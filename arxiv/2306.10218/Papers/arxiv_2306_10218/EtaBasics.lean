module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Papers.arxiv_2306_10218.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Dedekind Eta Quotients and the Ramanujan Differential Operator

Core definitions and basic analytic and transformation properties of Dedekind eta quotients
`∏_{t ∣ N} η(t z)^{r_t}` and the Ramanujan differential operator `D = q d/dq` for the
formalization of Akbary–Aygin (`arXiv:2306.10218`).

## Main declarations

- `etaQuotient`, `etaWeight`, `etaQOrder24`: Dedekind eta quotients, weight, and `24` times
  the leading `q`-exponent at `∞`.
- `etaQuotient_ne_zero`, `etaQuotient_mdifferentiable`: nonvanishing and holomorphicity on `ℍ`.
- `ramanujanDeriv`, `ramanujanDeriv_etaQuotient_div`: the Ramanujan operator `D = q d/dq` and
  the logarithmic derivative identity `D(f)/f = -∑_{t ∣ N} t r_t E_2(t z)`.
- `eta_pow_24_eq_discriminant`, `etaQuotient_pow_24_Gamma0`: `η(z)^24 = Δ(z)` and the 24th-power
  `Γ₀(N)` transformation law.
- `exists_etaQuotient_transform_rootOfUnity`, `exists_etaQuotient_sq_transform_rootOfUnity`:
  root-of-unity transformation multipliers of eta quotients and their squares under `Γ₀(N)`.

## Source correspondence

- `main.tex` (`arXiv:2306.10218`, Section 1 eq. `\label{eta}`, definition of `D`, and Section 3/4
  logarithmic derivative `D(f)/f`).
-/

public section

open scoped MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### Dedekind eta quotients and the Ramanujan differential operator -/

/-- An eta quotient of level `N` with integer exponents `r : ℕ → ℤ`:
`f(z) = ∏_{t ∣ N} η(t z)^{r_t}` (eq. `eta`). -/
noncomputable def etaQuotient (N : ℕ) (r : ℕ → ℤ) (z : ℍ) : ℂ :=
  ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * (z : ℂ)) ^ r t

theorem etaQuotient_def (N : ℕ) (r : ℕ → ℤ) (z : ℍ) :
    etaQuotient N r z = ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * (z : ℂ)) ^ r t := by rfl

/-- The weight `k = (1 / 2) ∑_{t ∣ N} r_t` attached to an eta quotient of level `N`. -/
def etaWeight (N : ℕ) (r : ℕ → ℤ) : ℚ :=
  (∑ t ∈ N.divisors, (r t : ℚ)) / 2

theorem etaWeight_def (N : ℕ) (r : ℕ → ℤ) :
    etaWeight N r = (∑ t ∈ N.divisors, (r t : ℚ)) / 2 := by rfl

/-- Twenty-four times the leading `q`-exponent at `∞`: `∑_{t ∣ N} t r_t`. -/
def etaQOrder24 (N : ℕ) (r : ℕ → ℤ) : ℤ :=
  ∑ t ∈ N.divisors, (t : ℤ) * r t

theorem etaQOrder24_def (N : ℕ) (r : ℕ → ℤ) :
    etaQOrder24 N r = ∑ t ∈ N.divisors, (t : ℤ) * r t := by rfl

/-- Every eta quotient is nonvanishing on the upper half-plane. -/
theorem etaQuotient_ne_zero (N : ℕ) (r : ℕ → ℤ) (z : ℍ) :
    etaQuotient N r z ≠ 0 := by
  rw [etaQuotient_def]
  refine Finset.prod_ne_zero_iff.mpr fun t ht ↦ zpow_ne_zero _ ?_
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors ht
  have hmem : (t : ℂ) * (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((t : ℂ) * (z : ℂ)).im
    simp [mul_im, htpos, z.im_pos]
  exact ModularForm.eta_ne_zero hmem

/-- Every eta quotient is holomorphic (`MDiff`) on the upper half-plane. -/
theorem etaQuotient_mdifferentiable (N : ℕ) (r : ℕ → ℤ) :
    MDiff (etaQuotient N r) := by
  have hfun : etaQuotient N r =
      ∏ t ∈ N.divisors, fun z : ℍ ↦ ModularForm.eta ((t : ℂ) * (z : ℂ)) ^ r t := by
    ext z
    simp [etaQuotient_def]
  rw [hfun]
  refine Finset.prod_induction
    (f := fun (t : ℕ) (z : ℍ) ↦ ModularForm.eta ((t : ℂ) * (z : ℂ)) ^ r t)
    (p := fun g : ℍ → ℂ ↦ MDiff g) (fun _ _ ha hb ↦ ha.mul hb)
    mdifferentiable_const fun t ht ↦ ?_
  intro z
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors ht
  have hmem : (t : ℂ) * (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((t : ℂ) * (z : ℂ)).im
    simp [mul_im, htpos, z.im_pos]
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w)) (z : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp (z : ℂ)
      (differentiableAt_id.const_mul (t : ℂ))
  have hzpow : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w) ^ r t) (z : ℂ) :=
    hcomp.zpow (Or.inl (ModularForm.eta_ne_zero hmem))
  exact (hzpow.mdifferentiableAt).comp z (UpperHalfPlane.mdifferentiable_coe z)

/-- The Ramanujan differential operator `D = q d/dq = (1 / (2πi)) d/dz`. -/
noncomputable def ramanujanDeriv (f : ℍ → ℂ) : ℍ → ℂ :=
  Derivative.normalizedDerivOfComplex f

theorem ramanujanDeriv_def (f : ℍ → ℂ) :
    ramanujanDeriv f = Derivative.normalizedDerivOfComplex f := by rfl

@[simp]
theorem ramanujanDeriv_apply (f : ℍ → ℂ) (z : ℍ) :
    ramanujanDeriv f z = Derivative.normalizedDerivOfComplex f z := by rfl

/-- Logarithmic derivative of an eta quotient with respect to `D`:
`D(f) / f = -∑_{t ∣ N} t r_t E_2(t z)`. -/
theorem ramanujanDeriv_etaQuotient_div (N : ℕ) (r : ℕ → ℤ) (z : ℍ) :
    ramanujanDeriv (etaQuotient N r) z / etaQuotient N r z =
      -∑ t ∈ N.divisors.attach,
        ((t.1 : ℂ) * (r t.1 : ℂ)) *
          eisensteinSeries 2 (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := by
  have hfactor : ∀ t ∈ N.divisors,
      DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w) ^ r t) (z : ℂ) ∧
        ModularForm.eta ((t : ℂ) * (z : ℂ)) ^ r t ≠ 0 := by
    intro t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors ht
    have hmem : (t : ℂ) * (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((t : ℂ) * (z : ℂ)).im
      simp [mul_im, htpos, z.im_pos]
    have hne := ModularForm.eta_ne_zero hmem
    have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w)) (z : ℂ) :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp (z : ℂ)
        (differentiableAt_id.const_mul (t : ℂ))
    exact ⟨hcomp.zpow (Or.inl hne), zpow_ne_zero _ hne⟩
  have hEq : (etaQuotient N r ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * w) ^ r t := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change etaQuotient N r (UpperHalfPlane.ofComplex w) = _
    have hcoe : ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hw)
    simp [etaQuotient_def, hcoe]
  have hderiv : deriv (etaQuotient N r ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      deriv (fun w : ℂ ↦ ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * w) ^ r t) (z : ℂ) :=
    hEq.deriv_eq
  rw [ramanujanDeriv_apply, Derivative.normalizedDerivOfComplex, hderiv]
  have hlog : deriv (fun w : ℂ ↦ ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * w) ^ r t) (z : ℂ) /
      etaQuotient N r z =
      ∑ t ∈ N.divisors, logDeriv (fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w) ^ r t) (z : ℂ) := by
    have hld := logDeriv_prod (s := N.divisors)
      (f := fun t (w : ℂ) ↦ ModularForm.eta ((t : ℂ) * w) ^ r t) (x := (z : ℂ))
      (fun t ht ↦ (hfactor t ht).2) (fun t ht ↦ (hfactor t ht).1)
    have hfn : (∏ t ∈ N.divisors, fun w : ℂ ↦ ModularForm.eta ((t : ℂ) * w) ^ r t) =
        fun w : ℂ ↦ ∏ t ∈ N.divisors, ModularForm.eta ((t : ℂ) * w) ^ r t := by
      ext w; simp
    rw [hfn] at hld
    simpa [logDeriv_apply, etaQuotient_def] using hld
  rw [mul_div_assoc, hlog, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have htpos : 0 < t.1 := Nat.pos_of_mem_divisors t.2
  have htz : ((scaleUHP t.1 htpos z : ℍ) : ℂ) = (t.1 : ℂ) * (z : ℂ) := coe_scaleUHP t.1 htpos z
  have hmem : (t.1 : ℂ) * (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    rw [← htz]; exact (scaleUHP t.1 htpos z).im_pos
  have hne : ModularForm.eta ((t.1 : ℂ) * (z : ℂ)) ≠ 0 := ModularForm.eta_ne_zero hmem
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) (z : ℂ) :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem).comp (z : ℂ)
      (differentiableAt_id.const_mul (t.1 : ℂ))
  have hld1 : logDeriv (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w) ^ r t.1) (z : ℂ) =
      (r t.1 : ℂ) * logDeriv (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) (z : ℂ) := by
    have h1 := logDeriv_comp (f := fun u : ℂ ↦ u ^ r t.1)
      (g := fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) (x := (z : ℂ))
      (differentiableAt_zpow.mpr (Or.inl hne)) hcomp
    rw [show (fun u : ℂ ↦ u ^ r t.1) ∘ (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) =
        (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w) ^ r t.1) from rfl] at h1
    rw [h1, logDeriv_zpow, logDeriv_apply]
    ring
  have hld2 : logDeriv (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) (z : ℂ) =
      (t.1 : ℂ) * logDeriv ModularForm.eta ((t.1 : ℂ) * (z : ℂ)) := by
    have h2 := logDeriv_comp (f := ModularForm.eta) (g := fun w : ℂ ↦ (t.1 : ℂ) * w) (x := (z : ℂ))
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmem)
      (differentiableAt_id.const_mul (t.1 : ℂ))
    have hd : deriv (fun w : ℂ ↦ (t.1 : ℂ) * w) (z : ℂ) = (t.1 : ℂ) := by
      simp
    rw [show ModularForm.eta ∘ (fun w : ℂ ↦ (t.1 : ℂ) * w) =
        (fun w : ℂ ↦ ModularForm.eta ((t.1 : ℂ) * w)) from rfl] at h2
    rw [h2, hd, mul_comm]
  rw [hld1, hld2, ← htz, ModularForm.logDeriv_eta_eq_E2 (scaleUHP t.1 htpos z),
    eisensteinSeries_two_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

/-- The 24th power of `η(z)` equals `Δ(z)` on `ℍ`. -/
theorem eta_pow_24_eq_discriminant (z : ℍ) :
    ModularForm.eta (z : ℂ) ^ 24 = ModularForm.discriminant z := by
  have h1 := ModularForm.discriminant_eq_q_prod z
  have h2 := TauCeti.ModularForm.eta_eq_exp_mul_tprod (z : ℂ)
  rw [h1, h2, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  · simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    congr 1
    ring
  · have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ < 1 := by
      rw [Complex.norm_exp]
      have hre : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)).re = -(2 * Real.pi * z.im) := by
        simp [mul_assoc]
      rw [hre, Real.exp_lt_one_iff]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have him : (0 : ℝ) < z.im := z.im_pos
      nlinarith
    have hmul : Multipliable fun n : ℕ ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * z) ^ (n + 1) :=
      ModularForm.multipliable_one_sub_pow hq
    rw [← Multipliable.tprod_pow hmul 24]
    refine tprod_congr fun n ↦ ?_
    rw [ModularForm.eta_q_eq_pow]

/-- Integer power of a nonzero complex number distributes over a finite sum in the exponent. -/
private theorem zpow_finset_sum {ι : Type*} {a : ℂ} (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

/-- The 24th power of an eta quotient transforms by `(cz + d)^{12 ∑ r_t}` under `Γ₀(N)`. -/
theorem etaQuotient_pow_24_Gamma0 {N : ℕ} (r : ℕ → ℤ) {M : SL(2, ℤ)} (hM : M ∈ Gamma0 N)
    (z : ℍ) :
    etaQuotient N r (M • z) ^ 24 =
      denom M z ^ (12 * ∑ t ∈ N.divisors, r t) * etaQuotient N r z ^ 24 := by
  rw [etaQuotient_def, etaQuotient_def, ← Finset.prod_pow, ← Finset.prod_pow,
    Finset.mul_sum, zpow_finset_sum (UpperHalfPlane.denom_ne_zero M z), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have htpos : 0 < t := Nat.pos_of_mem_divisors ht
  have htN : t ∣ N := Nat.dvd_of_mem_divisors ht
  have : NeZero t := ⟨htpos.ne'⟩
  have hc_dvd : (t : ℤ) ∣ M 1 0 :=
    (Int.ofNat_dvd.mpr htN).trans (CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hM)
  obtain ⟨c, hc⟩ := hc_dvd
  let M' : SL(2, ℤ) := TauCeti.conjScale t M c hc
  have hact : scaleUHP t htpos (M • z) = M' • scaleUHP t htpos z := by
    have hconj := TauCeti.mapGL_conjScale (d := t) M c hc
    have h1 : TauCeti.scaleGL t * mapGL ℝ M = mapGL ℝ M' * TauCeti.scaleGL t := by
      have := congrArg (· * TauCeti.scaleGL t) hconj
      simpa [mul_assoc] using this
    rw [scaleUHP_def, scaleUHP_def]
    change TauCeti.scaleGL t • (mapGL ℝ M • z) = mapGL ℝ M' • (TauCeti.scaleGL t • z)
    rw [← mul_smul, ← mul_smul, h1]
  have hden : denom M' (scaleUHP t htpos z) = denom M z := by
    have hM'10 : M' 1 0 = c := by
      change (TauCeti.conjScale t M c hc : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c
      simp [TauCeti.coe_conjScale]
    have hM'11 : M' 1 1 = M 1 1 := by
      change (TauCeti.conjScale t M c hc : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = M 1 1
      simp [TauCeti.coe_conjScale]
    change (((M' 1 0 : ℤ) : ℝ) : ℂ) * ((scaleUHP t htpos z : ℍ) : ℂ) +
        (((M' 1 1 : ℤ) : ℝ) : ℂ) =
      (((M 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((M 1 1 : ℤ) : ℝ) : ℂ)
    rw [hM'10, hM'11, coe_scaleUHP, hc]
    push_cast
    ring
  have hΔ : ModularForm.discriminant (M' • scaleUHP t htpos z) =
      denom M' (scaleUHP t htpos z) ^ 12 * ModularForm.discriminant (scaleUHP t htpos z) := by
    have hslash := CuspForm.discriminant.slash_action_eq' (mapGL ℝ M') (Set.mem_range_self _)
    have hval := congrFun hslash (scaleUHP t htpos z)
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at hval
    change ModularForm.discriminant (M' • scaleUHP t htpos z) *
        denom M' (scaleUHP t htpos z) ^ (-12 : ℤ) =
      ModularForm.discriminant (scaleUHP t htpos z) at hval
    have hne : denom M' (scaleUHP t htpos z) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
    have hmul := congrArg (denom M' (scaleUHP t htpos z) ^ 12 * ·) hval
    have hcancel : denom M' (scaleUHP t htpos z) ^ 12 *
        (ModularForm.discriminant (M' • scaleUHP t htpos z) *
          denom M' (scaleUHP t htpos z) ^ (-12 : ℤ)) =
        ModularForm.discriminant (M' • scaleUHP t htpos z) := by
      rw [_root_.zpow_neg, zpow_ofNat]
      field_simp [hne]
    rw [hcancel] at hmul
    exact hmul
  have hpow_zpow (w : ℂ) (m : ℤ) : (w ^ m) ^ (24 : ℕ) = (w ^ (24 : ℕ)) ^ m := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
  rw [hpow_zpow, hpow_zpow, ← coe_scaleUHP t htpos (M • z), ← coe_scaleUHP t htpos z,
    eta_pow_24_eq_discriminant, eta_pow_24_eq_discriminant, hact, hΔ, hden, mul_zpow,
    ← zpow_natCast, ← _root_.zpow_mul]
  congr 2

/-- A continuous complex function on `ℍ` whose `n`-th power is identically `1` (`n ≥ 1`) is
constant. -/
private theorem continuous_eq_const_of_pow_eq_one {g : ℍ → ℂ} (hg : Continuous g) {n : ℕ}
    (hn : 0 < n) (hpow : ∀ z : ℍ, g z ^ n = 1) (z : ℍ) :
    g z = g UpperHalfPlane.I := by
  let S : Finset ℂ := (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).roots.toFinset
  have hmem : ∀ w : ℍ, g w ∈ S := fun w ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    exact hpow w
  let U : Set ℍ := {w : ℍ | g w = g UpperHalfPlane.I}
  have hU_closed : IsClosed U := isClosed_eq hg continuous_const
  have hU_compl_closed : IsClosed Uᶜ := by
    have heq : Uᶜ = ⋃ c ∈ S.erase (g UpperHalfPlane.I), {w : ℍ | g w = c} := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, U]
      exact ⟨fun hne ↦ ⟨g w, ⟨hne, hmem w⟩, rfl⟩, fun ⟨c, ⟨hne, _⟩, hc⟩ ↦ hc ▸ hne⟩
    rw [heq]
    exact (S.erase (g UpperHalfPlane.I)).finite_toSet.isClosed_biUnion fun c _ ↦
      isClosed_eq hg continuous_const
  have hU_clopen : IsClopen U := ⟨hU_closed, isClosed_compl_iff.mp hU_compl_closed⟩
  have hne : U.Nonempty := ⟨UpperHalfPlane.I, rfl⟩
  have hU_univ : U = Set.univ := (isClopen_iff.mp hU_clopen).resolve_left hne.ne_empty
  exact Set.eq_univ_iff_forall.mp hU_univ z

/-- For an eta quotient of level `N` and integer weight `k` (`∑ r_t = 2k`) and any `M ∈ Γ₀(N)`,
there exists a 24th root of unity `ψ` such that `f(Mz) = ψ (cz + d)^k f(z)` for all `z ∈ ℍ`. -/
theorem exists_etaQuotient_transform_rootOfUnity {N : ℕ} (r : ℕ → ℤ) {k : ℤ}
    (hk : ∑ t ∈ N.divisors, r t = 2 * k) {M : SL(2, ℤ)} (hM : M ∈ Gamma0 N) :
    ∃ ψ : ℂ, ψ ^ 24 = 1 ∧
      ∀ z : ℍ, etaQuotient N r (M • z) = ψ * denom M z ^ k * etaQuotient N r z := by
  let g : ℍ → ℂ := fun z ↦ etaQuotient N r (M • z) / (denom M z ^ k * etaQuotient N r z)
  have hg24 : ∀ z : ℍ, g z ^ 24 = 1 := fun z ↦ by
    have hf : etaQuotient N r z ≠ 0 := etaQuotient_ne_zero N r z
    dsimp only [g]
    rw [div_pow, mul_pow, etaQuotient_pow_24_Gamma0 r hM z, hk]
    have hpow : (denom M z ^ k) ^ (24 : ℕ) = denom M z ^ (12 * (2 * k)) := by
      rw [← zpow_natCast, ← _root_.zpow_mul]
      congr 1; ring
    rw [hpow]
    exact div_self (mul_ne_zero (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero M z))
      (pow_ne_zero 24 hf))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun z : ℍ ↦ etaQuotient N r (M • z)) :=
      (etaQuotient_mdifferentiable N r).continuous.comp
        (continuous_const_smul (mapGL ℝ M))
    have h2 : Continuous (fun z : ℍ ↦ denom M z ^ k) :=
      Continuous.zpow₀ (by unfold UpperHalfPlane.denom; fun_prop) k
        (fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero M z))
    have h3 : Continuous (etaQuotient N r) := (etaQuotient_mdifferentiable N r).continuous
    exact h1.div (h2.mul h3) (fun z ↦ mul_ne_zero
      (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero M z)) (etaQuotient_ne_zero N r z))
  have hconst : ∀ z : ℍ, g z = g UpperHalfPlane.I :=
    continuous_eq_const_of_pow_eq_one hg_cont (by norm_num) hg24
  refine ⟨g UpperHalfPlane.I, hg24 UpperHalfPlane.I, fun z ↦ ?_⟩
  have h := hconst z
  dsimp only [g] at h
  have hne : denom M z ^ k * etaQuotient N r z ≠ 0 :=
    mul_ne_zero (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero M z)) (etaQuotient_ne_zero N r z)
  rw [div_eq_iff hne] at h
  rw [h, mul_assoc]

/-- For an eta quotient of arbitrary half-integer weight (`∑ r_t = w : ℤ`) and any `M ∈ Γ₀(N)`,
there exists a 12th root of unity `ψ` such that
`f(Mz)^2 = ψ (cz + d)^w f(z)^2` for all `z ∈ ℍ`. -/
theorem exists_etaQuotient_sq_transform_rootOfUnity {N : ℕ} (r : ℕ → ℤ) {M : SL(2, ℤ)}
    (hM : M ∈ Gamma0 N) :
    ∃ ψ : ℂ, ψ ^ 12 = 1 ∧ ∀ z : ℍ,
      etaQuotient N r (M • z) ^ 2 =
        ψ * denom M z ^ (∑ t ∈ N.divisors, r t) * etaQuotient N r z ^ 2 := by
  let w : ℤ := ∑ t ∈ N.divisors, r t
  let g : ℍ → ℂ := fun z ↦ etaQuotient N r (M • z) ^ 2 / (denom M z ^ w * etaQuotient N r z ^ 2)
  have hg12 : ∀ z : ℍ, g z ^ 12 = 1 := fun z ↦ by
    have hf : etaQuotient N r z ≠ 0 := etaQuotient_ne_zero N r z
    dsimp only [g]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, show 2 * 12 = 24 by rfl,
      etaQuotient_pow_24_Gamma0 r hM z]
    have hpow : (denom M z ^ w) ^ (12 : ℕ) = denom M z ^ (12 * w) := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
      norm_cast
    rw [hpow]
    exact div_self (mul_ne_zero (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero M z))
      (pow_ne_zero 24 hf))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun z : ℍ ↦ etaQuotient N r (M • z) ^ 2) :=
      ((etaQuotient_mdifferentiable N r).continuous.comp
        (continuous_const_smul (mapGL ℝ M))).pow 2
    have h2 : Continuous (fun z : ℍ ↦ denom M z ^ w) :=
      Continuous.zpow₀ (by unfold UpperHalfPlane.denom; fun_prop) w
        (fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero M z))
    have h3 : Continuous (fun z : ℍ ↦ etaQuotient N r z ^ 2) :=
      (etaQuotient_mdifferentiable N r).continuous.pow 2
    exact h1.div (h2.mul h3) (fun z ↦ mul_ne_zero
      (zpow_ne_zero w (UpperHalfPlane.denom_ne_zero M z))
      (pow_ne_zero 2 (etaQuotient_ne_zero N r z)))
  have hconst : ∀ z : ℍ, g z = g UpperHalfPlane.I :=
    continuous_eq_const_of_pow_eq_one hg_cont (by norm_num) hg12
  refine ⟨g UpperHalfPlane.I, hg12 UpperHalfPlane.I, fun z ↦ ?_⟩
  have h := hconst z
  dsimp only [g] at h
  have hne : denom M z ^ w * etaQuotient N r z ^ 2 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero w (UpperHalfPlane.denom_ne_zero M z))
      (pow_ne_zero 2 (etaQuotient_ne_zero N r z))
  rw [div_eq_iff hne] at h
  rw [h, mul_assoc]

end Papers.arxiv_2306_10218
