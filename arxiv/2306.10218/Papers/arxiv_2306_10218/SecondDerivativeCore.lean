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

public import Papers.arxiv_2306_10218.EtaBasics
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Second-Order Derivatives of Eta Quotients: Core Transformation Laws and Level-4 Identities

First part of Section 4 of Akbary–Aygin (`arXiv:2306.10218`), formalizing Lemma 4.2, Proposition
4.1, the Ramanujan and Williams weight-2 Eisenstein product identities (`conv1`–`convlast`), and
the corrected level-4 expansion of `D^2(f) / f` (`secondDerivCoeffs4`, restoring `+(1/6) r_1 r_4`
omitted in `main.tex` line 929; see `README.md#formalization-notes`) under standard Lean axioms.

## Main declarations

- Differential rules: `ramanujanDeriv_mdifferentiable`, `ramanujanDeriv_add`, `ramanujanDeriv_sub`,
  `ramanujanDeriv_const_mul`, `ramanujanDeriv_mul`, `mdifferentiable_comp_scaleUHP`,
  `ramanujanDeriv_scaleUHP`, `ramanujanDeriv_div_sq`.
- Transformation laws & weight determination: `ramanujanDeriv_logDeriv_SL_smul`,
  `ramanujanDeriv_two_div_SL_smul`, `ramanujanDeriv_two_div_SL_smul_of_sq`, `proposition_4_1`.
- Ramanujan/Williams identities & level-4 expansion: `eisensteinSeries_two_sq`,
  `eisensteinDiffMF_two_sq`, `eisensteinSeries_two_mul_two`, `eisensteinDiffMF_four_sq`,
  `eisensteinSeries_two_mul_four`, `eisensteinSeries_two_scale_two_sq`,
  `eisensteinSeries_two_scale_four_sq`, `eisensteinSeries_two_mul_two_four`, `secondDerivCoeffs4`,
  `ramanujanDeriv_two_etaQuotient_four_div`, `secondDerivEtaQuotient4MF`,
  `secondDerivEtaQuotient4MF_mem_eisensteinSpace`.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### 1. Differential rules for `ramanujanDeriv` -/

private theorem mdiff_div_of_ne_zero {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hne : ∀ z : ℍ, g z ≠ 0) : MDiff fun z : ℍ ↦ f z / g z := fun z ↦
  UpperHalfPlane.mdifferentiableAt_iff.mpr ((UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)).div
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hg z)) (by simpa using hne z))

private theorem mul_mem_upperHalfPlaneSet {d : ℕ} (hd : 0 < d) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    (d : ℂ) * w ∈ UpperHalfPlane.upperHalfPlaneSet := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  change 0 < ((d : ℂ) * w).im; simp [mul_im, hdpos, show 0 < w.im from hw]

private theorem scaleUHP_ofComplex {d : ℕ} (hd : 0 < d) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    scaleUHP d hd (UpperHalfPlane.ofComplex w) = UpperHalfPlane.ofComplex ((d : ℂ) * w) := by
  ext; simp only [coe_scaleUHP, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos (mul_mem_upperHalfPlaneSet hd hw)]

theorem ramanujanDeriv_mdifferentiable {f : ℍ → ℂ} (hf : MDiff f) : MDiff (ramanujanDeriv f) :=
  by rw [ramanujanDeriv_def]; exact Derivative.normalizedDerivOfComplex_mdifferentiable hf

theorem ramanujanDeriv_add {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    ramanujanDeriv (fun w ↦ f w + g w) z = ramanujanDeriv f z + ramanujanDeriv g z := by
  simpa only [ramanujanDeriv_apply, Pi.add_def, Pi.add_apply] using
    congrFun (Derivative.normalizedDerivOfComplex_add f g hf hg) z

theorem ramanujanDeriv_sub {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    ramanujanDeriv (fun w ↦ f w - g w) z = ramanujanDeriv f z - ramanujanDeriv g z := by
  simpa only [ramanujanDeriv_apply, Pi.sub_def, Pi.sub_apply] using
    congrFun (Derivative.normalizedDerivOfComplex_sub f g hf hg) z

theorem ramanujanDeriv_const_mul (c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    ramanujanDeriv (fun w ↦ c * f w) z = c * ramanujanDeriv f z := by
  rw [show (fun w ↦ c * f w) = c • f by ext; simp]
  simpa only [ramanujanDeriv_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (Derivative.normalizedDerivOfComplex_smul c f hf) z

theorem ramanujanDeriv_mul {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    ramanujanDeriv (fun w ↦ f w * g w) z =
      ramanujanDeriv f z * g z + f z * ramanujanDeriv g z := by
  simpa only [ramanujanDeriv_apply, Pi.mul_def, Pi.add_apply, Pi.mul_apply] using
    congrFun (Derivative.normalizedDerivOfComplex_mul f g hf hg) z

theorem mdifferentiable_comp_scaleUHP {g : ℍ → ℂ} (hg : MDiff g) (d : ℕ) (hd : 0 < d) :
    MDiff (fun z : ℍ ↦ g (scaleUHP d hd z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hg ⊢; intro z hz
  refine ((hg ((d : ℂ) * z) (mul_mem_upperHalfPlaneSet hd hz)).comp z
    (differentiableWithinAt_id.const_mul (d : ℂ))
    (fun _ hw ↦ mul_mem_upperHalfPlaneSet hd hw)).congr_of_eventuallyEq ?_
      (congrArg g (scaleUHP_ofComplex hd hz))
  filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
  exact congrArg g (scaleUHP_ofComplex hd hw)

theorem ramanujanDeriv_scaleUHP {g : ℍ → ℂ} (hg : MDiff g) (d : ℕ) (hd : 0 < d) (z : ℍ) :
    ramanujanDeriv (fun w ↦ g (scaleUHP d hd w)) z =
      (d : ℂ) * ramanujanDeriv g (scaleUHP d hd z) := by
  have hg_at : DifferentiableAt ℂ (g ∘ UpperHalfPlane.ofComplex) ((d : ℂ) * (z : ℂ)) := by
    rw [← coe_scaleUHP d hd z]; exact UpperHalfPlane.mdifferentiableAt_iff.mp (hg (scaleUHP d hd z))
  have heq : ((fun w ↦ g (scaleUHP d hd w)) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ (g ∘ UpperHalfPlane.ofComplex) ((d : ℂ) * w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact congrArg g (scaleUHP_ofComplex hd hw)
  have hder : deriv (fun w : ℂ ↦ (g ∘ UpperHalfPlane.ofComplex) ((d : ℂ) * w)) (z : ℂ) =
      deriv (g ∘ UpperHalfPlane.ofComplex) ((d : ℂ) * (z : ℂ)) * (d : ℂ) := by
    simpa [Function.comp_def] using
      ((hg_at.hasDerivAt.comp (z : ℂ) ((hasDerivAt_id (z : ℂ)).const_mul (d : ℂ)))).deriv
  rw [ramanujanDeriv_apply, ramanujanDeriv_apply, Derivative.normalizedDerivOfComplex,
    Derivative.normalizedDerivOfComplex, heq.deriv_eq, hder, ← coe_scaleUHP d hd z]; ring

theorem ramanujanDeriv_div_sq {f : ℍ → ℂ} (hf : MDiff f) (hne : ∀ z : ℍ, f z ≠ 0) (z : ℍ) :
    ramanujanDeriv (ramanujanDeriv f) z / f z =
      ramanujanDeriv (fun w ↦ ramanujanDeriv f w / f w) z + (ramanujanDeriv f z / f z) ^ 2 := by
  have hm := ramanujanDeriv_mul
    (mdiff_div_of_ne_zero (ramanujanDeriv_mdifferentiable hf) hf hne) hf z
  rw [show (fun w ↦ (ramanujanDeriv f w / f w) * f w) = ramanujanDeriv f from
    funext fun w ↦ div_mul_cancel₀ _ (hne w)] at hm; rw [hm]; field_simp [hne z]

/-! ### 2. Transformation of `D(f)/f` and `D^2(f)/f` under `SL(2, ℤ)` (Lemma 4.2) -/

private theorem zpow_cancel {x : ℂ} (hx : x ≠ 0) (n : ℕ) (k : ℤ) (hk : (n : ℤ) + k = 0) (y : ℂ) :
    x ^ n * (x ^ k * y) = y := by
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hx, hk, zpow_zero, one_mul]

private theorem ramanujanDeriv_SL_smul_zero {F : ℍ → ℂ} (hF : MDiff F) (M : SL(2, ℤ)) (z : ℍ) :
    ramanujanDeriv (fun w ↦ F (M • w)) z = denom M z ^ (-2 : ℤ) * ramanujanDeriv F (M • z) := by
  have h := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := 0) hF (γ := M)) z
  rw [show F ∣[(0 : ℤ)] M = fun w ↦ F (M • w) by ext w; rw [ModularForm.SL_slash_apply]; simp] at h
  simpa only [ramanujanDeriv_apply, ramanujanDeriv_def, Pi.sub_apply, ModularForm.SL_slash_apply,
    zero_add, Int.cast_zero, zero_mul, sub_zero, mul_comm] using h

private theorem denom_pow_comp_ofComplex_eq (M : SL(2, ℤ)) (n : ℕ) (z : ℍ) :
    ((fun w : ℍ ↦ denom M w ^ n) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      fun u : ℂ ↦ denom (M : GL (Fin 2) ℝ) u ^ n := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
  simp only [Function.comp_apply]; congr 1
  change (((M 1 0 : ℤ) : ℝ) : ℂ) * ((UpperHalfPlane.ofComplex u : ℍ) : ℂ) + _ = _
  rw [congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hu)]; rfl

private theorem mdifferentiable_denom_pow (M : SL(2, ℤ)) (n : ℕ) :
    MDiff (fun w : ℍ ↦ denom M w ^ n) := fun w ↦ by
  have hd : DifferentiableAt ℂ (fun v : ℂ ↦ denom (M : GL (Fin 2) ℝ) v ^ n) (w : ℂ) := by
    simpa only [zpow_natCast] using
      (UpperHalfPlane.hasDerivAt_denom_zpow (M : GL (Fin 2) ℝ) n w).differentiableAt
  exact UpperHalfPlane.mdifferentiableAt_iff.mpr
    (hd.congr_of_eventuallyEq (denom_pow_comp_ofComplex_eq M n w))

private theorem mdifferentiable_c_div_denom (M : SL(2, ℤ)) :
    MDiff (fun w : ℍ ↦ (M 1 0 : ℂ) / denom M w) :=
  mdiff_div_of_ne_zero mdifferentiable_const
    (by simpa only [pow_one] using mdifferentiable_denom_pow M 1)
    (fun w ↦ UpperHalfPlane.denom_ne_zero M w)

private theorem ramanujanDeriv_c_div_denom (M : SL(2, ℤ)) (z : ℍ) :
    ramanujanDeriv (fun w ↦ (M 1 0 : ℂ) / denom M w) z =
      -(1 / (2 * Real.pi * Complex.I)) * ((M 1 0 : ℂ) / denom M z) ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd2 : (fun w : ℍ ↦ (M 1 0 : ℂ) / denom M w) =
      (1 / (2 * Real.pi * Complex.I) : ℂ) • EisensteinSeries.D2 M := by
    ext w; simp only [Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2]; field_simp [hpi, I_ne_zero]
  have hD2 : MDiff (EisensteinSeries.D2 M) := by
    rw [show EisensteinSeries.D2 M = fun w : ℍ ↦ (2 * Real.pi * Complex.I) *
      ((M 1 0 : ℂ) / denom M w) by ext w; simp only [EisensteinSeries.D2]; ring]
    simpa only [Pi.mul_def] using mdifferentiable_const.mul (mdifferentiable_c_div_denom M)
  have hm := congrFun (Derivative.normalizedDerivOfComplex_smul
    (1 / (2 * Real.pi * Complex.I) : ℂ) (EisensteinSeries.D2 M) hD2) z
  rw [← hd2, ← ramanujanDeriv_apply] at hm; rw [hm, Pi.smul_apply, smul_eq_mul,
    Derivative.normalizedDerivOfComplex_D2]
  field_simp [UpperHalfPlane.denom_ne_zero M z, hpi, Complex.I_ne_zero]

/-- First-order logarithmic derivative transformation under `SL(2, ℤ)`:
if `f(Mz) = ψ (cz + d)^k f(z)`, then
`(cz + d)^{-2} D(f)(Mz) / f(Mz) = D(f)(z) / f(z) + (k / (2πi)) (c / (cz + d))`. -/
theorem ramanujanDeriv_logDeriv_SL_smul {f : ℍ → ℂ} (hf : MDiff f) (hne : ∀ z : ℍ, f z ≠ 0)
    (M : SL(2, ℤ)) (k : ℤ) {ψ : ℂ} (hψ : ψ ≠ 0)
    (htrans : ∀ z : ℍ, f (M • z) = ψ * denom M z ^ k * f z) (z : ℍ) :
    denom M z ^ (-2 : ℤ) * (ramanujanDeriv f (M • z) / f (M • z)) =
      ramanujanDeriv f z / f z +
        (k : ℂ) / (2 * Real.pi * Complex.I) * ((M 1 0 : ℂ) / denom M z) := by
  have hden : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hslash : f ∣[k] M = ψ • f := by
    ext w; rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, htrans w, mul_assoc,
      mul_comm (f w), ← mul_assoc, mul_assoc ψ, ← zpow_add₀ (UpperHalfPlane.denom_ne_zero M w),
      add_neg_cancel, zpow_zero, mul_one]
  have hD := congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k := k) hf (γ := M)) z
  rw [hslash, Derivative.normalizedDerivOfComplex_smul ψ f hf] at hD; simp only [Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, ModularForm.SL_slash_apply, ← ramanujanDeriv_apply] at hD
  rw [show denom M z ^ (-(k + 2)) = denom M z ^ (-k) * denom M z ^ (-2 : ℤ) by
    rw [show -(k + 2) = -k + (-2 : ℤ) by ring, zpow_add₀ hden]] at hD
  have hdiv := congrArg (fun u : ℂ ↦ u / (ψ * f z)) hD
  rw [htrans z]; rw [_root_.zpow_neg (denom M z) k] at hdiv
  field_simp [hψ, hne z, hden, hpi, Complex.I_ne_zero, zpow_ne_zero k hden] at hdiv ⊢
  linear_combination -hdiv

private theorem ramanujanDeriv_two_div_of_logDeriv_SL_smul {f : ℍ → ℂ} (hf : MDiff f)
    (hne : ∀ z : ℍ, f z ≠ 0) (M : SL(2, ℤ)) (k : ℂ)
    (hlog : ∀ z : ℍ, denom M z ^ (-2 : ℤ) * (ramanujanDeriv f (M • z) / f (M • z)) =
      ramanujanDeriv f z / f z + k / (2 * Real.pi * Complex.I) * ((M 1 0 : ℂ) / denom M z))
    (z : ℍ) :
    denom M z ^ (-4 : ℤ) * (ramanujanDeriv (ramanujanDeriv f) (M • z) / f (M • z)) =
      ramanujanDeriv (ramanujanDeriv f) z / f z +
        ((k + 1) / (Real.pi * Complex.I)) * (ramanujanDeriv f z / f z) *
          ((M 1 0 : ℂ) / denom M z) -
        (k * (k + 1) / (4 * (Real.pi : ℂ) ^ 2)) * ((M 1 0 : ℂ) / denom M z) ^ 2 := by
  let L : ℍ → ℂ := fun w ↦ ramanujanDeriv f w / f w
  have hL : MDiff L := mdiff_div_of_ne_zero (ramanujanDeriv_mdifferentiable hf) hf hne
  have hLM : ∀ w : ℍ, L (M • w) =
      denom M w ^ (2 : ℕ) * (L w + k / (2 * Real.pi * Complex.I) * ((M 1 0 : ℂ) / denom M w)) :=
    fun w ↦ by
      have hm := congrArg (denom M w ^ (2 : ℕ) * ·) (hlog w)
      rwa [zpow_cancel (UpperHalfPlane.denom_ne_zero M w) 2 (-2) rfl] at hm
  have hden0 : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden_deriv : ramanujanDeriv (fun w : ℍ ↦ denom M w ^ (2 : ℕ)) z =
      (1 / (Real.pi * Complex.I)) * (M 1 0 : ℂ) * denom M z := by
    have hd : HasDerivAt (fun u : ℂ ↦ denom (M : GL (Fin 2) ℝ) u ^ (2 : ℕ))
        (2 * (M 1 0 : ℂ) * denom (M : GL (Fin 2) ℝ) z) (z : ℂ) := by
      simpa using UpperHalfPlane.hasDerivAt_denom_zpow (M : GL (Fin 2) ℝ) 2 z
    rw [ramanujanDeriv_apply, Derivative.normalizedDerivOfComplex,
      (denom_pow_comp_ofComplex_eq M 2 z).deriv_eq, hd.deriv]; field_simp [hpi, Complex.I_ne_zero]
  let R : ℍ → ℂ := fun w ↦ L w + k / (2 * Real.pi * Complex.I) * ((M 1 0 : ℂ) / denom M w)
  have hterm_mdiff : MDiff (fun w : ℍ ↦
      (k / (2 * Real.pi * Complex.I)) * ((M 1 0 : ℂ) / denom M w)) := by
    simpa only [Pi.mul_def] using mdifferentiable_const.mul (mdifferentiable_c_div_denom M)
  have hDR : ramanujanDeriv R z = ramanujanDeriv L z +
      (k / (4 * (Real.pi : ℂ) ^ 2)) * ((M 1 0 : ℂ) / denom M z) ^ 2 := by
    dsimp only [R]; rw [ramanujanDeriv_add hL hterm_mdiff z,
      ramanujanDeriv_const_mul _ (mdifferentiable_c_div_denom M) z, ramanujanDeriv_c_div_denom M z]
    field_simp [hpi, Complex.I_ne_zero]; linear_combination -4 * k * (M 1 0 : ℂ) ^ 2 * Complex.I_sq
  have hDLM : denom M z ^ (-2 : ℤ) * ramanujanDeriv L (M • z) =
      ramanujanDeriv (fun w ↦ denom M w ^ (2 : ℕ)) z * R z +
        denom M z ^ (2 : ℕ) * ramanujanDeriv R z := by
    rw [← ramanujanDeriv_SL_smul_zero hL M z,
      show (fun w : ℍ ↦ L (M • w)) = (fun w : ℍ ↦ denom M w ^ (2 : ℕ) * R w) from funext hLM]
    exact ramanujanDeriv_mul (mdifferentiable_denom_pow M 2)
      (by simpa only [R, Pi.add_def] using hL.add hterm_mdiff) z
  have hsq_z := ramanujanDeriv_div_sq hf hne z; rw [ramanujanDeriv_div_sq hf hne (M • z)]
  change denom M z ^ (-4 : ℤ) * (ramanujanDeriv L (M • z) + L (M • z) ^ 2) = _
  rw [mul_add, show denom M z ^ (-4 : ℤ) * ramanujanDeriv L (M • z) =
      denom M z ^ (-2 : ℤ) * (denom M z ^ (-2 : ℤ) * ramanujanDeriv L (M • z)) by
      rw [← mul_assoc, ← zpow_add₀ hden0]; norm_num, hDLM,
    show denom M z ^ (-4 : ℤ) * L (M • z) ^ 2 = R z ^ 2 by
      rw [hLM z, mul_pow, ← mul_assoc, show denom M z ^ (-4 : ℤ) * (denom M z ^ (2 : ℕ)) ^ 2 = 1 by
        rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hden0]; simp, one_mul], hden_deriv, hDR,
    show ramanujanDeriv L z = ramanujanDeriv (ramanujanDeriv f) z / f z - L z ^ 2 by
      change ramanujanDeriv (ramanujanDeriv f) z / f z = ramanujanDeriv L z + L z ^ 2 at hsq_z
      linear_combination -hsq_z]
  dsimp only [R, L]; rw [_root_.zpow_neg (denom M z) 2, zpow_ofNat]
  field_simp [hden0, hpi, Complex.I_ne_zero, hne z]
  linear_combination (M 1 0 : ℂ) ^ 2 * f z ^ 2 * (4 * k ^ 2 + 8 * k) * Complex.I_sq

/-- Lemma 4.2 (eqs. `\label{transformation}` and `\label{second-der}`):
if `f` is nonvanishing and holomorphic on `ℍ` with `f(Mz) = ψ (cz + d)^k f(z)` (`k : ℤ`, `ψ ≠ 0`),
then `(cz + d)^{-4} D^2(f)(Mz) / f(Mz)` satisfies the second-order transformation formula. -/
theorem ramanujanDeriv_two_div_SL_smul {f : ℍ → ℂ} (hf : MDiff f) (hne : ∀ z : ℍ, f z ≠ 0)
    (M : SL(2, ℤ)) (k : ℤ) {ψ : ℂ} (hψ : ψ ≠ 0)
    (htrans : ∀ z : ℍ, f (M • z) = ψ * denom M z ^ k * f z) (z : ℍ) :
    denom M z ^ (-4 : ℤ) * (ramanujanDeriv (ramanujanDeriv f) (M • z) / f (M • z)) =
      ramanujanDeriv (ramanujanDeriv f) z / f z +
        (((k : ℂ) + 1) / (Real.pi * Complex.I)) * (ramanujanDeriv f z / f z) *
          ((M 1 0 : ℂ) / denom M z) -
        ((k : ℂ) * ((k : ℂ) + 1) / (4 * (Real.pi : ℂ) ^ 2)) *
          ((M 1 0 : ℂ) / denom M z) ^ 2 :=
  ramanujanDeriv_two_div_of_logDeriv_SL_smul hf hne M (k : ℂ)
    (ramanujanDeriv_logDeriv_SL_smul hf hne M k hψ htrans) z

/-- Half-integer weight version of Lemma 4.2 via `f^2`:
if `f(Mz)^2 = ψ (cz + d)^w f(z)^2` (`w : ℤ`, `ψ ≠ 0`), then eq. `\label{second-der}` holds with
`k = w / 2`. -/
theorem ramanujanDeriv_two_div_SL_smul_of_sq {f : ℍ → ℂ} (hf : MDiff f) (hne : ∀ z : ℍ, f z ≠ 0)
    (M : SL(2, ℤ)) (w : ℤ) {ψ : ℂ} (hψ : ψ ≠ 0)
    (htrans : ∀ z : ℍ, f (M • z) ^ 2 = ψ * denom M z ^ w * f z ^ 2) (z : ℍ) :
    denom M z ^ (-4 : ℤ) * (ramanujanDeriv (ramanujanDeriv f) (M • z) / f (M • z)) =
      ramanujanDeriv (ramanujanDeriv f) z / f z +
        (((w : ℂ) / 2 + 1) / (Real.pi * Complex.I)) * (ramanujanDeriv f z / f z) *
          ((M 1 0 : ℂ) / denom M z) -
        (((w : ℂ) / 2) * ((w : ℂ) / 2 + 1) / (4 * (Real.pi : ℂ) ^ 2)) *
          ((M 1 0 : ℂ) / denom M z) ^ 2 := by
  refine ramanujanDeriv_two_div_of_logDeriv_SL_smul hf hne M ((w : ℂ) / 2) (fun u ↦ ?_) z
  have hlog2 := ramanujanDeriv_logDeriv_SL_smul (by simpa only [sq, Pi.mul_def] using hf.mul hf)
    (fun v ↦ pow_ne_zero 2 (hne v)) M w hψ htrans u
  have hDsq : ∀ v : ℍ, ramanujanDeriv (fun x ↦ f x ^ 2) v / f v ^ 2 =
      2 * (ramanujanDeriv f v / f v) := fun v ↦ by
    have hm := ramanujanDeriv_mul hf hf v; simp only [← sq] at hm; rw [hm]; field_simp [hne v]; ring
  rw [hDsq (M • u), hDsq u] at hlog2; linear_combination (1 / 2 : ℂ) * hlog2

/-! ### 3. Weight determination for `D^2(f)/f` (Proposition 4.1) -/

private def gamma0TestMatrix (N n : ℕ) : SL(2, ℤ) :=
  ⟨!![1, (n : ℤ); (N : ℤ), 1 + (n : ℤ) * (N : ℤ)], by rw [Matrix.det_fin_two_of]; ring⟩

private theorem gamma0TestMatrix_mem {N : ℕ} (n : ℕ) : gamma0TestMatrix N n ∈ Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]; simp [gamma0TestMatrix]

private theorem polynomial_eq_zero_of_infinite_eval {P : Polynomial ℂ} {x : ℕ → ℂ}
    (hinj : Function.Injective x) {S : Set ℕ} (hS : S.Infinite)
    (heval : ∀ n ∈ S, P.eval (x n) = 0) : P = 0 := by
  by_contra hP
  refine (hS.image hinj.injOn).not_finite ((P.roots.toFinset.finite_toSet).subset ?_)
  rintro _ ⟨n, hn, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]; exact heval n hn

private theorem coeff_C_mul_X_pow_eq (c : ℂ) (d k : ℕ) :
    (Polynomial.C c * Polynomial.X ^ d).coeff k = if d = k then c else 0 := by
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  exact if_congr eq_comm rfl rfl

private theorem finite_roots_twelve : Finite {u : ℂ | u ^ 12 = 1} :=
  Set.Finite.to_subtype
    (((Polynomial.X ^ 12 - Polynomial.C (1 : ℂ)).roots.toFinset.finite_toSet).subset fun u hu ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by norm_num) (1 : ℂ))]
      simpa [Polynomial.IsRoot.def, sub_eq_zero] using hu)

/-- Proposition 4.1:
if `f = etaQuotient N₁ r₁` and `D^2(f)/f = c₀ * etaQuotient N₂ r₂` with `c₀ ≠ 0` and
`N₁, N₂ > 0`, then `etaWeight N₁ r₁ = -1`, `etaWeight N₂ r₂ = 4`, and `D^2(f)/f` transforms
with trivial multiplier `χ_M = 1` of weight `4` on `Γ₀(N₁ * N₂)`. -/
theorem proposition_4_1 {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (r₁ r₂ : ℕ → ℤ)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (heq : ∀ z : ℍ,
      ramanujanDeriv (ramanujanDeriv (etaQuotient N₁ r₁)) z / etaQuotient N₁ r₁ z =
        c₀ * etaQuotient N₂ r₂ z) :
    etaWeight N₁ r₁ = -1 ∧ etaWeight N₂ r₂ = 4 ∧
      ∀ M ∈ Gamma0 (N₁ * N₂), ∀ z : ℍ,
        (ramanujanDeriv (ramanujanDeriv (etaQuotient N₁ r₁)) (M • z) /
            etaQuotient N₁ r₁ (M • z)) =
          denom M z ^ (4 : ℕ) *
            (ramanujanDeriv (ramanujanDeriv (etaQuotient N₁ r₁)) z / etaQuotient N₁ r₁ z) := by
  let f : ℍ → ℂ := etaQuotient N₁ r₁
  let g : ℍ → ℂ := fun z ↦ ramanujanDeriv (ramanujanDeriv f) z / f z
  let N : ℕ := N₁ * N₂
  have hN : 0 < N := Nat.mul_pos hN₁ hN₂; have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf_mdiff : MDiff f := etaQuotient_mdifferentiable N₁ r₁
  have hf_ne : ∀ z : ℍ, f z ≠ 0 := etaQuotient_ne_zero N₁ r₁
  have hg_ne : ∀ z : ℍ, g z ≠ 0 := fun z ↦ by
    change ramanujanDeriv (ramanujanDeriv f) z / f z ≠ 0
    rw [heq z]; exact mul_ne_zero hc₀ (etaQuotient_ne_zero N₂ r₂ z)
  let w₁ : ℤ := ∑ t ∈ N₁.divisors, r₁ t; let w₂ : ℤ := ∑ t ∈ N₂.divisors, r₂ t
  let k : ℂ := (w₁ : ℂ) / 2
  have hg_sq_transform : ∀ {M : SL(2, ℤ)}, M ∈ Gamma0 N →
      ∃ χ : ℂ, χ ^ 12 = 1 ∧ ∀ z : ℍ, g (M • z) ^ 2 = χ * denom M z ^ w₂ * g z ^ 2 := by
    intro M hM; obtain ⟨χ, hχ12, hχ⟩ := exists_etaQuotient_sq_transform_rootOfUnity r₂
      (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd (Nat.dvd_mul_left N₂ N₁) hM)
    exact ⟨χ, hχ12, fun z ↦ by simp only [g, f, heq (M • z), heq z, mul_pow]; rw [hχ z]; ring⟩
  have hpointwise : ∀ z : ℍ, w₂ = 8 ∧
      (((k + 1) / (Real.pi * Complex.I)) * (ramanujanDeriv f z / f z) * (N : ℂ) = 0 ∧
        (k * (k + 1) / (4 * (Real.pi : ℂ) ^ 2)) * (N : ℂ) ^ 2 = 0) := by
    intro z
    choose χ hχ12 hχ_eq using fun n : ℕ ↦ hg_sq_transform (gamma0TestMatrix_mem (N := N) n)
    have : Finite {u : ℂ | u ^ 12 = 1} := finite_roots_twelve
    let χ' : ℕ → {u : ℂ | u ^ 12 = 1} := fun n ↦ ⟨χ n, hχ12 n⟩
    obtain ⟨⟨χ₀, hχ₀12⟩, hS_coe⟩ := Finite.exists_infinite_fiber χ'
    let S : Set ℕ := χ' ⁻¹' {⟨χ₀, hχ₀12⟩}
    have hS : S.Infinite := Set.infinite_coe_iff.mp hS_coe
    let x : ℕ → ℂ := fun n ↦ denom (gamma0TestMatrix N n) z
    have hx_val : ∀ n : ℕ, x n = (N : ℂ) * (z : ℂ) + 1 + (n : ℂ) * (N : ℂ) := fun n ↦ by
      change (((N : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((1 + (n : ℤ) * (N : ℤ) : ℤ) : ℝ) : ℂ) = _
      push_cast; ring
    have hx_inj : Function.Injective x := fun n₁ n₂ h ↦ by
      rw [hx_val, hx_val] at h
      exact Nat.cast_injective (mul_right_cancel₀ hN0 (by linear_combination h))
    let b₁ : ℂ := ((k + 1) / (Real.pi * Complex.I)) * (ramanujanDeriv f z / f z) * (N : ℂ)
    let b₂ : ℂ := -(k * (k + 1) / (4 * (Real.pi : ℂ) ^ 2)) * (N : ℂ) ^ 2
    have hrel : ∀ n ∈ S, χ₀ * g z ^ 2 * x n ^ w₂ =
        (g z * x n ^ (4 : ℕ) + b₁ * x n ^ (3 : ℕ) + b₂ * x n ^ (2 : ℕ)) ^ 2 := by
      intro n hn
      obtain ⟨ψ, hψ12, hψ⟩ := exists_etaQuotient_sq_transform_rootOfUnity r₁
        (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd (Nat.dvd_mul_right N₁ N₂)
          (gamma0TestMatrix_mem (N := N) n))
      have hlem := ramanujanDeriv_two_div_SL_smul_of_sq hf_mdiff hf_ne
        (gamma0TestMatrix N n) w₁ (fun h0 ↦ by
          rw [h0, zero_pow (by norm_num)] at hψ12; exact zero_ne_one hψ12) hψ z
      have hx0 : x n ≠ 0 := UpperHalfPlane.denom_ne_zero (gamma0TestMatrix N n) z
      have hmul4 : g (gamma0TestMatrix N n • z) =
          g z * x n ^ (4 : ℕ) + b₁ * x n ^ (3 : ℕ) + b₂ * x n ^ (2 : ℕ) := by
        have hm := congrArg (x n ^ (4 : ℕ) * ·) hlem
        change x n ^ (4 : ℕ) * (x n ^ (-4 : ℤ) * g (gamma0TestMatrix N n • z)) = _ at hm
        rw [zpow_cancel hx0 4 (-4) rfl] at hm; rw [hm]
        rw [show denom (gamma0TestMatrix N n) z = x n from rfl,
          show ((gamma0TestMatrix N n 1 0 : ℤ) : ℂ) = (N : ℂ) by simp [gamma0TestMatrix]]
        dsimp only [b₁, b₂, k]; field_simp [hx0]; ring
      have hχn : χ n = χ₀ := congrArg Subtype.val (hn : χ' n = ⟨χ₀, hχ₀12⟩)
      have hsq := hχ_eq n z
      rw [hχn, show denom (gamma0TestMatrix N n) z = x n from rfl, hmul4] at hsq
      linear_combination -hsq
    have hgz0 : g z ≠ 0 := hg_ne z
    have hχ₀_ne : χ₀ ≠ 0 := fun h0 ↦ by
      change χ₀ ^ 12 = 1 at hχ₀12; rw [h0, zero_pow (by norm_num)] at hχ₀12
      exact zero_ne_one hχ₀12
    let X : Polynomial ℂ := Polynomial.X; let C : ℂ → Polynomial ℂ := Polynomial.C
    let Q : Polynomial ℂ := (C (g z) * X ^ 4 + C b₁ * X ^ 3 + C b₂ * X ^ 2) ^ 2
    have hQ_expand : Q = C (g z ^ 2) * X ^ 8 + C (2 * g z * b₁) * X ^ 7 +
        C (b₁ ^ 2 + 2 * g z * b₂) * X ^ 6 + C (2 * b₁ * b₂) * X ^ 5 + C (b₂ ^ 2) * X ^ 4 := by
      dsimp only [Q, C]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
    have hw₂_eq : w₂ = 8 := by
      by_contra hne8
      rcases le_or_gt 0 w₂ with hw0 | hw_neg
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, w₂ = m := ⟨w₂.toNat, (Int.toNat_of_nonneg hw0).symm⟩
        have hm8 : m ≠ 8 := by omega
        let P : Polynomial ℂ := C (χ₀ * g z ^ 2) * X ^ m - Q
        have hP0 : P = 0 := polynomial_eq_zero_of_infinite_eval hx_inj hS fun n hn ↦ by
          simp only [P, Q, C, X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have hr := hrel n hn; rw [hm, zpow_natCast] at hr; linear_combination hr
        rcases lt_or_gt_of_ne hm8 with hlt8 | hgt8
        · have hc8 : P.coeff 8 = -g z ^ 2 := by
            simp only [P, hQ_expand, C, X, Polynomial.coeff_sub, Polynomial.coeff_add,
              coeff_C_mul_X_pow_eq, ite_eq_right hm8]; norm_num
          rw [hP0, Polynomial.coeff_zero] at hc8; exact pow_ne_zero 2 hgz0 (neg_eq_zero.mp hc8.symm)
        · have hcm : P.coeff m = χ₀ * g z ^ 2 := by
            simp only [P, hQ_expand, C, X, Polynomial.coeff_sub, Polynomial.coeff_add,
              coeff_C_mul_X_pow_eq, ite_true, ite_eq_right (by omega : 8 ≠ m),
              ite_eq_right (by omega : 7 ≠ m), ite_eq_right (by omega : 6 ≠ m),
              ite_eq_right (by omega : 5 ≠ m), ite_eq_right (by omega : 4 ≠ m),
              add_zero, sub_zero]
          rw [hP0, Polynomial.coeff_zero] at hcm
          exact mul_ne_zero hχ₀_ne (pow_ne_zero 2 hgz0) hcm.symm
      · obtain ⟨m, hm_pos, hm⟩ : ∃ m : ℕ, 0 < m ∧ w₂ = -(m : ℤ) :=
          ⟨(-w₂).toNat, by omega, by omega⟩
        let P : Polynomial ℂ := X ^ m * Q - C (χ₀ * g z ^ 2)
        have hP0 : P = 0 := polynomial_eq_zero_of_infinite_eval hx_inj hS fun n hn ↦ by
          have hx0 : x n ≠ 0 := UpperHalfPlane.denom_ne_zero (gamma0TestMatrix N n) z
          have hr := hrel n hn; rw [hm, _root_.zpow_neg, zpow_natCast] at hr
          have hrm := congrArg (x n ^ m * ·) hr
          rw [show x n ^ m * (χ₀ * g z ^ 2 * (x n ^ m)⁻¹) = χ₀ * g z ^ 2 by
            field_simp [hx0]] at hrm
          simp only [P, Q, C, X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; linear_combination -hrm
        have hc0 : P.coeff 0 = -(χ₀ * g z ^ 2) := by
          simp only [P, C, X, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
            ite_eq_right (Nat.not_le.mpr hm_pos), Polynomial.coeff_C, ite_true, zero_sub]
        rw [hP0, Polynomial.coeff_zero] at hc0
        exact mul_ne_zero hχ₀_ne (pow_ne_zero 2 hgz0) (neg_eq_zero.mp hc0.symm)
    let P : Polynomial ℂ := C (χ₀ * g z ^ 2) * X ^ 8 - Q
    have hP0 : P = 0 := polynomial_eq_zero_of_infinite_eval hx_inj hS fun n hn ↦ by
      simp only [P, Q, C, X, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hr := hrel n hn; rw [hw₂_eq] at hr; norm_cast at hr; linear_combination hr
    have hc4 : P.coeff 4 = -b₂ ^ 2 := by
      simp only [P, hQ_expand, C, X, Polynomial.coeff_sub, Polynomial.coeff_add,
        coeff_C_mul_X_pow_eq]; norm_num
    have hc7 : P.coeff 7 = -(2 * g z * b₁) := by
      simp only [P, hQ_expand, C, X, Polynomial.coeff_sub, Polynomial.coeff_add,
        coeff_C_mul_X_pow_eq]; norm_num
    rw [hP0, Polynomial.coeff_zero] at hc4 hc7
    have hb₂0 : b₂ = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hc4.symm)
    refine ⟨hw₂_eq, (mul_eq_zero.mp (neg_eq_zero.mp hc7.symm)).resolve_left
      (mul_ne_zero two_ne_zero hgz0), by dsimp only [b₂] at hb₂0; linear_combination -hb₂0⟩
  have hk_cases : k = 0 ∨ k = -1 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp ((mul_eq_zero.mp
      (hpointwise UpperHalfPlane.I).2.2).resolve_right (pow_ne_zero 2 hN0))).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)))).imp id (fun h ↦ by linear_combination h)
  have hk_neg_one : k = -1 := by
    rcases hk_cases with hk0 | hk1
    · exfalso; have hDf_zero : ramanujanDeriv f = 0 := by
        ext z; have hb₁ := (hpointwise z).2.1; rw [hk0, zero_add] at hb₁
        exact (div_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb₁).resolve_right
          hN0)).resolve_left
          (div_ne_zero one_ne_zero (mul_ne_zero hpi Complex.I_ne_zero)))).resolve_right (hf_ne z)
      have hgI : g UpperHalfPlane.I = 0 := by
        change ramanujanDeriv (ramanujanDeriv f) UpperHalfPlane.I / f UpperHalfPlane.I = 0
        rw [hDf_zero, ramanujanDeriv_apply, show (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) from rfl,
          Derivative.normalizedDerivOfComplex_const, Pi.zero_apply, zero_div]
      exact hg_ne UpperHalfPlane.I hgI
    · exact hk1
  have hw₁_eq : w₁ = -2 := by
    exact_mod_cast (show (w₁ : ℂ) = -2 by
      dsimp only [k] at hk_neg_one; linear_combination 2 * hk_neg_one)
  refine ⟨?_, ?_, ?_⟩
  · rw [etaWeight_def, show (∑ t ∈ N₁.divisors, (r₁ t : ℚ)) = (w₁ : ℚ) by
      dsimp only [w₁]; push_cast; rfl, hw₁_eq]; norm_num
  · rw [etaWeight_def, show (∑ t ∈ N₂.divisors, (r₂ t : ℚ)) = (w₂ : ℚ) by
      dsimp only [w₂]; push_cast; rfl, (hpointwise UpperHalfPlane.I).1]; norm_num
  · intro M hM z; obtain ⟨ψ, hψ12, hψ⟩ := exists_etaQuotient_sq_transform_rootOfUnity r₁
      (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd (Nat.dvd_mul_right N₁ N₂) hM)
    have hlem := ramanujanDeriv_two_div_SL_smul_of_sq hf_mdiff hf_ne M w₁ (fun h0 ↦ by
      rw [h0, zero_pow (by norm_num)] at hψ12; exact zero_ne_one hψ12) hψ z
    rw [hw₁_eq] at hlem; simp only [Int.cast_neg, Int.cast_ofNat,
      show (-2 : ℂ) / 2 + 1 = 0 by norm_num, zero_div, zero_mul, add_zero, mul_zero, sub_zero]
      at hlem
    have hm := congrArg (denom M z ^ (4 : ℕ) * ·) hlem
    rwa [zpow_cancel (UpperHalfPlane.denom_ne_zero M z) 4 (-4) rfl] at hm

/-! ### 4. Ramanujan and Williams identities (`conv1`–`convlast`) -/

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h5 := sum_bernoulli 5; simp only [Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by norm_num), show Nat.choose 5 2 = 10 by decide]
    at h5; norm_num at h5; linarith

private theorem ramanujanDeriv_eisenstein2_scale (d : ℕ) (hd : 0 < d) (z : ℍ) :
    ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP d hd w)) z =
      (d : ℂ) * ramanujanDeriv (eisensteinSeries 2) (scaleUHP d hd z) := by
  simpa using ramanujanDeriv_scaleUHP (eisensteinSeries_mdifferentiable even_two (by norm_num))
    d hd z

/-- Ramanujan's identity (`conv1`): `E_2(z)^2 = (5/12) E_4(z) - (1/2) D(E_2(z))`. -/
theorem eisensteinSeries_two_sq (z : ℍ) :
    eisensteinSeries 2 z ^ 2 = (5 / 12 : ℂ) * eisensteinSeries 4 z -
      (1 / 2 : ℂ) * ramanujanDeriv (eisensteinSeries 2) z := by
  have hE2D := congrFun Derivative.normalizedDerivOfComplex_E₂ z
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul] at hE2D
  rw [eisensteinSeries_two_apply, eisensteinSeries_ge_three_apply (by norm_num : 3 ≤ 4),
    bernoulli_four_eq, show eisensteinSeries 2 = (-1 / 24 : ℂ) • EisensteinSeries.E2 from
      funext eisensteinSeries_two_apply, ramanujanDeriv_apply,
    Derivative.normalizedDerivOfComplex_smul _ _ E2_mdifferentiable]
  simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  linear_combination -(1 / 48 : ℂ) * hE2D

private theorem card_quotient_Gamma0_map (N : ℕ) :
    Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
    ← Subgroup.relIndex_comap, Subgroup.comap_map_eq_self_of_injective mapGL_injective,
    Subgroup.relIndex_top_right]

private theorem qExpansion_eisensteinDiffMF_coeff (N d : ℕ) (hd1 : 1 < d) (hdN : d ∣ N) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (eisensteinDiffMF N d hd1 hdN)).coeff n =
      if n = 0 then ((d : ℂ) - 1) / 24
      else (σ 1 n : ℂ) - if d ∣ n then (d : ℂ) * (σ 1 (n / d) : ℂ) else 0 := by
  rw [eisensteinDiffMF_def,
    show ⇑((-1 / 24 : ℂ) • TauCeti.EisensteinSeries.correctedE2AtLevel N ⟨d, hd1, hdN⟩) =
      (-1 / 24 : ℂ) • ⇑(TauCeti.EisensteinSeries.correctedE2AtLevel N ⟨d, hd1, hdN⟩) by ext; simp,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N),
    PowerSeries.coeff_smul, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2AtLevel,
    smul_eq_mul]; split_ifs <;> ring

private theorem qExpansion_eisensteinScaleMF4_coeff (N : ℕ) (hk : 3 ≤ 4) (d : ℕ) (hd0 : 0 < d)
    (hdN : d ∣ N) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (eisensteinScaleMF N 4 hk d hd0 hdN)).coeff n =
      if d ∣ n then (eisensteinSeriesCoeff 4 (n / d) : ℂ) else 0 := by
  have hsum : ∀ z : ℍ, HasSum (fun m : ℕ ↦ ((if d ∣ m then (eisensteinSeriesCoeff 4 (m / d) : ℂ)
      else 0) • Function.Periodic.qParam 1 (z : ℂ) ^ m))
      (eisensteinScaleMF N 4 hk d hd0 hdN z) := fun z ↦ by
    rw [eisensteinScaleMF_apply]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd0.ne') ?_).mp
      ((hasSum_eisensteinSeries (by decide : Even 4) (by norm_num)
        (scaleUHP d hd0 z)).congr_fun fun m ↦ ?_)
    · intro m hm; have hnd : ¬ d ∣ m := fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩; simp [hnd]
    · simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hd0,
        smul_eq_mul, pow_mul, Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_scaleUHP]
      congr 2; rw [← Complex.exp_nat_mul]; congr 1; ring
  exact (UpperHalfPlane.qExpansion_coeff_unique _ one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)) hsum n).symm

private theorem qExpansion_smul_add_smul {N : ℕ}
    (h1 : (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods) (a b : ℂ)
    (f g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 4) :
    UpperHalfPlane.qExpansion 1 ⇑(a • f + b • g) =
      a • UpperHalfPlane.qExpansion 1 f + b • UpperHalfPlane.qExpansion 1 g := by
  rw [show ⇑(a • f + b • g) = ⇑(a • f) + ⇑(b • g) by ext; simp,
    UpperHalfPlane.qExpansion_add (ModularFormClass.analyticAt_cuspFunction_zero (a • f) one_pos h1)
      (ModularFormClass.analyticAt_cuspFunction_zero (b • g) one_pos h1)]
  exact congrArg₂ (· + ·)
    (ModularForm.qExpansion_smul one_pos h1 a f) (ModularForm.qExpansion_smul one_pos h1 b g)

private theorem qExpansion_smul3 {N : ℕ}
    (h1 : (1 : ℝ) ∈ ((Gamma0 N).map (mapGL ℝ)).strictPeriods) (a b c : ℂ)
    (f g h : ModularForm ((Gamma0 N).map (mapGL ℝ)) 4) :
    UpperHalfPlane.qExpansion 1 ⇑(a • f + b • g + c • h) =
      a • UpperHalfPlane.qExpansion 1 f + b • UpperHalfPlane.qExpansion 1 g +
        c • UpperHalfPlane.qExpansion 1 h := by
  rw [show a • f + b • g + c • h = (1 : ℂ) • (a • f + b • g) + c • h by simp,
    qExpansion_smul_add_smul h1, one_smul, qExpansion_smul_add_smul h1]

/-- `(E_2(z) - 2 E_2(2z))^2 = (1/12) E_4(z) + (1/3) E_4(2z)` in `M_4(Γ₀(2))` via Sturm's bound. -/
theorem eisensteinDiffMF_two_sq :
    (eisensteinDiffMF 2 2 (by norm_num) dvd_rfl).mul
        (eisensteinDiffMF 2 2 (by norm_num) dvd_rfl) =
      (1 / 12 : ℂ) • eisensteinScaleMF 2 4 (by norm_num) 1 (by norm_num) (one_dvd 2) +
        (1 / 3 : ℂ) • eisensteinScaleMF 2 4 (by norm_num) 2 (by norm_num) dvd_rfl := by
  have : NeZero (2 : ℕ) := ⟨by norm_num⟩; refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Gamma0_map, CongruenceSubgroup.Gamma0_prime_index 2 Nat.prime_two] at hi
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma0, ModularForm.qExpansion_mul one_pos h1,
    qExpansion_smul_add_smul h1, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rw [qExpansion_eisensteinScaleMF4_coeff, qExpansion_eisensteinScaleMF4_coeff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : i ≤ 1) with rfl | rfl
  · rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide,
      Finset.sum_singleton]
    simp [qExpansion_eisensteinDiffMF_coeff, eisensteinSeriesCoeff_zero, bernoulli_four_eq]
    norm_num
  · rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [qExpansion_eisensteinDiffMF_coeff, eisensteinSeriesCoeff_of_ne_zero]; norm_num

/-- Williams identity (`conv2`):
`E_2(z) E_2(2z) = (1/12) E_4(z) + (1/3) E_4(2z) - (1/8) D(E_2(z)) - (1/4) D(E_2(2z))`. -/
theorem eisensteinSeries_two_mul_two (z : ℍ) :
    eisensteinSeries 2 z * eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) =
      (1 / 12 : ℂ) * eisensteinSeries 4 z +
        (1 / 3 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) -
        (1 / 8 : ℂ) * ramanujanDeriv (eisensteinSeries 2) z -
        (1 / 4 : ℂ) *
          ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 2 (by norm_num) w)) z := by
  have hm := congrFun (congrArg DFunLike.coe eisensteinDiffMF_two_sq) z
  simp only [ModularForm.coe_mul, add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
    eisensteinDiffMF_apply, Nat.cast_ofNat] at hm
  rw [eisensteinScaleMF_apply, eisensteinScaleMF_apply, scaleUHP_one] at hm
  linear_combination -(1 / 4 : ℂ) * hm + (1 / 4 : ℂ) * eisensteinSeries_two_sq z +
    eisensteinSeries_two_sq (scaleUHP 2 (by norm_num) z) +
    (1 / 4 : ℂ) * ramanujanDeriv_eisenstein2_scale 2 (by norm_num) z

/-- `(E_2(z) - 4 E_2(4z))^2 = (1/4) E_4(z) - (1/2) E_4(2z) + 4 E_4(4z)` in `M_4(Γ₀(4))`. -/
theorem eisensteinDiffMF_four_sq :
    (eisensteinDiffMF 4 4 (by norm_num) dvd_rfl).mul
        (eisensteinDiffMF 4 4 (by norm_num) dvd_rfl) =
      (1 / 4 : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 1 (by norm_num) (one_dvd 4) +
        (-1 / 2 : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 2 (by norm_num) (by norm_num) +
        (4 : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 4 (by norm_num) dvd_rfl := by
  have : NeZero (4 : ℕ) := ⟨by norm_num⟩; refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Gamma0_map, show (4 : ℕ) = 2 ^ 2 by rfl,
    CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)] at hi
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map 4
  simp only [CongruenceSubgroup.strictWidthInfty_Gamma0, ModularForm.qExpansion_mul one_pos h1,
    qExpansion_smul3 h1, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rw [qExpansion_eisensteinScaleMF4_coeff, qExpansion_eisensteinScaleMF4_coeff,
    qExpansion_eisensteinScaleMF4_coeff]
  have hi2 : i ≤ 2 := by omega
  interval_cases i
  · rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide,
      Finset.sum_singleton]
    simp [qExpansion_eisensteinDiffMF_coeff, eisensteinSeriesCoeff_zero, bernoulli_four_eq]
    norm_num
  · rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
      Finset.sum_pair (by decide)]
    simp [qExpansion_eisensteinDiffMF_coeff, eisensteinSeriesCoeff_of_ne_zero]; norm_num
  · rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [qExpansion_eisensteinDiffMF_coeff, eisensteinSeriesCoeff_of_ne_zero,
      ArithmeticFunction.sigma_apply, show Nat.divisors 2 = {1, 2} by decide]; norm_num

/-- Williams identity (`conv3`): `E_2(z) E_2(4z)` expanded in `E_4(dz)` and `D(E_2(dz))`. -/
theorem eisensteinSeries_two_mul_four (z : ℍ) :
    eisensteinSeries 2 z * eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) =
      (1 / 48 : ℂ) * eisensteinSeries 4 z +
        (1 / 16 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (1 / 3 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) -
        (1 / 16 : ℂ) * ramanujanDeriv (eisensteinSeries 2) z -
        (1 / 4 : ℂ) *
          ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 4 (by norm_num) w)) z := by
  have hm := congrFun (congrArg DFunLike.coe eisensteinDiffMF_four_sq) z
  simp only [ModularForm.coe_mul, add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
    eisensteinDiffMF_apply, Nat.cast_ofNat] at hm
  rw [eisensteinScaleMF_apply, eisensteinScaleMF_apply, eisensteinScaleMF_apply, scaleUHP_one] at hm
  linear_combination -(1 / 8 : ℂ) * hm + (1 / 8 : ℂ) * eisensteinSeries_two_sq z +
    2 * eisensteinSeries_two_sq (scaleUHP 4 (by norm_num) z) +
    (1 / 4 : ℂ) * ramanujanDeriv_eisenstein2_scale 4 (by norm_num) z

/-- Scaled Ramanujan identity at `2z`: `E_2(2z)^2 = (5/12) E_4(2z) - (1/4) D(E_2(2z))`. -/
theorem eisensteinSeries_two_scale_two_sq (z : ℍ) :
    eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) ^ 2 =
      (5 / 12 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) -
        (1 / 4 : ℂ) *
          ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 2 (by norm_num) w)) z := by
  linear_combination eisensteinSeries_two_sq (scaleUHP 2 (by norm_num) z) +
    (1 / 4 : ℂ) * ramanujanDeriv_eisenstein2_scale 2 (by norm_num) z

/-- Scaled Ramanujan identity at `4z`: `E_2(4z)^2 = (5/12) E_4(4z) - (1/8) D(E_2(4z))`. -/
theorem eisensteinSeries_two_scale_four_sq (z : ℍ) :
    eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) ^ 2 =
      (5 / 12 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) -
        (1 / 8 : ℂ) *
          ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 4 (by norm_num) w)) z := by
  linear_combination eisensteinSeries_two_sq (scaleUHP 4 (by norm_num) z) +
    (1 / 8 : ℂ) * ramanujanDeriv_eisenstein2_scale 4 (by norm_num) z

/-- Scaled Williams identity (`convlast`):
`E_2(2z) E_2(4z) = (1/12) E_4(2z) + (1/3) E_4(4z) - (1/16) D(E_2(2z)) - (1/8) D(E_2(4z))`. -/
theorem eisensteinSeries_two_mul_two_four (z : ℍ) :
    eisensteinSeries 2 (scaleUHP 2 (by norm_num) z) *
        eisensteinSeries 2 (scaleUHP 4 (by norm_num) z) =
      (1 / 12 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (1 / 3 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) -
        (1 / 16 : ℂ) * ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 2 (by norm_num) w)) z -
        (1 / 8 : ℂ) *
          ramanujanDeriv (fun w ↦ eisensteinSeries 2 (scaleUHP 4 (by norm_num) w)) z := by
  have h4 : ∀ w : ℍ, scaleUHP 2 (by norm_num) (scaleUHP 2 (by norm_num) w) =
      scaleUHP 4 (by norm_num) w := fun w ↦ by ext; simp [coe_scaleUHP]; ring
  have hm := eisensteinSeries_two_mul_two (scaleUHP 2 (by norm_num) z)
  have hsc4 := ramanujanDeriv_scaleUHP
    (mdifferentiable_comp_scaleUHP (eisensteinSeries_mdifferentiable even_two (by norm_num))
      2 (by norm_num)) 2 (by norm_num) z
  simp only [h4, Nat.cast_ofNat] at hsc4 hm
  linear_combination hm +
    (1 / 16 : ℂ) * ramanujanDeriv_eisenstein2_scale 2 (by norm_num) z + (1 / 8 : ℂ) * hsc4

/-! ### 5. Corrected level-4 expansion of `D^2(f)/f` -/

/-- Corrected rational coefficients `(s_1, s_2, s_4)` of `E_4(z), E_4(2z), E_4(4z)` in `D^2(f)/f`
for `f(z) = η(z)^{r_1} η(2z)^{r_2} η(4z)^{r_4}` (restoring `+(1/6) r_1 r_4` in `s_1`). -/
@[expose] def secondDerivCoeffs4 (r₁ r₂ r₄ : ℤ) : ℚ × ℚ × ℚ :=
  ((5 / 12 : ℚ) * r₁ ^ 2 + (1 / 3 : ℚ) * r₁ * r₂ + (1 / 6 : ℚ) * r₁ * r₄,
    (5 / 3 : ℚ) * r₂ ^ 2 + (4 / 3 : ℚ) * r₁ * r₂ + (1 / 2 : ℚ) * r₁ * r₄ + (4 / 3 : ℚ) * r₂ * r₄,
    (20 / 3 : ℚ) * r₄ ^ 2 + (8 / 3 : ℚ) * r₁ * r₄ + (16 / 3 : ℚ) * r₂ * r₄)

theorem secondDerivCoeffs4_def (r₁ r₂ r₄ : ℤ) : secondDerivCoeffs4 r₁ r₂ r₄ =
    ((5 / 12 : ℚ) * r₁ ^ 2 + (1 / 3 : ℚ) * r₁ * r₂ + (1 / 6 : ℚ) * r₁ * r₄,
      (5 / 3 : ℚ) * r₂ ^ 2 + (4 / 3 : ℚ) * r₁ * r₂ + (1 / 2 : ℚ) * r₁ * r₄ + (4 / 3 : ℚ) * r₂ * r₄,
      (20 / 3 : ℚ) * r₄ ^ 2 + (8 / 3 : ℚ) * r₁ * r₄ + (16 / 3 : ℚ) * r₂ * r₄) := rfl

private theorem mdiff_const_mul (c : ℂ) {f : ℍ → ℂ} (hf : MDiff f) : MDiff fun z : ℍ ↦ c * f z :=
  by simpa only [Pi.mul_def] using mdifferentiable_const.mul hf

private theorem mdiff_sub {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MDiff fun z : ℍ ↦ f z - g z := by simpa only [Pi.sub_def] using hf.sub hg

/-- Full six-term expansion of `D^2(f)/f` for any level-4 eta quotient
`f = etaQuotient 4 r` (correcting the omitted `+(1/6) r_1 r_4` term in `main.tex` line 929). -/
theorem ramanujanDeriv_two_etaQuotient_four_div (r : ℕ → ℤ) (z : ℍ) :
    let (s₁, s₂, s₄) := secondDerivCoeffs4 (r 1) (r 2) (r 4)
    let w : ℤ := r 1 + r 2 + r 4
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z / etaQuotient 4 r z =
      (s₁ : ℂ) * eisensteinSeries 4 z + (s₂ : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (s₄ : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) +
        (-(r 1 : ℂ) - (1 / 2 : ℂ) * (r 1 : ℂ) * (w : ℂ)) * ramanujanDeriv (eisensteinSeries 2) z +
        (-2 * (r 2 : ℂ) - (r 2 : ℂ) * (w : ℂ)) *
          ramanujanDeriv (fun u ↦ eisensteinSeries 2 (scaleUHP 2 (by norm_num) u)) z +
        (-4 * (r 4 : ℂ) - 2 * (r 4 : ℂ) * (w : ℂ)) *
          ramanujanDeriv (fun u ↦ eisensteinSeries 2 (scaleUHP 4 (by norm_num) u)) z := by
  dsimp only [secondDerivCoeffs4]
  have hlog : (fun u : ℍ ↦ ramanujanDeriv (etaQuotient 4 r) u / etaQuotient 4 r u) =
      fun u : ℍ ↦ -(r 1 : ℂ) * eisensteinSeries 2 u -
        2 * (r 2 : ℂ) * eisensteinSeries 2 (scaleUHP 2 (by norm_num) u) -
        4 * (r 4 : ℂ) * eisensteinSeries 2 (scaleUHP 4 (by norm_num) u) := by
    ext u
    have hdiv4 : (4 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} :=
      by decide
    rw [ramanujanDeriv_etaQuotient_div, hdiv4, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, one_mul, scaleUHP_one, Nat.cast_ofNat]; ring
  have hE2 := eisensteinSeries_mdifferentiable even_two (by norm_num)
  rw [ramanujanDeriv_div_sq (etaQuotient_mdifferentiable 4 r) (etaQuotient_ne_zero 4 r) z,
    congrFun hlog z, hlog,
    ramanujanDeriv_sub (mdiff_sub (mdiff_const_mul _ hE2)
      (mdiff_const_mul _ (mdifferentiable_comp_scaleUHP hE2 2 (by norm_num))))
      (mdiff_const_mul _ (mdifferentiable_comp_scaleUHP hE2 4 (by norm_num))) z,
    ramanujanDeriv_sub (mdiff_const_mul _ hE2)
      (mdiff_const_mul _ (mdifferentiable_comp_scaleUHP hE2 2 (by norm_num))) z,
    ramanujanDeriv_const_mul _ hE2 z,
    ramanujanDeriv_const_mul _ (mdifferentiable_comp_scaleUHP hE2 2 (by norm_num)) z,
    ramanujanDeriv_const_mul _ (mdifferentiable_comp_scaleUHP hE2 4 (by norm_num)) z]; push_cast
  linear_combination (r 1 : ℂ) ^ 2 * eisensteinSeries_two_sq z +
    4 * (r 2 : ℂ) ^ 2 * eisensteinSeries_two_scale_two_sq z +
    16 * (r 4 : ℂ) ^ 2 * eisensteinSeries_two_scale_four_sq z +
    4 * (r 1 : ℂ) * (r 2 : ℂ) * eisensteinSeries_two_mul_two z +
    8 * (r 1 : ℂ) * (r 4 : ℂ) * eisensteinSeries_two_mul_four z +
    16 * (r 2 : ℂ) * (r 4 : ℂ) * eisensteinSeries_two_mul_two_four z

/-- When `r_1 + r_2 + r_4 = -2` (i.e. weight `-1`), `D^2(f)/f` reduces purely to
`s_1 E_4(z) + s_2 E_4(2z) + s_4 E_4(4z)`. -/
theorem ramanujanDeriv_two_etaQuotient_four_div_of_weight_neg_one (r : ℕ → ℤ)
    (hw : r 1 + r 2 + r 4 = -2) (z : ℍ) :
    let (s₁, s₂, s₄) := secondDerivCoeffs4 (r 1) (r 2) (r 4)
    ramanujanDeriv (ramanujanDeriv (etaQuotient 4 r)) z / etaQuotient 4 r z =
      (s₁ : ℂ) * eisensteinSeries 4 z + (s₂ : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (s₄ : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) := by
  have h := ramanujanDeriv_two_etaQuotient_four_div r z; dsimp only at h ⊢; rw [h, hw]; push_cast
  ring

/-- The weight-4 Eisenstein combination `s_1 E_4(z) + s_2 E_4(2z) + s_4 E_4(4z)` packaged as a
modular form on `Γ₀(4)`. -/
noncomputable def secondDerivEtaQuotient4MF (r : ℕ → ℤ) :
    ModularForm ((Gamma0 4).map (mapGL ℝ)) 4 :=
  let (s₁, s₂, s₄) := secondDerivCoeffs4 (r 1) (r 2) (r 4)
  (s₁ : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 1 (by norm_num) (one_dvd 4) +
    (s₂ : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 2 (by norm_num) (by norm_num) +
    (s₄ : ℂ) • eisensteinScaleMF 4 4 (by norm_num) 4 (by norm_num) dvd_rfl

theorem secondDerivEtaQuotient4MF_apply (r : ℕ → ℤ) (z : ℍ) :
    let (s₁, s₂, s₄) := secondDerivCoeffs4 (r 1) (r 2) (r 4)
    secondDerivEtaQuotient4MF r z =
      (s₁ : ℂ) * eisensteinSeries 4 z + (s₂ : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by norm_num) z) +
        (s₄ : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by norm_num) z) := by
  dsimp only [secondDerivEtaQuotient4MF]; simp only [add_apply, smul_apply, smul_eq_mul]
  rw [eisensteinScaleMF_apply, eisensteinScaleMF_apply, eisensteinScaleMF_apply, scaleUHP_one]

/-- `secondDerivEtaQuotient4MF r` belongs to the weight-4 level-4 Eisenstein space `ℰ_4(4)`. -/
theorem secondDerivEtaQuotient4MF_mem_eisensteinSpace (r : ℕ → ℤ) :
    secondDerivEtaQuotient4MF r ∈ eisensteinSpace 4 4 := by
  have : NeZero (4 : ℕ) := ⟨by norm_num⟩
  let hmem (q : ℚ) {d : ℕ} (hd0 : 0 < d) (hd4 : d ∣ 4) := rat_smul_mem_eisensteinSpace q
    (eisensteinScaleMF_mem_eisensteinSpace (N := 4) (k := 4) (by norm_num) hd0 hd4)
  exact add_mem_eisensteinSpace (add_mem_eisensteinSpace (hmem _ (by norm_num) (one_dvd 4))
    (hmem _ (by norm_num) (by norm_num))) (hmem _ (by norm_num) dvd_rfl)

end Papers.arxiv_2306_10218
