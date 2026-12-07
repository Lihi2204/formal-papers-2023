module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Bethan Turner, "Integrable
   scattering theory with higher derivative Hamiltonians", arXiv:2307.15210 (v1),
   https://arxiv.org/abs/2307.15210v1, DOI: https://doi.org/10.1140/epjp/s13360-023-04726-3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2307_15210.QuantumOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2307_15210.Defs

/-!
# Quantum Mechanical Scattering Eigenmodes and Ladder Action in $A_2$-Calogero

Second half of Section 6 of `arXiv:2307.15210v1` (`Calogero.tex:531–545`): Bessel–Gegenbauer
eigenfunctions of $Q_2$ and the exact ladder action of $Q_3$ on individual eigenmodes, finite
superpositions, and infinite series superpositions (incorporating repaired coupling conventions at
`Calogero.tex:534, 536, 542`).
-/

public section

namespace Papers.arxiv_2307_15210

open scoped Real

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma sqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) x := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf


/-- Calogero coupling parameter $a = \frac{1}{2}\sqrt{4g+1}$ (`Calogero.tex:534, 536` with
$g_{\mathrm{Cal}} = 2g$). -/
noncomputable def calogeroParamA (g : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sqrt (4 * g + 1)
theorem calogeroParamA_def (g : ℝ) :
    calogeroParamA g = (1 / 2 : ℝ) * Real.sqrt (4 * g + 1) := by rfl

/-- Coupling relation $\lambda (\lambda - 1) = g$ for $\lambda = a + 1/2$ when `-1 / 4 ≤ g`. -/
theorem calogeroParamA_lambda_eq {g : ℝ} (hg : -1 / 4 ≤ g) :
    (calogeroParamA g + 1 / 2) * (calogeroParamA g - 1 / 2) = g := by
  rw [calogeroParamA_def]
  linear_combination (1 / 4 : ℝ) * Real.sq_sqrt (by linarith : 0 ≤ 4 * g + 1)

/-- Bridge between `calogeroParamA g` and the paper's `g_Cal = 2 * g` convention. -/
theorem calogeroParamA_eq_calogero (g : ℝ) :
    calogeroParamA g = (1 / 2 : ℝ) * Real.sqrt (2 * (2 * g) + 1) := by
  rw [calogeroParamA_def]; ring_nf

/-- Scaled Bessel–Gegenbauer separation mode with radial wavenumber `k` (`Calogero.tex:534`). -/
noncomputable def quantumModeScaled (g k : ℝ) (ℓ : ℕ) (r φ : ℝ) : ℝ :=
  Real.besselJ (3 * calogeroParamA g + 3 * (ℓ : ℝ) + 3 / 2) (k * r) *
    (Polynomial.gegenbauerPoly ℝ (calogeroParamA g + 1 / 2) ℓ).eval (Real.cos (3 * φ)) *
    (Real.sin (3 * φ)) ^ (calogeroParamA g + 1 / 2)
theorem quantumModeScaled_def (g k : ℝ) (ℓ : ℕ) (r φ : ℝ) : quantumModeScaled g k ℓ r φ =
    Real.besselJ (3 * calogeroParamA g + 3 * (ℓ : ℝ) + 3 / 2) (k * r) *
      (Polynomial.gegenbauerPoly ℝ (calogeroParamA g + 1 / 2) ℓ).eval (Real.cos (3 * φ)) *
      (Real.sin (3 * φ)) ^ (calogeroParamA g + 1 / 2) := by rfl

/-- Bessel–Gegenbauer eigenfunction $\psi_\ell(r, \phi)$ of `quantumQ2Polar` with eigenvalue `E`
(`Calogero.tex:534` with wavenumber $\sqrt{2E}$). -/
noncomputable def quantumMode (g E : ℝ) (ℓ : ℕ) (r φ : ℝ) : ℝ :=
  quantumModeScaled g (Real.sqrt (2 * E)) ℓ r φ
theorem quantumMode_def (g E : ℝ) (ℓ : ℕ) (r φ : ℝ) : quantumMode g E ℓ r φ =
    Real.besselJ (3 * calogeroParamA g + 3 * (ℓ : ℝ) + 3 / 2) (Real.sqrt (2 * E) * r) *
      (Polynomial.gegenbauerPoly ℝ (calogeroParamA g + 1 / 2) ℓ).eval (Real.cos (3 * φ)) *
      (Real.sin (3 * φ)) ^ (calogeroParamA g + 1 / 2) := by rfl
theorem quantumMode_eq_scaled (g E : ℝ) (ℓ : ℕ) (r φ : ℝ) :
    quantumMode g E ℓ r φ = quantumModeScaled g (Real.sqrt (2 * E)) ℓ r φ := by rfl

/-- The $\sqrt{E}\, r$ scaling printed in `Calogero.tex:534` equals `quantumModeScaled g (√E)`. -/
theorem quantumMode_half_energy (g E : ℝ) (ℓ : ℕ) (r φ : ℝ) :
    quantumModeScaled g (Real.sqrt E) ℓ r φ =
      Real.besselJ (3 * calogeroParamA g + 3 * (ℓ : ℝ) + 3 / 2) (Real.sqrt E * r) *
        (Polynomial.gegenbauerPoly ℝ (calogeroParamA g + 1 / 2) ℓ).eval (Real.cos (3 * φ)) *
        (Real.sin (3 * φ)) ^ (calogeroParamA g + 1 / 2) := by rfl

private abbrev sin3Pos : Set ℝ := {θ : ℝ | 0 < Real.sin (3 * θ)}
private lemma isOpen_sin3_pos : IsOpen sin3Pos :=
  isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_const.mul continuous_id))
private noncomputable def sumTerm {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A B : ι → ℝ → ℝ)
    (t θ : ℝ) : ℂ := ∑ i ∈ s, c i * ((A i t * B i θ : ℝ) : ℂ)
private lemma sumTerm_unit (A B : ℝ → ℝ) : sumTerm (Finset.univ : Finset Unit) (fun _ ↦ 1)
    (fun _ ↦ A) (fun _ ↦ B) = fun t θ ↦ ((A t * B θ : ℝ) : ℂ) := by ext t θ; simp [sumTerm]
private lemma polarDr_sumTerm {ι : Type*} (s : Finset ι) (c : ι → ℂ) {U : Set ℝ}
    {A0 A1 : ι → ℝ → ℝ} (B0 : ι → ℝ → ℝ) (h : ∀ i ∈ s, ∀ t ∈ U, HasDerivAt (A0 i) (A1 i t) t)
    {t : ℝ} (ht : t ∈ U) (θ : ℝ) : polarDr (sumTerm s c A0 B0) t θ = sumTerm s c A1 B0 t θ := by
  rw [polarDr_def]
  exact (HasDerivAt.fun_sum fun i hi ↦
    (hasDerivAt_ofReal_comp ((h i hi t ht).mul_const _)).const_mul (c i)).deriv
private lemma polarDr_sumTerm_on {ι : Type*} (s : Finset ι) (c : ι → ℂ) {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ → ℂ} {A0 A1 : ι → ℝ → ℝ} (B0 : ι → ℝ → ℝ) {t θ : ℝ} (ht : t ∈ U)
    (hf : ∀ x ∈ U, f x θ = sumTerm s c A0 B0 x θ)
    (h : ∀ i ∈ s, ∀ x ∈ U, HasDerivAt (A0 i) (A1 i x) x) :
    polarDr f t θ = sumTerm s c A1 B0 t θ := by
  rw [polarDr_def]
  exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds ht) hf)).trans
    (by simpa only [polarDr_def] using polarDr_sumTerm s c B0 h ht θ)
private lemma polarDphi_sumTerm {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A0 : ι → ℝ → ℝ)
    {V : Set ℝ} {B0 B1 : ι → ℝ → ℝ} (h : ∀ i ∈ s, ∀ θ ∈ V, HasDerivAt (B0 i) (B1 i θ) θ)
    {θ : ℝ} (hθ : θ ∈ V) (t : ℝ) :
    polarDphi (sumTerm s c A0 B0) t θ = sumTerm s c A0 B1 t θ := by
  rw [polarDphi_def]
  exact (HasDerivAt.fun_sum fun i hi ↦
    (hasDerivAt_ofReal_comp ((h i hi θ hθ).const_mul _)).const_mul (c i)).deriv
private lemma polarDphi_sumTerm_on {ι : Type*} (s : Finset ι) (c : ι → ℂ) {V : Set ℝ}
    (hV : IsOpen V) {f : ℝ → ℝ → ℂ} (A0 : ι → ℝ → ℝ) {B0 B1 : ι → ℝ → ℝ} {t θ : ℝ} (hθ : θ ∈ V)
    (hf : ∀ y ∈ V, f t y = sumTerm s c A0 B0 t y)
    (h : ∀ i ∈ s, ∀ y ∈ V, HasDerivAt (B0 i) (B1 i y) y) :
    polarDphi f t θ = sumTerm s c A0 B1 t θ := by
  rw [polarDphi_def]
  exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hV.mem_nhds hθ) hf)).trans
    (by simpa only [polarDphi_def] using polarDphi_sumTerm s c A0 h hθ t)
private lemma hasDerivAt_besselJ_deriv (ν : ℝ) {z : ℝ} (hz : 0 < z) : HasDerivAt
    (deriv (Real.besselJ ν)) (-deriv (Real.besselJ ν) z / z +
      (ν ^ 2 / z ^ 2 - 1) * Real.besselJ ν z) z := by
  have hev : deriv (Real.besselJ ν) =ᶠ[nhds z]
      fun x ↦ ν / x * Real.besselJ ν x - Real.besselJ (ν + 1) x :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hz) fun _ hx ↦ Real.deriv_besselJ ν hx
  have hd := hev.differentiableAt_iff.mpr ((((differentiableAt_const ν).div differentiableAt_id
    hz.ne').mul (Real.hasDerivAt_besselJ ν hz).differentiableAt).sub
    (Real.hasDerivAt_besselJ (ν + 1) hz).differentiableAt)
  refine hd.hasDerivAt.congr_deriv ?_; field_simp [hz.ne']
  linear_combination Real.sq_mul_deriv_deriv_besselJ_add ν hz
private noncomputable def besselR0 (ν k r : ℝ) : ℝ := Real.besselJ ν (k * r)
private noncomputable def besselR1 (ν k r : ℝ) : ℝ := k * deriv (Real.besselJ ν) (k * r)
private noncomputable def besselR2 (ν k r : ℝ) : ℝ := k ^ 2 *
  (-deriv (Real.besselJ ν) (k * r) / (k * r) + (ν ^ 2 / (k * r) ^ 2 - 1) * Real.besselJ ν (k * r))
private noncomputable def besselR3 (ν k r : ℝ) : ℝ := k ^ 3 * ((1 / (k * r) - 3 * ν ^ 2 /
  (k * r) ^ 3) * Real.besselJ ν (k * r) + ((ν ^ 2 + 2) / (k * r) ^ 2 - 1) *
    deriv (Real.besselJ ν) (k * r))
private lemma hasDerivAt_besselR0 (ν k : ℝ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselR0 ν k) (besselR1 ν k t) t :=
  ((Real.hasDerivAt_besselJ ν (mul_pos hk ht)).differentiableAt.hasDerivAt.comp t
    (by simpa using (hasDerivAt_id' t).const_mul k)).congr_deriv (by simp [besselR1]; ring)
private lemma hasDerivAt_besselR1 (ν k : ℝ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselR1 ν k) (besselR2 ν k t) t :=
  (((hasDerivAt_besselJ_deriv ν (mul_pos hk ht)).comp t
    (by simpa using (hasDerivAt_id' t).const_mul k)).const_mul k).congr_deriv
    (by simp [besselR2]; ring)
private lemma hasDerivAt_besselR2 (ν k : ℝ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselR2 ν k) (besselR3 ν k t) t := by
  have hkt := mul_pos hk ht
  have hdkt : HasDerivAt (fun x ↦ k * x) k t := by simpa using (hasDerivAt_id' t).const_mul k
  have hJ : HasDerivAt (fun x ↦ Real.besselJ ν (k * x)) (k * deriv (Real.besselJ ν) (k * t)) t :=
    ((Real.hasDerivAt_besselJ ν hkt).differentiableAt.hasDerivAt.comp t hdkt).congr_deriv (by ring)
  have hJ' : HasDerivAt (fun x ↦ deriv (Real.besselJ ν) (k * x)) (k * (-deriv (Real.besselJ ν)
      (k * t) / (k * t) + (ν ^ 2 / (k * t) ^ 2 - 1) * Real.besselJ ν (k * t))) t :=
    ((hasDerivAt_besselJ_deriv ν hkt).comp t hdkt).congr_deriv (by ring)
  exact (((hJ'.fun_neg.fun_div hdkt hkt.ne').fun_add ((((hasDerivAt_const t (ν ^ 2)).fun_div
    (hdkt.fun_pow 2) (pow_ne_zero 2 hkt.ne')).sub_const 1).fun_mul hJ)).const_mul
    (k ^ 2)).congr_deriv (by simp only [besselR3]; field_simp [hk.ne', ht.ne', hkt.ne']; ring)
private noncomputable def gegenG0 (lam : ℝ) (ℓ : ℕ) (φ : ℝ) : ℝ :=
  (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * φ))
private noncomputable def gegenG1 (lam : ℝ) (ℓ : ℕ) (φ : ℝ) : ℝ :=
  let C := Real.cos (3 * φ); let P := Polynomial.gegenbauerPoly ℝ lam ℓ
  3 * lam * C * P.eval C - 3 * (1 - C ^ 2) * P.derivative.eval C
private noncomputable def gegenG2 (lam : ℝ) (ℓ : ℕ) (φ : ℝ) : ℝ :=
  let C := Real.cos (3 * φ); let P := Polynomial.gegenbauerPoly ℝ lam ℓ
  (9 * (lam + ℓ) ^ 2 * C ^ 2 - 9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam)) * P.eval C
private noncomputable def gegenG3 (lam : ℝ) (ℓ : ℕ) (φ : ℝ) : ℝ :=
  let C := Real.cos (3 * φ); let P := Polynomial.gegenbauerPoly ℝ lam ℓ
  3 * (lam - 2) * C * gegenG2 lam ℓ φ - 3 * (1 - C ^ 2) * (18 * (lam + ℓ) ^ 2 * C * P.eval C +
    (9 * (lam + ℓ) ^ 2 * C ^ 2 - 9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam)) * P.derivative.eval C)
private noncomputable def gegenPhi (m : ℕ) (lam : ℝ) (ℓ : ℕ) (φ : ℝ) : ℝ :=
  (Real.sin (3 * φ)) ^ (lam - m) * match m with
    | 0 => gegenG0 lam ℓ φ | 1 => gegenG1 lam ℓ φ | 2 => gegenG2 lam ℓ φ | _ => gegenG3 lam ℓ φ
private lemma hasDerivAt_cos3 (θ : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (3 * x)) (-3 * Real.sin (3 * θ)) θ :=
  ((Real.hasDerivAt_cos (3 * θ)).comp θ
    (by simpa using (hasDerivAt_id' θ).const_mul 3)).congr_deriv (by ring)
private lemma hasDerivAt_cos3_eval (P : Polynomial ℝ) (θ : ℝ) : HasDerivAt (fun x ↦
    P.eval (Real.cos (3 * x))) (-3 * Real.sin (3 * θ) * P.derivative.eval (Real.cos (3 * θ))) θ :=
  ((P.hasDerivAt _).comp θ (hasDerivAt_cos3 θ)).congr_deriv (by ring)
private lemma hasDerivAt_gegenPhi_step (lam : ℝ) (m : ℕ) (G : ℝ → ℝ) (g' θ : ℝ)
    (hsin : Real.sin (3 * θ) ≠ 0) (hG : HasDerivAt G g' θ) :
    HasDerivAt (fun x ↦ (Real.sin (3 * x)) ^ (lam - (m : ℝ)) * G x) ((Real.sin (3 * θ)) ^
      (lam - ((m + 1 : ℕ) : ℝ)) * (3 * (lam - m) * Real.cos (3 * θ) * G θ +
        Real.sin (3 * θ) * g')) θ := by
  have hs := ((Real.hasDerivAt_rpow_const (p := lam - m) (Or.inl hsin)).comp θ
    ((Real.hasDerivAt_sin (3 * θ)).comp θ
      (by simpa using (hasDerivAt_id' θ).const_mul 3))).fun_mul hG
  have hsub : Real.sin (3 * θ) ^ (lam - m) = Real.sin (3 * θ) ^ (lam - ((m + 1 : ℕ) : ℝ)) *
      Real.sin (3 * θ) := by
    rw [show lam - ((m + 1 : ℕ) : ℝ) = lam - m - 1 by push_cast; ring, Real.rpow_sub_one hsin]
    field_simp [hsin]
  refine hs.congr_deriv ?_; dsimp only [Function.comp_def]
  rw [show lam - (m : ℝ) - 1 = lam - ((m + 1 : ℕ) : ℝ) by push_cast; ring] at *
  linear_combination g' * hsub
private lemma hasDerivAt_gegenPhi0 (lam : ℝ) (ℓ : ℕ) {θ : ℝ} (hsin : Real.sin (3 * θ) ≠ 0) :
    HasDerivAt (gegenPhi 0 lam ℓ) (gegenPhi 1 lam ℓ θ) θ := by
  refine (hasDerivAt_gegenPhi_step lam 0 (gegenG0 lam ℓ) _ θ hsin (hasDerivAt_cos3_eval _
    θ)).congr_deriv (congrArg (Real.sin (3 * θ) ^ (lam - ((1 : ℕ) : ℝ)) * ·) ?_)
  simp only [gegenG0, gegenG1, Nat.cast_zero, sub_zero]
  linear_combination -3 * (Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ)) *
    Real.sin_sq_add_cos_sq (3 * θ)
private lemma hasDerivAt_gegenPhi1 (lam : ℝ) (ℓ : ℕ) {θ : ℝ} (hsin : Real.sin (3 * θ) ≠ 0) :
    HasDerivAt (gegenPhi 1 lam ℓ) (gegenPhi 2 lam ℓ θ) θ := by
  let P := Polynomial.gegenbauerPoly ℝ lam ℓ; let C := Real.cos (3 * θ)
  have hC := hasDerivAt_cos3 θ
  have hG1 := ((hC.const_mul (3 * lam)).fun_mul (hasDerivAt_cos3_eval P θ)).fun_sub
    ((((hasDerivAt_const θ 1).fun_sub (hC.fun_pow 2)).const_mul 3).fun_mul
      (hasDerivAt_cos3_eval P.derivative θ))
  refine (hasDerivAt_gegenPhi_step lam 1 (gegenG1 lam ℓ) _ θ hsin hG1).congr_deriv
    (congrArg (Real.sin (3 * θ) ^ (lam - ((2 : ℕ) : ℝ)) * ·) ?_)
  have hode := congrArg (Polynomial.eval C) (Polynomial.gegenbauerPoly_ode ℝ lam ℓ)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, gegenG1,
    gegenG2, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, P, C] at hode ⊢
  linear_combination 9 * Real.sin (3 * θ) ^ 2 * hode + (9 * (lam - 1) * Real.cos (3 * θ) *
    P.derivative.eval C - 9 * (lam + (ℓ : ℝ) * (ℓ + 2 * lam)) * P.eval C) *
    Real.sin_sq_add_cos_sq (3 * θ)
private lemma hasDerivAt_gegenPhi2 (lam : ℝ) (ℓ : ℕ) {θ : ℝ} (hsin : Real.sin (3 * θ) ≠ 0) :
    HasDerivAt (gegenPhi 2 lam ℓ) (gegenPhi 3 lam ℓ θ) θ := by
  let P := Polynomial.gegenbauerPoly ℝ lam ℓ
  have hG2 := ((((hasDerivAt_cos3 θ).fun_pow 2).const_mul (9 * (lam + ℓ) ^ 2)).sub_const
    (9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam))).fun_mul (hasDerivAt_cos3_eval P θ)
  refine (hasDerivAt_gegenPhi_step lam 2 (gegenG2 lam ℓ) _ θ hsin hG2).congr_deriv
    (congrArg (Real.sin (3 * θ) ^ (lam - ((3 : ℕ) : ℝ)) * ·) ?_)
  simp only [gegenG2, gegenG3, Nat.cast_ofNat, Nat.reduceSub, pow_one, P]
  linear_combination 3 * (18 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) * P.eval (Real.cos (3 * θ)) +
    (9 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) ^ 2 - 9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam)) *
      P.derivative.eval (Real.cos (3 * θ))) * (-Real.sin_sq_add_cos_sq (3 * θ))
private lemma quantumModeScaled_eq_sep (g k : ℝ) (ℓ : ℕ) :
    (fun t θ ↦ (quantumModeScaled g k ℓ t θ : ℂ)) = fun t θ ↦ ((besselR0
      (3 * (calogeroParamA g + 1 / 2 + ℓ)) k t * gegenPhi 0 (calogeroParamA g + 1 / 2) ℓ θ : ℝ) :
        ℂ) := by
  ext t θ; simp only [quantumModeScaled, besselR0, gegenPhi, gegenG0, Nat.cast_zero, sub_zero]
  rw [show 3 * (calogeroParamA g + 1 / 2 + ↑ℓ) = 3 * calogeroParamA g + 3 * ↑ℓ + 3 / 2 by ring]
  congr 1; ring

/-- Bessel–Gegenbauer separation modes `quantumModeScaled g k ℓ` are eigenfunctions of
`quantumQ2Polar g` with eigenvalue `k^2 / 2` (`Calogero.tex:531, 534`). -/
theorem quantumQ2Polar_quantumModeScaled {g k : ℝ} (hg : -1 / 4 ≤ g) (hk : 0 < k) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ2Polar g (fun t θ ↦ (quantumModeScaled g k ℓ t θ : ℂ)) r φ =
      ((k ^ 2 / 2 : ℝ) : ℂ) * (quantumModeScaled g k ℓ r φ : ℂ) := by
  let lam := calogeroParamA g + 1 / 2; let ν := 3 * (lam + ℓ)
  have dr1 (t : ℝ) (ht : t ∈ Set.Ioi 0) := polarDr_sumTerm Finset.univ (fun (_ : Unit) ↦ 1)
    (fun _ ↦ gegenPhi 0 lam ℓ) (fun _ _ _ hx ↦ hasDerivAt_besselR0 ν k hk hx) ht φ
  have dr2 := polarDr_sumTerm_on Finset.univ (fun (_ : Unit) ↦ 1) isOpen_Ioi
    (fun _ ↦ gegenPhi 0 lam ℓ) hr dr1 (fun _ _ _ hx ↦ hasDerivAt_besselR1 ν k hk hx)
  have dp1 (θ : ℝ) (hθ : θ ∈ sin3Pos) := polarDphi_sumTerm Finset.univ (fun (_ : Unit) ↦ 1)
    (fun _ ↦ besselR0 ν k) (V := sin3Pos) (fun _ _ _ hy ↦ hasDerivAt_gegenPhi0 lam ℓ hy.ne') hθ r
  have dp2 := polarDphi_sumTerm_on Finset.univ (fun (_ : Unit) ↦ 1) isOpen_sin3_pos
    (fun _ ↦ besselR0 ν k) hsin dp1 (fun _ _ _ hy ↦ hasDerivAt_gegenPhi1 lam ℓ hy.ne')
  rw [quantumModeScaled_eq_sep, ← sumTerm_unit, quantumQ2Polar_def, dr2, dr1 r hr, dp2]
  simp only [sumTerm, Finset.univ_unique, Finset.sum_singleton, one_mul, besselR0, besselR1,
    besselR2, gegenPhi, gegenG0, gegenG2, Nat.cast_zero, sub_zero]
  have hglam : g = lam * (lam - 1) := by
    dsimp [lam]; linear_combination -(calogeroParamA_lambda_eq hg)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    quantumModeScaled_def, show calogeroParamA g + 1 / 2 = lam from rfl,
    show 3 * calogeroParamA g + 3 * ↑ℓ + 3 / 2 = ν by dsimp [ν, lam]; ring]
  norm_cast; rw [hglam, show Real.sin (3 * φ) ^ (lam - 2) = Real.sin (3 * φ) ^ lam /
    Real.sin (3 * φ) ^ 2 by rw [Real.rpow_sub hsin, Real.rpow_two]]
  dsimp only [ν]; field_simp [hk.ne', hr.ne', hsin.ne']
  rw [show Real.sin (3 * φ) ^ 2 = 1 - Real.cos (3 * φ) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (3 * φ)]]; ring

/-- Eigenvalue equation $Q_2 \psi_\ell = E \psi_\ell$ (`Calogero.tex:531, 534`). -/
theorem quantumQ2Polar_quantumMode {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ2Polar g (fun t θ ↦ (quantumMode g E ℓ t θ : ℂ)) r φ =
      (E : ℂ) * (quantumMode g E ℓ r φ : ℂ) := by
  have h := quantumQ2Polar_quantumModeScaled hg.le
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * E)) ℓ hr hsin
  rwa [Real.sq_sqrt (by linarith : 0 ≤ 2 * E), show 2 * E / 2 = E by ring] at h

/-- Eigenvalue $E / 2$ for the paper's $\sqrt{E}\, r$ convention (`Calogero.tex:534`). -/
theorem quantumQ2Polar_quantumMode_sqrtE {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ2Polar g (fun t θ ↦ (quantumModeScaled g (Real.sqrt E) ℓ t θ : ℂ)) r φ =
      ((E / 2 : ℝ) : ℂ) * (quantumModeScaled g (Real.sqrt E) ℓ r φ : ℂ) := by
  have h := quantumQ2Polar_quantumModeScaled hg.le (Real.sqrt_pos.mpr hE) ℓ hr hsin
  rwa [Real.sq_sqrt hE.le] at h

/-! ### Action of $Q_3$ on Bessel–Gegenbauer Eigenmodes -/

/-- Upper ladder coefficient $a_\ell$ in the $Q_3$ action (`Calogero.tex:538, 542`). -/
noncomputable def ladderCoeffA (g : ℝ) (ℓ : ℕ) : ℝ :=
  2 * ((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) + 1 + 2 * calogeroParamA g)
/-- Lower ladder coefficient $b_\ell = a_\ell - 2$ in the $Q_3$ action (`Calogero.tex:538, 543`). -/
noncomputable def ladderCoeffB (g : ℝ) (ℓ : ℕ) : ℝ := ladderCoeffA g ℓ - 2
theorem ladderCoeffA_def (g : ℝ) (ℓ : ℕ) :
    ladderCoeffA g ℓ = 2 * ((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) + 1 + 2 * calogeroParamA g) := by rfl
theorem ladderCoeffB_def (g : ℝ) (ℓ : ℕ) : ladderCoeffB g ℓ = ladderCoeffA g ℓ - 2 := by rfl

/-- Rationalized form of `ladderCoeffA` (`Calogero.tex:542` with $g_{\mathrm{Cal}} = 2g$). -/
theorem ladderCoeffA_eq_paper {g : ℝ} (hg : -1 / 4 ≤ g) {ℓ : ℕ}
    (hden : 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 * g ≠ 0) :
    ladderCoeffA g ℓ = ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1 - Real.sqrt (4 * g + 1)) /
      (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 * g) := by
  rw [ladderCoeffA_def, calogeroParamA_def]
  have hden1 : 2 * (ℓ : ℝ) + 1 + 2 * ((1 / 2 : ℝ) * Real.sqrt (4 * g + 1)) ≠ 0 := by
    have := Real.sqrt_nonneg (4 * g + 1); positivity
  rw [div_eq_div_iff hden1 hden]
  linear_combination ((ℓ : ℝ) + 1) * Real.sq_sqrt (by linarith : 0 ≤ 4 * g + 1)

/-- Exact `Calogero.tex:542` rationalized formula under $g_{\mathrm{Cal}} = 2g$. -/
theorem ladderCoeffA_eq_paper_cal {g : ℝ} (hg : -1 / 4 ≤ g) {ℓ : ℕ}
    (hden : 2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 * g ≠ 0) :
    ladderCoeffA g ℓ = ((ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 1 - Real.sqrt (2 * (2 * g) + 1)) /
      (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1) - 2 * g) := by
  rw [ladderCoeffA_eq_paper hg hden]; ring_nf

private lemma besselJ_z_deriv (ν z : ℝ) (hz : 0 < z) :
    z * deriv (Real.besselJ ν) z = ν * Real.besselJ ν z - z * Real.besselJ (ν + 1) z := by
  rw [Real.deriv_besselJ ν hz]; field_simp [hz.ne']
private lemma besselJ_add_three (ν : ℝ) {z : ℝ} (hz : 0 < z) : Real.besselJ (ν + 3) z =
    ((4 * ν * (ν + 1) * (ν + 2) - (3 * ν + 4) * z ^ 2) / z ^ 3) * Real.besselJ ν z +
    ((z ^ 2 - 4 * (ν + 1) * (ν + 2)) / z ^ 2) * deriv (Real.besselJ ν) z := by
  have h1 := Real.two_mul_self_mul_besselJ (ν + 1) z
  have h2 := Real.two_mul_self_mul_besselJ (ν + 2) z
  rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at h1
  rw [show ν + 2 - 1 = ν + 1 by ring, show ν + 2 + 1 = ν + 3 by ring] at h2
  field_simp [hz.ne']; linear_combination -z ^ 2 * h2 - 2 * (ν + 2) * z * h1 +
    (4 * (ν + 1) * (ν + 2) - z ^ 2) * besselJ_z_deriv ν z hz
private lemma besselJ_sub_three (ν : ℝ) {z : ℝ} (hz : 0 < z) : Real.besselJ (ν - 3) z =
    ((4 * ν * (ν - 1) * (ν - 2) - (3 * ν - 4) * z ^ 2) / z ^ 3) * Real.besselJ ν z -
    ((z ^ 2 - 4 * (ν - 1) * (ν - 2)) / z ^ 2) * deriv (Real.besselJ ν) z := by
  have h0 := Real.two_mul_self_mul_besselJ ν z
  have h1 := Real.two_mul_self_mul_besselJ (ν - 1) z
  have h2 := Real.two_mul_self_mul_besselJ (ν - 2) z
  rw [show ν - 1 - 1 = ν - 2 by ring, show ν - 1 + 1 = ν by ring] at h1
  rw [show ν - 2 - 1 = ν - 3 by ring, show ν - 2 + 1 = ν - 1 by ring] at h2
  field_simp [hz.ne']; linear_combination -z ^ 2 * h2 - 2 * (ν - 2) * z * h1 +
    (z ^ 2 - 4 * (ν - 1) * (ν - 2)) * (h0 + besselJ_z_deriv ν z hz)
private lemma gegenbauerPoly_deriv_pair (lam : ℝ) (n : ℕ) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.gegenbauerPoly ℝ lam (n + 1)).derivative =
      -Polynomial.C ((n : ℝ) + 1) * Polynomial.X * Polynomial.gegenbauerPoly ℝ lam (n + 1) +
      Polynomial.C ((n : ℝ) + 2 * lam) * Polynomial.gegenbauerPoly ℝ lam n) ∧
    ((1 - Polynomial.X ^ 2) * (Polynomial.gegenbauerPoly ℝ lam n).derivative =
      Polynomial.C ((n : ℝ) + 2 * lam) * Polynomial.X * Polynomial.gegenbauerPoly ℝ lam n -
      Polynomial.C ((n : ℝ) + 1) * Polynomial.gegenbauerPoly ℝ lam (n + 1)) := by
  induction n with
  | zero => simp [Polynomial.gegenbauerPoly_zero, Polynomial.gegenbauerPoly_one]; ring
  | succ n ih =>
    let C : ℝ → Polynomial ℝ := Polynomial.C; let X : Polynomial ℝ := Polynomial.X
    let G := Polynomial.gegenbauerPoly ℝ lam
    have hrec := Polynomial.gegenbauerPoly_recurrence ℝ lam n; rw [Polynomial.smul_eq_C_mul] at hrec
    have hrec' := congrArg Polynomial.derivative hrec
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one] at hrec'
    push_cast at hrec hrec' ih ⊢
    simp only [map_add, map_mul, map_one, map_ofNat] at hrec hrec' ih ⊢
    have hB : (1 - X ^ 2) * (G (n + 1)).derivative = (C (n : ℝ) + 1 + 2 * C lam) * X *
        G (n + 1) - (C (n : ℝ) + 1 + 1) * G (n + 2) := by rw [ih.1]; linear_combination hrec
    have hA : (C (n : ℝ) + 2) * ((1 - X ^ 2) * (G (n + 2)).derivative - (-(C (n : ℝ) + 1 + 1) *
        X * G (n + 2) + (C (n : ℝ) + 1 + 2 * C lam) * G (n + 1))) = 0 := by
      rw [mul_sub, show (C (n : ℝ) + 2) * ((1 - X ^ 2) * (G (n + 2)).derivative) = (1 - X ^ 2) *
        ((C (n : ℝ) + 2) * (G (n + 2)).derivative) by ring, hrec']
      linear_combination (2 * (C (n : ℝ) + 1 + C lam) * X) * ih.1 -
        (C (n : ℝ) + 2 * C lam) * ih.2 + (C (n : ℝ) + 2) * X * hrec
    have hc : Polynomial.C ((n : ℝ) + 2) ≠ 0 := Polynomial.C_ne_zero.mpr (by positivity)
    rw [map_add, map_ofNat] at hc
    exact ⟨sub_eq_zero.mp (mul_left_cancel₀ hc (by rw [mul_zero]; exact hA)), hB⟩
private noncomputable def q3RealInner (g r S C A0 A1 A2 A3 B0 B1 B2 B3 : ℝ) : ℝ :=
  (18 * g / S ^ 2 + 16) * (A0 * B1) - 2 * (A0 * B3) - 12 * (C / S) * (A0 * B2) +
    r * (6 * r * (A2 * B1) - 18 * (A1 * B1) - 3 * (C / S) * (18 * g / S ^ 2 + 2) * (A1 * B0) +
      6 * (C / S) * (A1 * B2) - 2 * r * (C / S) * (r * (A3 * B0) - 3 * (A2 * B0)))
private noncomputable def q3ModeExpr (g r φ A0 A1 A2 A3 B0 B1 B2 B3 : ℝ) : ℂ :=
  (Complex.I * ((Real.sin (3 * φ) / (6 * Real.sqrt 6 * r ^ 3) : ℝ) : ℂ)) *
    (q3RealInner g r (Real.sin (3 * φ)) (Real.cos (3 * φ)) A0 A1 A2 A3 B0 B1 B2 B3 : ℂ)
private lemma quantumQ3Polar_sumTerm {ι : Type*} (s : Finset ι) (c : ι → ℂ) {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (A0 A1 A2 A3 B0 B1 B2 B3 : ι → ℝ → ℝ)
    (hA1 : ∀ i ∈ s, ∀ t ∈ U, HasDerivAt (A0 i) (A1 i t) t)
    (hA2 : ∀ i ∈ s, ∀ t ∈ U, HasDerivAt (A1 i) (A2 i t) t)
    (hA3 : ∀ i ∈ s, ∀ t ∈ U, HasDerivAt (A2 i) (A3 i t) t)
    (hB1 : ∀ i ∈ s, ∀ θ ∈ V, HasDerivAt (B0 i) (B1 i θ) θ)
    (hB2 : ∀ i ∈ s, ∀ θ ∈ V, HasDerivAt (B1 i) (B2 i θ) θ)
    (hB3 : ∀ i ∈ s, ∀ θ ∈ V, HasDerivAt (B2 i) (B3 i θ) θ)
    (g : ℝ) {r φ : ℝ} (hr : r ∈ U) (hφ : φ ∈ V) :
    quantumQ3Polar g (sumTerm s c A0 B0) r φ = ∑ i ∈ s, c i * q3ModeExpr g r φ (A0 i r)
      (A1 i r) (A2 i r) (A3 i r) (B0 i φ) (B1 i φ) (B2 i φ) (B3 i φ) := by
  have dp1 t θ (hθ : θ ∈ V) := polarDphi_sumTerm s c A0 hB1 hθ t
  have dp2 t θ (hθ : θ ∈ V) := polarDphi_sumTerm_on s c hV A0 hθ (fun y hy ↦ dp1 t y hy) hB2
  have dp3 := polarDphi_sumTerm_on s c hV A0 hφ (fun y hy ↦ dp2 r y hy) hB3
  have dr1 t (ht : t ∈ U) := polarDr_sumTerm s c B0 hA1 ht φ
  have dr2 t (ht : t ∈ U) := polarDr_sumTerm_on s c hU B0 ht dr1 hA2
  have dr3 := polarDr_sumTerm_on s c hU B0 hr dr2 hA3
  have dr_dp t (ht : t ∈ U) := polarDr_sumTerm_on s c hU B1 ht (fun x _ ↦ dp1 x φ hφ) hA1
  have dr2_dp := polarDr_sumTerm_on s c hU B1 hr dr_dp hA2
  have dr_dp2 := polarDr_sumTerm_on s c hU B2 hr (fun x _ ↦ dp2 x φ hφ) hA1
  rw [quantumQ3Polar_def, dp1 r φ hφ, dp3, dp2 r φ hφ, dr2_dp, dr_dp r hr, dr1 r hr, dr_dp2, dr3,
    dr2 r hr]
  simp only [sumTerm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [q3ModeExpr, q3RealInner]; push_cast; ring
private lemma q3Real_core (k z S C S_lam g lam l J0 J1 P0 P1 P_next P_prev : ℝ)
    (hk : k ≠ 0) (hz : z ≠ 0) (hS : S ≠ 0) (hlm : l + lam ≠ 0) (hS2 : S ^ 2 = 1 - C ^ 2)
    (hg : g = lam * (lam - 1)) (hNext : (l + 1) * P_next = (l + 2 * lam) * C * P0 - S ^ 2 * P1)
    (hPrev : (l = 0 ∧ P_prev = 0 ∧ P1 = 0) ∨ ((l - 1 + 2 * lam) * P_prev = l * C * P0 +
      S ^ 2 * P1)) :
    let r := z / k; let ν := 3 * (lam + l); let A0 := J0; let A1 := k * J1
    let A2 := k ^ 2 * (-J1 / z + (ν ^ 2 / z ^ 2 - 1) * J0)
    let A3 := k ^ 3 * ((1 / z - 3 * ν ^ 2 / z ^ 3) * J0 + ((ν ^ 2 + 2) / z ^ 2 - 1) * J1)
    let Q := 9 * (lam + l) ^ 2 * C ^ 2 - 9 * (l * (l + 2 * lam) + lam)
    let B0 := S_lam * P0; let B1 := (S_lam / S) * (3 * lam * C * P0 - 3 * (1 - C ^ 2) * P1)
    let B2 := (S_lam / S ^ 2) * (Q * P0); let B3 := (S_lam / S ^ 3) * (3 * (lam - 2) * C *
      (Q * P0) - 3 * (1 - C ^ 2) * (18 * (lam + l) ^ 2 * C * P0 + Q * P1))
    let Jp3 := ((4 * ν * (ν + 1) * (ν + 2) - (3 * ν + 4) * z ^ 2) / z ^ 3) * J0 +
      ((z ^ 2 - 4 * (ν + 1) * (ν + 2)) / z ^ 2) * J1
    let Jm3 := ((4 * ν * (ν - 1) * (ν - 2) - (3 * ν - 4) * z ^ 2) / z ^ 3) * J0 -
      ((z ^ 2 - 4 * (ν - 1) * (ν - 2)) / z ^ 2) * J1
    let a := 2 * (l + 1) / (2 * l + 2 * lam); let b := a - 2
    S / r ^ 3 * q3RealInner g r S C A0 A1 A2 A3 B0 B1 B2 B3 =
      k ^ 3 * S_lam * (a * Jp3 * P_next + b * Jm3 * P_prev) := by
  have hC2 : C ^ 2 = 1 - S ^ 2 := by linarith
  have h2lm : 2 * l + 2 * lam ≠ 0 := fun h ↦ hlm (by linarith)
  have haP : (2 * (l + 1) / (2 * l + 2 * lam)) * P_next =
      ((l + 2 * lam) * C * P0 - S ^ 2 * P1) / (l + lam) := by
    rw [show 2 * (l + 1) / (2 * l + 2 * lam) = (l + 1) / (l + lam) by field_simp [hlm, h2lm]]
    field_simp [hlm]; linarith
  have hA x : (2 * (l + 1) / (2 * l + 2 * lam)) * x * P_next = x * (((l + 2 * lam) * C * P0 -
      S ^ 2 * P1) / (l + lam)) := by rw [mul_comm _ x, mul_assoc, haP]
  dsimp only [q3RealInner]; rw [← hS2, hC2, hg]; rcases hPrev with ⟨rfl, rfl, rfl⟩ | hPp
  · rw [hA]; field_simp [hk, hz, hS, hlm]; ring
  · have hbP : (2 * (l + 1) / (2 * l + 2 * lam) - 2) * P_prev = -(l * C * P0 + S ^ 2 * P1) /
        (l + lam) := by rw [show 2 * (l + 1) / (2 * l + 2 * lam) - 2 = -(l - 1 + 2 * lam) /
          (l + lam) by field_simp [hlm, h2lm]; ring]; field_simp [hlm]; linarith
    have hB x : (2 * (l + 1) / (2 * l + 2 * lam) - 2) * x * P_prev =
        x * (-(l * C * P0 + S ^ 2 * P1) / (l + lam)) := by rw [mul_comm _ x, mul_assoc, hbP]
    rw [hA, hB]; field_simp [hk, hz, hS, hlm]; ring
private lemma q3ModeExpr_mode {g k : ℝ} (hg : -1 / 4 ≤ g) (hk : 0 < k) (ℓ : ℕ) {r φ : ℝ}
    (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) : let lam := calogeroParamA g + 1 / 2
    let ν := 3 * (lam + ℓ); q3ModeExpr g r φ (besselR0 ν k r) (besselR1 ν k r) (besselR2 ν k r)
      (besselR3 ν k r) (gegenPhi 0 lam ℓ φ) (gegenPhi 1 lam ℓ φ) (gegenPhi 2 lam ℓ φ)
      (gegenPhi 3 lam ℓ φ) = (Complex.I * ((k ^ 3 / (6 * Real.sqrt 6) : ℝ) : ℂ)) *
      (((ladderCoeffA g ℓ : ℝ) : ℂ) * (quantumModeScaled g k (ℓ + 1) r φ : ℂ) +
        ((ladderCoeffB g ℓ : ℝ) : ℂ) * (if ℓ = 0 then 0 else
          (quantumModeScaled g k (ℓ - 1) r φ : ℂ))) := by
  let lam := calogeroParamA g + 1 / 2; let ν := 3 * (lam + ℓ); let C := Real.cos (3 * φ)
  let S := Real.sin (3 * φ); let P := Polynomial.gegenbauerPoly ℝ lam
  have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith [Real.sin_sq_add_cos_sq (3 * φ)]
  have hlm : (ℓ : ℝ) + lam ≠ 0 := by dsimp [lam]; rw [calogeroParamA_def]; positivity
  have hNext : ((ℓ : ℝ) + 1) * (P (ℓ + 1)).eval C =
      ((ℓ : ℝ) + 2 * lam) * C * (P ℓ).eval C - S ^ 2 * (P ℓ).derivative.eval C := by
    have hev := congrArg (Polynomial.eval C) (gegenbauerPoly_deriv_pair lam ℓ).2
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    linear_combination hev + (P ℓ).derivative.eval C * hS2
  have hPrev : ((ℓ : ℝ) = 0 ∧ (if ℓ = 0 then 0 else (P (ℓ - 1)).eval C) = 0 ∧
        (P ℓ).derivative.eval C = 0) ∨ (((ℓ : ℝ) - 1 + 2 * lam) * (if ℓ = 0 then 0 else
        (P (ℓ - 1)).eval C) = (ℓ : ℝ) * C * (P ℓ).eval C + S ^ 2 * (P ℓ).derivative.eval C) := by
    cases ℓ with
    | zero => exact Or.inl ⟨Nat.cast_zero, rfl, by simp [P, Polynomial.gegenbauerPoly_zero]⟩
    | succ m =>
      refine Or.inr ?_; have hev := congrArg (Polynomial.eval C) (gegenbauerPoly_deriv_pair lam m).1
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg,
        add_tsub_cancel_right, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hev ⊢
      push_cast; linear_combination -hev - (P (m + 1)).derivative.eval C * hS2
  have hglam : g = lam * (lam - 1) := by
    dsimp [lam]; linear_combination -(calogeroParamA_lambda_eq hg)
  have hinner := q3Real_core k (k * r) S C (S ^ lam) g lam (ℓ : ℝ) (Real.besselJ ν (k * r))
    (deriv (Real.besselJ ν) (k * r)) ((P ℓ).eval C) ((P ℓ).derivative.eval C)
    ((P (ℓ + 1)).eval C) (if ℓ = 0 then 0 else (P (ℓ - 1)).eval C) hk.ne'
    (mul_pos hk hr).ne' hsin.ne' hlm hS2 hglam hNext hPrev
  dsimp only at hinner; rw [mul_div_cancel_left₀ r hk.ne', show 2 * ((ℓ : ℝ) + 1) / (2 * (ℓ : ℝ) +
      2 * lam) = ladderCoeffA g ℓ by rw [ladderCoeffA_def]; congr 1; dsimp [lam]; ring,
    ← ladderCoeffB_def g ℓ, ← besselJ_add_three ν (mul_pos hk hr),
    ← besselJ_sub_three ν (mul_pos hk hr)] at hinner
  have hp : Real.besselJ (ν + 3) (k * r) * (P (ℓ + 1)).eval C * S ^ lam =
      quantumModeScaled g k (ℓ + 1) r φ := by
    have hνp : 3 * calogeroParamA g + 3 * ((ℓ + 1 : ℕ) : ℝ) + 3 / 2 = ν + 3 := by
      dsimp [ν, lam]; push_cast; ring
    rw [quantumModeScaled_def, hνp]
  have hm : (if ℓ = 0 then 0 else Real.besselJ (ν - 3) (k * r) * (P (ℓ - 1)).eval C * S ^ lam) =
      if ℓ = 0 then 0 else quantumModeScaled g k (ℓ - 1) r φ := by
    split_ifs with h0; · rfl
    have hνm : 3 * calogeroParamA g + 3 * ((ℓ - 1 : ℕ) : ℝ) + 3 / 2 = ν - 3 := by
      dsimp [ν, lam]; rw [Nat.cast_pred (Nat.pos_of_ne_zero h0)]; ring
    rw [quantumModeScaled_def, hνm]
  have hreal : S / r ^ 3 * q3RealInner g r S C (besselR0 ν k r) (besselR1 ν k r) (besselR2 ν k r)
      (besselR3 ν k r) (gegenPhi 0 lam ℓ φ) (gegenPhi 1 lam ℓ φ) (gegenPhi 2 lam ℓ φ)
      (gegenPhi 3 lam ℓ φ) = k ^ 3 * (ladderCoeffA g ℓ * quantumModeScaled g k (ℓ + 1) r φ +
        ladderCoeffB g ℓ * if ℓ = 0 then 0 else quantumModeScaled g k (ℓ - 1) r φ) := by
    simp only [besselR0, besselR1, besselR2, besselR3, gegenPhi, gegenG0, gegenG1, gegenG2,
      gegenG3, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show S ^ (lam - 1) = S ^ lam / S by rw [Real.rpow_sub hsin, Real.rpow_one],
      show S ^ (lam - 2) = S ^ lam / S ^ 2 by rw [Real.rpow_sub hsin, Real.rpow_two],
      show S ^ (lam - 3) = S ^ lam / S ^ 3 by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_sub hsin, Real.rpow_natCast],
      hinner, ← hp]
    split_ifs with h0 <;> simp only [h0, ↓reduceIte] at hm ⊢; exacts [by ring, by rw [← hm]; ring]
  have hc := congrArg (fun x : ℝ ↦ (Complex.I * ((1 / (6 * Real.sqrt 6) : ℝ) : ℂ)) * (x : ℂ)) hreal
  dsimp only [q3ModeExpr]; dsimp only [S] at hc; split_ifs at hc ⊢ <;> push_cast at hc ⊢ <;>
    linear_combination hc
private lemma quantumQ3Polar_modeScaled_eq {g k : ℝ} (hg : -1 / 4 ≤ g) (hk : 0 < k) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g (fun t θ ↦ (quantumModeScaled g k ℓ t θ : ℂ)) r φ =
      (Complex.I * ((k ^ 3 / (6 * Real.sqrt 6) : ℝ) : ℂ)) * ((ladderCoeffA g ℓ : ℂ) *
        (quantumModeScaled g k (ℓ + 1) r φ : ℂ) + (ladderCoeffB g ℓ : ℂ) *
          (if ℓ = 0 then 0 else (quantumModeScaled g k (ℓ - 1) r φ : ℂ))) := by
  rw [quantumModeScaled_eq_sep, ← sumTerm_unit, quantumQ3Polar_sumTerm (Finset.univ : Finset Unit)
    (fun _ ↦ 1) isOpen_Ioi isOpen_sin3_pos _ _ _ _ _ _ _ _ (fun _ _ _ ht ↦
      hasDerivAt_besselR0 _ k hk ht) (fun _ _ _ ht ↦ hasDerivAt_besselR1 _ k hk ht)
    (fun _ _ _ ht ↦ hasDerivAt_besselR2 _ k hk ht) (fun _ _ _ hθ ↦ hasDerivAt_gegenPhi0 _ ℓ hθ.ne')
    (fun _ _ _ hθ ↦ hasDerivAt_gegenPhi1 _ ℓ hθ.ne')
    (fun _ _ _ hθ ↦ hasDerivAt_gegenPhi2 _ ℓ hθ.ne') g hr hsin]
  simpa using q3ModeExpr_mode hg hk ℓ hr hsin

/-- Scaled `Q_3` ladder action for `ℓ = 0` (`Calogero.tex:538`). -/
theorem quantumQ3Polar_quantumModeScaled_zero {g k : ℝ} (hg : -1 / 4 ≤ g) (hk : 0 < k)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g (fun t θ ↦ (quantumModeScaled g k 0 t θ : ℂ)) r φ =
      (Complex.I * ((k ^ 3 / (6 * Real.sqrt 6) : ℝ) : ℂ)) *
        ((ladderCoeffA g 0 : ℂ) * (quantumModeScaled g k 1 r φ : ℂ)) := by
  simpa using quantumQ3Polar_modeScaled_eq hg hk 0 hr hsin

/-- Scaled `Q_3` ladder action for `ℓ + 1` (`Calogero.tex:538`). -/
theorem quantumQ3Polar_quantumModeScaled_succ {g k : ℝ} (hg : -1 / 4 ≤ g) (hk : 0 < k) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g (fun t θ ↦ (quantumModeScaled g k (ℓ + 1) t θ : ℂ)) r φ =
      (Complex.I * ((k ^ 3 / (6 * Real.sqrt 6) : ℝ) : ℂ)) *
        ((ladderCoeffA g (ℓ + 1) : ℂ) * (quantumModeScaled g k (ℓ + 2) r φ : ℂ) +
          (ladderCoeffB g (ℓ + 1) : ℂ) * (quantumModeScaled g k ℓ r φ : ℂ)) := by
  simpa using quantumQ3Polar_modeScaled_eq hg hk (ℓ + 1) hr hsin

private lemma scale_Q3_prefactor (E : ℝ) (hE : 0 ≤ E) :
    Complex.I * ((Real.sqrt (2 * E) ^ 3 / (6 * Real.sqrt 6) : ℝ) : ℂ) =
      Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ)) := by
  have h : Real.sqrt (2 * E) ^ 3 / (6 * Real.sqrt 6) = E * Real.sqrt E / (3 * Real.sqrt 3) := by
    rw [Real.sqrt_mul (by norm_num) E, mul_pow, show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by
      rw [pow_succ, sqrt2_sq], show Real.sqrt E ^ 3 = E * Real.sqrt E by
      rw [pow_succ, Real.sq_sqrt hE], sqrt6_eq]; field_simp [sqrt2_ne, sqrt3_ne]; ring
  rw [h]; push_cast; ring

/-- Action of $Q_3$ on the ground angular mode $\ell = 0$ (`Calogero.tex:538`). -/
theorem quantumQ3Polar_quantumMode_zero {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g (fun t θ ↦ (quantumMode g E 0 t θ : ℂ)) r φ =
      (Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))) *
        ((ladderCoeffA g 0 : ℂ) * (quantumMode g E 1 r φ : ℂ)) := by
  have h := quantumQ3Polar_quantumModeScaled_zero hg.le
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * E)) hr hsin
  rwa [scale_Q3_prefactor E hE.le] at h

/-- Ladder action of $Q_3$ on eigenmodes $\psi_{\ell+1}$ (`Calogero.tex:538`). -/
theorem quantumQ3Polar_quantumMode_succ {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g) (ℓ : ℕ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g (fun t θ ↦ (quantumMode g E (ℓ + 1) t θ : ℂ)) r φ =
      (Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))) *
        ((ladderCoeffA g (ℓ + 1) : ℂ) * (quantumMode g E (ℓ + 2) r φ : ℂ) +
          (ladderCoeffB g (ℓ + 1) : ℂ) * (quantumMode g E ℓ r φ : ℂ)) := by
  have h := quantumQ3Polar_quantumModeScaled_succ hg.le
    (Real.sqrt_pos.mpr (by linarith : 0 < 2 * E)) ℓ hr hsin
  rwa [scale_Q3_prefactor E hE.le] at h

/-- Finite-sum reindexing identity for the $Q_3$ ladder action (`Calogero.tex:538`). -/
theorem sum_ladder_reindex (M : ℕ) (N a b ψ : ℕ → ℂ) : (∑ ℓ ∈ Finset.range (M + 1),
      N ℓ * (a ℓ * ψ (ℓ + 1) + (if ℓ = 0 then 0 else b ℓ * ψ (ℓ - 1)))) =
      ∑ m ∈ Finset.range (M + 2), ((if m = 0 then 0 else N (m - 1) * a (m - 1)) +
          (if m < M then N (m + 1) * b (m + 1) else 0)) * ψ m := by
  let f1 (m : ℕ) := if m = 0 then 0 else N (m - 1) * a (m - 1) * ψ m
  let f2 (m : ℕ) := if m < M then N (m + 1) * b (m + 1) * ψ m else 0
  have h1 : (∑ ℓ ∈ Finset.range (M + 1), N ℓ * a ℓ * ψ (ℓ + 1)) =
      ∑ m ∈ Finset.range (M + 2), f1 m := by rw [Finset.sum_range_succ' f1]; simp [f1]
  have h2 : (∑ ℓ ∈ Finset.range (M + 1), N ℓ * (if ℓ = 0 then 0 else b ℓ * ψ (ℓ - 1))) =
      ∑ m ∈ Finset.range (M + 2), f2 m := by
    rw [Finset.sum_range_succ' (fun ℓ ↦ N ℓ * (if ℓ = 0 then 0 else b ℓ * ψ (ℓ - 1))),
      Finset.sum_range_succ f2, Finset.sum_range_succ f2]
    simp only [f2, ↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, lt_self_iff_false, show ¬ (M + 1 < M) by omega]
    exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_range.mp hm, mul_assoc]
  simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [f1, f2]; split_ifs <;> ring

/-- Action of $Q_3$ on a finite superposition of Bessel–Gegenbauer modes (`Calogero.tex:538`). -/
theorem quantumQ3Polar_sum_quantumMode {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g) (M : ℕ)
    (N : ℕ → ℂ) {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ3Polar g
        (fun t θ ↦ ∑ ℓ ∈ Finset.range (M + 1), N ℓ * (quantumMode g E ℓ t θ : ℂ)) r φ =
      (Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))) *
        ∑ m ∈ Finset.range (M + 2),
          ((if m = 0 then 0 else N (m - 1) * (ladderCoeffA g (m - 1) : ℂ)) +
            (if m < M then N (m + 1) * (ladderCoeffB g (m + 1) : ℂ) else 0)) *
          (quantumMode g E m r φ : ℂ) := by
  let k := Real.sqrt (2 * E); let lam := calogeroParamA g + 1 / 2
  have hk : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hmode : (fun t θ ↦ ∑ ℓ ∈ Finset.range (M + 1), N ℓ * (quantumMode g E ℓ t θ : ℂ)) =
      sumTerm (Finset.range (M + 1)) N (fun ℓ ↦ besselR0 (3 * (lam + ℓ)) k)
        (fun ℓ ↦ gegenPhi 0 lam ℓ) := by
    ext t θ; simp only [sumTerm]; exact Finset.sum_congr rfl fun ℓ _ ↦
      congrArg (N ℓ * ·) (congrArg (fun f ↦ f t θ) (quantumModeScaled_eq_sep g k ℓ))
  rw [hmode, quantumQ3Polar_sumTerm (Finset.range (M + 1)) N isOpen_Ioi isOpen_sin3_pos
    _ _ _ _ _ _ _ _ (fun ℓ _ _ ht ↦ hasDerivAt_besselR0 _ k hk ht)
    (fun ℓ _ _ ht ↦ hasDerivAt_besselR1 _ k hk ht) (fun ℓ _ _ ht ↦ hasDerivAt_besselR2 _ k hk ht)
    (fun ℓ _ _ hθ ↦ hasDerivAt_gegenPhi0 lam ℓ hθ.ne') (fun ℓ _ _ hθ ↦
      hasDerivAt_gegenPhi1 lam ℓ hθ.ne') (fun ℓ _ _ hθ ↦ hasDerivAt_gegenPhi2 lam ℓ hθ.ne')
    g hr hsin]
  have hterm : ∀ ℓ ∈ Finset.range (M + 1), N ℓ * q3ModeExpr g r φ
      (besselR0 (3 * (lam + ℓ)) k r) (besselR1 (3 * (lam + ℓ)) k r)
      (besselR2 (3 * (lam + ℓ)) k r) (besselR3 (3 * (lam + ℓ)) k r) (gegenPhi 0 lam ℓ φ)
      (gegenPhi 1 lam ℓ φ) (gegenPhi 2 lam ℓ φ) (gegenPhi 3 lam ℓ φ) = (Complex.I *
        ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))) * (N ℓ * ((ladderCoeffA g ℓ : ℂ) *
        (quantumMode g E (ℓ + 1) r φ : ℂ) + (if ℓ = 0 then 0 else (ladderCoeffB g ℓ : ℂ) *
        (quantumMode g E (ℓ - 1) r φ : ℂ)))) := fun ℓ _ ↦ by
    have hm := q3ModeExpr_mode hg.le hk ℓ hr hsin
    dsimp only [lam, k] at hm ⊢; rw [hm, ← mul_assoc, scale_Q3_prefactor E hE.le]
    simp only [← quantumMode_eq_scaled]; push_cast; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  exact congrArg _ (sum_ladder_reindex M N (fun ℓ ↦ (ladderCoeffA g ℓ : ℂ))
    (fun ℓ ↦ (ladderCoeffB g ℓ : ℂ)) (fun ℓ ↦ (quantumMode g E ℓ r φ : ℂ)))

/-! ### Infinite-Series Superpositions (`Calogero.tex:533–539`) -/

private noncomputable def tsumTerm (c : ℕ → ℂ) (A B : ℕ → ℝ → ℝ) (t θ : ℝ) : ℂ :=
  ∑' ℓ : ℕ, c ℓ * ((A ℓ t * B ℓ θ : ℝ) : ℂ)

private lemma polarDr_tsumTerm_on (c : ℕ → ℂ) {U : Set ℝ} (hU : IsOpen U)
    (hUp : IsPreconnected U) {f : ℝ → ℝ → ℂ} {A0 A1 : ℕ → ℝ → ℝ} (B0 : ℕ → ℝ → ℝ)
    {u : ℕ → ℝ} (hu : Summable u) {r θ : ℝ} (hr : r ∈ U)
    (hf : ∀ x ∈ U, f x θ = tsumTerm c A0 B0 x θ)
    (hA : ∀ ℓ, ∀ x ∈ U, HasDerivAt (A0 ℓ) (A1 ℓ x) x)
    (hb : ∀ ℓ, ∀ x ∈ U, ‖c ℓ * ((A1 ℓ x * B0 ℓ θ : ℝ) : ℂ)‖ ≤ u ℓ)
    (hs : Summable (fun ℓ ↦ c ℓ * ((A0 ℓ r * B0 ℓ θ : ℝ) : ℂ))) :
    polarDr f r θ = tsumTerm c A1 B0 r θ := by
  have hd : ∀ ℓ x, x ∈ U → HasDerivAt (fun y ↦ c ℓ * ((A0 ℓ y * B0 ℓ θ : ℝ) : ℂ))
      (c ℓ * ((A1 ℓ x * B0 ℓ θ : ℝ) : ℂ)) x := fun ℓ x hx ↦ by
    simpa [mul_assoc] using (hasDerivAt_ofReal_comp ((hA ℓ x hx).mul_const (B0 ℓ θ))).const_mul
      (c ℓ)
  have hts := hasDerivAt_tsum_of_isPreconnected hu hU hUp hd hb hr hs hr
  have hev : (fun x ↦ f x θ) =ᶠ[nhds r] fun x ↦ tsumTerm c A0 B0 x θ :=
    Filter.eventually_of_mem (hU.mem_nhds hr) hf
  rw [polarDr_def, hev.deriv_eq]
  exact hts.deriv

private lemma polarDr_tsumTerm (c : ℕ → ℂ) {U : Set ℝ} (hU : IsOpen U)
    (hUp : IsPreconnected U) {A0 A1 : ℕ → ℝ → ℝ} (B0 : ℕ → ℝ → ℝ)
    {u : ℕ → ℝ} (hu : Summable u) {r θ : ℝ} (hr : r ∈ U)
    (hA : ∀ ℓ, ∀ x ∈ U, HasDerivAt (A0 ℓ) (A1 ℓ x) x)
    (hb : ∀ ℓ, ∀ x ∈ U, ‖c ℓ * ((A1 ℓ x * B0 ℓ θ : ℝ) : ℂ)‖ ≤ u ℓ)
    (hs : Summable (fun ℓ ↦ c ℓ * ((A0 ℓ r * B0 ℓ θ : ℝ) : ℂ))) :
    polarDr (tsumTerm c A0 B0) r θ = tsumTerm c A1 B0 r θ :=
  polarDr_tsumTerm_on c hU hUp B0 hu hr (fun _ _ ↦ rfl) hA hb hs

private lemma polarDphi_tsumTerm_on (c : ℕ → ℂ) {V : Set ℝ} (hV : IsOpen V)
    (hVp : IsPreconnected V) {f : ℝ → ℝ → ℂ} (A0 : ℕ → ℝ → ℝ) {B0 B1 : ℕ → ℝ → ℝ}
    {u : ℕ → ℝ} (hu : Summable u) {r θ : ℝ} (hθ : θ ∈ V)
    (hf : ∀ y ∈ V, f r y = tsumTerm c A0 B0 r y)
    (hB : ∀ ℓ, ∀ y ∈ V, HasDerivAt (B0 ℓ) (B1 ℓ y) y)
    (hb : ∀ ℓ, ∀ y ∈ V, ‖c ℓ * ((A0 ℓ r * B1 ℓ y : ℝ) : ℂ)‖ ≤ u ℓ)
    (hs : Summable (fun ℓ ↦ c ℓ * ((A0 ℓ r * B0 ℓ θ : ℝ) : ℂ))) :
    polarDphi f r θ = tsumTerm c A0 B1 r θ := by
  have hd : ∀ ℓ y, y ∈ V → HasDerivAt (fun z ↦ c ℓ * ((A0 ℓ r * B0 ℓ z : ℝ) : ℂ))
      (c ℓ * ((A0 ℓ r * B1 ℓ y : ℝ) : ℂ)) y := fun ℓ y hy ↦ by
    simpa [mul_assoc] using (hasDerivAt_ofReal_comp ((hB ℓ y hy).const_mul (A0 ℓ r))).const_mul
      (c ℓ)
  have hts := hasDerivAt_tsum_of_isPreconnected hu hV hVp hd hb hθ hs hθ
  have hev : (fun y ↦ f r y) =ᶠ[nhds θ] fun y ↦ tsumTerm c A0 B0 r y :=
    Filter.eventually_of_mem (hV.mem_nhds hθ) hf
  rw [polarDphi_def, hev.deriv_eq]
  exact hts.deriv

private lemma polarDphi_tsumTerm (c : ℕ → ℂ) {V : Set ℝ} (hV : IsOpen V)
    (hVp : IsPreconnected V) (A0 : ℕ → ℝ → ℝ) {B0 B1 : ℕ → ℝ → ℝ}
    {u : ℕ → ℝ} (hu : Summable u) {r θ : ℝ} (hθ : θ ∈ V)
    (hB : ∀ ℓ, ∀ y ∈ V, HasDerivAt (B0 ℓ) (B1 ℓ y) y)
    (hb : ∀ ℓ, ∀ y ∈ V, ‖c ℓ * ((A0 ℓ r * B1 ℓ y : ℝ) : ℂ)‖ ≤ u ℓ)
    (hs : Summable (fun ℓ ↦ c ℓ * ((A0 ℓ r * B0 ℓ θ : ℝ) : ℂ))) :
    polarDphi (tsumTerm c A0 B0) r θ = tsumTerm c A0 B1 r θ :=
  polarDphi_tsumTerm_on c hV hVp A0 hu hθ (fun _ _ ↦ rfl) hB hb hs

private lemma gamma_add_nat_ge (a : ℝ) (ha : 1 ≤ a) (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma a ≤ Real.Gamma (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by linarith), Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have h1 := mul_le_mul (by linarith : 1 + (m : ℝ) ≤ a + m) ih
      (mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le) (by linarith)
    linarith

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]

private lemma besselJ_uniform_bound {lam k r₀ r₁ : ℝ} (hlam : 1 / 2 < lam) (hk : 0 < k)
    (hr₀ : 0 < r₀) (_hr₁ : r₀ ≤ r₁) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ ℓ : ℕ, ∀ t ∈ Set.Icc r₀ r₁, ∀ j ∈ ({-1, 0, 1} : Finset ℤ),
      |Real.besselJ (3 * (lam + ℓ) + (j : ℝ)) (k * t)| ≤
        C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
  let Z : ℝ := max 1 (k * r₁ / 2)
  let cΓ : ℝ := min (Real.Gamma (3 * lam))
    (min (Real.Gamma (3 * lam + 1)) (Real.Gamma (3 * lam + 2)))
  have hcΓ : 0 < cΓ := lt_min (Real.Gamma_pos_of_pos (by linarith))
    (lt_min (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  refine ⟨Z ^ (3 * lam + 1) / cΓ, Z ^ 3, by positivity, by positivity, fun ℓ t ht j hj ↦ ?_⟩
  have hkt_pos : 0 < k * t := mul_pos hk (lt_of_lt_of_le hr₀ ht.1)
  have hj_lo : (-1 : ℝ) ≤ (j : ℝ) := by fin_cases hj <;> norm_num
  have hj_hi : (j : ℝ) ≤ 1 := by fin_cases hj <;> norm_num
  set μ : ℝ := 3 * (lam + ℓ) + (j : ℝ)
  have hbd := Real.abs_besselJ_le_div_Gamma (by linarith [Nat.cast_nonneg (α := ℝ) ℓ] :
    -1 / 2 < μ) hkt_pos
  have hkt_le : k * t / 2 ≤ Z :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hk.le) (by norm_num))
      (le_max_right _ _)
  have hnum : (k * t / 2) ^ μ ≤ Z ^ (3 * lam + 1) * (Z ^ 3) ^ ℓ := by
    calc (k * t / 2) ^ μ ≤ Z ^ μ :=
          Real.rpow_le_rpow (by positivity) hkt_le (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
      _ ≤ Z ^ (3 * lam + 1 + 3 * (ℓ : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by dsimp only [μ]; linarith)
      _ = Z ^ (3 * lam + 1) * Z ^ (3 * (ℓ : ℝ)) := Real.rpow_add (by positivity) _ _
      _ = Z ^ (3 * lam + 1) * (Z ^ 3) ^ ℓ := by
        congr 1; rw [show (3 * (ℓ : ℝ)) = ((3 * ℓ : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul]
  have hγ_a : cΓ ≤ Real.Gamma (3 * lam + (j : ℝ) + 1) := by
    fin_cases hj <;> dsimp only [cΓ]
    · rw [show 3 * lam + ((-1 : ℤ) : ℝ) + 1 = 3 * lam by push_cast; ring]; exact min_le_left _ _
    · rw [show 3 * lam + ((0 : ℤ) : ℝ) + 1 = 3 * lam + 1 by push_cast; ring]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [show 3 * lam + ((1 : ℤ) : ℝ) + 1 = 3 * lam + 2 by push_cast; ring]
      exact (min_le_right _ _).trans (min_le_right _ _)
  have hγ_le : ((3 * ℓ).factorial : ℝ) * cΓ ≤ Real.Gamma (μ + 1) := by
    have h1 := gamma_add_nat_ge (3 * lam + (j : ℝ) + 1) (by linarith) (3 * ℓ)
    have h2 : ((3 * ℓ).factorial : ℝ) * cΓ ≤
        ((3 * ℓ).factorial : ℝ) * Real.Gamma (3 * lam + (j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hγ_a (Nat.cast_nonneg _)
    have hμ_eq : 3 * lam + (j : ℝ) + 1 + ((3 * ℓ : ℕ) : ℝ) = μ + 1 := by
      dsimp only [μ]; push_cast; ring
    linarith [hμ_eq ▸ h1]
  calc |Real.besselJ μ (k * t)| ≤ (k * t / 2) ^ μ / Real.Gamma (μ + 1) := hbd
    _ ≤ (Z ^ (3 * lam + 1) * (Z ^ 3) ^ ℓ) / (((3 * ℓ).factorial : ℝ) * cΓ) :=
      div_le_div₀ (by positivity) hnum (mul_pos (Nat.cast_pos.mpr (3 * ℓ).factorial_pos) hcΓ)
        hγ_le
    _ = (Z ^ (3 * lam + 1) / cΓ) * (Z ^ 3) ^ ℓ / ((3 * ℓ).factorial : ℝ) := by ring

private lemma besselR_uniform_bound {lam k r₀ r₁ : ℝ} (hlam : 1 / 2 < lam) (hk : 0 < k)
    (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ r₁) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ ℓ : ℕ, ∀ t ∈ Set.Icc r₀ r₁,
      let ν := 3 * (lam + ℓ)
      |besselR0 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) ∧
      |besselR1 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) ∧
      |besselR2 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) ∧
      |besselR3 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
  obtain ⟨CJ, MJ, hCJ, hMJ, hJ⟩ := besselJ_uniform_bound hlam hk hr₀ hr₁
  let z₀ : ℝ := k * r₀; have hz₀ : 0 < z₀ := mul_pos hk hr₀
  let L0 : ℝ := 3 * lam + 3; have hL0 : 0 ≤ L0 := by linarith
  let K2 : ℝ := 1 / z₀ + (L0 ^ 2 / z₀ ^ 2 + 1)
  let K3 : ℝ := 1 / z₀ + 3 * L0 ^ 2 / z₀ ^ 3 + ((L0 ^ 2 + 2) / z₀ ^ 2 + 1)
  let C : ℝ := CJ * max (1 + k) (max (k ^ 2 * K2) (k ^ 3 * K3)); let M : ℝ := 4 * max 1 MJ
  refine ⟨C, M, by positivity, by positivity, fun ℓ t ht ↦ ?_⟩
  set ν := 3 * (lam + ℓ)
  have hkt : z₀ ≤ k * t := mul_le_mul_of_nonneg_left ht.1 hk.le
  have hkt_pos : 0 < k * t := lt_of_lt_of_le hz₀ hkt
  have hJ0 : |Real.besselJ ν (k * t)| ≤ CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    simpa [ν] using hJ ℓ t ht 0 (by simp)
  have hJm : |Real.besselJ (ν - 1) (k * t)| ≤ CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    simpa [ν, sub_eq_add_neg] using hJ ℓ t ht (-1) (by simp)
  have hJp : |Real.besselJ (ν + 1) (k * t)| ≤ CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    simpa [ν] using hJ ℓ t ht 1 (by simp)
  have hJd : |deriv (Real.besselJ ν) (k * t)| ≤ CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    rw [Real.deriv_besselJ_eq_sub_div ν hkt_pos, abs_div, abs_two]
    exact (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)).trans (by linarith)
  have hν_nonneg : 0 ≤ ν := by dsimp only [ν]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hν_le : ν ≤ L0 * (2 : ℝ) ^ ℓ := by
    calc ν = 3 * lam + 3 * (ℓ : ℝ) := by dsimp only [ν]; ring
      _ ≤ (3 * lam + 3) * ((ℓ : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
      _ ≤ L0 * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_left (nat_add_one_le_two_pow ℓ) hL0
  have hν2_le : ν ^ 2 ≤ L0 ^ 2 * (4 : ℝ) ^ ℓ := by
    calc ν ^ 2 ≤ (L0 * (2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ hν_nonneg hν_le 2
      _ = L0 ^ 2 * (4 : ℝ) ^ ℓ := by rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
  have h4pow : (1 : ℝ) ≤ (4 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have h4MJ : (4 : ℝ) ^ ℓ * MJ ^ ℓ ≤ M ^ ℓ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) _
  have hpowM : ∀ A : ℝ, 0 ≤ A → A * (4 : ℝ) ^ ℓ * (CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ)) ≤
      A * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := fun A hA ↦ by
    rw [show A * (4 : ℝ) ^ ℓ * (CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ)) =
        A * (CJ * ((4 : ℝ) ^ ℓ * MJ ^ ℓ) / ((3 * ℓ).factorial : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4MJ hCJ) (Nat.cast_nonneg _)) hA
  have hJM : CJ * MJ ^ ℓ / ((3 * ℓ).factorial : ℝ) ≤
      CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hMJ (by nlinarith [le_max_left (1 : ℝ) MJ, le_max_right (1 : ℝ) MJ] :
        MJ ≤ M) _) hCJ) (Nat.cast_nonneg _)
  have hscale : ∀ A : ℝ, 0 ≤ A → A ≤ max (1 + k) (max (k ^ 2 * K2) (k ^ 3 * K3)) →
      A * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) :=
    fun A _ hA ↦ by
      rw [show A * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) =
          (CJ * A) * M ^ ℓ / ((3 * ℓ).factorial : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA hCJ) (by positivity)) (Nat.cast_nonneg _)
  have hinv1 : 1 / (k * t) ≤ 1 / z₀ := one_div_le_one_div_of_le hz₀ hkt
  have hinv2 : 1 / (k * t) ^ 2 ≤ 1 / z₀ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hz₀) (pow_le_pow_left₀ hz₀.le hkt 2)
  have hinv3 : 1 / (k * t) ^ 3 ≤ 1 / z₀ ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hz₀ 3) (pow_le_pow_left₀ hz₀.le hkt 3)
  have hR0 : |besselR0 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    rw [besselR0]
    calc |Real.besselJ ν (k * t)| ≤ 1 * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := by
          rw [one_mul]; exact hJ0.trans hJM
      _ ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) :=
          hscale 1 (by norm_num) (le_trans (by linarith) (le_max_left _ _))
  have hR1 : |besselR1 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    rw [besselR1, abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (hJd.trans hJM) hk.le).trans
      (hscale k hk.le (le_trans (by linarith) (le_max_left _ _)))
  have hR2 : |besselR2 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    rw [besselR2, abs_mul, abs_of_pos (pow_pos hk 2)]
    have ha : |-deriv (Real.besselJ ν) (k * t) / (k * t) +
        (ν ^ 2 / (k * t) ^ 2 - 1) * Real.besselJ ν (k * t)| ≤
        |deriv (Real.besselJ ν) (k * t)| / (k * t) +
          (ν ^ 2 / (k * t) ^ 2 + 1) * |Real.besselJ ν (k * t)| := by
      have hsub : |ν ^ 2 / (k * t) ^ 2 - 1| ≤ ν ^ 2 / (k * t) ^ 2 + 1 :=
        (abs_sub _ _).trans (by rw [abs_div, abs_of_nonneg (sq_nonneg ν),
          abs_of_nonneg (sq_nonneg _), abs_one])
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_neg, abs_of_pos hkt_pos]
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
    have ht1 : |deriv (Real.besselJ ν) (k * t)| / (k * t) ≤
        (1 / z₀) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul hinv1 (hJd.trans hJM) (abs_nonneg _) (by positivity)
    have hv2 : ν ^ 2 / (k * t) ^ 2 + 1 ≤ (L0 ^ 2 / z₀ ^ 2 + 1) * (4 : ℝ) ^ ℓ := by
      calc ν ^ 2 / (k * t) ^ 2 + 1
          = ν ^ 2 * (1 / (k * t) ^ 2) + 1 := by ring
        _ ≤ (L0 ^ 2 * (4 : ℝ) ^ ℓ) * (1 / z₀ ^ 2) + 1 :=
            add_le_add (mul_le_mul hν2_le hinv2 (by positivity) (by positivity)) le_rfl
        _ ≤ L0 ^ 2 * (4 : ℝ) ^ ℓ * (1 / z₀ ^ 2) + (4 : ℝ) ^ ℓ := by linarith [h4pow]
        _ = (L0 ^ 2 / z₀ ^ 2 + 1) * (4 : ℝ) ^ ℓ := by ring
    have ht2 : (ν ^ 2 / (k * t) ^ 2 + 1) * |Real.besselJ ν (k * t)| ≤
        (L0 ^ 2 / z₀ ^ 2 + 1) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) :=
      (mul_le_mul hv2 hJ0 (abs_nonneg _) (by positivity)).trans (hpowM _ (by positivity))
    have hsum : (1 / z₀) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) +
        (L0 ^ 2 / z₀ ^ 2 + 1) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) =
        K2 * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := by dsimp only [K2]; ring
    refine (mul_le_mul_of_nonneg_left (ha.trans ((add_le_add ht1 ht2).trans hsum.le))
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact hscale (k ^ 2 * K2) (by positivity) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hR3 : |besselR3 ν k t| ≤ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    rw [besselR3, abs_mul, abs_of_pos (pow_pos hk 3)]
    have ha : |(1 / (k * t) - 3 * ν ^ 2 / (k * t) ^ 3) * Real.besselJ ν (k * t) +
        ((ν ^ 2 + 2) / (k * t) ^ 2 - 1) * deriv (Real.besselJ ν) (k * t)| ≤
        (1 / (k * t) + 3 * ν ^ 2 / (k * t) ^ 3) * |Real.besselJ ν (k * t)| +
          ((ν ^ 2 + 2) / (k * t) ^ 2 + 1) * |deriv (Real.besselJ ν) (k * t)| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by rw [abs_of_pos (one_div_pos.mpr hkt_pos), abs_div,
            abs_of_nonneg (by positivity : 0 ≤ 3 * ν ^ 2), abs_of_pos (pow_pos hkt_pos 3)]))
          (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ ν ^ 2 + 2),
            abs_of_pos (pow_pos hkt_pos 2), abs_one])) (abs_nonneg _)
    have hc1 : 1 / (k * t) + 3 * ν ^ 2 / (k * t) ^ 3 ≤
        (1 / z₀ + 3 * L0 ^ 2 / z₀ ^ 3) * (4 : ℝ) ^ ℓ := by
      have h1 : 1 / (k * t) ≤ (1 / z₀) * (4 : ℝ) ^ ℓ :=
        hinv1.trans (le_mul_of_one_le_right (by positivity) h4pow)
      have h2 : 3 * ν ^ 2 / (k * t) ^ 3 ≤ (3 * L0 ^ 2 / z₀ ^ 3) * (4 : ℝ) ^ ℓ := by
        calc 3 * ν ^ 2 / (k * t) ^ 3 = (3 * ν ^ 2) * (1 / (k * t) ^ 3) := by ring
          _ ≤ (3 * (L0 ^ 2 * (4 : ℝ) ^ ℓ)) * (1 / z₀ ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hν2_le (by norm_num)) hinv3 (by positivity)
                (by positivity)
          _ = (3 * L0 ^ 2 / z₀ ^ 3) * (4 : ℝ) ^ ℓ := by ring
      linarith
    have hc2 : (ν ^ 2 + 2) / (k * t) ^ 2 + 1 ≤
        ((L0 ^ 2 + 2) / z₀ ^ 2 + 1) * (4 : ℝ) ^ ℓ := by
      have h1 : (ν ^ 2 + 2) / (k * t) ^ 2 ≤ ((L0 ^ 2 + 2) / z₀ ^ 2) * (4 : ℝ) ^ ℓ := by
        calc (ν ^ 2 + 2) / (k * t) ^ 2 = (ν ^ 2 + 2) * (1 / (k * t) ^ 2) := by ring
          _ ≤ (L0 ^ 2 * (4 : ℝ) ^ ℓ + 2 * (4 : ℝ) ^ ℓ) * (1 / z₀ ^ 2) :=
              mul_le_mul (add_le_add hν2_le (le_mul_of_one_le_right (by norm_num) h4pow))
                hinv2 (by positivity) (by positivity)
          _ = ((L0 ^ 2 + 2) / z₀ ^ 2) * (4 : ℝ) ^ ℓ := by ring
      linarith [h4pow]
    have ht1 : (1 / (k * t) + 3 * ν ^ 2 / (k * t) ^ 3) * |Real.besselJ ν (k * t)| ≤
        (1 / z₀ + 3 * L0 ^ 2 / z₀ ^ 3) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) :=
      (mul_le_mul hc1 hJ0 (abs_nonneg _) (by positivity)).trans (hpowM _ (by positivity))
    have ht2 : ((ν ^ 2 + 2) / (k * t) ^ 2 + 1) * |deriv (Real.besselJ ν) (k * t)| ≤
        ((L0 ^ 2 + 2) / z₀ ^ 2 + 1) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) :=
      (mul_le_mul hc2 hJd (abs_nonneg _) (by positivity)).trans (hpowM _ (by positivity))
    have hsum3 : (1 / z₀ + 3 * L0 ^ 2 / z₀ ^ 3) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) +
        ((L0 ^ 2 + 2) / z₀ ^ 2 + 1) * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) =
        K3 * (CJ * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := by dsimp only [K3]; ring
    refine (mul_le_mul_of_nonneg_left (ha.trans ((add_le_add ht1 ht2).trans hsum3.le))
      (by positivity)).trans ?_
    rw [← mul_assoc]
    exact hscale (k ^ 3 * K3) (by positivity) (le_trans (le_max_right _ _) (le_max_right _ _))
  exact ⟨hR0, hR1, hR2, hR3⟩

private lemma eval_one_gegenbauerPoly_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 ≤ (Polynomial.gegenbauerPoly ℝ lam n).eval 1 ∧
      (Polynomial.gegenbauerPoly ℝ lam n).eval 1 ≤ (1 + 2 * lam) ^ n := by
  induction n with
  | zero => simp [Polynomial.gegenbauerPoly_zero]
  | succ n ih =>
    have hstep : ((n : ℝ) + 1) * (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 =
        ((n : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 := by
      simp only [Polynomial.eval_one_gegenbauerPoly, Nat.cast_succ]
      rw [show (n : ℝ) + 1 + 2 * lam - 1 = (n : ℝ) + 2 * lam by ring]
      simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
        Ring.choose_smul_choose ((n : ℝ) + 2 * lam) (show 1 ≤ n + 1 by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnonneg : 0 ≤ (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 := by
      have hprod : 0 ≤ ((n : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam n).eval 1 :=
        mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) ih.1
      nlinarith
    have hle_ratio : (n : ℝ) + 2 * lam ≤ ((n : ℝ) + 1) * (1 + 2 * lam) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 ≤ (1 + 2 * lam) ^ (n + 1) := by
      rw [pow_succ']
      have h1 : ((n : ℝ) + 1) * (Polynomial.gegenbauerPoly ℝ lam (n + 1)).eval 1 ≤
          ((n : ℝ) + 1) * ((1 + 2 * lam) * (1 + 2 * lam) ^ n) := by
        rw [hstep]
        calc ((n : ℝ) + 2 * lam) * (Polynomial.gegenbauerPoly ℝ lam n).eval 1
            ≤ ((n : ℝ) + 2 * lam) * (1 + 2 * lam) ^ n :=
              mul_le_mul_of_nonneg_left ih.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ ≤ (((n : ℝ) + 1) * (1 + 2 * lam)) * (1 + 2 * lam) ^ n :=
              mul_le_mul_of_nonneg_right hle_ratio (by positivity)
          _ = ((n : ℝ) + 1) * ((1 + 2 * lam) * (1 + 2 * lam) ^ n) := by ring
      exact le_of_mul_le_mul_left h1 hn1
    exact ⟨hnonneg, hle⟩

private lemma gegenPhi_uniform_bound {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ ℓ : ℕ, ∀ θ : ℝ, ε ≤ Real.sin (3 * θ) →
      |gegenPhi 0 lam ℓ θ| ≤ C * M ^ ℓ ∧ |gegenPhi 1 lam ℓ θ| ≤ C * M ^ ℓ ∧
      |gegenPhi 2 lam ℓ θ| ≤ C * M ^ ℓ ∧ |gegenPhi 3 lam ℓ θ| ≤ C * M ^ ℓ := by
  let S0 : ℝ := max 1 (ε⁻¹ ^ 3); have hS0 : 0 ≤ S0 := by positivity
  let M : ℝ := 4 * (1 + 2 * (lam + 1)); let K0 : ℝ := 1; let K1 : ℝ := 3 * lam + 6 * lam
  let K2 : ℝ := 9 * (lam + 1) ^ 2 + 9 * (1 + 2 * lam + lam)
  let K3 : ℝ := 3 * |lam - 2| * K2 + 3 * (18 * (lam + 1) ^ 2 + 2 * lam * K2)
  let C : ℝ := S0 * max (max K0 K1) (max K2 K3)
  refine ⟨C, M, by positivity, by positivity, fun ℓ θ hsinθ ↦ ?_⟩
  have hsin_pos : 0 < Real.sin (3 * θ) := lt_of_lt_of_le hε hsinθ
  have hsin_le : Real.sin (3 * θ) ≤ 1 := Real.sin_le_one _
  have hcos_le : |Real.cos (3 * θ)| ≤ 1 := Real.abs_cos_le_one _
  have hsin2 : |1 - Real.cos (3 * θ) ^ 2| ≤ 1 := by
    rw [show 1 - Real.cos (3 * θ) ^ 2 = Real.sin (3 * θ) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (3 * θ)], abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ hsin_pos.le hsin_le
  have hsin_pow : ∀ m : ℕ, m ≤ 3 → Real.sin (3 * θ) ^ (lam - (m : ℝ)) ≤ S0 := fun m hm ↦ by
    by_cases hxp : 0 ≤ lam - (m : ℝ)
    · exact (Real.rpow_le_one hsin_pos.le hsin_le hxp).trans (le_max_left _ _)
    · rw [not_le] at hxp
      have hexp_le : (m : ℝ) - lam ≤ (3 : ℝ) := by
        have : (m : ℝ) ≤ 3 := by exact_mod_cast hm
        linarith
      have h1 : (Real.sin (3 * θ))⁻¹ ^ ((m : ℝ) - lam) ≤ (max 1 ε⁻¹) ^ ((m : ℝ) - lam) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hsin_pos.le)
          ((inv_le_inv₀ hsin_pos hε).mpr hsinθ |>.trans (le_max_right _ _)) (by linarith)
      have h2 : (max 1 ε⁻¹) ^ ((m : ℝ) - lam) ≤ (max 1 ε⁻¹) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp_le
      calc Real.sin (3 * θ) ^ (lam - (m : ℝ))
          = (Real.sin (3 * θ))⁻¹ ^ ((m : ℝ) - lam) := by
            rw [Real.inv_rpow hsin_pos.le, ← Real.rpow_neg hsin_pos.le, neg_sub]
        _ ≤ (max 1 ε⁻¹) ^ (3 : ℝ) := h1.trans h2
        _ = (max 1 ε⁻¹) ^ (3 : ℕ) := by norm_cast
        _ ≤ S0 := by
          rcases le_total (1 : ℝ) ε⁻¹ with h | h
          · rw [max_eq_right h]; exact le_max_right _ _
          · rw [max_eq_left h, one_pow]; exact le_max_left _ _
  have hP0 : |(Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))| ≤
      (1 + 2 * lam) ^ ℓ :=
    (Polynomial.abs_gegenbauerPoly_eval_cos_le hlam ℓ (3 * θ)).trans
      (eval_one_gegenbauerPoly_le hlam ℓ).2
  have hP0_M : |(Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))| ≤ M ^ ℓ :=
    hP0.trans (pow_le_pow_left₀ (by positivity) (by dsimp only [M]; linarith) _)
  have hP1' : |(Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ))| ≤
      2 * lam * (1 + 2 * (lam + 1)) ^ ℓ := by
    cases ℓ with
    | zero =>
      rw [Polynomial.derivative_gegenbauerPoly_zero, Polynomial.eval_zero, abs_zero]; positivity
    | succ ℓ =>
      rw [Polynomial.derivative_gegenbauerPoly, Polynomial.eval_mul, Polynomial.eval_C,
        abs_mul, abs_of_pos (by linarith)]
      have hbd := (Polynomial.abs_gegenbauerPoly_eval_cos_le (by linarith : 0 < lam + 1)
        ℓ (3 * θ)).trans (eval_one_gegenbauerPoly_le (by linarith : 0 < lam + 1) ℓ).2
      exact mul_le_mul_of_nonneg_left
        (hbd.trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))) (by positivity)
  have hP1 : |(Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ))| ≤
      2 * lam * M ^ ℓ :=
    hP1'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by dsimp only [M]; linarith) _) (by positivity))
  have hG0 : |gegenG0 lam ℓ θ| ≤ K0 * M ^ ℓ := by simpa [gegenG0, K0] using hP0_M
  have hG1 : |gegenG1 lam ℓ θ| ≤ K1 * M ^ ℓ := by
    rw [gegenG1]
    have h1 : |3 * lam * Real.cos (3 * θ) *
        (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))| ≤ 3 * lam * M ^ ℓ := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith)]
      calc 3 * lam * |Real.cos (3 * θ)| *
            |(Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))|
          ≤ 3 * lam * 1 * M ^ ℓ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcos_le (by positivity)) hP0_M
              (abs_nonneg _) (by positivity)
        _ = 3 * lam * M ^ ℓ := by ring
    have h2 : |3 * (1 - Real.cos (3 * θ) ^ 2) *
        (Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ))| ≤
        6 * lam * M ^ ℓ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |1 - Real.cos (3 * θ) ^ 2| *
            |(Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ))|
          ≤ 3 * 1 * (2 * lam * M ^ ℓ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin2 (by norm_num)) hP1 (abs_nonneg _)
              (by positivity)
        _ = 6 * lam * M ^ ℓ := by ring
    exact (abs_sub _ _).trans (by dsimp only [K1]; linarith)
  have h2pow : (ℓ : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := nat_add_one_le_two_pow ℓ
  have hlam_add : lam + (ℓ : ℝ) ≤ (lam + 1) * (2 : ℝ) ^ ℓ := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hlam_sq : (lam + (ℓ : ℝ)) ^ 2 ≤ (lam + 1) ^ 2 * (4 : ℝ) ^ ℓ := by
    calc (lam + (ℓ : ℝ)) ^ 2 ≤ ((lam + 1) * (2 : ℝ) ^ ℓ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) hlam_add 2
      _ = (lam + 1) ^ 2 * (4 : ℝ) ^ ℓ := by
          rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
  have hquad : (ℓ : ℝ) * ((ℓ : ℝ) + 2 * lam) + lam ≤ (1 + 2 * lam) * (4 : ℝ) ^ ℓ := by
    have h4 : ((ℓ : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ ℓ := by
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) h2pow 2
        _ = (4 : ℝ) ^ ℓ := by rw [← pow_mul, mul_comm ℓ 2, pow_mul]; norm_num
    calc (ℓ : ℝ) * ((ℓ : ℝ) + 2 * lam) + lam
        ≤ (1 + 2 * lam) * ((ℓ : ℝ) + 1) ^ 2 := by
          have : 0 ≤ 2 * lam * (ℓ : ℝ) ^ 2 + 2 * (1 + lam) * (ℓ : ℝ) + (1 + lam) := by positivity
          linarith
      _ ≤ (1 + 2 * lam) * (4 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hcoeff2 : |9 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) ^ 2 -
      9 * ((ℓ : ℝ) * ((ℓ : ℝ) + 2 * lam) + lam)| ≤ K2 * (4 : ℝ) ^ ℓ := by
    have h1 : |9 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) ^ 2| ≤ 9 * (lam + 1) ^ 2 * (4 : ℝ) ^ ℓ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 9 * (lam + (ℓ : ℝ)) ^ 2 * |Real.cos (3 * θ) ^ 2|
          = 9 * (lam + (ℓ : ℝ)) ^ 2 * |Real.cos (3 * θ)| ^ 2 := by rw [abs_pow]
        _ ≤ 9 * ((lam + 1) ^ 2 * (4 : ℝ) ^ ℓ) * 1 ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlam_sq (by norm_num))
              (pow_le_pow_left₀ (abs_nonneg _) hcos_le 2) (by positivity) (by positivity)
        _ = 9 * (lam + 1) ^ 2 * (4 : ℝ) ^ ℓ := by ring
    have h2 : |9 * ((ℓ : ℝ) * ((ℓ : ℝ) + 2 * lam) + lam)| ≤ 9 * (1 + 2 * lam) * (4 : ℝ) ^ ℓ := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    exact (abs_sub _ _).trans (by dsimp only [K2]; nlinarith)
  have h4mul_le : (4 : ℝ) ^ ℓ * (1 + 2 * lam) ^ ℓ ≤ M ^ ℓ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by dsimp only [M]; linarith) _
  have hG2' : |gegenG2 lam ℓ θ| ≤ K2 * M ^ ℓ := by
    rw [gegenG2, abs_mul]
    calc _ ≤ K2 * ((4 : ℝ) ^ ℓ * (1 + 2 * lam) ^ ℓ) := by
          rw [← mul_assoc]; exact mul_le_mul hcoeff2 hP0 (abs_nonneg _) (by positivity)
      _ ≤ K2 * M ^ ℓ := mul_le_mul_of_nonneg_left h4mul_le (by dsimp only [K2]; positivity)
  have hG3' : |gegenG3 lam ℓ θ| ≤ K3 * M ^ ℓ := by
    rw [gegenG3]
    have ht1 : |3 * (lam - 2) * Real.cos (3 * θ) * gegenG2 lam ℓ θ| ≤
        3 * |lam - 2| * K2 * M ^ ℓ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |lam - 2| * |Real.cos (3 * θ)| * |gegenG2 lam ℓ θ|
          ≤ 3 * |lam - 2| * 1 * (K2 * M ^ ℓ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcos_le (by positivity)) hG2' (abs_nonneg _)
              (by positivity)
        _ = 3 * |lam - 2| * K2 * M ^ ℓ := by ring
    have ht2a : |18 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) *
        (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))| ≤
        18 * (lam + 1) ^ 2 * M ^ ℓ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18),
        abs_of_nonneg (sq_nonneg _)]
      calc 18 * (lam + ℓ) ^ 2 * |Real.cos (3 * θ)| *
            |(Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ))|
          ≤ 18 * ((lam + 1) ^ 2 * (4 : ℝ) ^ ℓ) * 1 * (1 + 2 * lam) ^ ℓ :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlam_sq (by norm_num)) hcos_le
              (abs_nonneg _) (by positivity)) hP0 (abs_nonneg _) (by positivity)
        _ = 18 * (lam + 1) ^ 2 * ((4 : ℝ) ^ ℓ * (1 + 2 * lam) ^ ℓ) := by ring
        _ ≤ 18 * (lam + 1) ^ 2 * M ^ ℓ := mul_le_mul_of_nonneg_left h4mul_le (by positivity)
    have ht2b : |(9 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) ^ 2 -
        9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam)) *
        (Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ))| ≤
        2 * lam * K2 * M ^ ℓ := by
      rw [abs_mul]
      calc _ ≤ (K2 * (4 : ℝ) ^ ℓ) * (2 * lam * (1 + 2 * (lam + 1)) ^ ℓ) :=
            mul_le_mul hcoeff2 hP1' (abs_nonneg _) (by dsimp only [K2]; positivity)
        _ = 2 * lam * K2 * M ^ ℓ := by dsimp only [M]; rw [mul_pow]; ring
    have ht2 : |3 * (1 - Real.cos (3 * θ) ^ 2) *
        (18 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) *
            (Polynomial.gegenbauerPoly ℝ lam ℓ).eval (Real.cos (3 * θ)) +
          (9 * (lam + ℓ) ^ 2 * Real.cos (3 * θ) ^ 2 -
            9 * ((ℓ : ℝ) * (ℓ + 2 * lam) + lam)) *
            (Polynomial.gegenbauerPoly ℝ lam ℓ).derivative.eval (Real.cos (3 * θ)))| ≤
        3 * (18 * (lam + 1) ^ 2 + 2 * lam * K2) * M ^ ℓ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |1 - Real.cos (3 * θ) ^ 2| * |_ + _|
          ≤ 3 * 1 * (18 * (lam + 1) ^ 2 * M ^ ℓ + 2 * lam * K2 * M ^ ℓ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsin2 (by norm_num))
              ((abs_add_le _ _).trans (add_le_add ht2a ht2b)) (abs_nonneg _) (by positivity)
        _ = 3 * (18 * (lam + 1) ^ 2 + 2 * lam * K2) * M ^ ℓ := by ring
    exact (abs_sub _ _).trans (by dsimp only [K3]; linarith)
  have hPhi : ∀ m : ℕ, m ≤ 3 → ∀ G K : ℝ, |G| ≤ K * M ^ ℓ →
      K ≤ max (max K0 K1) (max K2 K3) →
      |Real.sin (3 * θ) ^ (lam - (m : ℝ)) * G| ≤ C * M ^ ℓ := fun m hm G K hG hK ↦ by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsin_pos _)]
    calc Real.sin (3 * θ) ^ (lam - (m : ℝ)) * |G|
        ≤ S0 * (K * M ^ ℓ) := mul_le_mul (hsin_pow m hm) hG (abs_nonneg _) hS0
      _ ≤ S0 * (max (max K0 K1) (max K2 K3) * M ^ ℓ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (by positivity)) hS0
      _ = C * M ^ ℓ := by dsimp only [C]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [gegenPhi] using hPhi 0 (by omega) _ K0 hG0 (le_trans (le_max_left _ _) (le_max_left _ _))
  · simpa [gegenPhi] using hPhi 1 (by omega) _ K1 hG1
      (le_trans (le_max_right _ _) (le_max_left _ _))
  · simpa [gegenPhi] using hPhi 2 (by omega) _ K2 hG2'
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · simpa [gegenPhi] using hPhi 3 (by omega) _ K3 hG3'
      (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma summable_exp_bound_div_fact (C M : ℝ) (hM : 0 ≤ M) :
    Summable (fun ℓ : ℕ ↦ C * M ^ ℓ / ((3 * ℓ).factorial : ℝ)) := by
  have h : Summable (fun ℓ : ℕ ↦ |C| * (M ^ ℓ / (ℓ.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial M).mul_left |C|
  refine Summable.of_norm_bounded h fun ℓ ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hM _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hfac : (ℓ.factorial : ℝ) ≤ ((3 * ℓ).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : ℓ ≤ 3 * ℓ)
  calc |C| * M ^ ℓ / ((3 * ℓ).factorial : ℝ)
      ≤ |C| * M ^ ℓ / (ℓ.factorial : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (pow_nonneg hM _))
          (Nat.cast_pos.mpr ℓ.factorial_pos) hfac
    _ = |C| * (M ^ ℓ / (ℓ.factorial : ℝ)) := by ring

private noncomputable def besselRIdx (i : ℕ) (ν k r : ℝ) : ℝ :=
  match i with
  | 0 => besselR0 ν k r | 1 => besselR1 ν k r | 2 => besselR2 ν k r | _ => besselR3 ν k r

private lemma quantumModeScaled_local_bounds {g k : ℝ} (hg : -1 / 4 < g) (hk : 0 < k)
    (N : ℕ → ℂ) (hN : ∃ CN RN : ℝ, ∀ ℓ : ℕ, ‖N ℓ‖ ≤ CN * RN ^ ℓ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    let lam := calogeroParamA g + 1 / 2
    ∃ (U V : Set ℝ) (u : ℕ → ℝ),
      IsOpen U ∧ IsPreconnected U ∧ r ∈ U ∧ (∀ t ∈ U, 0 < t) ∧
      IsOpen V ∧ IsPreconnected V ∧ φ ∈ V ∧ (∀ θ ∈ V, 0 < Real.sin (3 * θ)) ∧
      Summable u ∧
      (∀ ℓ : ℕ, ∀ t ∈ U, ∀ θ ∈ V,
        ∀ i ∈ ({0, 1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ),
          ‖N ℓ * ((besselRIdx i (3 * (lam + ℓ)) k t * gegenPhi j lam ℓ θ : ℝ) : ℂ)‖ ≤ u ℓ) := by
  intro lam
  have ha_pos : 0 < calogeroParamA g := by
    rw [calogeroParamA_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hlam : 1 / 2 < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  let U : Set ℝ := Set.Ioo (r / 2) (2 * r)
  have hcont : ContinuousAt (fun θ ↦ Real.sin (3 * θ)) φ :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (Real.sin (3 * φ) / 2) (by linarith)
  let V : Set ℝ := Set.Ioo (φ - δ) (φ + δ)
  have hV_sin : ∀ θ ∈ V, Real.sin (3 * φ) / 2 ≤ Real.sin (3 * θ) := fun θ hθ ↦ by
    have h2 := hδ (x := θ) (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    rw [Real.dist_eq, abs_lt] at h2; linarith [h2.1]
  obtain ⟨CR, MR, hCR, hMR, hR⟩ := besselR_uniform_bound hlam hk (by linarith : 0 < r / 2)
    (by linarith : r / 2 ≤ 2 * r)
  obtain ⟨CP, MP, hCP, hMP, hP⟩ := gegenPhi_uniform_bound hlam_pos
    (by linarith : 0 < Real.sin (3 * φ) / 2)
  obtain ⟨CN, RN, hNbd⟩ := hN
  let u : ℕ → ℝ := fun ℓ ↦ |CN| * CR * CP * (|RN| * MR * MP) ^ ℓ / ((3 * ℓ).factorial : ℝ)
  refine ⟨U, V, u, isOpen_Ioo, isPreconnected_Ioo, ⟨by linarith, by linarith⟩,
    fun t ht ↦ by linarith [ht.1], isOpen_Ioo, isPreconnected_Ioo, ⟨by linarith, by linarith⟩,
    fun θ hθ ↦ by linarith [hV_sin θ hθ],
    summable_exp_bound_div_fact (|CN| * CR * CP) (|RN| * MR * MP) (by positivity), ?_⟩
  intro ℓ t ht θ hθ i hi j hj
  have hNt : ‖N ℓ‖ ≤ |CN| * |RN| ^ ℓ :=
    (hNbd ℓ).trans ((le_abs_self _).trans (by rw [abs_mul, abs_pow]))
  obtain ⟨hR0, hR1, hR2, hR3⟩ := hR ℓ t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨hP0, hP1, hP2, hP3⟩ := hP ℓ θ (hV_sin θ hθ)
  have hAi : |besselRIdx i (3 * (lam + ℓ)) k t| ≤ CR * MR ^ ℓ / ((3 * ℓ).factorial : ℝ) := by
    fin_cases hi <;> simpa [besselRIdx] using (by assumption)
  have hPj : |gegenPhi j lam ℓ θ| ≤ CP * MP ^ ℓ := by fin_cases hj <;> assumption
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc ‖N ℓ‖ * (|besselRIdx i (3 * (lam + ℓ)) k t| * |gegenPhi j lam ℓ θ|)
      ≤ (|CN| * |RN| ^ ℓ) * ((CR * MR ^ ℓ / ((3 * ℓ).factorial : ℝ)) * (CP * MP ^ ℓ)) :=
        mul_le_mul hNt (mul_le_mul hAi hPj (abs_nonneg _) (by positivity)) (by positivity)
          (by positivity)
    _ = u ℓ := by dsimp only [u]; rw [mul_pow, mul_pow]; ring

/-- Summability of the Bessel–Gegenbauer series with coefficients of at most exponential growth
(`Calogero.tex:533–534`). -/
theorem summable_quantumModeScaled {g k : ℝ} (hg : -1 / 4 < g) (hk : 0 < k)
    (N : ℕ → ℂ) (hN : ∃ C R : ℝ, ∀ ℓ : ℕ, ‖N ℓ‖ ≤ C * R ^ ℓ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    Summable (fun ℓ : ℕ ↦ N ℓ * (quantumModeScaled g k ℓ r φ : ℂ)) := by
  obtain ⟨U, V, u, _, _, hrU, _, _, _, hφV, _, hu, hbd⟩ :=
    quantumModeScaled_local_bounds hg hk N hN hr hsin
  refine Summable.of_norm_bounded hu fun ℓ ↦ ?_
  have h0 := hbd ℓ r hrU φ hφV 0 (by simp) 0 (by simp)
  rw [besselRIdx] at h0
  rw [show (quantumModeScaled g k ℓ r φ : ℂ) = _ from
    congrArg (fun f ↦ f r φ) (quantumModeScaled_eq_sep g k ℓ)]
  exact h0

/-- Summability of the energy-$E$ Bessel–Gegenbauer series (`Calogero.tex:533–534`). -/
theorem summable_quantumMode {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g)
    (N : ℕ → ℂ) (hN : ∃ C R : ℝ, ∀ ℓ : ℕ, ‖N ℓ‖ ≤ C * R ^ ℓ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    Summable (fun ℓ : ℕ ↦ N ℓ * (quantumMode g E ℓ r φ : ℂ)) :=
  summable_quantumModeScaled hg (Real.sqrt_pos.mpr (by linarith)) N hN hr hsin

private lemma quantumQ3Polar_tsumTerm (c : ℕ → ℂ) {U V : Set ℝ}
    (hU : IsOpen U) (hUp : IsPreconnected U) (hV : IsOpen V) (hVp : IsPreconnected V)
    (A0 A1 A2 A3 B0 B1 B2 B3 : ℕ → ℝ → ℝ)
    (hA1 : ∀ ℓ, ∀ t ∈ U, HasDerivAt (A0 ℓ) (A1 ℓ t) t)
    (hA2 : ∀ ℓ, ∀ t ∈ U, HasDerivAt (A1 ℓ) (A2 ℓ t) t)
    (hA3 : ∀ ℓ, ∀ t ∈ U, HasDerivAt (A2 ℓ) (A3 ℓ t) t)
    (hB1 : ∀ ℓ, ∀ θ ∈ V, HasDerivAt (B0 ℓ) (B1 ℓ θ) θ)
    (hB2 : ∀ ℓ, ∀ θ ∈ V, HasDerivAt (B1 ℓ) (B2 ℓ θ) θ)
    (hB3 : ∀ ℓ, ∀ θ ∈ V, HasDerivAt (B2 ℓ) (B3 ℓ θ) θ)
    {u : ℕ → ℝ} (hu : Summable u)
    (hbd : ∀ ℓ : ℕ, ∀ t ∈ U, ∀ θ ∈ V,
      (∀ A ∈ ({A0 ℓ t, A1 ℓ t, A2 ℓ t, A3 ℓ t} : Finset ℝ),
        ∀ B ∈ ({B0 ℓ θ, B1 ℓ θ, B2 ℓ θ, B3 ℓ θ} : Finset ℝ),
          ‖c ℓ * ((A * B : ℝ) : ℂ)‖ ≤ u ℓ))
    (g : ℝ) {r φ : ℝ} (hr : r ∈ U) (hφ : φ ∈ V) :
    quantumQ3Polar g (tsumTerm c A0 B0) r φ = ∑' ℓ : ℕ, c ℓ * q3ModeExpr g r φ (A0 ℓ r)
      (A1 ℓ r) (A2 ℓ r) (A3 ℓ r) (B0 ℓ φ) (B1 ℓ φ) (B2 ℓ φ) (B3 ℓ φ) := by
  have hs {X Y : ℕ → ℝ → ℝ} {t θ} (ht : t ∈ U) (hθ : θ ∈ V)
      (hX : ∀ ℓ t, X ℓ t ∈ ({A0 ℓ t, A1 ℓ t, A2 ℓ t, A3 ℓ t} : Finset ℝ) := by intros; simp)
      (hY : ∀ ℓ θ, Y ℓ θ ∈ ({B0 ℓ θ, B1 ℓ θ, B2 ℓ θ, B3 ℓ θ} : Finset ℝ) := by intros; simp) :
      Summable (fun ℓ ↦ c ℓ * ((X ℓ t * Y ℓ θ : ℝ) : ℂ)) :=
    Summable.of_norm_bounded hu fun ℓ ↦ hbd ℓ t ht θ hθ _ (hX ℓ t) _ (hY ℓ θ)
  have dp1 t θ (ht : t ∈ U) (hθ : θ ∈ V) := polarDphi_tsumTerm c hV hVp A0 hu hθ hB1
    (fun ℓ y hy ↦ hbd ℓ t ht y hy _ (by simp) _ (by simp)) (hs ht hθ)
  have dp2 t θ (ht : t ∈ U) (hθ : θ ∈ V) := polarDphi_tsumTerm_on c hV hVp A0 hu hθ
    (fun y hy ↦ dp1 t y ht hy) hB2 (fun ℓ y hy ↦ hbd ℓ t ht y hy _ (by simp) _ (by simp))
    (hs ht hθ)
  have dp3 := polarDphi_tsumTerm_on c hV hVp A0 hu hφ (fun y hy ↦ dp2 r y hr hy) hB3
    (fun ℓ y hy ↦ hbd ℓ r hr y hy _ (by simp) _ (by simp)) (hs hr hφ)
  have dr1 t (ht : t ∈ U) := polarDr_tsumTerm c hU hUp B0 hu ht hA1
    (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp)) (hs ht hφ)
  have dr2 t (ht : t ∈ U) := polarDr_tsumTerm_on c hU hUp B0 hu ht dr1 hA2
    (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp)) (hs ht hφ)
  have dr3 := polarDr_tsumTerm_on c hU hUp B0 hu hr dr2 hA3
    (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp)) (hs hr hφ)
  have dr_dp t (ht : t ∈ U) := polarDr_tsumTerm_on c hU hUp B1 hu ht
    (fun x hx ↦ dp1 x φ hx hφ) hA1 (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp))
    (hs ht hφ)
  have dr2_dp := polarDr_tsumTerm_on c hU hUp B1 hu hr dr_dp hA2
    (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp)) (hs hr hφ)
  have dr_dp2 := polarDr_tsumTerm_on c hU hUp B2 hu hr (fun x hx ↦ dp2 x φ hx hφ) hA1
    (fun ℓ x hx ↦ hbd ℓ x hx φ hφ _ (by simp) _ (by simp)) (hs hr hφ)
  rw [quantumQ3Polar_def, dp1 r φ hr hφ, dp3, dp2 r φ hr hφ, dr2_dp, dr_dp r hr, dr1 r hr,
    dr_dp2, dr3, dr2 r hr]
  dsimp only [tsumTerm]
  have h_eq : ∀ ℓ : ℕ, c ℓ * q3ModeExpr g r φ (A0 ℓ r) (A1 ℓ r) (A2 ℓ r) (A3 ℓ r)
      (B0 ℓ φ) (B1 ℓ φ) (B2 ℓ φ) (B3 ℓ φ) =
      let pref : ℂ := Complex.I * ((Real.sin (3 * φ) : ℂ) /
        (6 * (Real.sqrt 6 : ℂ) * (r : ℂ) ^ 3))
      let S : ℂ := (Real.sin (3 * φ) : ℂ); let C : ℂ := (Real.cos (3 * φ) : ℂ)
      pref * (((18 * (g : ℂ) / S ^ 2 + 16) * (c ℓ * ((A0 ℓ r * B1 ℓ φ : ℝ) : ℂ)) -
        2 * (c ℓ * ((A0 ℓ r * B3 ℓ φ : ℝ) : ℂ)) -
        12 * (C / S) * (c ℓ * ((A0 ℓ r * B2 ℓ φ : ℝ) : ℂ))) +
        (r : ℂ) * (6 * (r : ℂ) * (c ℓ * ((A2 ℓ r * B1 ℓ φ : ℝ) : ℂ)) -
          18 * (c ℓ * ((A1 ℓ r * B1 ℓ φ : ℝ) : ℂ)) -
          3 * (C / S) * (18 * (g : ℂ) / S ^ 2 + 2) * (c ℓ * ((A1 ℓ r * B0 ℓ φ : ℝ) : ℂ)) +
          6 * (C / S) * (c ℓ * ((A1 ℓ r * B2 ℓ φ : ℝ) : ℂ)) -
          2 * (r : ℂ) * (C / S) * ((r : ℂ) * (c ℓ * ((A3 ℓ r * B0 ℓ φ : ℝ) : ℂ)) -
            3 * (c ℓ * ((A2 ℓ r * B0 ℓ φ : ℝ) : ℂ))))) := fun ℓ ↦ by
    simp only [q3ModeExpr, q3RealInner]; push_cast; ring
  have s01 := hs hr hφ (X := A0) (Y := B1); have s02 := hs hr hφ (X := A0) (Y := B2)
  have s03 := hs hr hφ (X := A0) (Y := B3); have s10 := hs hr hφ (X := A1) (Y := B0)
  have s20 := hs hr hφ (X := A2) (Y := B0); have s30 := hs hr hφ (X := A3) (Y := B0)
  have s11 := hs hr hφ (X := A1) (Y := B1); have s21 := hs hr hφ (X := A2) (Y := B1)
  have s12 := hs hr hφ (X := A1) (Y := B2)
  let S : ℂ := (Real.sin (3 * φ) : ℂ); let C : ℂ := (Real.cos (3 * φ) : ℂ)
  simp_rw [h_eq]; rw [tsum_mul_left]; congr 1
  · push_cast; ring
  have ha1 := (s01.mul_left (18 * (g : ℂ) / S ^ 2 + 16)).sub (s03.mul_left 2)
  have ha := ha1.sub (s02.mul_left (12 * (C / S)))
  have hb1 := (s21.mul_left (6 * (r : ℂ))).sub (s11.mul_left 18)
  have hb1' := hb1.sub (s10.mul_left (3 * (C / S) * (18 * (g : ℂ) / S ^ 2 + 2)))
  have hb2 := hb1'.add (s12.mul_left (6 * (C / S)))
  have hb3 := (s30.mul_left (r : ℂ)).sub (s20.mul_left 3)
  have hb := (hb2.sub (hb3.mul_left (2 * (r : ℂ) * (C / S)))).mul_left (r : ℂ)
  dsimp only [S, C] at ha1 ha hb1 hb1' hb2 hb3 hb
  rw [Summable.tsum_add ha hb, Summable.tsum_sub ha1 (s02.mul_left _),
    Summable.tsum_sub (s01.mul_left _) (s03.mul_left _)]
  simp only [tsum_mul_left]
  rw [Summable.tsum_sub hb2 (hb3.mul_left _), Summable.tsum_add hb1' (s12.mul_left _),
    Summable.tsum_sub hb1 (s10.mul_left _), Summable.tsum_sub (s21.mul_left _) (s11.mul_left _)]
  simp only [tsum_mul_left]
  rw [Summable.tsum_sub (s30.mul_left _) (s20.mul_left _)]
  simp only [tsum_mul_left]

/-- Eigenvalue equation $Q_2 \psi = E \psi$ for the infinite series
$\psi = \sum_{\ell=0}^\infty N_\ell \psi_\ell$ (`Calogero.tex:531–534`). -/
theorem quantumQ2Polar_tsum_quantumMode {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g)
    (N : ℕ → ℂ) (hN : ∃ C R : ℝ, ∀ ℓ : ℕ, ‖N ℓ‖ ≤ C * R ^ ℓ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    quantumQ2Polar g (fun t θ ↦ ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ t θ : ℂ)) r φ =
      (E : ℂ) * ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ r φ : ℂ) := by
  let k := Real.sqrt (2 * E); let lam := calogeroParamA g + 1 / 2
  have hk : 0 < k := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨U, V, u, hU, hUp, hrU, hU_pos, hV, hVp, hφV, hV_pos, hu, hbd⟩ :=
    quantumModeScaled_local_bounds hg hk N hN hr hsin
  let A0 (ℓ : ℕ) := besselR0 (3 * (lam + ℓ)) k; let A1 (ℓ : ℕ) := besselR1 (3 * (lam + ℓ)) k
  let A2 (ℓ : ℕ) := besselR2 (3 * (lam + ℓ)) k
  let B0 (ℓ : ℕ) := gegenPhi 0 lam ℓ; let B1 (ℓ : ℕ) := gegenPhi 1 lam ℓ
  let B2 (ℓ : ℕ) := gegenPhi 2 lam ℓ
  have hmode : (fun t θ ↦ ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ t θ : ℂ)) = tsumTerm N A0 B0 := by
    ext t θ; simp only [tsumTerm]; congr 1; ext ℓ; rw [quantumMode_eq_scaled]
    exact congrArg (N ℓ * ·) (congrArg (fun f ↦ f t θ) (quantumModeScaled_eq_sep g k ℓ))
  have hs (i j : ℕ) (hi : i ∈ ({0, 1, 2, 3} : Finset ℕ)) (hj : j ∈ ({0, 1, 2, 3} : Finset ℕ))
      {t θ} (ht : t ∈ U) (hθ : θ ∈ V) :
      Summable (fun ℓ ↦ N ℓ * ((besselRIdx i (3 * (lam + ℓ)) k t *
        gegenPhi j lam ℓ θ : ℝ) : ℂ)) :=
    Summable.of_norm_bounded hu fun ℓ ↦ hbd ℓ t ht θ hθ i hi j hj
  have dr1 t (ht : t ∈ U) := polarDr_tsumTerm N hU hUp B0 hu ht
    (fun ℓ x hx ↦ hasDerivAt_besselR0 _ k hk (hU_pos x hx)) (fun ℓ x hx ↦ by
      simpa [besselRIdx, A1, B0, lam] using hbd ℓ x hx φ hφV 1 (by simp) 0 (by simp))
    (hs 0 0 (by simp) (by simp) ht hφV)
  have dr2 := polarDr_tsumTerm_on N hU hUp B0 hu hrU dr1
    (fun ℓ x hx ↦ hasDerivAt_besselR1 _ k hk (hU_pos x hx)) (fun ℓ x hx ↦ by
      simpa [besselRIdx, A2, B0, lam] using hbd ℓ x hx φ hφV 2 (by simp) 0 (by simp))
    (hs 1 0 (by simp) (by simp) hrU hφV)
  have dp1 θ (hθ : θ ∈ V) := polarDphi_tsumTerm N hV hVp A0 hu hθ
    (fun ℓ y hy ↦ hasDerivAt_gegenPhi0 lam ℓ (hV_pos y hy).ne') (fun ℓ y hy ↦ by
      simpa [besselRIdx, A0, B1, lam] using hbd ℓ r hrU y hy 0 (by simp) 1 (by simp))
    (hs 0 0 (by simp) (by simp) hrU hθ)
  have dp2 := polarDphi_tsumTerm_on N hV hVp A0 hu hφV dp1
    (fun ℓ y hy ↦ hasDerivAt_gegenPhi1 lam ℓ (hV_pos y hy).ne') (fun ℓ y hy ↦ by
      simpa [besselRIdx, A0, B2, lam] using hbd ℓ r hrU y hy 0 (by simp) 2 (by simp))
    (hs 0 1 (by simp) (by simp) hrU hφV)
  rw [hmode, quantumQ2Polar_def, dr2, dr1 r hrU, dp2]; dsimp only [tsumTerm]
  have s00 := hs 0 0 (by simp) (by simp) hrU hφV; have s10 := hs 1 0 (by simp) (by simp) hrU hφV
  have s20 := hs 2 0 (by simp) (by simp) hrU hφV; have s02 := hs 0 2 (by simp) (by simp) hrU hφV
  simp only [besselRIdx] at s00 s10 s20 s02
  have hterm : ∀ ℓ : ℕ, (1 / 2 : ℂ) * (-((N ℓ * ((A2 ℓ r * B0 ℓ φ : ℝ) : ℂ))) -
      1 / (r : ℂ) * (N ℓ * ((A1 ℓ r * B0 ℓ φ : ℝ) : ℂ)) -
      1 / (r : ℂ) ^ 2 * (N ℓ * ((A0 ℓ r * B2 ℓ φ : ℝ) : ℂ)) +
      ((9 * g / (r ^ 2 * Real.sin (3 * φ) ^ 2) : ℝ) : ℂ) *
        (N ℓ * ((A0 ℓ r * B0 ℓ φ : ℝ) : ℂ))) =
      (E : ℂ) * (N ℓ * (quantumMode g E ℓ r φ : ℂ)) := fun ℓ ↦ by
    have hq := quantumQ2Polar_quantumMode hE hg ℓ hr hsin; rw [quantumQ2Polar_def] at hq
    have hsep : (fun t θ ↦ (quantumMode g E ℓ t θ : ℂ)) =
        sumTerm Finset.univ (fun (_ : Unit) ↦ 1) (fun _ ↦ A0 ℓ) (fun _ ↦ B0 ℓ) := by
      rw [sumTerm_unit]; ext t θ; rw [quantumMode_eq_scaled]
      exact congrArg (fun f ↦ f t θ) (quantumModeScaled_eq_sep g k ℓ)
    have hdr1 t (ht : t ∈ Set.Ioi 0) := polarDr_sumTerm Finset.univ (fun (_ : Unit) ↦ 1)
      (fun _ ↦ B0 ℓ) (fun _ _ _ hx ↦ hasDerivAt_besselR0 (3 * (lam + ℓ)) k hk hx) ht φ
    have hdr2 := polarDr_sumTerm_on Finset.univ (fun (_ : Unit) ↦ 1) isOpen_Ioi
      (fun _ ↦ B0 ℓ) hr hdr1 (fun _ _ _ hx ↦ hasDerivAt_besselR1 (3 * (lam + ℓ)) k hk hx)
    have hdp1 θ (hθ : θ ∈ sin3Pos) := polarDphi_sumTerm Finset.univ (fun (_ : Unit) ↦ 1)
      (fun _ ↦ A0 ℓ) (V := sin3Pos) (fun _ _ _ hy ↦ hasDerivAt_gegenPhi0 lam ℓ hy.ne') hθ r
    have hdp2 := polarDphi_sumTerm_on Finset.univ (fun (_ : Unit) ↦ 1) isOpen_sin3_pos
      (fun _ ↦ A0 ℓ) hsin hdp1 (fun _ _ _ hy ↦ hasDerivAt_gegenPhi1 lam ℓ hy.ne')
    rw [hsep, hdr2, hdr1 r hr, hdp2] at hq
    simp only [sumTerm, Finset.univ_unique, Finset.sum_singleton, one_mul] at hq
    have hm_eq : (quantumMode g E ℓ r φ : ℂ) = ((A0 ℓ r * B0 ℓ φ : ℝ) : ℂ) := by
      have hc := congrArg (fun f ↦ f r φ) hsep; simpa [sumTerm] using hc
    have hqN := congrArg (N ℓ * ·) hq
    rw [hm_eq] at hqN ⊢; linear_combination hqN
  dsimp only [A0, A1, A2, B0, B2] at hterm ⊢
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg, ← Summable.tsum_sub s20.neg
      (s10.mul_left _), ← Summable.tsum_sub ((s20.neg).sub (s10.mul_left _)) (s02.mul_left _),
    ← Summable.tsum_add (((s20.neg).sub (s10.mul_left _)).sub (s02.mul_left _))
      (s00.mul_left _), ← tsum_mul_left, tsum_congr hterm, tsum_mul_left]

private lemma norm_ladderCoeffA_le {g : ℝ} (hg : -1 / 4 < g) (ℓ : ℕ) :
    ‖(ladderCoeffA g ℓ : ℂ)‖ ≤ 2 := by
  have ha : 0 < calogeroParamA g := by
    rw [calogeroParamA_def]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hden : 0 < 2 * (ℓ : ℝ) + 1 + 2 * calogeroParamA g := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, ladderCoeffA_def, abs_of_nonneg (by positivity),
    div_le_iff₀ hden]
  nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]

private lemma norm_ladderCoeffB_le {g : ℝ} (hg : -1 / 4 < g) (ℓ : ℕ) :
    ‖(ladderCoeffB g ℓ : ℂ)‖ ≤ 4 := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [ladderCoeffB_def, Complex.ofReal_sub, Complex.ofReal_ofNat]
  exact (norm_sub_le _ _).trans (by linarith [norm_ladderCoeffA_le hg ℓ, h2])

/-- Ladder action of $Q_3$ on the infinite series $\psi = \sum_{\ell=0}^\infty N_\ell \psi_\ell$,
matching both equalities of `Calogero.tex:538`. -/
theorem quantumQ3Polar_tsum_quantumMode {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g)
    (N : ℕ → ℂ) (hN : ∃ C R : ℝ, ∀ ℓ : ℕ, ‖N ℓ‖ ≤ C * R ^ ℓ)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    let pref : ℂ := Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))
    quantumQ3Polar g (fun t θ ↦ ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ t θ : ℂ)) r φ =
        pref * ((∑' ℓ : ℕ, N ℓ * (ladderCoeffA g ℓ : ℂ) * (quantumMode g E (ℓ + 1) r φ : ℂ)) +
          ∑' ℓ : ℕ, N (ℓ + 1) * (ladderCoeffB g (ℓ + 1) : ℂ) * (quantumMode g E ℓ r φ : ℂ)) ∧
      quantumQ3Polar g (fun t θ ↦ ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ t θ : ℂ)) r φ =
        pref * ∑' ℓ : ℕ, ((if ℓ = 0 then 0 else N (ℓ - 1) * (ladderCoeffA g (ℓ - 1) : ℂ)) +
          N (ℓ + 1) * (ladderCoeffB g (ℓ + 1) : ℂ)) * (quantumMode g E ℓ r φ : ℂ) := by
  intro pref
  let k := Real.sqrt (2 * E); let lam := calogeroParamA g + 1 / 2
  have hk : 0 < k := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨U, V, u, hU, hUp, hrU, hU_pos, hV, hVp, hφV, hV_pos, hu, hbd⟩ :=
    quantumModeScaled_local_bounds hg hk N hN hr hsin
  let A0 (ℓ : ℕ) := besselR0 (3 * (lam + ℓ)) k; let A1 (ℓ : ℕ) := besselR1 (3 * (lam + ℓ)) k
  let A2 (ℓ : ℕ) := besselR2 (3 * (lam + ℓ)) k; let A3 (ℓ : ℕ) := besselR3 (3 * (lam + ℓ)) k
  let B0 (ℓ : ℕ) := gegenPhi 0 lam ℓ; let B1 (ℓ : ℕ) := gegenPhi 1 lam ℓ
  let B2 (ℓ : ℕ) := gegenPhi 2 lam ℓ; let B3 (ℓ : ℕ) := gegenPhi 3 lam ℓ
  have hmode : (fun t θ ↦ ∑' ℓ : ℕ, N ℓ * (quantumMode g E ℓ t θ : ℂ)) = tsumTerm N A0 B0 := by
    ext t θ; simp only [tsumTerm]; congr 1; ext ℓ; rw [quantumMode_eq_scaled]
    exact congrArg (N ℓ * ·) (congrArg (fun f ↦ f t θ) (quantumModeScaled_eq_sep g k ℓ))
  have hbd' : ∀ ℓ : ℕ, ∀ t ∈ U, ∀ θ ∈ V,
      ∀ A ∈ ({A0 ℓ t, A1 ℓ t, A2 ℓ t, A3 ℓ t} : Finset ℝ),
      ∀ B ∈ ({B0 ℓ θ, B1 ℓ θ, B2 ℓ θ, B3 ℓ θ} : Finset ℝ),
        ‖N ℓ * ((A * B : ℝ) : ℂ)‖ ≤ u ℓ := fun ℓ t ht θ hθ A hA B hB ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    have hA' : ∃ i ∈ ({0, 1, 2, 3} : Finset ℕ), A = besselRIdx i (3 * (lam + ℓ)) k t := by
      rcases hA with rfl | rfl | rfl | rfl
      exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩, ⟨3, by simp, rfl⟩]
    have hB' : ∃ j ∈ ({0, 1, 2, 3} : Finset ℕ), B = gegenPhi j lam ℓ θ := by
      rcases hB with rfl | rfl | rfl | rfl
      exacts [⟨0, by simp, rfl⟩, ⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩, ⟨3, by simp, rfl⟩]
    obtain ⟨i, hi, rfl⟩ := hA'; obtain ⟨j, hj, rfl⟩ := hB'; exact hbd ℓ t ht θ hθ i hi j hj
  have hq3 := quantumQ3Polar_tsumTerm N hU hUp hV hVp A0 A1 A2 A3 B0 B1 B2 B3
    (fun ℓ t ht ↦ hasDerivAt_besselR0 _ k hk (hU_pos t ht))
    (fun ℓ t ht ↦ hasDerivAt_besselR1 _ k hk (hU_pos t ht))
    (fun ℓ t ht ↦ hasDerivAt_besselR2 _ k hk (hU_pos t ht))
    (fun ℓ θ hθ ↦ hasDerivAt_gegenPhi0 lam ℓ (hV_pos θ hθ).ne')
    (fun ℓ θ hθ ↦ hasDerivAt_gegenPhi1 lam ℓ (hV_pos θ hθ).ne')
    (fun ℓ θ hθ ↦ hasDerivAt_gegenPhi2 lam ℓ (hV_pos θ hθ).ne')
    hu hbd' g hrU hφV
  rw [hmode, hq3]
  have hterm : ∀ ℓ : ℕ, N ℓ * q3ModeExpr g r φ (A0 ℓ r) (A1 ℓ r) (A2 ℓ r) (A3 ℓ r)
      (B0 ℓ φ) (B1 ℓ φ) (B2 ℓ φ) (B3 ℓ φ) =
      pref * (N ℓ * (ladderCoeffA g ℓ : ℂ) * (quantumMode g E (ℓ + 1) r φ : ℂ) +
        (if ℓ = 0 then 0 else N ℓ * (ladderCoeffB g ℓ : ℂ) *
          (quantumMode g E (ℓ - 1) r φ : ℂ))) := fun ℓ ↦ by
    have hm := q3ModeExpr_mode hg.le hk ℓ hr hsin
    dsimp only [lam, k, pref] at hm ⊢
    rw [hm, ← mul_assoc, scale_Q3_prefactor E hE.le]
    simp only [← quantumMode_eq_scaled]; split_ifs <;> ring
  simp_rw [hterm, tsum_mul_left]
  obtain ⟨CN, RN, hNbd⟩ := hN; let R' := max 1 |RN|; have hR' : 1 ≤ R' := le_max_left _ _
  have hRN' (ℓ : ℕ) : ‖N ℓ‖ ≤ |CN| * R' ^ ℓ := ((hNbd ℓ).trans (le_abs_self _)).trans (by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
      (abs_nonneg _))
  let Ma : ℕ → ℂ := fun m ↦ if m = 0 then 0 else N (m - 1) * (ladderCoeffA g (m - 1) : ℂ)
  have hMa_bd : ∃ C R : ℝ, ∀ m : ℕ, ‖Ma m‖ ≤ C * R ^ m := ⟨2 * |CN|, R', fun m ↦ by
    cases m with
    | zero => simp only [Ma, ↓reduceIte, norm_zero, pow_zero, mul_one]; positivity
    | succ m =>
      simp only [Ma, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        norm_mul]
      calc ‖N m‖ * ‖(ladderCoeffA g m : ℂ)‖ ≤ (|CN| * R' ^ m) * 2 :=
            mul_le_mul (hRN' m) (norm_ladderCoeffA_le hg m) (norm_nonneg _) (by positivity)
        _ ≤ 2 * |CN| * R' ^ (m + 1) := by
          rw [mul_comm (|CN| * R' ^ m) 2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR' (Nat.le_succ _)) (by positivity)⟩
  have hsMa := summable_quantumMode hE hg Ma hMa_bd hr hsin
  have hs1 : Summable (fun ℓ : ℕ ↦
      N ℓ * (ladderCoeffA g ℓ : ℂ) * (quantumMode g E (ℓ + 1) r φ : ℂ)) :=
    ((summable_nat_add_iff 1).mpr hsMa).congr fun ℓ ↦ by simp [Ma, mul_assoc]
  let Mb : ℕ → ℂ := fun ℓ ↦ N (ℓ + 1) * (ladderCoeffB g (ℓ + 1) : ℂ)
  have hMb_bd : ∃ C R : ℝ, ∀ ℓ : ℕ, ‖Mb ℓ‖ ≤ C * R ^ ℓ := ⟨4 * |CN| * R', R', fun ℓ ↦ by
    dsimp only [Mb]; rw [norm_mul]
    exact (mul_le_mul (hRN' _) (norm_ladderCoeffB_le hg _) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [pow_succ]; ring)⟩
  have hsMb := summable_quantumMode hE hg Mb hMb_bd hr hsin
  have hs2 : Summable (fun ℓ : ℕ ↦
      if ℓ = 0 then 0 else N ℓ * (ladderCoeffB g ℓ : ℂ) * (quantumMode g E (ℓ - 1) r φ : ℂ)) := by
    rw [← summable_nat_add_iff 1]; exact hsMb.congr fun ℓ ↦ by simp [Mb]
  have hts1 : (∑' ℓ : ℕ, N ℓ * (ladderCoeffA g ℓ : ℂ) * (quantumMode g E (ℓ + 1) r φ : ℂ)) =
      ∑' m : ℕ, Ma m * (quantumMode g E m r φ : ℂ) := by rw [hsMa.tsum_eq_zero_add]; simp [Ma]
  have hts2 : (∑' ℓ : ℕ, if ℓ = 0 then 0 else
      N ℓ * (ladderCoeffB g ℓ : ℂ) * (quantumMode g E (ℓ - 1) r φ : ℂ)) =
      ∑' ℓ : ℕ, Mb ℓ * (quantumMode g E ℓ r φ : ℂ) := by rw [hs2.tsum_eq_zero_add]; simp [Mb]
  rw [hs1.tsum_add hs2]; refine ⟨by rw [hts2], ?_⟩
  rw [hts1, hts2, ← hsMa.tsum_add hsMb]; congr 1
  exact tsum_congr fun ℓ ↦ by dsimp only [Ma, Mb]; ring

/-- Unnormalized infinite-series $Q_3$ ladder identity (`N_\ell = 1`, `Calogero.tex:538`). -/
theorem quantumQ3Polar_tsum_quantumMode_one {g E : ℝ} (hE : 0 < E) (hg : -1 / 4 < g)
    {r φ : ℝ} (hr : 0 < r) (hsin : 0 < Real.sin (3 * φ)) :
    let pref : ℂ := Complex.I * ((E * Real.sqrt E : ℝ) : ℂ) / (3 * (Real.sqrt 3 : ℂ))
    quantumQ3Polar g (fun t θ ↦ ∑' ℓ : ℕ, (quantumMode g E ℓ t θ : ℂ)) r φ =
        pref * ((∑' ℓ : ℕ, (ladderCoeffA g ℓ : ℂ) * (quantumMode g E (ℓ + 1) r φ : ℂ)) +
          ∑' ℓ : ℕ, (ladderCoeffB g (ℓ + 1) : ℂ) * (quantumMode g E ℓ r φ : ℂ)) ∧
      quantumQ3Polar g (fun t θ ↦ ∑' ℓ : ℕ, (quantumMode g E ℓ t θ : ℂ)) r φ =
        pref * ∑' ℓ : ℕ, ((if ℓ = 0 then 0 else (ladderCoeffA g (ℓ - 1) : ℂ)) +
          (ladderCoeffB g (ℓ + 1) : ℂ)) * (quantumMode g E ℓ r φ : ℂ) := by
  simpa using quantumQ3Polar_tsum_quantumMode hE hg (fun _ ↦ 1) ⟨1, 1, fun _ ↦ by simp⟩ hr hsin

end Papers.arxiv_2307_15210
