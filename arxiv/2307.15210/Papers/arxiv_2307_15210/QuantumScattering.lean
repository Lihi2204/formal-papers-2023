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
public import Papers.arxiv_2307_15210.Defs
public import Papers.arxiv_2307_15210.QuantumOperators

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantum Mechanical Scattering Eigenmodes and Ladder Action in $A_2$-Calogero

Second half of Section 6 of `arXiv:2307.15210v1` (`Calogero.tex:531–545`): Bessel–Gegenbauer
eigenfunctions of $Q_2$ and the exact ladder action of $Q_3$ on individual eigenmodes and finite
superpositions (incorporating repaired coupling conventions at `Calogero.tex:534, 536, 542`).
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

end Papers.arxiv_2307_15210
