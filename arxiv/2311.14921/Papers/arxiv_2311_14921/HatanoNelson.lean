module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuncheng Xiong, Haiping Hu, "Graph
   Morphology of Non-Hermitian Bands", arXiv:2311.14921 (v1), https://arxiv.org/abs/2311.14921.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14921.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hatano–Nelson Model: Spectral Ellipse, GBZ, Local Potential, and Linear DOS

Formalization of the Hatano–Nelson model (`H(β) = t_L β + t_R β⁻¹`, `t_L, t_R > 0`) from
Yuncheng Xiong and Haiping Hu, *Graph Morphology of Non-Hermitian Bands* (`arXiv:2311.14921v1`),
main text and Supplemental Material Sec. (II)(A):

- PBC spectral ellipse and foci (`hatanoNelson_pbc_ellipse`, `hatanoNelson_pbc_foci`).
- Exact OBC spectral graph `[-2√(t_L t_R), 2√(t_L t_R)]` (`hatanoNelson_spectralGraph`) and
  circular GBZ of radius `√(t_R / t_L)` (`hatanoNelson_gbz`).
- Exact local potential `Φ(E) = log(max(|E + w|, |E - w|) / 2)` (`hatanoNelson_localPotential`)
  and counterexamples to the missing factors/logarithms in the main text (line 79) and
  SM `\label{eqSM:potential_hn}` (line 223)
  (`hatanoNelson_mainText_potential_counterexample`, `hatanoNelson_eqS9_counterexample`).
- Exact linear DOS `(π √(4 t_L t_R - x²))⁻¹` (`hatanoNelson_linearDOS`) and endpoint divergence
  (`hatanoNelson_linearDOS_tendsto_top`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_14921

open Polynomial Complex Matrix Filter Topology
open scoped Real

/-! ### Private Algebraic and Analytic Helpers -/

private lemma hn_sortedRootNorms_eq_of_perm {P : ℂ[X]} {l : List ℝ}
    (hperm : (l : Multiset ℝ) = P.roots.map (fun z : ℂ => ‖z‖))
    (hsort : l.Pairwise (· ≤ ·)) :
    sortedRootNorms P = l := by
  have hp : (sortedRootNorms P).Perm l := by
    rw [← Multiset.coe_eq_coe, sortedRootNorms_coe, hperm]
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (sortedRootNorms_pairwise P) hsort

private lemma hn_sortedRootNorms_pair {P : ℂ[X]} {z₁ z₂ : ℂ}
    (hroots : P.roots = {z₁, z₂}) (hle : ‖z₁‖ ≤ ‖z₂‖) :
    sortedRootNorms P = [‖z₁‖, ‖z₂‖] := by
  apply hn_sortedRootNorms_eq_of_perm
  · rw [hroots]; rfl
  · simp [hle]

private lemma hn_roots_eq_of_eq_C_mul_prod_two {P : ℂ[X]} {c z₁ z₂ : ℂ} (hc : c ≠ 0)
    (hP : P = C c * (X - C z₁) * (X - C z₂)) :
    P.roots = {z₁, z₂} := by
  have h1 : C c * (X - C z₁) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero z₁)
  have h2 : X - C z₂ ≠ 0 := X_sub_C_ne_zero z₂
  rw [hP, roots_mul (mul_ne_zero h1 h2), roots_mul h1, roots_C, zero_add,
    roots_X_sub_C, roots_X_sub_C]
  rfl

private lemma hn_hasDerivAt_log_norm_comp {g : ℂ → ℂ} {g' z₀ v : ℂ}
    (hg : HasDerivAt g g' z₀) (hg0 : g z₀ ≠ 0) :
    HasDerivAt (fun ε : ℝ => Real.log ‖g (z₀ + (ε : ℂ) * v)‖) ((g' * v / g z₀).re) 0 := by
  have hφ : HasDerivAt (fun ε : ℝ => z₀ + (ε : ℂ) * v) v (0 : ℝ) := by
    have h1 : HasDerivAt (fun ε : ℝ => (ε : ℂ)) (1 : ℂ) (0 : ℝ) :=
      Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const v).const_add z₀
  have hcomp : HasDerivAt (fun ε : ℝ => g (z₀ + (ε : ℂ) * v)) (g' * v) (0 : ℝ) := by
    have hg' : HasFDerivAt g
        ((ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ)
        (z₀ + ((0 : ℝ) : ℂ) * v) := by
      simpa using hg.hasFDerivAt.restrictScalars ℝ
    have h1 := (hg'.comp (0 : ℝ) hφ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, mul_comm] using h1
  set f : ℝ → ℂ := fun ε => g (z₀ + (ε : ℂ) * v)
  have hf0 : f 0 ≠ 0 := by simpa [f] using hg0
  have hre : HasDerivAt (fun ε : ℝ => (f ε).re) (g' * v).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have him : HasDerivAt (fun ε : ℝ => (f ε).im) (g' * v).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hnsq : HasDerivAt (fun ε : ℝ => (f ε).re ^ 2 + (f ε).im ^ 2)
      (2 * (f 0).re * (g' * v).re + 2 * (f 0).im * (g' * v).im) 0 := by
    convert (hre.pow 2).add (him.pow 2) using 1
    ring
  have hpos : 0 < (f 0).re ^ 2 + (f 0).im ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply]
    exact Complex.normSq_pos.mpr hf0
  have hlog := (hnsq.log hpos.ne').const_mul (1 / 2 : ℝ)
  have heq : (fun ε : ℝ => Real.log ‖f ε‖) =
      fun ε : ℝ => (1 / 2 : ℝ) * Real.log ((f ε).re ^ 2 + (f ε).im ^ 2) := by
    ext ε
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, sq, sq]
    ring
  rw [heq]
  convert hlog using 1
  have hf0eq : f 0 = g z₀ := by simp [f]
  rw [hf0eq, Complex.div_re, Complex.normSq_apply]
  have hne : (g z₀).re * (g z₀).re + (g z₀).im * (g z₀).im ≠ 0 := by
    rw [← sq, ← sq, ← hf0eq]; exact hpos.ne'
  field_simp [hne]

private lemma hn_hasOneSidedDeriv_of_eventually_eq {Φ : ℂ → ℝ} {f : ℝ → ℝ} {E v : ℂ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h0 : Φ E = f 0)
    (hEv : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), Φ (E + (ε : ℂ) * v) = f ε) :
    HasOneSidedDeriv Φ E v d := by
  rw [hasOneSidedDeriv_iff]
  have ht : Tendsto (fun ε : ℝ => (f ε - f 0) / ε)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds d) := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hf.tendsto_slope_zero_right
  refine ht.congr' ?_
  filter_upwards [hEv] with ε hε
  rw [hε, h0]

private lemma hn_localInverse_apply {h : ℂ → ℂ} {h' z₀ : ℂ}
    (hh : HasStrictDerivAt h h' z₀) (hh' : h' ≠ 0) :
    hh.localInverse h h' z₀ hh' (h z₀) = z₀ :=
  HasStrictFDerivAt.localInverse_apply_image (hf := hh.hasStrictFDerivAt_equiv hh')

private lemma hn_exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  rcases IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by norm_num) with ⟨w, hw⟩
  exact ⟨w, hw⟩

/-! ### Hamiltonian, Characteristic Polynomial, and PBC Ellipse -/

/-- The `1 × 1` Bloch Hamiltonian `H(β) = t_L β + t_R β⁻¹` of the Hatano–Nelson model. -/
noncomputable def hatanoNelsonHam (tL tR : ℝ) : Matrix (Fin 1) (Fin 1) (LaurentPolynomial ℂ) :=
  Matrix.of fun _ _ =>
    LaurentPolynomial.C (tL : ℂ) * LaurentPolynomial.T 1 +
    LaurentPolynomial.C (tR : ℂ) * LaurentPolynomial.T (-1)

lemma hatanoNelsonHam_def (tL tR : ℝ) :
    hatanoNelsonHam tL tR = Matrix.of fun _ _ =>
      LaurentPolynomial.C (tL : ℂ) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C (tR : ℂ) * LaurentPolynomial.T (-1) := by
  rfl

/-- The shifted characteristic polynomial `P_E(β) = β f(E, β) = t_L β² - E β + t_R`
of the Hatano–Nelson model (`p = q = 1`). -/
noncomputable def hatanoNelsonPoly (tL tR : ℝ) (E : ℂ) : ℂ[X] :=
  C (tL : ℂ) * X ^ 2 - C E * X + C (tR : ℂ)

lemma hatanoNelsonPoly_def (tL tR : ℝ) (E : ℂ) :
    hatanoNelsonPoly tL tR E = C (tL : ℂ) * X ^ 2 - C E * X + C (tR : ℂ) := by
  rfl

/-- `hatanoNelsonPoly tL tR E` is the `β`-shift of `chpLaurent (hatanoNelsonHam tL tR) E`. -/
theorem chpLaurent_hatanoNelsonHam (tL tR : ℝ) (E : ℂ) :
    chpLaurent (hatanoNelsonHam tL tR) E * LaurentPolynomial.T 1 =
      Polynomial.toLaurent (hatanoNelsonPoly tL tR E) := by
  rw [chpLaurent_def, hatanoNelsonHam_def, hatanoNelsonPoly_def, Matrix.det_fin_one]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, map_add, map_sub, map_mul, map_pow, Polynomial.toLaurent_C,
    Polynomial.toLaurent_X]
  have hTm : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  rw [sub_mul, add_mul, mul_assoc, mul_assoc, hTm, mul_one, ← sq]
  ring

/-- The PBC spectrum `E(θ) = t_L e^{iθ} + t_R e^{-iθ}` of the Hatano–Nelson model traces
an ellipse with semi-axes `t_L + t_R` and `|t_L - t_R|`. -/
theorem hatanoNelson_pbc_ellipse {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) (hne : tL ≠ tR)
    (θ : ℝ) :
    let E : ℂ := (tL : ℂ) * Complex.exp (I * θ) + (tR : ℂ) * Complex.exp (-I * θ)
    (E.re / (tL + tR)) ^ 2 + (E.im / (tL - tR)) ^ 2 = 1 := by
  intro E
  have h1 : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (-I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    have : -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hre : E.re = (tL + tR) * Real.cos θ := by
    simp only [E, h1, h2, Complex.add_re, Complex.mul_re, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : E.im = (tL - tR) * Real.sin θ := by
    simp only [E, h1, h2, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hadd : tL + tR ≠ 0 := by linarith
  have hsub : tL - tR ≠ 0 := sub_ne_zero.mpr hne
  rw [hre, him, mul_div_cancel_left₀ _ hadd, mul_div_cancel_left₀ _ hsub]
  exact Real.cos_sq_add_sin_sq θ

/-- The semi-focal distance of the Hatano–Nelson PBC ellipse is `2√(t_L t_R)`, placing the
two foci at `±2√(t_L t_R)`. -/
theorem hatanoNelson_pbc_foci {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) :
    (tL + tR) ^ 2 - (tL - tR) ^ 2 = (2 * Real.sqrt (tL * tR)) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg htL.le htR.le)]
  ring

/-! ### Spectral Graph, GBZ, Local Potential, and Errata Counterexamples -/

private lemma hatanoNelsonPoly_natDegree {tL tR : ℝ} (htL : 0 < tL) (E : ℂ) :
    (hatanoNelsonPoly tL tR E).natDegree = 2 := by
  rw [hatanoNelsonPoly_def]
  have hdeg1 : (C (tL : ℂ) * X ^ 2).natDegree = 2 := by
    rw [natDegree_C_mul (Complex.ofReal_ne_zero.mpr htL.ne'), natDegree_X_pow]
  have hdeg2 : (C E * X).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
  have hdeg3 : (C (tL : ℂ) * X ^ 2 - C E * X).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), hdeg1]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg3]; omega), hdeg3]

private lemma hatanoNelsonPoly_leadingCoeff {tL tR : ℝ} (htL : 0 < tL) (E : ℂ) :
    (hatanoNelsonPoly tL tR E).leadingCoeff = (tL : ℂ) := by
  rw [Polynomial.leadingCoeff, hatanoNelsonPoly_natDegree htL, hatanoNelsonPoly_def]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

private lemma hatanoNelsonPoly_factor {tL tR : ℝ} (htL : 0 < tL) {E w : ℂ}
    (hw : w ^ 2 = E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) :
    hatanoNelsonPoly tL tR E =
      C (tL : ℂ) * (X - C ((E + w) / (2 * (tL : ℂ)))) *
        (X - C ((E - w) / (2 * (tL : ℂ)))) := by
  have htLc : (tL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htL.ne'
  rw [hatanoNelsonPoly_def]
  have hsum : (E + w) / (2 * (tL : ℂ)) + (E - w) / (2 * (tL : ℂ)) = E / (tL : ℂ) := by
    field_simp; ring
  have hprod : (E + w) / (2 * (tL : ℂ)) * ((E - w) / (2 * (tL : ℂ))) = (tR : ℂ) / (tL : ℂ) := by
    field_simp; linear_combination -hw
  have hexp : C (tL : ℂ) * (X - C ((E + w) / (2 * (tL : ℂ)))) *
      (X - C ((E - w) / (2 * (tL : ℂ)))) =
      C (tL : ℂ) * X ^ 2 -
        C ((tL : ℂ) * ((E + w) / (2 * (tL : ℂ)) + (E - w) / (2 * (tL : ℂ)))) * X +
        C ((tL : ℂ) * ((E + w) / (2 * (tL : ℂ)) * ((E - w) / (2 * (tL : ℂ))))) := by
    simp only [map_mul, map_add]; ring
  rw [hexp, hsum, hprod, mul_div_cancel₀ _ htLc, mul_div_cancel₀ _ htLc]

private lemma hatanoNelsonPoly_roots {tL tR : ℝ} (htL : 0 < tL) {E w : ℂ}
    (hw : w ^ 2 = E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) :
    (hatanoNelsonPoly tL tR E).roots =
      {(E + w) / (2 * (tL : ℂ)), (E - w) / (2 * (tL : ℂ))} :=
  hn_roots_eq_of_eq_C_mul_prod_two (Complex.ofReal_ne_zero.mpr htL.ne')
    (hatanoNelsonPoly_factor htL hw)

private lemma mul_sqrt_div_eq {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) :
    tL * Real.sqrt (tR / tL) = Real.sqrt (tL * tR) := by
  have hL : Real.sqrt tL ≠ 0 := (Real.sqrt_pos.mpr htL).ne'
  rw [Real.sqrt_div htR.le, Real.sqrt_mul htL.le]
  calc tL * (Real.sqrt tR / Real.sqrt tL)
      = Real.sqrt tL * Real.sqrt tL * (Real.sqrt tR / Real.sqrt tL) := by
          rw [Real.mul_self_sqrt htL.le]
    _ = Real.sqrt tL * Real.sqrt tR := by field_simp [hL]

/-- Exact OBC spectral graph of the Hatano–Nelson model: the real segment
`[-2√(t_L t_R), 2√(t_L t_R)]` joining the two foci of the PBC ellipse. -/
theorem hatanoNelson_spectralGraph {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) :
    spectralGraph 1 (hatanoNelsonPoly tL tR) =
      {E : ℂ | E.im = 0 ∧ |E.re| ≤ 2 * Real.sqrt (tL * tR)} := by
  ext E
  simp only [mem_spectralGraph_iff, inSpectralGraph_iff, hatanoNelsonPoly_natDegree htL,
    Set.mem_ofPred_eq]
  have htLc : (tL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htL.ne'
  constructor
  · rintro ⟨_, _, heq⟩
    rcases hn_exists_sq_eq (E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) with ⟨w, hw⟩
    set β₁ := (E + w) / (2 * (tL : ℂ))
    set β₂ := (E - w) / (2 * (tL : ℂ))
    have hroots : (hatanoNelsonPoly tL tR E).roots = {β₁, β₂} :=
      hatanoNelsonPoly_roots htL hw
    have hnorm_eq : ‖β₁‖ = ‖β₂‖ := by
      rcases le_total ‖β₁‖ ‖β₂‖ with hle | hle
      · have hs := hn_sortedRootNorms_pair hroots hle
        simpa [nthRootNorm_def, hs] using heq
      · have hs := hn_sortedRootNorms_pair (by rw [hroots, Multiset.pair_comm]) hle
        simpa [nthRootNorm_def, hs] using heq.symm
    have hprod : β₁ * β₂ = ((tR / tL : ℝ) : ℂ) := by
      push_cast; simp only [β₁, β₂]; field_simp; linear_combination -hw
    have hsum : β₁ + β₂ = E / (tL : ℂ) := by
      simp only [β₁, β₂]; field_simp; ring
    have hsq : ‖β₁‖ ^ 2 = tR / tL := by
      have h1 : ‖β₁ * β₂‖ = tR / tL := by
        rw [hprod, Complex.norm_real, Real.norm_of_nonneg (div_nonneg htR.le htL.le)]
      rw [norm_mul, ← hnorm_eq, ← sq] at h1
      exact h1
    have hβ₁0 : β₁ ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      linarith [div_pos htR htL]
    have hconj : β₂ = starRingEnd ℂ β₁ := by
      apply mul_left_cancel₀ hβ₁0
      rw [hprod, mul_comm β₁ (starRingEnd ℂ β₁), Complex.conj_mul']
      exact_mod_cast hsq.symm
    have hE : E = ((2 * tL * β₁.re : ℝ) : ℂ) := by
      have h1 : E = (tL : ℂ) * (β₁ + β₂) := by rw [hsum, mul_div_cancel₀ _ htLc]
      rw [h1, hconj, Complex.add_conj]
      push_cast; ring
    refine ⟨by rw [hE]; simp, ?_⟩
    rw [hE, Complex.ofReal_re, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos htL]
    have hn : ‖β₁‖ = Real.sqrt (tR / tL) := by
      rw [← Real.sqrt_sq (norm_nonneg β₁), hsq]
    calc 2 * tL * |β₁.re| ≤ 2 * tL * Real.sqrt (tR / tL) := by
            rw [← hn]
            exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm β₁) (by positivity)
      _ = 2 * Real.sqrt (tL * tR) := by rw [mul_assoc, mul_sqrt_div_eq htL htR]
  · rintro ⟨him, habs⟩
    refine ⟨le_rfl, by norm_num, ?_⟩
    have hE : E = (E.re : ℂ) := Complex.ext rfl (by simp [him])
    have hD : 0 ≤ 4 * tL * tR - E.re ^ 2 := by
      have hsq : E.re ^ 2 ≤ (2 * Real.sqrt (tL * tR)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg htL.le htR.le)] at hsq
      linarith
    set w : ℂ := I * (Real.sqrt (4 * tL * tR - E.re ^ 2) : ℂ)
    have hw : w ^ 2 = E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by
      rw [hE]; simp only [w]
      have hsq : ((Real.sqrt (4 * tL * tR - E.re ^ 2) : ℝ) : ℂ) ^ 2 =
          ((4 * tL * tR - E.re ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt hD
      calc (I * (Real.sqrt (4 * tL * tR - E.re ^ 2) : ℂ)) ^ 2
          = I ^ 2 * (Real.sqrt (4 * tL * tR - E.re ^ 2) : ℂ) ^ 2 := by ring
        _ = -1 * ((4 * tL * tR - E.re ^ 2 : ℝ) : ℂ) := by rw [I_sq, hsq]
        _ = (E.re : ℂ) ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by push_cast; ring
    have hroots := hatanoNelsonPoly_roots htL hw
    have hnorm : ‖(E + w) / (2 * (tL : ℂ))‖ = ‖(E - w) / (2 * (tL : ℂ))‖ := by
      have hc : starRingEnd ℂ ((E + w) / (2 * (tL : ℂ))) = (E - w) / (2 * (tL : ℂ)) := by
        rw [hE]; simp [w, map_ofNat]; ring
      rw [← hc, Complex.norm_conj]
    have hs := hn_sortedRootNorms_pair hroots hnorm.le
    rw [nthRootNorm_def, nthRootNorm_def, hs]
    simpa using hnorm

/-- Exact generalized Brillouin zone (GBZ) of the Hatano–Nelson model: the circle
`|β| = √(t_R / t_L)`. -/
theorem hatanoNelson_gbz {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) :
    gbz 1 (hatanoNelsonPoly tL tR) = {β : ℂ | ‖β‖ = Real.sqrt (tR / tL)} := by
  ext β
  simp only [mem_gbz_iff, Set.mem_ofPred_eq]
  have htLc : (tL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htL.ne'
  constructor
  · rintro ⟨E, hE, hroot, _⟩
    have heq : nthRootNorm (hatanoNelsonPoly tL tR E) 0 =
        nthRootNorm (hatanoNelsonPoly tL tR E) 1 :=
      ((inSpectralGraph_iff 1 _).mp ((mem_spectralGraph_iff 1 _ E).mp hE)).2.2
    rcases hn_exists_sq_eq (E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) with ⟨w, hw⟩
    have hroots := hatanoNelsonPoly_roots htL hw
    have hmem : β ∈ (hatanoNelsonPoly tL tR E).roots := by
      rw [Polynomial.mem_roots]
      · exact hroot
      · intro h0
        have := hatanoNelsonPoly_natDegree (tR := tR) htL E
        rw [h0, natDegree_zero] at this; omega
    have hprod : ((E + w) / (2 * (tL : ℂ))) * ((E - w) / (2 * (tL : ℂ))) =
        ((tR / tL : ℝ) : ℂ) := by
      push_cast; field_simp; linear_combination -hw
    have hne : ‖(E + w) / (2 * (tL : ℂ))‖ = ‖(E - w) / (2 * (tL : ℂ))‖ := by
      rcases le_total ‖(E + w) / (2 * (tL : ℂ))‖ ‖(E - w) / (2 * (tL : ℂ))‖ with hle | hle
      · have hs := hn_sortedRootNorms_pair hroots hle
        simpa [nthRootNorm_def, hs] using heq
      · have hs := hn_sortedRootNorms_pair (by rw [hroots, Multiset.pair_comm]) hle
        simpa [nthRootNorm_def, hs] using heq.symm
    have hsq : ‖(E + w) / (2 * (tL : ℂ))‖ ^ 2 = tR / tL := by
      have h1 : ‖((E + w) / (2 * (tL : ℂ))) * ((E - w) / (2 * (tL : ℂ)))‖ = tR / tL := by
        rw [hprod, Complex.norm_real, Real.norm_of_nonneg (div_nonneg htR.le htL.le)]
      rw [norm_mul, ← hne, ← sq] at h1; exact h1
    rw [hroots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    have hβsq : ‖β‖ ^ 2 = tR / tL := by
      rcases hmem with rfl | rfl
      · exact hsq
      · rw [← hne]; exact hsq
    rw [← Real.sqrt_sq (norm_nonneg β), hβsq]
  · intro hβ
    have hβsq : ‖β‖ ^ 2 = tR / tL := by rw [hβ, Real.sq_sqrt (div_nonneg htR.le htL.le)]
    set E : ℂ := ((2 * tL * β.re : ℝ) : ℂ)
    have hEG : E ∈ spectralGraph 1 (hatanoNelsonPoly tL tR) := by
      rw [hatanoNelson_spectralGraph htL htR]
      refine ⟨by simp [E], ?_⟩
      simp only [E, Complex.ofReal_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos htL]
      calc 2 * tL * |β.re| ≤ 2 * tL * ‖β‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm β) (by positivity)
        _ = 2 * Real.sqrt (tL * tR) := by rw [hβ, mul_assoc, mul_sqrt_div_eq htL htR]
    have hconj : β * starRingEnd ℂ β = ((tR / tL : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul']; exact_mod_cast hβsq
    have hadd : β + starRingEnd ℂ β = (2 * β.re : ℂ) := by
      rw [Complex.add_conj]; push_cast; ring
    refine ⟨E, hEG, ?_, ?_⟩
    · rw [Polynomial.IsRoot, hatanoNelsonPoly_def]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      have h1 : (tL : ℂ) * β ^ 2 - E * β + (tR : ℂ) =
          (tL : ℂ) * β * (β - (2 * β.re : ℂ)) + (tL : ℂ) * ((tR / tL : ℝ) : ℂ) := by
        simp only [E]; push_cast; field_simp [htLc]
      rw [h1, ← hconj, ← hadd]; ring
    · have hEconj : (hatanoNelsonPoly tL tR E).roots = {β, starRingEnd ℂ β} := by
        apply hn_roots_eq_of_eq_C_mul_prod_two htLc
        rw [hatanoNelsonPoly_def]
        have hexp : C (tL : ℂ) * (X - C β) * (X - C (starRingEnd ℂ β)) =
            C (tL : ℂ) * X ^ 2 - C ((tL : ℂ) * (β + starRingEnd ℂ β)) * X +
              C ((tL : ℂ) * (β * starRingEnd ℂ β)) := by
          simp only [map_mul, map_add]; ring
        rw [hexp, hadd, hconj]
        have h1 : (tL : ℂ) * (2 * (β.re : ℂ)) = E := by simp [E]; ring
        have h2 : (tL : ℂ) * ((tR / tL : ℝ) : ℂ) = (tR : ℂ) := by push_cast; field_simp [htLc]
        rw [h1, h2]
      have hs := hn_sortedRootNorms_pair hEconj (by simp)
      simp [nthRootNorm_def, hs]

/-- Exact local spectral potential of the Hatano–Nelson model:
`Φ(E) = log(max(‖E + w‖, ‖E - w‖) / 2)` for any `w` with `w² = E² - 4 t_L t_R`. -/
theorem hatanoNelson_localPotential {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR)
    (E w : ℂ) (hw : w ^ 2 = E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) :
    localPotential 1 (hatanoNelsonPoly tL tR E) = Real.log (max ‖E + w‖ ‖E - w‖ / 2) := by
  rw [localPotential_def, hatanoNelsonPoly_leadingCoeff htL]
  have hroots := hatanoNelsonPoly_roots htL hw
  have hmax : (((sortedRootNorms (hatanoNelsonPoly tL tR E)).drop 1).map Real.log).sum =
      Real.log (max ‖(E + w) / (2 * (tL : ℂ))‖ ‖(E - w) / (2 * (tL : ℂ))‖) := by
    rcases le_total ‖(E + w) / (2 * (tL : ℂ))‖ ‖(E - w) / (2 * (tL : ℂ))‖ with hle | hle
    · rw [hn_sortedRootNorms_pair hroots hle, max_eq_right hle]; simp
    · rw [hn_sortedRootNorms_pair (by rw [hroots, Multiset.pair_comm]) hle, max_eq_left hle]; simp
  rw [hmax]
  have hnorm_tL : ‖(tL : ℂ)‖ = tL := by rw [Complex.norm_real, Real.norm_of_nonneg htL.le]
  have hnorm_2tL : ‖(2 * (tL : ℂ))‖ = 2 * tL := by
    rw [norm_mul, Complex.norm_ofNat, hnorm_tL]
  have hdiv : max ‖(E + w) / (2 * (tL : ℂ))‖ ‖(E - w) / (2 * (tL : ℂ))‖ =
      max ‖E + w‖ ‖E - w‖ / (2 * tL) := by
    rw [norm_div, norm_div, hnorm_2tL]
    rcases le_total ‖E + w‖ ‖E - w‖ with hle | hle
    · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (by positivity))]
    · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle (by positivity))]
  have hprod_ne : (E + w) * (E - w) ≠ 0 := by
    have h1 : (E + w) * (E - w) = 4 * (tL : ℂ) * (tR : ℂ) := by linear_combination -hw
    rw [h1]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr htL.ne'))
      (Complex.ofReal_ne_zero.mpr htR.ne')
  have hpos : 0 < max ‖E + w‖ ‖E - w‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (left_ne_zero_of_mul hprod_ne)) (le_max_left _ _)
  rw [hnorm_tL, hdiv, ← Real.log_mul htL.ne' (div_pos hpos (by positivity)).ne']
  congr 1
  field_simp [htL.ne']

/-- Counterexample refuting the displayed potential formula
`(1/2) log max(|E + w|, |E - w|)` (which omits the factor `1/2` inside the logarithm and inserts
an extraneous prefactor `1/2`): at `t_L = t_R = 1, E = 0, w = 2i`, the true local potential is
`0` whereas `(1/2) log 2 ≠ 0`. -/
theorem hatanoNelson_mainText_potential_counterexample :
    (2 * I) ^ 2 = (0 : ℂ) ^ 2 - 4 * (1 : ℂ) * (1 : ℂ) ∧
    localPotential 1 (hatanoNelsonPoly 1 1 0) ≠
      (1 / 2 : ℝ) * Real.log (max ‖(0 : ℂ) + 2 * I‖ ‖(0 : ℂ) - 2 * I‖) := by
  have hw : (2 * I) ^ 2 = (0 : ℂ) ^ 2 - 4 * (1 : ℂ) * (1 : ℂ) := by
    rw [mul_pow, I_sq]; norm_num
  refine ⟨hw, ?_⟩
  rw [hatanoNelson_localPotential zero_lt_one zero_lt_one 0 (2 * I) hw]
  have hnorm : max ‖(0 : ℂ) + 2 * I‖ ‖(0 : ℂ) - 2 * I‖ = 2 := by simp [Complex.norm_I]
  rw [hnorm]
  norm_num

/-- Counterexample refuting the missing-logarithm potential expression
`|t_L| max(|(E + w)/(2 t_L)|, |(E - w)/(2 t_L)|)`: at `t_L = t_R = 1, E = 0, w = 2i`, the true
local potential is `0` whereas the unlogged expression equals `1 ≠ 0`. -/
theorem hatanoNelson_eqS9_counterexample :
    (2 * I) ^ 2 = (0 : ℂ) ^ 2 - 4 * (1 : ℂ) * (1 : ℂ) ∧
    localPotential 1 (hatanoNelsonPoly 1 1 0) ≠
      |(1 : ℝ)| * max ‖((0 : ℂ) + 2 * I) / (2 * (1 : ℂ))‖
        ‖((0 : ℂ) - 2 * I) / (2 * (1 : ℂ))‖ := by
  have hw : (2 * I) ^ 2 = (0 : ℂ) ^ 2 - 4 * (1 : ℂ) * (1 : ℂ) := by
    rw [mul_pow, I_sq]; norm_num
  refine ⟨hw, ?_⟩
  rw [hatanoNelson_localPotential zero_lt_one zero_lt_one 0 (2 * I) hw]
  have h1 : max ‖(0 : ℂ) + 2 * I‖ ‖(0 : ℂ) - 2 * I‖ = 2 := by simp [Complex.norm_I]
  have h2 : max ‖((0 : ℂ) + 2 * I) / (2 * (1 : ℂ))‖
      ‖((0 : ℂ) - 2 * I) / (2 * (1 : ℂ))‖ = 1 := by simp [Complex.norm_I]
  rw [h1, h2]
  norm_num

/-! ### Linear Density of States and Endpoint Divergence -/

private lemma hatanoNelson_conj_potential {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) (E : ℂ) :
    localPotential 1 (hatanoNelsonPoly tL tR (starRingEnd ℂ E)) =
      localPotential 1 (hatanoNelsonPoly tL tR E) := by
  rcases hn_exists_sq_eq (E ^ 2 - 4 * (tL : ℂ) * (tR : ℂ)) with ⟨w, hw⟩
  have hwc : (starRingEnd ℂ w) ^ 2 =
      (starRingEnd ℂ E) ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by
    have := congrArg (starRingEnd ℂ) hw
    simpa [map_pow, map_sub, map_mul, map_ofNat] using this
  rw [hatanoNelson_localPotential htL htR E w hw,
    hatanoNelson_localPotential htL htR (starRingEnd ℂ E) (starRingEnd ℂ w) hwc]
  have h1 : ‖starRingEnd ℂ E + starRingEnd ℂ w‖ = ‖E + w‖ := by
    rw [← map_add, Complex.norm_conj]
  have h2 : ‖starRingEnd ℂ E - starRingEnd ℂ w‖ = ‖E - w‖ := by
    rw [← map_sub, Complex.norm_conj]
  rw [h1, h2]

/-- Exact linear density of states of the Hatano–Nelson model on the open spectral arc
`(-2√(t_L t_R), 2√(t_L t_R))`: `dρ/dE = 1 / (π √(4 t_L t_R - x²))`. -/
theorem hatanoNelson_linearDOS {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR)
    (x : ℝ) (hx : |x| < 2 * Real.sqrt (tL * tR)) :
    HasLinearDOS (fun E => localPotential 1 (hatanoNelsonPoly tL tR E)) (x : ℂ) I (-I)
      (1 / (Real.pi * Real.sqrt (4 * tL * tR - x ^ 2))) := by
  have hD : 0 < 4 * tL * tR - x ^ 2 := by
    have hsq : x ^ 2 < (2 * Real.sqrt (tL * tR)) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hx (abs_nonneg x) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (mul_nonneg htL.le htR.le)] at hsq
    linarith
  set s : ℝ := Real.sqrt (4 * tL * tR - x ^ 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr hD
  have htLc : (tL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htL.ne'
  set h : ℂ → ℂ := fun β => (tL : ℂ) * β + (tR : ℂ) * β⁻¹
  set β₁ : ℂ := ((x : ℂ) + I * (s : ℂ)) / (2 * (tL : ℂ))
  set β₂ : ℂ := ((x : ℂ) - I * (s : ℂ)) / (2 * (tL : ℂ))
  have hsq_s : ((s : ℝ) : ℂ) ^ 2 = ((4 * tL * tR - x ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hD.le
  have hIs2 : (I * (s : ℂ)) ^ 2 = (x : ℂ) ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by
    rw [mul_pow, I_sq, hsq_s]; push_cast; ring
  have hβ₁_ne : β₁ ≠ 0 := by
    intro h0
    have h1 : (x : ℂ) + I * (s : ℂ) = 0 := by
      have := congrArg (· * (2 * (tL : ℂ))) h0
      simpa [β₁, htLc] using this
    have him := congrArg Complex.im h1
    simp at him; linarith
  have hβ₂_ne : β₂ ≠ 0 := by
    intro h0
    have h1 : (x : ℂ) - I * (s : ℂ) = 0 := by
      have := congrArg (· * (2 * (tL : ℂ))) h0
      simpa [β₂, htLc] using this
    have him := congrArg Complex.im h1
    simp at him; linarith
  have hβ₁_eq : (tL : ℂ) * β₁ ^ 2 - (x : ℂ) * β₁ + (tR : ℂ) = 0 := by
    have h2 : (2 * (tL : ℂ) * β₁ - (x : ℂ)) ^ 2 = (x : ℂ) ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by
      have h1 : 2 * (tL : ℂ) * β₁ - (x : ℂ) = I * (s : ℂ) := by
        simp only [β₁]; field_simp [htLc]; ring
      rw [h1, hIs2]
    have h3 : 4 * (tL : ℂ) * ((tL : ℂ) * β₁ ^ 2 - (x : ℂ) * β₁ + (tR : ℂ)) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) htLc)
  have hβ₂_eq : (tL : ℂ) * β₂ ^ 2 - (x : ℂ) * β₂ + (tR : ℂ) = 0 := by
    have h2 : (2 * (tL : ℂ) * β₂ - (x : ℂ)) ^ 2 = (x : ℂ) ^ 2 - 4 * (tL : ℂ) * (tR : ℂ) := by
      have h1 : 2 * (tL : ℂ) * β₂ - (x : ℂ) = -I * (s : ℂ) := by
        simp only [β₂]; field_simp [htLc]; ring
      rw [h1]; linear_combination hIs2
    have h3 : 4 * (tL : ℂ) * ((tL : ℂ) * β₂ ^ 2 - (x : ℂ) * β₂ + (tR : ℂ)) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) htLc)
  have hh₁ : h β₁ = (x : ℂ) := by
    simp only [h]; field_simp [hβ₁_ne]; linear_combination hβ₁_eq
  have hh₂ : h β₂ = (x : ℂ) := by
    simp only [h]; field_simp [hβ₂_ne]; linear_combination hβ₂_eq
  have hd_h : ∀ β ≠ 0, HasStrictDerivAt h ((tL : ℂ) - (tR : ℂ) / β ^ 2) β := by
    intro β hβ
    have h1 : HasStrictDerivAt (fun z : ℂ => (tL : ℂ) * z) (tL : ℂ) β := by
      simpa using (hasStrictDerivAt_id β).const_mul (tL : ℂ)
    have h2 : HasStrictDerivAt (fun z : ℂ => (tR : ℂ) * z⁻¹) (-(tR : ℂ) / β ^ 2) β := by
      convert (hasStrictDerivAt_inv hβ).const_mul (tR : ℂ) using 1; ring
    convert h1.add h2 using 1; ring
  have hd1_val : (tL : ℂ) - (tR : ℂ) / β₁ ^ 2 = I * (s : ℂ) / β₁ := by
    have h2b : 2 * (tL : ℂ) * β₁ - (x : ℂ) = I * (s : ℂ) := by
      simp only [β₁]; field_simp [htLc]; ring
    field_simp [hβ₁_ne]
    linear_combination -hβ₁_eq + β₁ * h2b
  have hd2_val : (tL : ℂ) - (tR : ℂ) / β₂ ^ 2 = -I * (s : ℂ) / β₂ := by
    have h2b : 2 * (tL : ℂ) * β₂ - (x : ℂ) = -I * (s : ℂ) := by
      simp only [β₂]; field_simp [htLc]; ring
    field_simp [hβ₂_ne]
    linear_combination -hβ₂_eq + β₂ * h2b
  have hsd1 : HasStrictDerivAt h (I * (s : ℂ) / β₁) β₁ := by
    rw [← hd1_val]; exact hd_h β₁ hβ₁_ne
  have hsd2 : HasStrictDerivAt h (-I * (s : ℂ) / β₂) β₂ := by
    rw [← hd2_val]; exact hd_h β₂ hβ₂_ne
  have hd1_ne : I * (s : ℂ) / β₁ ≠ 0 :=
    div_ne_zero (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hspos.ne')) hβ₁_ne
  have hd2_ne : -I * (s : ℂ) / β₂ ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hspos.ne')) hβ₂_ne
  set g₁ : ℂ → ℂ := hsd1.localInverse h _ β₁ hd1_ne
  set g₂ : ℂ → ℂ := hsd2.localInverse h _ β₂ hd2_ne
  have hg₁0 : g₁ (x : ℂ) = β₁ := by rw [← hh₁]; exact hn_localInverse_apply hsd1 hd1_ne
  have hg₂0 : g₂ (x : ℂ) = β₂ := by rw [← hh₂]; exact hn_localInverse_apply hsd2 hd2_ne
  have hdg₁ : HasDerivAt g₁ (β₁ / (I * (s : ℂ))) (x : ℂ) := by
    have h1 := (hsd1.to_localInverse hd1_ne).hasDerivAt
    rw [hh₁] at h1
    convert h1 using 1; field_simp [hβ₁_ne, hspos.ne']
  have hdg₂ : HasDerivAt g₂ (β₂ / (-I * (s : ℂ))) (x : ℂ) := by
    have h1 := (hsd2.to_localInverse hd2_ne).hasDerivAt
    rw [hh₂] at h1
    convert h1 using 1; field_simp [hβ₂_ne, hspos.ne']
  have hlog1 : HasDerivAt (fun ε : ℝ => Real.log ‖g₁ ((x : ℂ) + (ε : ℂ) * I)‖) (1 / s) 0 := by
    have := hn_hasDerivAt_log_norm_comp hdg₁ (by rw [hg₁0]; exact hβ₁_ne) (v := I)
    convert this using 1
    rw [hg₁0]
    have hsimp : β₁ / (I * (s : ℂ)) * I / β₁ = ((1 / s : ℝ) : ℂ) := by
      push_cast; field_simp [hβ₁_ne, I_ne_zero, Complex.ofReal_ne_zero.mpr hspos.ne']
    rw [hsimp, Complex.ofReal_re]
  have hlog2 : HasDerivAt (fun ε : ℝ => Real.log ‖g₂ ((x : ℂ) + (ε : ℂ) * I)‖) (-(1 / s)) 0 := by
    have := hn_hasDerivAt_log_norm_comp hdg₂ (by rw [hg₂0]; exact hβ₂_ne) (v := I)
    convert this using 1
    rw [hg₂0]
    have hsimp : β₂ / (-I * (s : ℂ)) * I / β₂ = ((-(1 / s) : ℝ) : ℂ) := by
      push_cast; field_simp [hβ₂_ne, I_ne_zero, Complex.ofReal_ne_zero.mpr hspos.ne']
    rw [hsimp, Complex.ofReal_re]
  have hnorm_eq : ‖β₁‖ = ‖β₂‖ := by
    have hc : starRingEnd ℂ β₁ = β₂ := by simp [β₁, β₂, map_ofNat]; ring
    rw [← hc, Complex.norm_conj]
  have hβ₁_ne_β₂ : β₁ ≠ β₂ := by
    intro h0
    have h1 : (x : ℂ) + I * (s : ℂ) = (x : ℂ) - I * (s : ℂ) := by
      have := congrArg (· * (2 * (tL : ℂ))) h0
      simpa [β₁, β₂, htLc] using this
    have him := congrArg Complex.im h1
    simp at him; linarith
  have hEv_root : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
      localPotential 1 (hatanoNelsonPoly tL tR ((x : ℂ) + (ε : ℂ) * I)) =
        Real.log tL + Real.log ‖g₁ ((x : ℂ) + (ε : ℂ) * I)‖ := by
    set φ : ℝ → ℂ := fun ε => (x : ℂ) + (ε : ℂ) * I
    have hφ0 : φ 0 = (x : ℂ) := by simp [φ]
    have hcont : ContinuousAt φ 0 := by fun_prop
    have hcg₁ : ContinuousAt g₁ (φ 0) := by rw [hφ0]; exact hdg₁.continuousAt
    have hcg₂ : ContinuousAt g₂ (φ 0) := by rw [hφ0]; exact hdg₂.continuousAt
    have hc1 : ContinuousAt (fun ε : ℝ => g₁ (φ ε)) 0 := hcg₁.comp hcont
    have hc2 : ContinuousAt (fun ε : ℝ => g₂ (φ ε)) 0 := hcg₂.comp hcont
    have hinv1 : ∀ᶠ ε : ℝ in nhds 0, h (g₁ (φ ε)) = φ ε :=
      hcont.eventually (by rw [hφ0, ← hh₁]; exact hsd1.eventually_right_inverse hd1_ne)
    have hinv2 : ∀ᶠ ε : ℝ in nhds 0, h (g₂ (φ ε)) = φ ε :=
      hcont.eventually (by rw [hφ0, ← hh₂]; exact hsd2.eventually_right_inverse hd2_ne)
    have hne1 : ∀ᶠ ε : ℝ in nhds 0, g₁ (φ ε) ≠ 0 :=
      hc1.eventually_ne (by simpa [hφ0, hg₁0] using hβ₁_ne)
    have hne2 : ∀ᶠ ε : ℝ in nhds 0, g₂ (φ ε) ≠ 0 :=
      hc2.eventually_ne (by simpa [hφ0, hg₂0] using hβ₂_ne)
    have hdist : ∀ᶠ ε : ℝ in nhds 0, g₁ (φ ε) ≠ g₂ (φ ε) :=
      ((hc1.sub hc2).eventually (isOpen_ne.mem_nhds (by
        simpa [hφ0, hg₁0, hg₂0, sub_ne_zero] using hβ₁_ne_β₂))).mono fun _ h =>
          sub_ne_zero.mp h
    have hdiff : HasDerivAt
        (fun ε : ℝ => Real.log ‖g₁ (φ ε)‖ - Real.log ‖g₂ (φ ε)‖) (2 / s) 0 := by
      convert hlog1.sub hlog2 using 1; ring
    have hgt : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
        0 < Real.log ‖g₁ (φ ε)‖ - Real.log ‖g₂ (φ ε)‖ := by
      have hs := hdiff.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (by positivity))
      filter_upwards [hs, self_mem_nhdsWithin] with ε hε hε0
      have hv0 : Real.log ‖g₁ (φ 0)‖ - Real.log ‖g₂ (φ 0)‖ = 0 := by
        simp [hφ0, hg₁0, hg₂0, hnorm_eq]
      simp only [zero_add, hv0, sub_zero, smul_eq_mul] at hε
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hε0)).mp hε
    filter_upwards [nhdsWithin_le_nhds hinv1, nhdsWithin_le_nhds hinv2,
      nhdsWithin_le_nhds hne1, nhdsWithin_le_nhds hne2, nhdsWithin_le_nhds hdist, hgt] with
      ε hi1 hi2 hn1 hn2 hd hlt
    have hr1 : (hatanoNelsonPoly tL tR (φ ε)).IsRoot (g₁ (φ ε)) := by
      rw [Polynomial.IsRoot, hatanoNelsonPoly_def]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      have := congrArg (· * g₁ (φ ε)) hi1
      simp only [h] at this; field_simp [hn1] at this; linear_combination this
    have hr2 : (hatanoNelsonPoly tL tR (φ ε)).IsRoot (g₂ (φ ε)) := by
      rw [Polynomial.IsRoot, hatanoNelsonPoly_def]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
      have := congrArg (· * g₂ (φ ε)) hi2
      simp only [h] at this; field_simp [hn2] at this; linear_combination this
    have hP0 : hatanoNelsonPoly tL tR (φ ε) ≠ 0 := by
      intro h0'; have := hatanoNelsonPoly_natDegree (tR := tR) htL (φ ε)
      rw [h0', natDegree_zero] at this; omega
    have hroots : (hatanoNelsonPoly tL tR (φ ε)).roots = {g₂ (φ ε), g₁ (φ ε)} := by
      have hsub : ({g₂ (φ ε), g₁ (φ ε)} : Multiset ℂ) ≤ (hatanoNelsonPoly tL tR (φ ε)).roots := by
        rw [Multiset.le_iff_subset (by simp [hd.symm])]
        intro r hr
        rw [Polynomial.mem_roots hP0]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      have hcard : ({g₂ (φ ε), g₁ (φ ε)} : Multiset ℂ).card =
          (hatanoNelsonPoly tL tR (φ ε)).roots.card := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hatanoNelsonPoly_natDegree htL]; simp
      exact (Multiset.eq_of_le_of_card_le hsub hcard.ge).symm
    have hle : ‖g₂ (φ ε)‖ ≤ ‖g₁ (φ ε)‖ :=
      le_of_lt ((Real.log_lt_log_iff (norm_pos_iff.mpr hn2) (norm_pos_iff.mpr hn1)).mp
        (by linarith))
    rw [localPotential_def, hatanoNelsonPoly_leadingCoeff htL, hn_sortedRootNorms_pair hroots hle]
    simp [φ, Complex.norm_real, Real.norm_of_nonneg htL.le]
  have hPhi0 : localPotential 1 (hatanoNelsonPoly tL tR (x : ℂ)) =
      Real.log tL + Real.log ‖g₁ ((x : ℂ) + ((0 : ℝ) : ℂ) * I)‖ := by
    have hroots : (hatanoNelsonPoly tL tR (x : ℂ)).roots = {β₁, β₂} :=
      hatanoNelsonPoly_roots htL hIs2
    rw [localPotential_def, hatanoNelsonPoly_leadingCoeff htL,
      hn_sortedRootNorms_pair hroots hnorm_eq.le]
    simp only [Complex.norm_real, Real.norm_of_nonneg htL.le, List.drop_succ_cons, List.drop_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Complex.ofReal_zero,
      zero_mul, add_zero, hg₁0, hnorm_eq]
  have hdPlus : HasOneSidedDeriv (fun E => localPotential 1 (hatanoNelsonPoly tL tR E))
      (x : ℂ) I (1 / s) :=
    hn_hasOneSidedDeriv_of_eventually_eq (hlog1.const_add (Real.log tL)) hPhi0 hEv_root
  have hdMinus : HasOneSidedDeriv (fun E => localPotential 1 (hatanoNelsonPoly tL tR E))
      (x : ℂ) (-I) (1 / s) := by
    rw [hasOneSidedDeriv_iff] at hdPlus ⊢
    refine hdPlus.congr fun ε => ?_
    have hc : starRingEnd ℂ ((x : ℂ) + (ε : ℂ) * (-I)) = (x : ℂ) + (ε : ℂ) * I := by
      simp [map_add, map_mul]
    rw [← hatanoNelson_conj_potential htL htR ((x : ℂ) + (ε : ℂ) * (-I)), hc]
  rw [hasLinearDOS_iff]
  refine ⟨1 / s, 1 / s, hdPlus, hdMinus, ?_⟩
  field_simp [Real.pi_ne_zero, hspos.ne']
  ring

/-- The Hatano–Nelson linear DOS diverges to `+∞` as `x → (2√(t_L t_R))⁻`. -/
theorem hatanoNelson_linearDOS_tendsto_top {tL tR : ℝ} (htL : 0 < tL) (htR : 0 < tR) :
    Tendsto (fun x : ℝ => 1 / (Real.pi * Real.sqrt (4 * tL * tR - x ^ 2)))
      (nhdsWithin (2 * Real.sqrt (tL * tR)) (Set.Iio (2 * Real.sqrt (tL * tR)))) atTop := by
  set b : ℝ := 2 * Real.sqrt (tL * tR)
  have hbpos : 0 < b := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos htL htR))
  have hbsq : b ^ 2 = 4 * tL * tR := by
    simp only [b, mul_pow, Real.sq_sqrt (mul_nonneg htL.le htR.le)]; ring
  have h1 : Tendsto (fun x : ℝ => Real.pi * Real.sqrt (4 * tL * tR - x ^ 2))
      (nhdsWithin b (Set.Iio b)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => Real.pi * Real.sqrt (4 * tL * tR - x ^ 2)) b := by
        fun_prop
      simpa [hbsq] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos : ∀ᶠ x : ℝ in nhdsWithin b (Set.Iio b), 0 < x :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hbpos)
      filter_upwards [hpos, self_mem_nhdsWithin] with x hx0 hxb
      have hsq : x ^ 2 < 4 * tL * tR := by
        rw [← hbsq]; exact pow_lt_pow_left₀ hxb hx0.le two_ne_zero
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by linarith))
  have h2 := h1.inv_tendsto_nhdsGT_zero
  exact h2.congr fun x => (one_div _).symm

end Papers.arxiv_2311_14921

end
