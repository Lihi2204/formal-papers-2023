module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.Harmonic.ComplexHarmonic
public import PaperLib.NumberTheory.SelbergClass.HurwitzChebyshev
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2301_06317.Defs
public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Preliminary Lemmas for Gamma, Digamma, Polygamma, and Harmonic Numbers

Formalizes Section 2 (`Lem-A`, `LemB`, and `\eqref{e:1}`–`\eqref{e:2}`) of Batir and Choi,
*Four types of variant Euler harmonic sums* (`arXiv:2301.06317v1`), together with the holomorphic
properties and derivatives of $1 / \Gamma(z)$ at nonpositive integers needed for later sections.

## Main declarations

* `Papers.arxiv_2301_06317.gamma_reflection`: Lemma `Lem-A` (i) (`\eqref{Lem-A-eq1}`).
* `Papers.arxiv_2301_06317.meromorphic_gamma`,
  `Papers.arxiv_2301_06317.meromorphicOrderAt_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_add_nat_mul_gamma`,
  `Papers.arxiv_2301_06317.residue_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.meromorphic_digamma`,
  `Papers.arxiv_2301_06317.meromorphicOrderAt_digamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_add_nat_mul_digamma`,
  `Papers.arxiv_2301_06317.residue_digamma_neg_nat`: Lemma `Lem-A` (ii) (meromorphicity,
  simple-pole orders at $z = -k$, `\eqref{Gamma-Res}`, and `\eqref{psi-Res}`).
* `Papers.arxiv_2301_06317.hasSum_digamma_laurent`,
  `Papers.arxiv_2301_06317.hasSum_polygamma_laurent`: Lemma `Lem-A` (iii)–(iv) Laurent
  expansions `\eqref{LE-psi}` and `\eqref{LE-polygamm}` on `0 < ‖z + k‖ < 1`.
* `Papers.arxiv_2301_06317.digamma_add_nat_eq`,
  `Papers.arxiv_2301_06317.polygamma_add_nat_eq`: Lemma `Lem-A` (v) shift formulas
  (`\eqref{psi-ext}`, `\eqref{polygam-ext}`).
* `Papers.arxiv_2301_06317.tendsto_digamma_div_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_deriv_digamma_div_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_digamma_cube_div_gamma_neg_nat`,
  `Papers.arxiv_2301_06317.tendsto_iteratedDeriv_two_digamma_div_gamma_neg_nat`: Lemma `LemB`
  (`\eqref{LemB-eq1}`–`\eqref{LemB-eq3}`).
* `Papers.arxiv_2301_06317.genHarmonicC_eq_extHarmonic`,
  `Papers.arxiv_2301_06317.extHarmonic_one_eq_harmonicNumber`,
  `Papers.arxiv_2301_06317.extHarmonic_two_eq_harmonicNumberTwo`: `\eqref{e:1}`, `\eqref{e:2}`,
  and `\eqref{G-HN}` bridges to `Complex.harmonicNumber` and `Complex.harmonicNumberTwo`.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 1, `\eqref{e:1}`–`\eqref{e:2}`, `\eqref{G-HN}`:
    `genHarmonicC_eq_extHarmonic`, `extHarmonic_one_eq_harmonicNumber`,
    `extHarmonic_two_eq_harmonicNumberTwo`.
  - Section 2, `\ref{Lem-A}` (i)–(v): `gamma_reflection`, `meromorphic_gamma`,
    `meromorphicOrderAt_gamma_neg_nat`, `residue_gamma_neg_nat`, `meromorphic_digamma`,
    `meromorphicOrderAt_digamma_neg_nat`, `residue_digamma_neg_nat`, `hasSum_digamma_laurent`,
    `hasSum_polygamma_laurent`, `digamma_add_nat_eq`, `polygamma_add_nat_eq`.
  - Section 2, `\ref{LemB}`: `tendsto_digamma_div_gamma_neg_nat`,
    `tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat`,
    `tendsto_deriv_digamma_div_gamma_neg_nat`,
    `tendsto_digamma_cube_div_gamma_neg_nat`,
    `tendsto_iteratedDeriv_two_digamma_div_gamma_neg_nat`.

## Formalization notes

None for these preliminary lemmas.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Topology
open scoped Nat

/-! ### Harmonic numbers and polygamma bridges (`\eqref{e:1}`, `\eqref{e:2}`) -/

/-- Bridges `genHarmonicC n (m : ℂ)` to `Harmonic.genHarmonic n (m : ℝ)`. -/
theorem genHarmonicC_natCast (n m : ℕ) :
    genHarmonicC n (m : ℂ) = (Harmonic.genHarmonic n (m : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, genHarmonicC_ofReal]

/-- Finite sum representation of `genHarmonicC n (m : ℂ)` with natural exponent `m`. -/
theorem genHarmonicC_natCast_eq_sum (n m : ℕ) :
    genHarmonicC n (m : ℂ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℂ) / (k : ℂ) ^ m := by
  rw [genHarmonicC_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.cpow_natCast]

/-- Bridges `genHarmonicC n m` (`m ≥ 1`) to `extHarmonic (n : ℂ) m` (`\eqref{e:1}`,
`\eqref{e:2}`). -/
theorem genHarmonicC_eq_extHarmonic (n m : ℕ) (hm : 1 ≤ m) :
    genHarmonicC n m = extHarmonic (n : ℂ) m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  cases r with
  | zero =>
    rw [zero_add, Nat.cast_one, genHarmonicC_one_right, extHarmonic_one,
      Complex.digamma_nat_add_one]
    ring
  | succ r =>
    have h1 : 1 ≤ r + 1 := Nat.succ_pos r
    have hpg : Complex.polygamma (r + 1) ((n : ℂ) + 1) =
        (-1 : ℂ) ^ (r + 2) * ((r + 1).factorial : ℂ) *
          SelbergClass.hurwitzZetaNat (r + 2) ((n : ℂ) + 1) :=
      SelbergClass.polygamma_eq_hurwitzZetaNat h1 fun k h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    have hsplit : SelbergClass.hurwitzZetaNat (r + 2) (1 : ℂ) =
        (∑ j ∈ Finset.range n, (1 : ℂ) / ((j : ℂ) + 1) ^ (r + 2)) +
          SelbergClass.hurwitzZetaNat (r + 2) ((n : ℂ) + 1) := by
      simpa [add_comm] using
        SelbergClass.hurwitzZetaNat_add_nat (k := r + 2) (by omega) (1 : ℂ) n
    have hrz : riemannZeta (((r + 2 : ℕ) : ℂ)) = SelbergClass.hurwitzZetaNat (r + 2) 1 := by
      have hre : 1 < (((r + 2 : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re, Nat.cast_add, Nat.cast_ofNat]
        linarith [Nat.cast_nonneg (α := ℝ) r]
      refine (zeta_eq_tsum_one_div_nat_add_one_cpow hre).trans ?_
      rw [SelbergClass.hurwitzZetaNat_def]
      refine tsum_congr fun j ↦ ?_
      have hcast : ((j : ℂ) + 1) ^ (((r + 2 : ℕ) : ℂ)) = ((j : ℂ) + 1) ^ (r + 2) := by
        rw [cpow_natCast]
      rw [hcast, one_div]
    have hsum : (∑ j ∈ Finset.range n, (1 : ℂ) / ((j : ℂ) + 1) ^ (r + 2)) =
        genHarmonicC n ((r + 2 : ℕ) : ℂ) := by
      rw [genHarmonicC_natCast_eq_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        (fun j₁ _ j₂ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
          rw [Finset.mem_Icc] at hk; omega⟩)
        (fun j _ ↦ by push_cast; ring)
    have hfac : ((r + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (r + 1).factorial_ne_zero
    have hsign : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 2) = -1 := by
      rw [← pow_add, show r + 1 + (r + 2) = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [show r + 1 + 1 = r + 2 by omega, extHarmonic_add_two, hpg, hrz, hsplit, hsum]
    have hmul : (-1 : ℂ) ^ (r + 1) / ((r + 1).factorial : ℂ) *
        ((-1 : ℂ) ^ (r + 2) * ((r + 1).factorial : ℂ) *
          SelbergClass.hurwitzZetaNat (r + 2) ((n : ℂ) + 1)) =
        ((-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 2)) *
          (((r + 1).factorial : ℂ) / ((r + 1).factorial : ℂ)) *
          SelbergClass.hurwitzZetaNat (r + 2) ((n : ℂ) + 1) := by ring
    rw [hmul, hsign, div_self hfac]
    ring

/-- Bridges `extHarmonic eta 1` (`\eqref{G-HN}`) to `Complex.harmonicNumber eta`. -/
theorem extHarmonic_one_eq_harmonicNumber (eta : ℂ) :
    extHarmonic eta 1 = Complex.harmonicNumber eta := by
  rw [extHarmonic_one, Complex.harmonicNumber_def, add_comm]

/-- Bridges `extHarmonic eta 2` (`\eqref{G-HN}`) to `Complex.harmonicNumberTwo eta`. -/
theorem extHarmonic_two_eq_harmonicNumberTwo (eta : ℂ) :
    extHarmonic eta 2 = Complex.harmonicNumberTwo eta := by
  have h := extHarmonic_add_two eta 0
  simp only [zero_add, Nat.cast_ofNat, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    neg_one_mul] at h
  rw [h, riemannZeta_two, Complex.harmonicNumberTwo_def, sub_eq_add_neg]

/-- Harmonic identity `\eqref{e:1}`: `(harmonic n : ℂ) = γ + ψ(n + 1)`. -/
theorem harmonic_eq_eulerMascheroni_add_digamma (n : ℕ) :
    (harmonic n : ℂ) = (Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((n : ℂ) + 1) := by
  have h := genHarmonicC_eq_extHarmonic n 1 le_rfl
  rwa [Nat.cast_one, genHarmonicC_one_right, extHarmonic_one] at h

/-- Generalized harmonic identity `\eqref{e:2}` for `m ≥ 1`:
`H_n^{(m+1)} = ζ(m + 1) + ((-1)^m / m!) * ψ^{(m)}(n + 1)`. -/
theorem genHarmonicC_succ_eq_zeta_add_polygamma {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    genHarmonicC n (m + 1) =
      riemannZeta ((m + 1 : ℕ) : ℂ) +
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * Complex.polygamma m ((n : ℂ) + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := genHarmonicC_eq_extHarmonic n (r + 2) (by omega)
  rw [show r + 1 + 1 = r + 2 by omega, extHarmonic_add_two] at h
  rw [show ((r + 1 : ℕ) : ℂ) + 1 = ((r + 2 : ℕ) : ℂ) by push_cast; ring,
    show r + 1 + 1 = r + 2 by omega]
  exact h

/-! ### Holomorphic properties of `1 / Γ(z)` and Lemma `Lem-A` -/

/-- Reciprocal Gamma function $z \mapsto (\Gamma(z))^{-1}$, which is entire on $\mathbb{C}$. -/
def invGamma (z : ℂ) : ℂ :=
  (Complex.Gamma z)⁻¹

/-- Definitional expansion of `invGamma`. -/
theorem invGamma_def (z : ℂ) : invGamma z = (Complex.Gamma z)⁻¹ :=
  (rfl)

/-- `invGamma` is complex analytic everywhere on $\mathbb{C}$. -/
@[fun_prop]
theorem analyticAt_invGamma (z : ℂ) : AnalyticAt ℂ invGamma z :=
  Complex.differentiable_one_div_Gamma.analyticAt z

/-- `invGamma` is smooth of order $\omega$ everywhere on $\mathbb{C}$. -/
@[fun_prop]
theorem contDiffAt_invGamma {n : WithTop ℕ∞} (z : ℂ) : ContDiffAt ℂ n invGamma z :=
  (analyticAt_invGamma z).contDiffAt.of_le le_top

/-- Product decomposition of `invGamma` around `-(k : ℂ)`:
`invGamma z = (z + k) * (∏ j ∈ Finset.range k, (z + j)) * invGamma (z + k + 1)`. -/
private theorem invGamma_eq_mul_prod_invGamma_add_nat (k : ℕ) (z : ℂ) :
    invGamma z = (z + (k : ℂ)) * (∏ j ∈ Finset.range k, (z + (j : ℂ))) *
      invGamma (z + (k : ℂ) + 1) := by
  have heq : ∀ n : ℕ, invGamma z = (∏ j ∈ Finset.range n, (z + (j : ℂ))) *
      invGamma (z + (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [invGamma_def]
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_assoc, Nat.cast_succ, ← add_assoc]
      have hstep : invGamma (z + (n : ℂ)) = (z + (n : ℂ)) * invGamma (z + (n : ℂ) + 1) := by
        simpa [invGamma_def, one_div] using
          Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + (n : ℂ))
      rw [← hstep]
      exact ih
  have hk1 := heq (k + 1)
  rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc] at hk1
  rw [hk1]
  ring

/-- Regular factor around `-(k : ℂ)` for `invGamma`:
`invGammaFactor k z := (∏ j ∈ Finset.range k, (z + j)) * invGamma (z + k + 1)`. -/
private def invGammaFactor (k : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.range k, (z + (j : ℂ))) * invGamma (z + (k : ℂ) + 1)

private theorem analyticAt_invGammaFactor (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (invGammaFactor k) z := by
  unfold invGammaFactor
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range k, (w + (j : ℂ))) z :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ invGamma (w + (k : ℂ) + 1)) z :=
    (analyticAt_invGamma _).comp ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  exact h1.mul h2

private theorem invGamma_eq_add_nat_mul_factor (k : ℕ) (z : ℂ) :
    invGamma z = (z + (k : ℂ)) * invGammaFactor k z := by
  rw [invGamma_eq_mul_prod_invGamma_add_nat k z, invGammaFactor]
  ring

private theorem invGammaFactor_eval_neg_nat (k : ℕ) :
    invGammaFactor k (-(k : ℂ)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  have hdiff : HasDerivAt invGamma ((-1 : ℂ) ^ k * (k.factorial : ℂ)) (-(k : ℂ)) :=
    Complex.hasDerivAt_inv_Gamma_neg_nat k
  have hprod : HasDerivAt (fun z : ℂ ↦ (z + (k : ℂ)) * invGammaFactor k z)
      (invGammaFactor k (-(k : ℂ))) (-(k : ℂ)) := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z + (k : ℂ)) 1 (-(k : ℂ)) :=
      (hasDerivAt_id' _).add_const (k : ℂ)
    have h2 : HasDerivAt (invGammaFactor k) (deriv (invGammaFactor k) (-(k : ℂ))) (-(k : ℂ)) :=
      (analyticAt_invGammaFactor k _).differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun z : ℂ ↦ (z + (k : ℂ)) * invGammaFactor k z)
        (1 * invGammaFactor k (-(k : ℂ)) + (-(k : ℂ) + (k : ℂ)) *
          deriv (invGammaFactor k) (-(k : ℂ))) (-(k : ℂ)) :=
      h1.mul h2
    simpa [neg_add_cancel, zero_mul, one_mul, add_zero] using hmul
  have heq : invGamma = fun z : ℂ ↦ (z + (k : ℂ)) * invGammaFactor k z :=
    funext (invGamma_eq_add_nat_mul_factor k)
  rw [heq] at hdiff
  exact (hdiff.unique hprod).symm

/-- Lemma `Lem-A` (i) (`\eqref{Lem-A-eq1}`): Euler's reflection formula
$\Gamma(z)\Gamma(1 - z) = \frac{\pi}{\sin(\pi z)}$ for all $z \in \mathbb{C}$ (generalizing the
paper's domain $\mathbb{C} \setminus \mathbb{Z}$ under Mathlib's totalized division). -/
theorem gamma_reflection (z : ℂ) :
    Complex.Gamma z * Complex.Gamma (1 - z) = (Real.pi : ℂ) / Complex.sin (Real.pi * z) :=
  Complex.Gamma_mul_Gamma_one_sub z

/-- Lemma `Lem-A` (ii): $\Gamma(z)$ is meromorphic on the whole complex plane $\mathbb{C}$. -/
theorem meromorphic_gamma : Meromorphic Complex.Gamma := by
  have h : Complex.Gamma = invGamma⁻¹ := funext fun z ↦ (inv_inv (Complex.Gamma z)).symm
  rw [h]
  exact Meromorphic.inv fun z ↦ (analyticAt_invGamma z).meromorphicAt

/-- Lemma `Lem-A` (ii): $\Gamma(z)$ has a simple pole at each $z = -k$
($k \in \mathbb{Z}_{\ge 0}$). -/
theorem meromorphicOrderAt_gamma_neg_nat (k : ℕ) :
    meromorphicOrderAt Complex.Gamma (-(k : ℂ)) = -1 :=
  Complex.meromorphicOrderAt_Gamma_neg_nat k

/-- Punctured limit for `\eqref{Gamma-Res}`: `(z + k) * Γ(z) → (-1)^k / k!` as `z → -k`. -/
theorem tendsto_add_nat_mul_gamma (k : ℕ) :
    Tendsto (fun z : ℂ ↦ (z + (k : ℂ)) * Complex.Gamma z)
      (𝓝[≠] (-(k : ℂ))) (𝓝 ((-1 : ℂ) ^ k / (k.factorial : ℂ))) := by
  have hne : invGammaFactor k (-(k : ℂ)) ≠ 0 := by
    rw [invGammaFactor_eval_neg_nat]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have ht : Tendsto (fun z : ℂ ↦ (invGammaFactor k z)⁻¹)
      (𝓝[≠] (-(k : ℂ))) (𝓝 ((invGammaFactor k (-(k : ℂ)))⁻¹)) :=
    ((analyticAt_invGammaFactor k _).continuousAt.tendsto.inv₀ hne).mono_left nhdsWithin_le_nhds
  have heq : (invGammaFactor k (-(k : ℂ)))⁻¹ = (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
    rw [invGammaFactor_eval_neg_nat, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num,
      div_eq_mul_inv]
  rw [heq] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦
    (Set.mem_compl_singleton_iff.mp hz) (by linear_combination h0)
  have hev := invGamma_eq_add_nat_mul_factor k z
  rw [invGamma_def] at hev
  by_cases hG : Complex.Gamma z = 0
  · rw [hG, inv_zero] at hev
    obtain h0 | h0 := mul_eq_zero.mp hev.symm
    · exact absurd h0 hzk
    · rw [h0, inv_zero, hG, mul_zero]
  · have hmul : (z + (k : ℂ)) * Complex.Gamma z = (invGammaFactor k z)⁻¹ := by
      have hev' : (Complex.Gamma z)⁻¹ = (z + (k : ℂ)) * invGammaFactor k z := hev
      refine eq_inv_of_mul_eq_one_left ?_
      calc ((z + (k : ℂ)) * Complex.Gamma z) * invGammaFactor k z
          = Complex.Gamma z * ((z + (k : ℂ)) * invGammaFactor k z) := by ring
        _ = Complex.Gamma z * (Complex.Gamma z)⁻¹ := by rw [← hev']
        _ = 1 := mul_inv_cancel₀ hG
    rw [hmul]

/-- Residue of `Complex.Gamma` at `-(k : ℂ)` (`\eqref{Gamma-Res}`). -/
theorem residue_gamma_neg_nat (k : ℕ) :
    TauCeti.Contour.residue Complex.Gamma (-(k : ℂ)) = (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
  have hne : (invGammaFactor k (-(k : ℂ)))⁻¹ ≠ 0 := by
    have : invGammaFactor k (-(k : ℂ)) ≠ 0 := by
      rw [invGammaFactor_eval_neg_nat]
      exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    exact inv_ne_zero this
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ (invGammaFactor k z)⁻¹) (-(k : ℂ)) := by
    refine (analyticAt_invGammaFactor k _).inv ?_
    rw [invGammaFactor_eval_neg_nat]
    exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hfg : Complex.Gamma =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦ (z - (-(k : ℂ))) ^ (-1 : ℤ) • (invGammaFactor k z)⁻¹ := by
    have hball : ∀ᶠ z in 𝓝[≠] (-(k : ℂ)), invGammaFactor k z ≠ 0 :=
      ((analyticAt_invGammaFactor k _).continuousAt.eventually_ne
        (by
          rw [invGammaFactor_eval_neg_nat]
          exact mul_ne_zero (pow_ne_zero k (by norm_num))
            (Nat.cast_ne_zero.mpr k.factorial_ne_zero))).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hball] with z hz hf0
    have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦
      (Set.mem_compl_singleton_iff.mp hz) (by linear_combination h0)
    have hev := invGamma_eq_add_nat_mul_factor k z
    rw [invGamma_def] at hev
    have hG : Complex.Gamma z ≠ 0 := by
      intro h0
      rw [h0, inv_zero] at hev
      obtain h1 | h1 := mul_eq_zero.mp hev.symm
      · exact hzk h1
      · exact hf0 h1
    simp only [zpow_neg_one, smul_eq_mul, sub_neg_eq_add]
    calc Complex.Gamma z = ((Complex.Gamma z)⁻¹)⁻¹ := (inv_inv _).symm
      _ = ((z + (k : ℂ)) * invGammaFactor k z)⁻¹ := by rw [hev]
      _ = (z + (k : ℂ))⁻¹ * (invGammaFactor k z)⁻¹ := mul_inv_rev _ _ |>.trans (mul_comm _ _)
  have hres := TauCeti.Contour.residue_eq_of_order_lt_zero (n := -1) (by omega) hg hne hfg
  have hval : (invGammaFactor k (-(k : ℂ)))⁻¹ = (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
    rw [invGammaFactor_eval_neg_nat, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num,
      div_eq_mul_inv]
  simpa [hval] using hres

/-- Regular part of `digamma` near `-(k : ℂ)`:
`digammaReg k z := digamma (z + k + 1) - ∑ j ∈ Finset.range k, (z + j)⁻¹`.
Satisfies `digamma z = -(z + k)⁻¹ + digammaReg k z` away from `-(k : ℂ)` inside `ball (-k) 1`. -/
private def digammaReg (k : ℕ) (z : ℂ) : ℂ :=
  Complex.digamma (z + (k : ℂ) + 1) - ∑ j ∈ Finset.range k, (z + (j : ℂ))⁻¹

private theorem mem_ball_neg_nat_nonpole {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (-(k : ℂ)) 1)
    (m : ℕ) : z + (k : ℂ) + 1 + (m : ℂ) ≠ 0 := by
  have hnorm : ‖z + (k : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz
  have hre : -1 < (z + (k : ℂ)).re := by
    have := abs_re_le_norm (z + (k : ℂ))
    linarith [neg_le_abs (z + (k : ℂ)).re]
  intro h0
  have h0re := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at h0re
  rw [Complex.add_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem mem_ball_neg_nat_shift_ne_zero {k j : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (-(k : ℂ)) 1) (hj : j < k) : z + (j : ℂ) ≠ 0 := by
  have hnorm : ‖z + (k : ℂ)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz
  intro h0
  have hkj : (z + (k : ℂ)) = ((k - j : ℕ) : ℂ) := by
    rw [Nat.cast_sub hj.le]; linear_combination h0
  rw [hkj, Complex.norm_natCast] at hnorm
  have h1 : (1 : ℝ) ≤ (k - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  linarith

private theorem digamma_eq_neg_inv_add_digammaReg {k : ℕ} {z : ℂ}
    (hz : z ∈ Metric.ball (-(k : ℂ)) 1) (hzk : z ≠ -(k : ℂ)) :
    Complex.digamma z = -(z + (k : ℂ))⁻¹ + digammaReg k z := by
  have hnz : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m hm
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · exact mem_ball_neg_nat_shift_ne_zero hz hmk (by linear_combination hm)
    · exact hzk hm
    · have hnorm : ‖z + (k : ℂ)‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz
      have : z + (k : ℂ) = -((m - k : ℕ) : ℂ) := by
        rw [Nat.cast_sub hkm.le]; linear_combination hm
      rw [this, norm_neg, Complex.norm_natCast] at hnorm
      have h1 : (1 : ℝ) ≤ (m - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hkm
      linarith
  have hshift := Complex.digamma_apply_add_nat hnz (k + 1)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Finset.sum_range_succ] at hshift
  unfold digammaReg
  linear_combination -hshift

/-- Analyticity of `digammaReg k` on `Metric.ball (-(k : ℂ)) 1`. -/
private theorem analyticOnNhd_digammaReg (k : ℕ) :
    AnalyticOnNhd ℂ (digammaReg k) (Metric.ball (-(k : ℂ)) 1) := by
  intro z hz
  unfold digammaReg
  refine AnalyticAt.sub ?_ ?_
  · have ha : AnalyticAt ℂ Complex.digamma (z + (k : ℂ) + 1) := by
      simpa [funext Complex.polygamma_zero] using
        Complex.analyticAt_polygamma 0 (fun m ↦ mem_ball_neg_nat_nonpole hz m)
    have hinner : AnalyticAt ℂ (fun w : ℂ ↦ w + (k : ℂ) + 1) z :=
      ((analyticAt_id.add analyticAt_const).add analyticAt_const)
    exact AnalyticAt.comp_of_eq ha hinner rfl
  · refine Finset.analyticAt_fun_sum _ fun j hj ↦ ?_
    exact (analyticAt_id.add analyticAt_const).inv
      (mem_ball_neg_nat_shift_ne_zero hz (Finset.mem_range.mp hj))

/-- Power series expansion of `digamma (1 + w)` on `‖w‖ < 1`:
`digamma (1 + w) = digamma 1 + ∑' m : ℕ, (-1)^m * ζ(m + 2) * w^(m + 1)`. -/
private theorem hasSum_digamma_one_add {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 2) * riemannZeta ((n + 2 : ℕ) : ℂ) * w ^ (n + 1))
      (Complex.digamma (1 + w) - Complex.digamma 1) := by
  have hw' : ‖-w‖ < (1 : ℂ).re := by simpa using hw
  have hds := SelbergClass.digamma_sub_digamma_eq_tsum (z := (1 : ℂ)) (w := -w)
    (by norm_num) hw'
  have hs := (SelbergClass.summable_pow_mul_hurwitzZetaNat (z := (1 : ℂ)) (w := -w)
    (by norm_num) hw').hasSum
  have hsub : (1 : ℂ) - (-w) = 1 + w := by ring
  rw [hsub] at hds
  have hds' : -(Complex.digamma (1 + w) - Complex.digamma 1) =
      ∑' k : ℕ, (-w) ^ (k + 1) * SelbergClass.hurwitzZetaNat (k + 2) 1 := by
    rw [hds]; ring
  rw [← hds'] at hs
  have hneg := hs.neg
  rw [neg_neg] at hneg
  refine hneg.congr_fun fun n ↦ ?_
  have hrz : riemannZeta (((n + 2 : ℕ) : ℂ)) = SelbergClass.hurwitzZetaNat (n + 2) 1 := by
    have hre : 1 < (((n + 2 : ℕ) : ℂ)).re := by
      rw [Complex.natCast_re, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (zeta_eq_tsum_one_div_nat_add_one_cpow hre).trans ?_
    rw [SelbergClass.hurwitzZetaNat_def]
    exact tsum_congr fun j ↦ by rw [cpow_natCast, one_div]
  rw [hrz]
  have hp : (-w) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * w ^ (n + 1) := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [hp]
  have hpow : -((-1 : ℂ) ^ (n + 1)) = (-1 : ℂ) ^ (n + 2) := by
    rw [pow_succ]; ring
  rw [← hpow]
  ring

/-- Geometric power series of `-(w - m)⁻¹` for `m ≥ 1` and `‖w‖ < 1`:
`-(w - m)⁻¹ = ∑' n : ℕ, (1 / m^(n + 1)) * w^n`. -/
private theorem hasSum_neg_sub_nat_inv {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((1 : ℂ) / (m : ℂ) ^ (n + 1)) * w ^ n) (-(w - (m : ℂ))⁻¹) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : ‖w / (m : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one (by positivity)]
    linarith
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left ((1 : ℂ) / (m : ℂ))
  have hwm : (m : ℂ) - w ≠ 0 := by
    intro h0
    have heq : w = (m : ℂ) := by linear_combination -h0
    rw [heq, Complex.norm_natCast] at hw
    linarith
  have hwm' : -((m : ℂ) - w) = w - (m : ℂ) := by ring
  have hval : (1 : ℂ) / (m : ℂ) * (1 - w / (m : ℂ))⁻¹ = -(w - (m : ℂ))⁻¹ := by
    have h1 : (1 - w / (m : ℂ)) = ((m : ℂ) - w) / (m : ℂ) := by field_simp [hm0]
    rw [h1, inv_div, ← hwm', inv_neg, neg_neg]
    field_simp [hm0, hwm]
  rw [hval] at hg
  refine hg.congr_fun fun n ↦ ?_
  rw [div_pow, pow_succ']
  field_simp [hm0]

/-- Power-series coefficient sequence for `digammaReg k (-(k : ℂ) + w)`:
`c_0 = digamma (k + 1)` and `c_{n + 1} = psiLaurentCoeff k (n + 2)`. -/
private def digammaRegCoeff (k n : ℕ) : ℂ :=
  if n = 0 then Complex.digamma ((k : ℂ) + 1) else psiLaurentCoeff k (n + 1)

private theorem hasSum_digammaReg {k : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (-(k : ℂ)) 1) :
    HasSum (fun n : ℕ ↦ digammaRegCoeff k n * (z + (k : ℂ)) ^ n) (digammaReg k z) := by
  set w := z + (k : ℂ)
  have hw : ‖w‖ < 1 := by
    simpa [w, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz
  have h1 := hasSum_digamma_one_add hw
  have h1_ext : HasSum (fun n : ℕ ↦
      (if n = 0 then Complex.digamma 1
        else (-1 : ℂ) ^ (n + 1) * riemannZeta ((n + 1 : ℕ) : ℂ)) * w ^ n)
      (Complex.digamma (1 + w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, add_assoc]
    have h1' : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 2) * riemannZeta ((n + 2 : ℕ) : ℂ) * w ^ (n + 1))
        (Complex.digamma (1 + w) - Complex.digamma 1) := h1
    refine h1'.congr_fun fun n ↦ ?_
    rw [show n + (1 + 1) = n + 2 by omega, show n + 1 = 1 + n by omega]
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      HasSum (fun n : ℕ ↦ ((1 : ℂ) / ((k - j : ℕ) : ℂ) ^ (n + 1)) * w ^ n)
        (-(z + (j : ℂ))⁻¹) := by
    have hjk : j < k := Finset.mem_range.mp hj
    have hinv := hasSum_neg_sub_nat_inv (Nat.sub_pos_of_lt hjk) hw
    have hval_eq : -(w - ((k - j : ℕ) : ℂ))⁻¹ = -(z + (j : ℂ))⁻¹ := by
      congr 2; simp only [w]; rw [Nat.cast_sub hjk.le]; ring
    rwa [hval_eq] at hinv
  have hsum_fin := hasSum_sum hterm
  have htot := h1_ext.add hsum_fin
  have hval : Complex.digamma (1 + w) + ∑ j ∈ Finset.range k, (-(z + (j : ℂ))⁻¹) =
      digammaReg k z := by
    unfold digammaReg
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    congr 2; simp only [w]; ring
  rw [hval] at htot
  refine htot.congr_fun fun n ↦ ?_
  rw [← Finset.sum_mul, ← add_mul]
  congr 1
  rcases n with _ | n
  · simp only [↓reduceIte, digammaRegCoeff, one_div]
    have hk_ne : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdig := Complex.digamma_apply_add_nat hk_ne k
    rw [add_comm (1 : ℂ) (k : ℂ)] at hdig
    rw [hdig]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ k - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨k - 1 - i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega), by
        rw [Finset.mem_range] at hi; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have h1 : k - (k - 1 - j) = j + 1 := by omega
        rw [h1, pow_one, Nat.cast_add, Nat.cast_one, add_comm (j : ℂ) 1])
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, digammaRegCoeff,
      psiLaurentCoeff_def, add_assoc]
    rw [show n + (1 + 1) = n + 2 by omega, ← genHarmonicC_ofReal, Complex.ofReal_natCast,
      genHarmonicC_def]
    congr 1
    refine Finset.sum_bij (fun i _ ↦ k - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨k - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, by
        rw [Finset.mem_range] at hj; omega⟩, by rw [Finset.mem_range] at hj; omega⟩)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [Complex.cpow_natCast, Nat.sub_sub_self hi.2])

/-- Lemma `Lem-A` (ii): $\psi(z)$ is meromorphic on the whole complex plane $\mathbb{C}$. -/
theorem meromorphic_digamma : Meromorphic Complex.digamma :=
  Complex.meromorphic_digamma

/-- Lemma `Lem-A` (ii): $\psi(z)$ has a simple pole at each $z = -k$
($k \in \mathbb{Z}_{\ge 0}$). -/
theorem meromorphicOrderAt_digamma_neg_nat (k : ℕ) :
    meromorphicOrderAt Complex.digamma (-(k : ℂ)) = -1 := by
  have hball : Metric.ball (-(k : ℂ)) 1 ∈ 𝓝[≠] (-(k : ℂ)) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  have hev : Complex.digamma =ᶠ[𝓝[≠] (-(k : ℂ))]
      (fun z : ℂ ↦ -(z - (-(k : ℂ))) ^ (-1 : ℤ)) + digammaReg k := by
    filter_upwards [self_mem_nhdsWithin, hball] with z hzne hzb
    rw [Pi.add_apply, digamma_eq_neg_inv_add_digammaReg hzb hzne, sub_neg_eq_add, zpow_neg_one]
  have hreg : AnalyticAt ℂ (digammaReg k) (-(k : ℂ)) :=
    analyticOnNhd_digammaReg k _ (Metric.mem_ball_self zero_lt_one)
  have hpole : meromorphicOrderAt (fun z : ℂ ↦ -(z - (-(k : ℂ))) ^ (-1 : ℤ)) (-(k : ℂ)) =
      ((-1 : ℤ) : WithTop ℤ) := by
    rw [← meromorphicOrderAt_fun_neg]
    change meromorphicOrderAt ((fun z : ℂ ↦ z - (-(k : ℂ))) ^ (-1 : ℤ)) (-(k : ℂ)) =
      ((-1 : ℤ) : WithTop ℤ)
    exact meromorphicOrderAt_zpow_id_sub_const
  have hlt : meromorphicOrderAt (fun z : ℂ ↦ -(z - (-(k : ℂ))) ^ (-1 : ℤ)) (-(k : ℂ)) <
      meromorphicOrderAt (digammaReg k) (-(k : ℂ)) := by
    rw [hpole]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num : (-1 : ℤ) < 0))
      hreg.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_add_eq_left_of_lt hreg.meromorphicAt hlt,
    hpole]
  rfl

/-- Lemma `Lem-A` (ii) (`\eqref{psi-Res}`): `(z + k) * ψ(z) → -1` as `z → -k`. -/
theorem tendsto_add_nat_mul_digamma (k : ℕ) :
    Tendsto (fun z : ℂ ↦ (z + (k : ℂ)) * Complex.digamma z) (𝓝[≠] (-(k : ℂ))) (𝓝 (-1)) := by
  have hcont : Tendsto (fun z : ℂ ↦ -1 + (z + (k : ℂ)) * digammaReg k z)
      (𝓝[≠] (-(k : ℂ))) (𝓝 (-1 : ℂ)) := by
    have ha : AnalyticAt ℂ (digammaReg k) (-(k : ℂ)) :=
      analyticOnNhd_digammaReg k _ (Metric.mem_ball_self zero_lt_one)
    have ha' : ContinuousAt (fun z : ℂ ↦ -1 + (z + (k : ℂ)) * digammaReg k z) (-(k : ℂ)) :=
      (continuousAt_const.add ((continuousAt_id.add continuousAt_const).mul ha.continuousAt))
    have h0 : Tendsto (fun z : ℂ ↦ -1 + (z + (k : ℂ)) * digammaReg k z)
        (𝓝 (-(k : ℂ))) (𝓝 (-1 + (-(k : ℂ) + (k : ℂ)) * digammaReg k (-(k : ℂ)))) :=
      ha'.tendsto
    simp only [neg_add_cancel, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  have hball : Metric.ball (-(k : ℂ)) 1 ∈ 𝓝[≠] (-(k : ℂ)) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hball] with z hzne hzb
  have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦
    (Set.mem_compl_singleton_iff.mp hzne) (by linear_combination h0)
  rw [digamma_eq_neg_inv_add_digammaReg hzb hzne, mul_add, mul_neg, mul_inv_cancel₀ hzk]

/-- Residue of `Complex.digamma` at `-(k : ℂ)` equals `-1` (`\eqref{psi-Res}`). -/
theorem residue_digamma_neg_nat (k : ℕ) :
    TauCeti.Contour.residue Complex.digamma (-(k : ℂ)) = -1 := by
  have hg : AnalyticAt ℂ (fun z : ℂ ↦ -1 + (z + (k : ℂ)) * digammaReg k z) (-(k : ℂ)) :=
    analyticAt_const.add ((analyticAt_id.add analyticAt_const).mul
      (analyticOnNhd_digammaReg k _ (Metric.mem_ball_self zero_lt_one)))
  have hne : (-1 : ℂ) + (-(k : ℂ) + (k : ℂ)) * digammaReg k (-(k : ℂ)) ≠ 0 := by simp
  have hfg : Complex.digamma =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦ (z - (-(k : ℂ))) ^ (-1 : ℤ) • (-1 + (z + (k : ℂ)) * digammaReg k z) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) zero_lt_one)] with z hzne hzb
    have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦
      (Set.mem_compl_singleton_iff.mp hzne) (by linear_combination h0)
    rw [digamma_eq_neg_inv_add_digammaReg hzb hzne]
    simp only [zpow_neg_one, smul_eq_mul, sub_neg_eq_add]
    field_simp [hzk]
  simpa using TauCeti.Contour.residue_eq_of_order_lt_zero (n := -1) (by omega) hg hne hfg

/-- Lemma `Lem-A` (iii) (`\eqref{LE-psi}`): Laurent series expansion of $\psi(z)$ around $z = -k$
on the punctured open unit disk $0 < \|z + k\| < 1$:
$\psi(z) + \frac{1}{z + k} - \psi(k + 1) = \sum_{n=2}^{\infty} \alpha_n (z + k)^{n - 1}$. -/
theorem hasSum_digamma_laurent (k : ℕ) {z : ℂ} (hz0 : z ≠ -(k : ℂ))
    (hz1 : ‖z + (k : ℂ)‖ < 1) :
    HasSum (fun n : ℕ ↦ psiLaurentCoeff k (n + 2) * (z + (k : ℂ)) ^ (n + 1))
      (Complex.digamma z + (z + (k : ℂ))⁻¹ - Complex.digamma ((k : ℂ) + 1)) := by
  have hzb : z ∈ Metric.ball (-(k : ℂ)) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz1
  have hs := hasSum_digammaReg hzb
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, digammaRegCoeff, ↓reduceIte, pow_zero, mul_one,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, add_assoc] at hs
  rw [digamma_eq_neg_inv_add_digammaReg hzb hz0]
  have hval : (-(z + (k : ℂ))⁻¹ + digammaReg k z) + (z + (k : ℂ))⁻¹ -
      Complex.digamma ((k : ℂ) + 1) = digammaReg k z - Complex.digamma ((k : ℂ) + 1) := by ring
  rw [hval]
  refine hs.congr_fun fun n ↦ ?_
  rw [show n + (1 + 1) = n + 2 by omega, show n + 1 = 1 + n by omega]

private theorem norm_riemannZeta_add_two_le (r : ℕ) :
    ‖riemannZeta ((r + 2 : ℕ) : ℂ)‖ ≤ 2 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_cast; omega)]
  have hs_sum : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ)) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have ht_le (m : ℕ) : ‖(1 : ℂ) / ((m : ℂ) + 1) ^ (((r + 2 : ℕ) : ℂ))‖ ≤
      (1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ) := by
    rw [norm_div, norm_one, cpow_natCast, norm_pow,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast pow_le_pow_right₀ hm1 (by omega : 2 ≤ r + 2))
  have hs_norm : Summable (fun m : ℕ ↦ ‖(1 : ℂ) / ((m : ℂ) + 1) ^ (((r + 2 : ℕ) : ℂ))‖) :=
    hs_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht_le
  have hsub : ‖∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ (((r + 2 : ℕ) : ℂ))‖ ≤
      ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ) :=
    (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_mono hs_sum ht_le)
  have hbasel : (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ)) ≤ 2 := by
    have hhz : HasSum (fun m : ℕ ↦ (1 : ℂ) / ((m : ℂ) + 1) ^ 2)
        (SelbergClass.hurwitzZetaNat 2 1) := by
      simpa [add_comm] using SelbergClass.hasSum_hurwitzZetaNat (k := 2) le_rfl (1 : ℂ)
    have hre := Complex.hasSum_re hhz
    rw [SelbergClass.hurwitzZetaNat_two_one] at hre
    have hterm (m : ℕ) : ((1 : ℂ) / ((m : ℂ) + 1) ^ 2).re =
        (1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ) := by
      have hc : (1 : ℂ) / ((m : ℂ) + 1) ^ 2 =
          (((1 : ℝ) / ((m : ℝ) + 1) ^ (2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    simp_rw [hterm] at hre
    rw [hre.tsum_eq]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hre_pi : (((Real.pi : ℂ) ^ 2 / 6).re) = Real.pi ^ 2 / 6 := by
      norm_cast
    rw [hre_pi]
    nlinarith [Real.pi_pos]
  exact hsub.trans hbasel

private theorem norm_digammaRegCoeff_le (k n : ℕ) :
    ‖digammaRegCoeff k n‖ ≤ 1 + (k : ℝ) + (‖Complex.digamma ((k : ℂ) + 1)‖ + 2) := by
  rcases n with _ | n
  · simp only [digammaRegCoeff, ↓reduceIte]
    linarith [norm_nonneg (Complex.digamma ((k : ℂ) + 1)), Nat.cast_nonneg (α := ℝ) k]
  · simp only [digammaRegCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      psiLaurentCoeff_def, add_assoc]
    have hrz_bd := norm_riemannZeta_add_two_le n
    have hH_bd : ‖genHarmonicC k ((n + 2 : ℕ) : ℂ)‖ ≤ (k : ℝ) := by
      rw [genHarmonicC_def]
      simp_rw [Complex.cpow_natCast]
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ j ∈ Finset.Icc 1 k, ‖(1 : ℂ) / (j : ℂ) ^ (n + 2)‖ ≤
          ∑ _j ∈ Finset.Icc 1 k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [norm_div, norm_one, norm_pow, Complex.norm_natCast]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        exact div_le_one_of_le₀ (one_le_pow₀ hj1) (by positivity)
      simpa [Nat.card_Icc] using hle
    have hadd_n : n + (1 + 1) = n + 2 := by omega
    rw [hadd_n, ← genHarmonicC_ofReal, Complex.ofReal_natCast]
    have hnorm : ‖(-1 : ℂ) ^ (n + 2) * riemannZeta ((n + 2 : ℕ) : ℂ) +
        genHarmonicC k ((n + 2 : ℕ) : ℂ)‖ ≤
        ‖(-1 : ℂ) ^ (n + 2) * riemannZeta ((n + 2 : ℕ) : ℂ)‖ +
          ‖genHarmonicC k ((n + 2 : ℕ) : ℂ)‖ := norm_add_le _ _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
    linarith [norm_nonneg (Complex.digamma ((k : ℂ) + 1))]

/-- `HasFPowerSeriesOnBall` for `fun w ↦ digammaReg k (-(k : ℂ) + w)` at `0` with radius `1`. -/
private theorem hasFPowerSeriesOnBall_digammaReg (k : ℕ) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ digammaReg k (-(k : ℂ) + w))
      (FormalMultilinearSeries.ofScalars ℂ (digammaRegCoeff k)) 0 1 := by
  have hsumm : ∀ r : NNReal, r < 1 →
      Summable (fun n : ℕ ↦ ‖digammaRegCoeff k n‖ * (r : ℝ) ^ n) := by
    intro r hr
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one r.2 hr).mul_left
        (1 + (k : ℝ) + (‖Complex.digamma ((k : ℂ) + 1)‖ + 2)))
    exact mul_le_mul_of_nonneg_right (norm_digammaRegCoeff_le k n) (pow_nonneg r.2 n)
  refine ⟨?_, zero_lt_one, fun {w} hw ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsumm r (by exact_mod_cast hr)
  · have hw1 : ‖w‖ < 1 := by
      have hw' : ‖w‖ₑ < (1 : NNReal) := by
        simpa [Metric.mem_eball, edist_zero_right] using hw
      rw [eNorm_lt_coe] at hw'
      exact hw'
    have hzb : -(k : ℂ) + w ∈ Metric.ball (-(k : ℂ)) 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw1
    have hs := hasSum_digammaReg hzb
    rw [zero_add]
    refine hs.congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars_apply_eq]
    ring

private theorem iteratedDeriv_inv_add_nat (a : ℂ) :
    ∀ (l : ℕ) {z : ℂ}, z + a ≠ 0 →
      iteratedDeriv l (fun u : ℂ ↦ (u + a)⁻¹) z =
        (-1 : ℂ) ^ l * (l.factorial : ℂ) * (z + a)⁻¹ ^ (l + 1) := by
  intro l
  induction l with
  | zero =>
    intro z _
    simp
  | succ l ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv l fun u : ℂ ↦ (u + a)⁻¹) =ᶠ[𝓝 z]
        fun u : ℂ ↦ (-1 : ℂ) ^ l * (l.factorial : ℂ) * (u + a)⁻¹ ^ (l + 1) := by
      filter_upwards [isOpen_ne.preimage (continuous_id.add continuous_const) |>.mem_nhds hz]
        with u hu
      exact ih hu
    rw [hev.deriv_eq]
    have hpow := (((hasDerivAt_id' z).add_const a).inv hz).fun_pow (l + 1)
    have hmul : HasDerivAt (fun u : ℂ ↦ (-1 : ℂ) ^ l * (l.factorial : ℂ) * (u + a)⁻¹ ^ (l + 1))
        ((-1 : ℂ) ^ l * (l.factorial : ℂ) *
          (((l + 1 : ℕ) : ℂ) * (z + a)⁻¹ ^ l * (-1 / (z + a) ^ 2))) z := by
      simpa [Nat.add_sub_cancel] using hpow.const_mul ((-1 : ℂ) ^ l * (l.factorial : ℂ))
    rw [hmul.deriv, Nat.factorial_succ]
    simp only [inv_pow]
    rw [pow_succ, pow_succ]
    field_simp [hz]
    push_cast
    ring

/-- Lemma `Lem-A` (iv) (`\eqref{LE-polygamm}`): Laurent series expansion of $\psi^{(\ell)}(z)$
around $z = -k$ on $0 < \|z + k\| < 1$ for $\ell \ge 1$:
$\psi^{(\ell)}(z) - \frac{(-1)^{\ell + 1}\,\ell!}{(z + k)^{\ell + 1}} =
\sum_{n=\ell}^{\infty} \{n\}_\ell \alpha_{n + 1} (z + k)^{n - \ell}$. -/
theorem hasSum_polygamma_laurent (k : ℕ) {l : ℕ} (hl : 1 ≤ l) {z : ℂ} (hz0 : z ≠ -(k : ℂ))
    (hz1 : ‖z + (k : ℂ)‖ < 1) :
    HasSum (fun m : ℕ ↦ (descPochhammer ℂ l).eval ((m + l : ℕ) : ℂ) *
        psiLaurentCoeff k (m + l + 1) * (z + (k : ℂ)) ^ m)
      (Complex.polygamma l z - (-1 : ℂ) ^ (l + 1) * (l.factorial : ℂ) /
        (z + (k : ℂ)) ^ (l + 1)) := by
  have hball : Metric.ball (-(k : ℂ)) 1 ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz1)
  have hne : ({-(k : ℂ)} : Set ℂ)ᶜ ∈ 𝓝 z :=
    isOpen_compl_singleton.mem_nhds hz0
  have hev : Complex.digamma =ᶠ[𝓝 z] fun u : ℂ ↦ -(u + (k : ℂ))⁻¹ + digammaReg k u := by
    filter_upwards [hball, hne] with u hub hune
    exact digamma_eq_neg_inv_add_digammaReg hub hune
  have hpg : Complex.polygamma l z =
      iteratedDeriv l (fun u : ℂ ↦ -(u + (k : ℂ))⁻¹ + digammaReg k u) z := by
    rw [Complex.polygamma_def]
    exact hev.iteratedDeriv_eq l
  have hzk : z + (k : ℂ) ≠ 0 := fun h0 ↦ hz0 (by linear_combination h0)
  have hd1 : ContDiffAt ℂ l (fun u : ℂ ↦ -(u + (k : ℂ))⁻¹) z :=
    ((analyticAt_id.add analyticAt_const).inv hzk).neg.contDiffAt.of_le le_top
  have hd2 : ContDiffAt ℂ l (digammaReg k) z :=
    (analyticOnNhd_digammaReg k _ (by
      simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz1)).contDiffAt.of_le le_top
  rw [hpg, iteratedDeriv_fun_add hd1 hd2]
  have hterm1 : iteratedDeriv l (fun u : ℂ ↦ -(u + (k : ℂ))⁻¹) z =
      (-1 : ℂ) ^ (l + 1) * (l.factorial : ℂ) / (z + (k : ℂ)) ^ (l + 1) := by
    rw [iteratedDeriv_fun_neg, iteratedDeriv_inv_add_nat (k : ℂ) l hzk, inv_pow, pow_succ']
    ring
  rw [hterm1, add_sub_cancel_left]
  have hshift_deriv : iteratedDeriv l (digammaReg k) z =
      iteratedDeriv l (fun w : ℂ ↦ digammaReg k (-(k : ℂ) + w)) (z + (k : ℂ)) := by
    have hcomp := congrFun (iteratedDeriv_comp_const_add l (digammaReg k) (-(k : ℂ))) (z + (k : ℂ))
    rw [hcomp, show -(k : ℂ) + (z + (k : ℂ)) = z by ring]
  have hzw : ‖z + (k : ℂ)‖ₑ < 1 := by
    have hz1' : ‖z + (k : ℂ)‖₊ < (1 : NNReal) := hz1
    rw [← eNorm_lt_coe] at hz1'
    exact hz1'
  have hps := (hasFPowerSeriesOnBall_digammaReg k).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := z + (k : ℂ)) hzw l
  rw [hshift_deriv, hps]
  have hsumm : Summable fun m : ℕ ↦ ((m + l).descFactorial l : ℂ) * digammaRegCoeff k (m + l) *
      (z + (k : ℂ)) ^ m := by
    let C : ℝ := 1 + (k : ℝ) + (‖Complex.digamma ((k : ℂ) + 1)‖ + 2)
    have hpow_summ : Summable fun m : ℕ ↦ ((m + l).descFactorial l : ℝ) *
        ‖z + (k : ℂ)‖ ^ m := by
      have hm_le : ∀ m : ℕ, ((m + l).descFactorial l : ℝ) ≤ ((m + l : ℕ) : ℝ) ^ l := by
        intro m
        exact_mod_cast Nat.descFactorial_le_pow (m + l) l
      have hm_poly : Summable fun m : ℕ ↦ ((m + l : ℕ) : ℝ) ^ l * ‖z + (k : ℂ)‖ ^ m := by
        have hzk_ne : z + (k : ℂ) ≠ 0 := fun h0 ↦ hz0 (by linear_combination h0)
        have hnorm_pos : 0 < ‖z + (k : ℂ)‖ := norm_pos_iff.mpr hzk_ne
        have hp := summable_pow_mul_geometric_of_norm_lt_one l (r := ‖z + (k : ℂ)‖)
          (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hz1)
        have hcomp : Summable (fun m : ℕ ↦ ((m + l : ℕ) : ℝ) ^ l * ‖z + (k : ℂ)‖ ^ (m + l)) :=
          hp.comp_injective (add_left_injective l)
        have hcomp' := hcomp.mul_right (‖z + (k : ℂ)‖ ^ l)⁻¹
        refine hcomp'.congr fun m ↦ ?_
        simp only [pow_add, mul_assoc]
        field_simp [pow_ne_zero l hnorm_pos.ne']
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun m ↦ mul_le_mul_of_nonneg_right (hm_le m) (by positivity)) hm_poly
    refine (hpow_summ.mul_left C).of_norm_bounded fun m ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc ((m + l).descFactorial l : ℝ) * ‖digammaRegCoeff k (m + l)‖ * ‖z + (k : ℂ)‖ ^ m
        ≤ ((m + l).descFactorial l : ℝ) * C * ‖z + (k : ℂ)‖ ^ m := by
          gcongr; exact norm_digammaRegCoeff_le k (m + l)
      _ = C * (((m + l).descFactorial l : ℝ) * ‖z + (k : ℂ)‖ ^ m) := by ring
  have hshift_sum : (∑' r : ℕ, (r.descFactorial l : ℂ) * digammaRegCoeff k r *
      (z + (k : ℂ)) ^ (r - l)) =
      ∑' m : ℕ, ((m + l).descFactorial l : ℂ) * digammaRegCoeff k (m + l) *
        (z + (k : ℂ)) ^ m := by
    have hsumm_r : Summable fun r : ℕ ↦
        (r.descFactorial l : ℂ) * digammaRegCoeff k r * (z + (k : ℂ)) ^ (r - l) := by
      rw [← summable_nat_add_iff l]
      refine hsumm.congr fun m ↦ ?_
      rw [Nat.add_sub_cancel]
    have hsplit : ∑' r : ℕ, (r.descFactorial l : ℂ) * digammaRegCoeff k r *
        (z + (k : ℂ)) ^ (r - l) =
        (∑ r ∈ Finset.range l, (r.descFactorial l : ℂ) * digammaRegCoeff k r *
          (z + (k : ℂ)) ^ (r - l)) +
        ∑' m : ℕ, (((m + l).descFactorial l : ℂ) * digammaRegCoeff k (m + l) *
          (z + (k : ℂ)) ^ (m + l - l)) :=
      (hsumm_r.sum_add_tsum_nat_add l).symm
    have hzero : (∑ r ∈ Finset.range l, (r.descFactorial l : ℂ) * digammaRegCoeff k r *
        (z + (k : ℂ)) ^ (r - l)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hr)]
      simp
    rw [hsplit, hzero, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [Nat.add_sub_cancel]
  rw [hshift_sum]
  refine hsumm.hasSum.congr_fun fun m ↦ ?_
  have hcoeff : digammaRegCoeff k (m + l) = psiLaurentCoeff k (m + l + 1) := by
    rw [digammaRegCoeff, ite_eq_right_iff]
    intro h0; omega
  rw [hcoeff, descPochhammer_eval_eq_descFactorial]

/-- Lemma `Lem-A` (v) (`\eqref{psi-ext}`): shift identity for `Complex.digamma`,
$\psi(z + m) = \psi(z) + \sum_{j=0}^{m-1} \frac{1}{z + j}$. -/
theorem digamma_add_nat_eq {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) (m : ℕ) :
    Complex.digamma (z + (m : ℂ)) =
      Complex.digamma z + ∑ j ∈ Finset.range m, (z + (j : ℂ))⁻¹ :=
  Complex.digamma_apply_add_nat hz m

/-- Lemma `Lem-A` (v) (`\eqref{polygam-ext}`): shift identity for `Complex.polygamma`,
$\psi^{(n)}(z + m) = \psi^{(n)}(z) + (-1)^n n! \sum_{j=0}^{m-1} \frac{1}{(z + j)^{n + 1}}$
for $m, n \ge 0$. -/
theorem polygamma_add_nat_eq (n : ℕ) {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) ≠ 0) (m : ℕ) :
    Complex.polygamma n (z + (m : ℂ)) =
      Complex.polygamma n z +
        (-1 : ℂ) ^ n * (n.factorial : ℂ) * ∑ j ∈ Finset.range m, 1 / (z + (j : ℂ)) ^ (n + 1) := by
  cases n with
  | zero =>
    have hnz : ∀ k : ℕ, z ≠ -(k : ℂ) := fun k h ↦ hz k (by linear_combination h)
    simpa [one_div] using Complex.digamma_apply_add_nat hnz m
  | succ n =>
    rw [Complex.polygamma_add_nat (Nat.succ_pos n) hz m, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_eq_add_one]
    ring

/-! ### Lemma `LemB` (`\eqref{LemB-eq1}`–`\eqref{LemB-eq3}`) -/

private theorem prod_range_add_neg_nat (k : ℕ) :
    (∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := by
  have hprod : (∏ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))) =
      ∏ j ∈ Finset.range k, (-((k - j : ℕ) : ℂ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub hj.le]
    ring
  rw [hprod, Finset.prod_neg, Finset.card_range]
  congr 1
  have hbij : (∏ j ∈ Finset.range k, ((k - j : ℕ) : ℂ)) =
      ∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ℂ) := by
    refine Finset.prod_bij (fun j _ ↦ k - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨k - 1 - i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega), by
        rw [Finset.mem_range] at hi; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [show k - j = (k - 1 - j) + 1 by omega])
  rw [hbij]
  exact_mod_cast (Nat.factorial_eq_prod_range_add_one k).symm

private theorem invGammaFactor_deriv_eval_neg_nat (k : ℕ) :
    deriv (invGammaFactor k) (-(k : ℂ)) =
      -((-1 : ℂ) ^ k * (k.factorial : ℂ) * Complex.digamma ((k : ℂ) + 1)) := by
  let P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.range k, (z + (j : ℂ))
  have hP_eval : P (-(k : ℂ)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := prod_range_add_neg_nat k
  have hP_analytic : AnalyticAt ℂ P (-(k : ℂ)) :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const
  have hI_analytic : AnalyticAt ℂ (fun z : ℂ ↦ invGamma (z + (k : ℂ) + 1)) (-(k : ℂ)) :=
    (analyticAt_invGamma _).comp ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  have hP_diff : ∀ j ∈ Finset.range k, -(k : ℂ) + (j : ℂ) ≠ 0 := fun j hj h0 ↦ by
    rw [Finset.mem_range] at hj
    have := congrArg Complex.re h0
    simp only [Complex.neg_re, Complex.natCast_re, Complex.add_re, Complex.zero_re] at this
    have : (j : ℝ) < k := by exact_mod_cast hj
    linarith
  have hP_deriv : deriv P (-(k : ℂ)) =
      P (-(k : ℂ)) * ∑ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))⁻¹ := by
    have hfd := HasDerivAt.fun_finsetProd (u := Finset.range k)
      (f := fun j (z : ℂ) ↦ z + (j : ℂ)) (x := -(k : ℂ))
      fun j _ ↦ (hasDerivAt_id' (-(k : ℂ))).add_const (j : ℂ)
    rw [hfd.deriv]
    have hsub (j : ℕ) (hj : j ∈ Finset.range k) :
        (∏ i ∈ (Finset.range k).erase j, (-(k : ℂ) + (i : ℂ))) =
          P (-(k : ℂ)) * (-(k : ℂ) + (j : ℂ))⁻¹ := by
      have hne := hP_diff j hj
      have hfac : (-(k : ℂ) + (j : ℂ)) *
          ∏ i ∈ (Finset.range k).erase j, (-(k : ℂ) + (i : ℂ)) = P (-(k : ℂ)) :=
        Finset.mul_prod_erase (Finset.range k) (fun i ↦ -(k : ℂ) + (i : ℂ)) hj
      exact eq_mul_inv_iff_mul_eq₀ hne |>.mpr (by rw [mul_comm, hfac])
    calc ∑ j ∈ Finset.range k, (∏ i ∈ (Finset.range k).erase j, (-(k : ℂ) + (i : ℂ))) • (1 : ℂ)
        = ∑ j ∈ Finset.range k, P (-(k : ℂ)) * (-(k : ℂ) + (j : ℂ))⁻¹ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [smul_eq_mul, mul_one, hsub j hj]
      _ = P (-(k : ℂ)) * ∑ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))⁻¹ := by
          rw [Finset.mul_sum]
  have hI_eval : invGamma (-(k : ℂ) + (k : ℂ) + 1) = 1 := by
    simp [invGamma_def, Complex.Gamma_one]
  have hI_deriv : deriv (fun z : ℂ ↦ invGamma (z + (k : ℂ) + 1)) (-(k : ℂ)) =
      -Complex.digamma 1 := by
    have hG1 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma z) (-Real.eulerMascheroniConstant) 1 :=
      Complex.hasDerivAt_Gamma_one
    have hI1 : HasDerivAt invGamma (Real.eulerMascheroniConstant : ℂ) 1 :=
      ((hG1.inv (by simp [Complex.Gamma_one])).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (rfl))).congr_deriv (by simp [Complex.Gamma_one])
    have hcomp : HasDerivAt (fun z : ℂ ↦ invGamma (z + (k : ℂ) + 1))
        (Real.eulerMascheroniConstant : ℂ) (-(k : ℂ)) := by
      have hlin : HasDerivAt (fun z : ℂ ↦ z + ((k : ℂ) + 1)) 1 (-(k : ℂ)) :=
        (hasDerivAt_id' _).add_const ((k : ℂ) + 1)
      have hI1' : HasDerivAt invGamma (Real.eulerMascheroniConstant : ℂ)
          (-(k : ℂ) + ((k : ℂ) + 1)) := by
        simpa [neg_add_cancel_left] using hI1
      have hcomp' := HasDerivAt.comp (-(k : ℂ)) hI1' hlin
      refine (hcomp'.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv (by ring)
      dsimp [Function.comp_def]
      rw [add_assoc]
    rw [hcomp.deriv, Complex.digamma_one, neg_neg]
  have hfac_deriv : deriv (invGammaFactor k) (-(k : ℂ)) =
      deriv P (-(k : ℂ)) * invGamma (-(k : ℂ) + (k : ℂ) + 1) +
        P (-(k : ℂ)) * deriv (fun z : ℂ ↦ invGamma (z + (k : ℂ) + 1)) (-(k : ℂ)) := by
    have hm := (hP_analytic.differentiableAt.hasDerivAt.mul
      hI_analytic.differentiableAt.hasDerivAt).deriv
    exact hm
  rw [hfac_deriv, hP_deriv, hI_deriv, hP_eval, hI_eval]
  have hsum_neg : ∑ j ∈ Finset.range k, (-(k : ℂ) + (j : ℂ))⁻¹ = -(harmonic k : ℂ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, Nat.sub_le k j⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega), by
        rw [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [Nat.cast_sub hj.le, ← inv_neg]
        congr 1; ring)
  rw [hsum_neg, Complex.digamma_one, Complex.digamma_nat_add_one]
  ring

private theorem invGamma_deriv_eval_neg_nat (k : ℕ) :
    deriv invGamma (-(k : ℂ)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) :=
  (Complex.hasDerivAt_inv_Gamma_neg_nat k).deriv

private theorem invGamma_iteratedDeriv_two_eval_neg_nat (k : ℕ) :
    iteratedDeriv 2 invGamma (-(k : ℂ)) =
      -(2 * (-1 : ℂ) ^ k * (k.factorial : ℂ) * Complex.digamma ((k : ℂ) + 1)) := by
  have heq : invGamma = fun z : ℂ ↦ (z + (k : ℂ)) * invGammaFactor k z :=
    funext (invGamma_eq_add_nat_mul_factor k)
  rw [heq]
  have h1 : ContDiffAt ℂ 2 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) :=
    (analyticAt_id.add analyticAt_const).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ 2 (invGammaFactor k) (-(k : ℂ)) :=
    (analyticAt_invGammaFactor k _).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1 h2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hd0 : iteratedDeriv 0 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 0 := by simp
  have hd1 : iteratedDeriv 1 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 1 := by
    rw [iteratedDeriv_one]; simp
  have hd2 : iteratedDeriv 2 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv : deriv (fun z : ℂ ↦ z + (k : ℂ)) = fun _ ↦ (1 : ℂ) :=
      funext fun z ↦ by simp
    rw [hderiv, deriv_const]
  rw [hd0, hd1, hd2, iteratedDeriv_one, invGammaFactor_deriv_eval_neg_nat]
  norm_num [Nat.choose]; ring

private theorem invGammaFactor_iteratedDeriv_two_eval_neg_nat (k : ℕ) :
    iteratedDeriv 2 (invGammaFactor k) (-(k : ℂ)) =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        (Complex.digamma ((k : ℂ) + 1) ^ 2 - (riemannZeta 2 + genHarmonicC k 2)) := by
  let P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.range k, (z + (j : ℂ))
  let I : ℂ → ℂ := fun z ↦ invGamma (z + (k : ℂ) + 1)
  have hP_eval : P (-(k : ℂ)) = (-1 : ℂ) ^ k * (k.factorial : ℂ) := prod_range_add_neg_nat k
  have hP_analytic : AnalyticAt ℂ P (-(k : ℂ)) :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.add analyticAt_const
  have hI_analytic : AnalyticAt ℂ I (-(k : ℂ)) :=
    (analyticAt_invGamma _).comp (((analyticAt_id.add analyticAt_const).add analyticAt_const) :
      AnalyticAt ℂ (fun w : ℂ ↦ w + (k : ℂ) + 1) (-(k : ℂ)))
  have hP_nonpole : ∀ z : ℂ, z ∈ Metric.ball (-(k : ℂ)) (1 / 2) →
      ∀ j ∈ Finset.range k, z + (j : ℂ) ≠ 0 := by
    intro z hz j hj h0
    rw [Finset.mem_range] at hj
    have hdist : ‖z + (k : ℂ)‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz
    have hkj : z + (k : ℂ) = ((k - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub hj.le]; linear_combination h0
    rw [hkj, Complex.norm_natCast] at hdist
    have h1 : (1 : ℝ) ≤ (k - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    linarith
  let S : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range k, (z + (j : ℂ))⁻¹
  have hP_deriv_nhds : deriv P =ᶠ[𝓝 (-(k : ℂ))] fun z : ℂ ↦ P z * S z := by
    filter_upwards [Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hfd := HasDerivAt.fun_finsetProd (u := Finset.range k)
      (f := fun j (u : ℂ) ↦ u + (j : ℂ)) (x := z)
      fun j _ ↦ (hasDerivAt_id' z).add_const (j : ℂ)
    rw [hfd.deriv]
    have hsub (j : ℕ) (hj : j ∈ Finset.range k) :
        (∏ i ∈ (Finset.range k).erase j, (z + (i : ℂ))) = P z * (z + (j : ℂ))⁻¹ := by
      have hne := hP_nonpole z hz j hj
      have hfac : (z + (j : ℂ)) * ∏ i ∈ (Finset.range k).erase j, (z + (i : ℂ)) = P z :=
        Finset.mul_prod_erase (Finset.range k) (fun i ↦ z + (i : ℂ)) hj
      exact eq_mul_inv_iff_mul_eq₀ hne |>.mpr (by rw [mul_comm, hfac])
    calc ∑ j ∈ Finset.range k, (∏ i ∈ (Finset.range k).erase j, (z + (i : ℂ))) • (1 : ℂ)
        = ∑ j ∈ Finset.range k, P z * (z + (j : ℂ))⁻¹ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [smul_eq_mul, mul_one, hsub j hj]
      _ = P z * S z := by simp only [S, Finset.mul_sum]
  have hS_analytic : AnalyticAt ℂ S (-(k : ℂ)) :=
    Finset.analyticAt_fun_sum _ fun j hj ↦ (analyticAt_id.add analyticAt_const).inv
      (hP_nonpole _ (Metric.mem_ball_self (by norm_num)) j hj)
  have hP_d1 : deriv P (-(k : ℂ)) = P (-(k : ℂ)) * S (-(k : ℂ)) := by
    simpa using hP_deriv_nhds.eq_of_nhds
  have hP_d2 : iteratedDeriv 2 P (-(k : ℂ)) =
      P (-(k : ℂ)) * (S (-(k : ℂ)) ^ 2 + deriv S (-(k : ℂ))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hP_deriv_nhds.deriv_eq]
    have hmul : deriv (fun z : ℂ ↦ P z * S z) (-(k : ℂ)) =
        deriv P (-(k : ℂ)) * S (-(k : ℂ)) + P (-(k : ℂ)) * deriv S (-(k : ℂ)) :=
      (hP_analytic.differentiableAt.hasDerivAt.mul hS_analytic.differentiableAt.hasDerivAt).deriv
    rw [hmul, hP_d1]
    ring
  have hS_eval : S (-(k : ℂ)) = -(harmonic k : ℂ) := by
    dsimp [S]
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, Nat.sub_le k j⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega), by
        rw [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [Nat.cast_sub hj.le, ← inv_neg]
        congr 1; ring)
  have hS_deriv : deriv S (-(k : ℂ)) = -genHarmonicC k 2 := by
    have hfd : HasDerivAt S (∑ j ∈ Finset.range k, (-((-(k : ℂ) + (j : ℂ)) ^ 2)⁻¹)) (-(k : ℂ)) := by
      refine HasDerivAt.fun_sum fun j hj ↦ ?_
      have hne := hP_nonpole _ (Metric.mem_ball_self (by norm_num)) j hj
      have hi := (((hasDerivAt_id' (-(k : ℂ))).add_const (j : ℂ)).inv hne).congr_deriv
        (by rw [neg_div, one_div])
      exact hi
    rw [hfd.deriv, genHarmonicC_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hj; omega, Nat.sub_le k j⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨k - i, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega), by
        rw [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [Complex.cpow_two, Nat.cast_sub hj.le]
        have hsq : (-(k : ℂ) + (j : ℂ)) ^ 2 = ((k : ℂ) - (j : ℂ)) ^ 2 := by ring
        simp only [one_div]
        rw [hsq])
  have hI_nonpole : ∀ z ∈ Metric.ball (-(k : ℂ)) (1 / 2), ∀ m : ℕ,
      z + (k : ℂ) + 1 + (m : ℂ) ≠ 0 :=
    fun z hz m ↦ mem_ball_neg_nat_nonpole (Metric.ball_subset_ball (by norm_num) hz) m
  have hI_deriv_nhds : deriv I =ᶠ[𝓝 (-(k : ℂ))]
      fun z : ℂ ↦ -I z * Complex.digamma (z + (k : ℂ) + 1) := by
    filter_upwards [Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    have hnz : ∀ m : ℕ, z + (k : ℂ) + 1 ≠ -(m : ℂ) := fun m hm ↦
      hI_nonpole z hz m (by linear_combination hm)
    have hG_diff : DifferentiableAt ℂ Complex.Gamma (z + (k : ℂ) + 1) :=
      Complex.differentiableAt_Gamma _ hnz
    have hG_ne : Complex.Gamma (z + (k : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero hnz
    have hlin : HasDerivAt (fun u : ℂ ↦ u + ((k : ℂ) + 1)) 1 z :=
      (hasDerivAt_id' z).add_const _
    have hcomp : HasDerivAt I
        (-(deriv Complex.Gamma (z + (k : ℂ) + 1)) / Complex.Gamma (z + (k : ℂ) + 1) ^ 2) z := by
      have hi := HasDerivAt.comp z (by simpa [← add_assoc] using (hG_diff.hasDerivAt.inv hG_ne))
        hlin
      refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
      · simp [I, invGamma_def, add_assoc]
      · simp [div_eq_mul_inv]
    have hI_eq : I z = (Complex.Gamma (z + (k : ℂ) + 1))⁻¹ := rfl
    rw [hcomp.deriv, Complex.digamma_def, logDeriv_apply, hI_eq]
    field_simp [hG_ne]
  have hI_eval : I (-(k : ℂ)) = 1 := by simp [I, invGamma_def, Complex.Gamma_one]
  have hI_d1 : deriv I (-(k : ℂ)) = Real.eulerMascheroniConstant := by
    have he := hI_deriv_nhds.eq_of_nhds
    simpa [I, invGamma_def, Complex.Gamma_one, Complex.digamma_one] using he
  have hI_d2 : iteratedDeriv 2 I (-(k : ℂ)) =
      (Real.eulerMascheroniConstant : ℂ) ^ 2 - Complex.polygamma 1 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hI_deriv_nhds.deriv_eq]
    have hdig_a : AnalyticAt ℂ (fun z : ℂ ↦ Complex.digamma (z + (k : ℂ) + 1)) (-(k : ℂ)) := by
      have ha : AnalyticAt ℂ Complex.digamma (-(k : ℂ) + (k : ℂ) + 1) := by
        simpa [funext Complex.polygamma_zero] using Complex.analyticAt_polygamma 0
          (fun m h ↦ by
            have := congrArg Complex.re h
            simp only [Complex.natCast_re, Complex.add_re, Complex.one_re, Complex.zero_re] at this
            linarith [Nat.cast_nonneg (α := ℝ) m])
      have hinner : AnalyticAt ℂ (fun w : ℂ ↦ w + (k : ℂ) + 1) (-(k : ℂ)) :=
        (analyticAt_id.add analyticAt_const).add analyticAt_const
      exact AnalyticAt.comp_of_eq ha hinner rfl
    have hd_dig : deriv (fun z : ℂ ↦ Complex.digamma (z + (k : ℂ) + 1)) (-(k : ℂ)) =
        Complex.polygamma 1 1 := by
      have hlin := congrFun (iteratedDeriv_comp_add_const (n := 1) (f := Complex.digamma)
        (s := (k : ℂ) + 1)) (-(k : ℂ))
      rw [iteratedDeriv_one, iteratedDeriv_one] at hlin
      have heq : (fun z : ℂ ↦ Complex.digamma (z + (k : ℂ) + 1)) =
          fun z : ℂ ↦ Complex.digamma (z + ((k : ℂ) + 1)) := funext fun z ↦ by ring_nf
      rw [heq, hlin, ← Complex.polygamma_one]
      congr 1; ring
    have hm : deriv (fun z : ℂ ↦ -I z * Complex.digamma (z + (k : ℂ) + 1)) (-(k : ℂ)) =
        (-deriv I (-(k : ℂ))) * Complex.digamma (-(k : ℂ) + (k : ℂ) + 1) +
          (-I (-(k : ℂ))) * deriv (fun z : ℂ ↦ Complex.digamma (z + (k : ℂ) + 1)) (-(k : ℂ)) := by
      have hd := ((hI_analytic.neg.differentiableAt.hasDerivAt).mul
        hdig_a.differentiableAt.hasDerivAt).deriv
      change deriv (fun w : ℂ ↦ (-I w) * Complex.digamma (w + (k : ℂ) + 1)) (-(k : ℂ)) =
        deriv (fun w : ℂ ↦ -I w) (-(k : ℂ)) * Complex.digamma (-(k : ℂ) + (k : ℂ) + 1) +
          (-I (-(k : ℂ))) * deriv (fun w : ℂ ↦ Complex.digamma (w + (k : ℂ) + 1)) (-(k : ℂ)) at hd
      have hneg_I : deriv (fun w : ℂ ↦ -I w) (-(k : ℂ)) = -deriv I (-(k : ℂ)) :=
        deriv.neg (f := I) (x := -(k : ℂ))
      rwa [hneg_I] at hd
    rw [hm, hI_d1, hI_eval, hd_dig]
    have hdig1 : Complex.digamma (-(k : ℂ) + (k : ℂ) + 1) =
        -(Real.eulerMascheroniConstant : ℂ) := by
      simp [Complex.digamma_one]
    rw [hdig1]
    ring
  have hfac_eq : invGammaFactor k = fun z : ℂ ↦ P z * I z := rfl
  rw [hfac_eq, iteratedDeriv_fun_mul (hP_analytic.contDiffAt.of_le le_top)
    (hI_analytic.contDiffAt.of_le le_top)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_one, iteratedDeriv_one,
    hP_d2, hP_d1, hI_d2, hI_d1, hI_eval, hP_eval, hS_eval, hS_deriv, Complex.polygamma_one_one,
    riemannZeta_two, Complex.digamma_nat_add_one]
  norm_num [Nat.choose]
  ring

private theorem invGamma_iteratedDeriv_three_eval_neg_nat (k : ℕ) :
    iteratedDeriv 3 invGamma (-(k : ℂ)) =
      3 * (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        (Complex.digamma ((k : ℂ) + 1) ^ 2 - riemannZeta 2 - genHarmonicC k 2) := by
  have heq : invGamma = fun z : ℂ ↦ (z + (k : ℂ)) * invGammaFactor k z :=
    funext (invGamma_eq_add_nat_mul_factor k)
  rw [heq]
  have h1 : ContDiffAt ℂ 3 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) :=
    (analyticAt_id.add analyticAt_const).contDiffAt.of_le le_top
  have h2 : ContDiffAt ℂ 3 (invGammaFactor k) (-(k : ℂ)) :=
    (analyticAt_invGammaFactor k _).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul h1 h2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hd0 : iteratedDeriv 0 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 0 := by simp
  have hd1 : iteratedDeriv 1 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 1 := by
    rw [iteratedDeriv_one]; simp
  have hd2 : iteratedDeriv 2 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv : deriv (fun z : ℂ ↦ z + (k : ℂ)) = fun _ ↦ (1 : ℂ) :=
      funext fun z ↦ by simp
    rw [hderiv, deriv_const]
  have hd3 : iteratedDeriv 3 (fun z : ℂ ↦ z + (k : ℂ)) (-(k : ℂ)) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv : deriv (fun z : ℂ ↦ z + (k : ℂ)) = fun _ ↦ (1 : ℂ) :=
      funext fun z ↦ by simp
    simp [hderiv]
  rw [hd0, hd1, hd2, hd3, invGammaFactor_iteratedDeriv_two_eval_neg_nat]
  norm_num [Nat.choose]
  ring

private theorem punctured_ball_nonpole (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)}) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro hm
  have hne_mk : m ≠ k := fun h ↦ hz.2 (by rw [hm, h, Set.mem_singleton_iff])
  rcases lt_or_gt_of_ne hne_mk with hlt | hgt
  · exact mem_ball_neg_nat_shift_ne_zero (Metric.ball_subset_ball (by norm_num) hz.1) hlt
      (by linear_combination hm)
  · have hnorm : ‖z + (k : ℂ)‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hz.1
    have heq : z + (k : ℂ) = -((m - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub hgt.le]; linear_combination hm
    rw [heq, norm_neg, Complex.norm_natCast] at hnorm
    have h1 : (1 : ℝ) ≤ (m - k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hgt
    linarith

private theorem invGamma_deriv_nhdsNE_neg_nat (k : ℕ) :
    (fun z : ℂ ↦ -deriv invGamma z) =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with z
    hzne hzb
  have hnz := punctured_ball_nonpole k ⟨hzb, hzne⟩
  have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hnz
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hnz
  have hd := hG_diff.hasDerivAt.inv hG_ne
  change HasDerivAt invGamma _ z at hd
  rw [hd.deriv, Complex.digamma_def, logDeriv_apply]
  field_simp [hG_ne]

private theorem invGamma_iteratedDeriv_two_at_nonpole {k : ℕ} {z : ℂ}
    (hz_mem : z ∈ Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)}) :
    iteratedDeriv 2 invGamma z =
      (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z := by
  have hopen : IsOpen (Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have hev : (fun u : ℂ ↦ -deriv invGamma u) =ᶠ[𝓝 z]
      fun u : ℂ ↦ Complex.digamma u / Complex.Gamma u := by
    filter_upwards [hopen.mem_nhds hz_mem] with u hu
    have hnz := punctured_ball_nonpole k hu
    have hG_diff : DifferentiableAt ℂ Complex.Gamma u := Complex.differentiableAt_Gamma u hnz
    have hG_ne : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero hnz
    have hd := hG_diff.hasDerivAt.inv hG_ne
    change HasDerivAt invGamma _ u at hd
    rw [hd.deriv, Complex.digamma_def, logDeriv_apply]
    field_simp [hG_ne]
  have hnz_z := punctured_ball_nonpole k hz_mem
  have hnz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hnz_z m (by linear_combination hm)
  have hG_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hnz_z
  have hG_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hnz_z
  have hdig_diff : DifferentiableAt ℂ Complex.digamma z := by
    simpa [funext Complex.polygamma_zero] using Complex.differentiableAt_polygamma 0 hnz_add
  have hd_quot := hdig_diff.hasDerivAt.fun_div hG_diff.hasDerivAt hG_ne
  have hder : deriv (fun u : ℂ ↦ -deriv invGamma u) z = -iteratedDeriv 2 invGamma z := by
    have heq : (fun u : ℂ ↦ -deriv invGamma u) = fun u : ℂ ↦ -iteratedDeriv 1 invGamma u :=
      funext fun u ↦ by rw [iteratedDeriv_one]
    rw [heq]
    have hn := deriv.fun_neg (f := iteratedDeriv 1 invGamma) (x := z)
    rw [hn]
    exact congrArg Neg.neg (congrFun (iteratedDeriv_succ (n := 1) (f := invGamma)) z).symm
  rw [hev.deriv_eq] at hder
  have hdg : deriv Complex.Gamma z = Complex.digamma z * Complex.Gamma z := by
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp [hG_ne]
  have hd_val : deriv (fun u : ℂ ↦ Complex.digamma u / Complex.Gamma u) z =
      (deriv Complex.digamma z - Complex.digamma z ^ 2) / Complex.Gamma z := by
    rw [hd_quot.deriv, hdg]
    field_simp [hG_ne]
  rw [hd_val] at hder
  have hsub_val : (Complex.digamma z ^ 2 - deriv Complex.digamma z) / Complex.Gamma z =
      -((deriv Complex.digamma z - Complex.digamma z ^ 2) / Complex.Gamma z) := by ring
  rw [Complex.polygamma_one, hsub_val]
  linear_combination hder

private theorem invGamma_iteratedDeriv_two_nhdsNE_neg_nat (k : ℕ) :
    (fun z : ℂ ↦ iteratedDeriv 2 invGamma z) =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦ (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with z
    hzne hzb
  exact invGamma_iteratedDeriv_two_at_nonpole ⟨hzb, hzne⟩

private theorem invGamma_iteratedDeriv_three_nhdsNE_neg_nat (k : ℕ) :
    (fun z : ℂ ↦ -iteratedDeriv 3 invGamma z) =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦
        (Complex.digamma z ^ 3 - 3 * Complex.digamma z * Complex.polygamma 1 z +
          Complex.polygamma 2 z) / Complex.Gamma z := by
  have hopen : IsOpen (Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with z
    hzne hzb
  have hz_mem : z ∈ Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)} := ⟨hzb, hzne⟩
  have hev : (fun u : ℂ ↦ iteratedDeriv 2 invGamma u) =ᶠ[𝓝 z]
      fun u : ℂ ↦ (Complex.digamma u ^ 2 - Complex.polygamma 1 u) / Complex.Gamma u := by
    filter_upwards [hopen.mem_nhds hz_mem] with u hu
    exact invGamma_iteratedDeriv_two_at_nonpole hu
  have hz_nz := punctured_ball_nonpole k hz_mem
  have hz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hz_nz m (by linear_combination hm)
  have hG_diff := Complex.differentiableAt_Gamma z hz_nz
  have hG_ne := Complex.Gamma_ne_zero hz_nz
  have hdig_diff : DifferentiableAt ℂ Complex.digamma z := by
    simpa [funext Complex.polygamma_zero] using Complex.differentiableAt_polygamma 0 hz_add
  have hpg1_diff : DifferentiableAt ℂ (Complex.polygamma 1) z :=
    Complex.differentiableAt_polygamma 1 hz_add
  have hnum_diff : HasDerivAt (fun u : ℂ ↦ Complex.digamma u ^ 2 - Complex.polygamma 1 u)
      (2 * Complex.digamma z * Complex.polygamma 1 z - Complex.polygamma 2 z) z := by
    have hsq : HasDerivAt (fun u : ℂ ↦ Complex.digamma u ^ 2)
        (2 * Complex.digamma z ^ (2 - 1) * Complex.polygamma 1 z) z := by
      have h1 := hdig_diff.hasDerivAt.pow 2
      rwa [Complex.polygamma_one]
    have hpg : HasDerivAt (Complex.polygamma 1) (Complex.polygamma 2 z) z := by
      rw [Complex.polygamma_succ]
      exact hpg1_diff.hasDerivAt
    have hsub : HasDerivAt (fun u : ℂ ↦ Complex.digamma u ^ 2 - Complex.polygamma 1 u)
        (2 * Complex.digamma z ^ (2 - 1) * Complex.polygamma 1 z - Complex.polygamma 2 z) z := by
      simpa [Pi.sub_def] using HasDerivAt.sub hsq hpg
    simpa using hsub
  have hdg : HasDerivAt Complex.Gamma (Complex.digamma z * Complex.Gamma z) z := by
    have hderiv_eq : deriv Complex.Gamma z = Complex.digamma z * Complex.Gamma z := by
      rw [Complex.digamma_def, logDeriv_apply]
      field_simp [hG_ne]
    exact hderiv_eq ▸ hG_diff.hasDerivAt
  have hd_quot := (hnum_diff.fun_div hdg hG_ne).deriv
  have hder : deriv (iteratedDeriv 2 invGamma) z = iteratedDeriv 3 invGamma z :=
    (congrFun (iteratedDeriv_succ (n := 2) (f := invGamma)) z).symm
  rw [hev.deriv_eq, hd_quot] at hder
  rw [← hder]
  field_simp [hG_ne]
  ring

private theorem contDiff_invGamma : ContDiff ℂ (⊤ : ℕ∞) invGamma :=
  (Complex.differentiable_one_div_Gamma.contDiff (n := (⊤ : ℕ∞)))

/-- Lemma `LemB` (`\eqref{LemB-eq1}`):
$\lim_{z \to -k} \frac{\psi(z)}{\Gamma(z)} = (-1)^{k - 1} k!$. -/
theorem tendsto_digamma_div_gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z)
      (𝓝[≠] (-(k : ℂ))) (𝓝 (-((-1 : ℂ) ^ k * (k.factorial : ℂ)))) := by
  have hcont : Tendsto (fun z : ℂ ↦ -deriv invGamma z) (𝓝[≠] (-(k : ℂ)))
      (𝓝 (-deriv invGamma (-(k : ℂ)))) := by
    have ha : AnalyticAt ℂ (fun z : ℂ ↦ -deriv invGamma z) (-(k : ℂ)) :=
      ((analyticAt_invGamma (-(k : ℂ))).deriv).neg
    exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [invGamma_deriv_eval_neg_nat] at hcont
  exact hcont.congr' (invGamma_deriv_nhdsNE_neg_nat k)

/-- Lemma `LemB` (`\eqref{LemB-eq2}`, first equality):
$\lim_{z \to -k} \frac{\psi^2(z) - \psi'(z)}{\Gamma(z)} = 2(-1)^{k - 1} k!\,\psi(k + 1)$. -/
theorem tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦ (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z)
      (𝓝[≠] (-(k : ℂ)))
      (𝓝 (-(2 * (-1 : ℂ) ^ k * (k.factorial : ℂ) * Complex.digamma ((k : ℂ) + 1)))) := by
  have hcont : Tendsto (fun z : ℂ ↦ iteratedDeriv 2 invGamma z) (𝓝[≠] (-(k : ℂ)))
      (𝓝 (iteratedDeriv 2 invGamma (-(k : ℂ)))) := by
    have hcont_all : Continuous (iteratedDeriv 2 invGamma) :=
      contDiff_invGamma.continuous_iteratedDeriv 2 (by simp)
    exact hcont_all.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [invGamma_iteratedDeriv_two_eval_neg_nat] at hcont
  exact hcont.congr' (invGamma_iteratedDeriv_two_nhdsNE_neg_nat k)

/-- Lemma `LemB` (`\eqref{LemB-eq2}`, derivative form):
$-\lim_{z \to -k} \frac{d}{dz}\left\{\frac{\psi(z)}{\Gamma(z)}\right\} =
2(-1)^{k - 1} k!\,\psi(k + 1)$. -/
theorem tendsto_deriv_digamma_div_gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦ -deriv (fun w : ℂ ↦ Complex.digamma w / Complex.Gamma w) z)
      (𝓝[≠] (-(k : ℂ)))
      (𝓝 (-(2 * (-1 : ℂ) ^ k * (k.factorial : ℂ) * Complex.digamma ((k : ℂ) + 1)))) := by
  have heq :
      (fun z : ℂ ↦ -deriv (fun w : ℂ ↦ Complex.digamma w / Complex.Gamma w) z) =ᶠ[𝓝[≠] (-(k : ℂ))]
      fun z : ℂ ↦ (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with z
      hzne hzb
    have hz_mem : z ∈ Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)} := ⟨hzb, hzne⟩
    have hnz_z := punctured_ball_nonpole k hz_mem
    have hnz_add : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := fun m hm ↦ hnz_z m (by linear_combination hm)
    have hG_diff := Complex.differentiableAt_Gamma z hnz_z
    have hG_ne := Complex.Gamma_ne_zero hnz_z
    have hdig_diff : DifferentiableAt ℂ Complex.digamma z := by
      simpa [funext Complex.polygamma_zero] using Complex.differentiableAt_polygamma 0 hnz_add
    have hdg : deriv Complex.Gamma z = Complex.digamma z * Complex.Gamma z := by
      rw [Complex.digamma_def, logDeriv_apply]
      field_simp [hG_ne]
    have hd_val := (hdig_diff.hasDerivAt.fun_div hG_diff.hasDerivAt hG_ne).deriv
    rw [hd_val, hdg, Complex.polygamma_one]
    field_simp [hG_ne]
    ring
  exact (tendsto_digamma_sq_sub_polygamma_div_gamma_neg_nat k).congr' heq.symm

/-- Lemma `LemB` (`\eqref{LemB-eq3}`, first equality):
$\lim_{z \to -k} \frac{\psi^3(z) - 3\psi(z)\psi'(z) + \psi^{(2)}(z)}{\Gamma(z)} =
3(-1)^k k!\,\left\{\zeta(2) + H_k^{(2)} - \psi^2(k + 1)\right\}$. -/
theorem tendsto_digamma_cube_div_gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦
        (Complex.digamma z ^ 3 - 3 * Complex.digamma z * Complex.polygamma 1 z +
          Complex.polygamma 2 z) / Complex.Gamma z)
      (𝓝[≠] (-(k : ℂ)))
      (𝓝 (3 * (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        (riemannZeta 2 + genHarmonicC k 2 - Complex.digamma ((k : ℂ) + 1) ^ 2))) := by
  have hcont : Tendsto (fun z : ℂ ↦ -iteratedDeriv 3 invGamma z) (𝓝[≠] (-(k : ℂ)))
      (𝓝 (-iteratedDeriv 3 invGamma (-(k : ℂ)))) := by
    have hcont_all : Continuous (fun z : ℂ ↦ -iteratedDeriv 3 invGamma z) :=
      (contDiff_invGamma.continuous_iteratedDeriv 3 (by simp)).neg
    exact hcont_all.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [invGamma_iteratedDeriv_three_eval_neg_nat] at hcont
  have heq : -((3 : ℂ) * (-1 : ℂ) ^ k * (k.factorial : ℂ) *
      (Complex.digamma ((k : ℂ) + 1) ^ 2 - riemannZeta 2 - genHarmonicC k 2)) =
      3 * (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        (riemannZeta 2 + genHarmonicC k 2 - Complex.digamma ((k : ℂ) + 1) ^ 2) := by ring
  rw [heq] at hcont
  exact hcont.congr' (invGamma_iteratedDeriv_three_nhdsNE_neg_nat k)

/-- Lemma `LemB` (`\eqref{LemB-eq3}`, derivative form):
$\lim_{z \to -k} \frac{d^2}{dz^2}\left\{\frac{\psi(z)}{\Gamma(z)}\right\} =
3(-1)^k k!\,\left\{\zeta(2) + H_k^{(2)} - \psi^2(k + 1)\right\}$. -/
theorem tendsto_iteratedDeriv_two_digamma_div_gamma_neg_nat (k : ℕ) :
    Tendsto (fun z : ℂ ↦ iteratedDeriv 2 (fun w : ℂ ↦ Complex.digamma w / Complex.Gamma w) z)
      (𝓝[≠] (-(k : ℂ)))
      (𝓝 (3 * (-1 : ℂ) ^ k * (k.factorial : ℂ) *
        (riemannZeta 2 + genHarmonicC k 2 - Complex.digamma ((k : ℂ) + 1) ^ 2))) := by
  have hopen : IsOpen (Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)}) :=
    Metric.isOpen_ball.sdiff isClosed_singleton
  have heq : (fun z : ℂ ↦ iteratedDeriv 2 (fun w : ℂ ↦ Complex.digamma w / Complex.Gamma w) z)
      =ᶠ[𝓝[≠] (-(k : ℂ))] fun z : ℂ ↦ -iteratedDeriv 3 invGamma z := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (-(k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2))] with z
      hzne hzb
    have hz_mem : z ∈ Metric.ball (-(k : ℂ)) (1 / 2) \ {-(k : ℂ)} := ⟨hzb, hzne⟩
    have hev : (fun w : ℂ ↦ Complex.digamma w / Complex.Gamma w) =ᶠ[𝓝 z]
        fun w : ℂ ↦ -deriv invGamma w := by
      filter_upwards [hopen.mem_nhds hz_mem] with w hw
      have hw_nz := punctured_ball_nonpole k hw
      have hGw_diff := Complex.differentiableAt_Gamma w hw_nz
      have hGw_ne := Complex.Gamma_ne_zero hw_nz
      have hd := hGw_diff.hasDerivAt.inv hGw_ne
      change HasDerivAt invGamma _ w at hd
      rw [hd.deriv, Complex.digamma_def, logDeriv_apply]
      field_simp [hGw_ne]
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_fun_neg]
    exact congrArg Neg.neg (congrFun (iteratedDeriv_succ' (n := 2) (f := invGamma)) z).symm
  have hlim := (tendsto_digamma_cube_div_gamma_neg_nat k).congr'
    (invGamma_iteratedDeriv_three_nhdsNE_neg_nat k).symm
  exact hlim.congr' heq.symm

end

end Papers.arxiv_2301_06317
