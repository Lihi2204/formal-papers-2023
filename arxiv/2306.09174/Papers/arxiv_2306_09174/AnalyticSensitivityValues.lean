module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.AnalyticSensitivity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Analytic Sensitivity Indices: Exact Coefficients, Variances, and GSIs for `f_2`

Formalization of the exact mixed Hilbert-basis coefficients, Appendix A errata verifications,
exact `L²` norm, expectation, total variance, ANOVA term variances, and analytic global
sensitivity indices for the 4-dimensional synthetic test function `f_2` from Section 5.2
(`\label{sec:5.2}`, lines 937–954) and Appendix A (`\label{c:1}`, lines 1226–1262) of Potts &
Schröter, *ANOVA approximation with mixed tensor product basis on scattered points*
(`NFMT.tex`), built on
`Papers.«arxiv-2306.09174».AnalyticSensitivity`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Mixed coefficients and Appendix A errata for `f_2`**:
  `repr_nfmtF2Lp`, `erratum_appendix_c1_f2_coeff_sign`, `erratum_appendix_c1_f2_coeff_x3_factor`.
* **Exact `L²` norm, expectation, total variance, ANOVA variances, and analytic GSIs of `f_2`**:
  `norm_sq_nfmtF2Lp`, `probMean_nfmtF2Lp`, `probVariance_nfmtF2Lp`, `probVariance_nfmtF2Lp_pos`,
  `probVariance_anovaTerm_nfmtF2_0`, `probVariance_anovaTerm_nfmtF2_01`,
  `probVariance_anovaTerm_nfmtF2_02`, `probVariance_anovaTerm_nfmtF2_2`,
  `probVariance_anovaTerm_nfmtF2_zero_of_notMem`,
  `globalSensitivityIndex_nfmtF2_0`, `globalSensitivityIndex_nfmtF2_2`,
  `globalSensitivityIndex_nfmtF2_01`, `globalSensitivityIndex_nfmtF2_02`,
  `globalSensitivityIndex_nfmtF2_zero_of_notMem`.

## Source correspondence & errata

* `NFMT.tex`: `\label{sec:5.2}` (lines 937–954) and `\label{c:1}`
  (lines 1226–1262).
* **Erratum 1 (`\label{c:1}`, lines 1236–1237)**: `NFMT.tex` writes `-1/\pi^2 \mp \frac{5}{12}i`,
  whereas `4 c(h_1)` yields `+1/\pi^2` (`erratum_appendix_c1_f2_coeff_sign`).
* **Erratum 2 (`\label{c:1}`, line 1239)**: `NFMT.tex` omits `1/3` on
  `\sqrt{2}((-1)^{k_3} - 1)/(\pi^2 k_3^2)` (`erratum_appendix_c1_f2_coeff_x3_factor`).
* **Minor typos in `\label{c:1}`**: line 1183 (`(-1^k)`), line 1191 (dropped `i`), line 1198
  (stray `1\sqrt{2}`), lines 1209–1210 (`k_1` for `k_2`), line 1246 (`\|f_2\|_{L^2}` missing `2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_09174

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### Exact Mixed Coefficients, Norms, Variances, and Analytic GSIs of `f_2` -/

section AnalyticSensitivityValues

private lemma memLp_liftIco_one_zero {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp (AddCircle.liftIco (1 : ℝ) 0 f) 2 BasisKind.exp.measure := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hmeas : Measurable (AddCircle.liftIco (1 : ℝ) 0 f) := by
    change Measurable (f ∘ Subtype.val ∘ AddCircle.measurableEquivIco (1 : ℝ) 0)
    exact hf.measurable.comp
      (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2; exact hM _ ⟨hx.1, by linarith [hx.2]⟩

private lemma gExp4_eq_basis_combo :
    gExp4 = (-(Complex.I / 2)) • BasisKind.exp.hilbertBasis 1 +
      (Complex.I / 2) • BasisKind.exp.hilbertBasis (-1) := by
  rw [gExp4_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.hilbertBasis_eq_toLp,
    ← map_smul, ← map_smul, ← map_add]
  congr 1; ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    BasisKind.modeFun_exp, ContinuousMap.coe_mk]
  rw [show ((_root_.fourier (T := (1 : ℝ)) 1 x).im : ℂ) =
    -(Complex.I / 2) * _root_.fourier (T := (1 : ℝ)) 1 x +
      (Complex.I / 2) * star (_root_.fourier (T := (1 : ℝ)) 1 x) by
    apply Complex.ext <;> simp; ring, _root_.fourier_neg]; rfl

private def gExpPolyA : Lp ℂ 2 BasisKind.exp.measure := (4 : ℂ) • gExp3 - (4 : ℂ) • gExp2 + gExp1
private def gExpPolyB : Lp ℂ 2 BasisKind.exp.measure :=
  (10 : ℂ) • gExp3 - (10 : ℂ) • gExp2 + (5 / 2 : ℂ) • gExp1

private lemma ae_eq_liftIco_combo (a b c : ℂ) :
    ((a • gExp3 + b • gExp2 + c • gExp1 : Lp ℂ 2 BasisKind.exp.measure) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ a * (t : ℂ) ^ 2 + b * t + c) := by
  have hmem3 := memLp_liftIco_one_zero (f := fun t : ℝ ↦ ((t : ℂ) ^ 2)) (by fun_prop)
  have hmem2 := memLp_liftIco_one_zero (f := fun t : ℝ ↦ (t : ℂ)) (by fun_prop)
  rw [gExp3_def hmem3, gExp2_def hmem2, gExp1_def]
  filter_upwards [Lp.coeFn_add (a • hmem3.toLp _ + b • hmem2.toLp _)
      (c • ContinuousMap.toLp 2 BasisKind.exp.measure ℂ (1 : C(BasisKind.exp.Domain, ℂ))),
    Lp.coeFn_add (a • hmem3.toLp _) (b • hmem2.toLp _), Lp.coeFn_smul a (hmem3.toLp _),
    Lp.coeFn_smul b (hmem2.toLp _), Lp.coeFn_smul c (ContinuousMap.toLp 2 BasisKind.exp.measure ℂ
      (1 : C(BasisKind.exp.Domain, ℂ))), hmem3.coeFn_toLp, hmem2.coeFn_toLp,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.exp.measure
      (1 : C(BasisKind.exp.Domain, ℂ))] with x ha1 ha2 hs3 hs2 hs1 h3 h2 h1
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs3, hs2, hs1, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h3, h2, h1, ContinuousMap.one_apply]
  simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply, mul_one]

private lemma gExpPolyA_ae_eq :
    (gExpPolyA : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) := by
  rw [show gExpPolyA = (4 : ℂ) • gExp3 + (-4 : ℂ) • gExp2 + (1 : ℂ) • gExp1 by
    rw [gExpPolyA, sub_eq_add_neg, ← neg_smul, one_smul]]
  filter_upwards [ae_eq_liftIco_combo 4 (-4) 1] with x hx
  rw [hx]; simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
  push_cast; ring

private lemma gExpPolyB_ae_eq :
    (gExpPolyB : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (10 : ℂ) * ((t - 1 / 2 : ℝ) : ℂ) ^ 2) := by
  rw [show gExpPolyB = (10 : ℂ) • gExp3 + (-10 : ℂ) • gExp2 + (5 / 2 : ℂ) • gExp1 by
    rw [gExpPolyB, sub_eq_add_neg, ← neg_smul]]
  filter_upwards [ae_eq_liftIco_combo 10 (-10) (5 / 2)] with x hx
  rw [hx]; simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
  push_cast; ring

private def tensor2 (f0 f1 : Lp ℂ 2 BasisKind.exp.measure)
    (f2 f3 : Lp ℂ 2 BasisKind.cos.measure) : Lp ℂ 2 (mixedMeasure nfmtSig2) :=
  TauCeti.L2piMul fun j : Fin 4 ↦ match j with
    | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2 | ⟨3, _⟩ => f3

private lemma repr_tensor2 (f0 f1 : Lp ℂ 2 BasisKind.exp.measure)
    (f2 f3 : Lp ℂ 2 BasisKind.cos.measure) (k : MixedIndex nfmtSig2) :
    (mixedHilbertBasis nfmtSig2).repr (tensor2 f0 f1 f2 f3) k =
      BasisKind.exp.hilbertBasis.repr f0 (k 0) * BasisKind.exp.hilbertBasis.repr f1 (k 1) *
        BasisKind.cos.hilbertBasis.repr f2 (k 2) * BasisKind.cos.hilbertBasis.repr f3 (k 3) := by
  rw [tensor2, mixedHilbertBasis_repr_L2piMul, Fin.prod_univ_four]

private lemma inner_tensor2 (f0 f1 g0 g1 : Lp ℂ 2 BasisKind.exp.measure)
    (f2 f3 g2 g3 : Lp ℂ 2 BasisKind.cos.measure) :
    inner ℂ (tensor2 f0 f1 f2 f3) (tensor2 g0 g1 g2 g3) =
      inner ℂ f0 g0 * inner ℂ f1 g1 * inner ℂ f2 g2 * inner ℂ f3 g3 := by
  rw [tensor2, tensor2, TauCeti.inner_L2piMul, Fin.prod_univ_four]

private lemma nfmtF2Lp_eq_tensor_sum :
    nfmtF2Lp = tensor2 gExpPolyA gExp1 gCos2 gCos1 +
      tensor2 gExp4 gExpPolyB gCos1 gCos1 + tensor2 gExp1 gExp1 gCos3 gCos1 := by
  let tA := tensor2 gExpPolyA gExp1 gCos2 gCos1
  let tB := tensor2 gExp4 gExpPolyB gCos1 gCos1
  let tC := tensor2 gExp1 gExp1 gCos3 gCos1
  refine Lp.ext ?_
  have hg4 := gExp4_def ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.exp.measure _
  have hg1e := gExp1_def ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.exp.measure
    (1 : C(BasisKind.exp.Domain, ℂ))
  have hg1c := gCos1_def ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure
    (1 : C(BasisKind.cos.Domain, ℂ))
  have hg2c := gCos2_def ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure _
  have hg3c := gCos3_def ▸ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure _
  have q0 := Measure.quasiMeasurePreserving_eval (fun i ↦ (nfmtSig2 i).measure) 0
  have q1 := Measure.quasiMeasurePreserving_eval (fun i ↦ (nfmtSig2 i).measure) 1
  have q2 := Measure.quasiMeasurePreserving_eval (fun i ↦ (nfmtSig2 i).measure) 2
  have q3 := Measure.quasiMeasurePreserving_eval (fun i ↦ (nfmtSig2 i).measure) 3
  rw [nfmtF2Lp_def]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (mixedMeasure nfmtSig2) nfmtF2,
    Lp.coeFn_add (tA + tB) tC, Lp.coeFn_add tA tB, TauCeti.coeFn_L2piMul (𝕜 := ℂ) _,
    TauCeti.coeFn_L2piMul (𝕜 := ℂ) _, TauCeti.coeFn_L2piMul (𝕜 := ℂ) _,
    q0.tendsto_ae gExpPolyA_ae_eq, q0.tendsto_ae hg4, q0.tendsto_ae hg1e, q1.tendsto_ae hg1e,
    q1.tendsto_ae gExpPolyB_ae_eq, q2.tendsto_ae hg2c, q2.tendsto_ae hg1c, q2.tendsto_ae hg3c,
    q3.tendsto_ae hg1c] with x hf2 hadd1 hadd2 hta htb htc hx0A hx04 hx01 hx11 hx1B hx22 hx21
      hx23 hx31
  change (ContinuousMap.toLp 2 (mixedMeasure nfmtSig2) ℂ nfmtF2 : MixedDomain nfmtSig2 → ℂ) x =
    ((tA + tB + tC : Lp ℂ 2 _) : _ → ℂ) x
  rw [hf2, hadd1, Pi.add_apply, hadd2, Pi.add_apply]
  have htA : (tA : MixedDomain nfmtSig2 → ℂ) x = AddCircle.liftIco (1 : ℝ) 0
      (fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) ^ 2) (x 0) * ((x 2 : ℝ) : ℂ) := by
    change (TauCeti.L2piMul _ : MixedDomain nfmtSig2 → ℂ) x = _
    rw [hta, Fin.prod_univ_four]; dsimp only; rw [hx0A, hx11, hx22, hx31]; simp
  have htB : (tB : MixedDomain nfmtSig2 → ℂ) x = 10 * (((_root_.fourier (T := (1 : ℝ)) 1
      (x 0)).im : ℝ) : ℂ) * AddCircle.liftIco (1 : ℝ) 0
      (fun t : ℝ ↦ ((t - 1 / 2 : ℝ) : ℂ) ^ 2) (x 1) := by
    change (TauCeti.L2piMul _ : MixedDomain nfmtSig2 → ℂ) x = _
    rw [htb, Fin.prod_univ_four]; dsimp only; rw [hx04, hx1B, hx21, hx31]
    simp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply,
      ContinuousMap.coe_one, Pi.one_apply, ContinuousMap.coe_mk]; ring
  have htC : (tC : MixedDomain nfmtSig2 → ℂ) x = Complex.exp ((x 2 : ℝ) : ℂ) := by
    change (TauCeti.L2piMul _ : MixedDomain nfmtSig2 → ℂ) x = _
    rw [htc, Fin.prod_univ_four]; dsimp only; rw [hx01, hx11, hx23, hx31, ← Complex.ofReal_exp]
    simp
  rw [htA, htB, htC, nfmtF2_apply]

private lemma repr_gExpPoly_aux (a b c : ℂ) (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr (a • gExp3 + b • gExp2 + c • gExp1) k =
      if k = 0 then a / 3 + b / 2 + c
      else a / (2 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) +
        (a + b) / (2 * (Real.pi : ℂ) * (k : ℂ)) * Complex.I := by
  rw [map_add, map_add, map_smul, map_smul, map_smul, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul,
    lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, repr_gExp1]
  by_cases hk : k = 0
  · subst hk; rw [repr_gExp3_zero, repr_gExp2_zero]; simp; ring
  · rw [repr_gExp3_of_ne_zero hk, repr_gExp2_of_ne_zero hk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; ring

private lemma repr_gExpPolyA (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr gExpPolyA k =
      if k = 0 then 1 / 3 else 2 / ((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
  rw [show gExpPolyA = (4 : ℂ) • gExp3 + (-4 : ℂ) • gExp2 + (1 : ℂ) • gExp1 by
    rw [gExpPolyA, sub_eq_add_neg, ← neg_smul, one_smul], repr_gExpPoly_aux]
  split_ifs <;> ring

private lemma repr_gExpPolyB (k : ℤ) :
    BasisKind.exp.hilbertBasis.repr gExpPolyB k =
      if k = 0 then 5 / 6 else 5 / ((Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
  rw [show gExpPolyB = (10 : ℂ) • gExp3 + (-10 : ℂ) • gExp2 + (5 / 2 : ℂ) • gExp1 by
    rw [gExpPolyB, sub_eq_add_neg, ← neg_smul], repr_gExpPoly_aux]
  split_ifs <;> ring

/-- Exact closed-form mixed Hilbert-basis coefficients `c_{\mathbf{k}}^{\mathbf{d}_2}(f_2)` for
all `k : MixedIndex nfmtSig2`. -/
theorem repr_nfmtF2Lp (k : MixedIndex nfmtSig2) :
    (mixedHilbertBasis nfmtSig2).repr nfmtF2Lp k =
      if k = 0 then (Real.exp 1 : ℂ) - 5 / 6
      else if k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 then
        1 / (Real.pi : ℂ) ^ 2 - (5 / 12 : ℂ) * Complex.I
      else if k 0 = -1 ∧ k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 then
        1 / (Real.pi : ℂ) ^ 2 + (5 / 12 : ℂ) * Complex.I
      else if k 1 = 0 ∧ k 2 = 0 ∧ k 3 = 0 ∧ 2 ≤ Int.natAbs (k 0) then
        1 / ((Real.pi : ℂ) ^ 2 * (k 0 : ℂ) ^ 2)
      else if k 0 = 0 ∧ k 1 = 0 ∧ k 3 = 0 ∧ k 2 ≠ 0 then
        (1 / 3 : ℂ) * Real.sqrt 2 *
            (((-1 : ℂ) ^ (k 2) - 1) / ((Real.pi : ℂ) ^ 2 * (k 2 : ℂ) ^ 2)) +
          Real.sqrt 2 *
            (((-1 : ℂ) ^ (k 2) * Real.exp 1 - 1) / ((Real.pi : ℂ) ^ 2 * (k 2 : ℂ) ^ 2 + 1))
      else if k 0 = 1 ∧ k 1 ≠ 0 ∧ k 2 = 0 ∧ k 3 = 0 then
        -(5 / (2 * (Real.pi : ℂ) ^ 2 * (k 1 : ℂ) ^ 2)) * Complex.I
      else if k 0 = -1 ∧ k 1 ≠ 0 ∧ k 2 = 0 ∧ k 3 = 0 then
        (5 / (2 * (Real.pi : ℂ) ^ 2 * (k 1 : ℂ) ^ 2)) * Complex.I
      else if k 0 ≠ 0 ∧ k 2 ≠ 0 ∧ k 1 = 0 ∧ k 3 = 0 then
        2 * Real.sqrt 2 * ((-1 : ℂ) ^ (k 2) - 1) /
          ((Real.pi : ℂ) ^ 4 * (k 0 : ℂ) ^ 2 * (k 2 : ℂ) ^ 2)
      else 0 := by
  rw [nfmtF2Lp_eq_tensor_sum, map_add, map_add, lp.coeFn_add, lp.coeFn_add, Pi.add_apply,
    Pi.add_apply, repr_tensor2, repr_tensor2, repr_tensor2]
  let k0 : ℤ := k 0; let k1 : ℤ := k 1; let k2 : ℕ := k 2; let k3 : ℕ := k 3
  change BasisKind.exp.hilbertBasis.repr gExpPolyA k0 * BasisKind.exp.hilbertBasis.repr gExp1 k1 *
        BasisKind.cos.hilbertBasis.repr gCos2 k2 * BasisKind.cos.hilbertBasis.repr gCos1 k3 +
      BasisKind.exp.hilbertBasis.repr gExp4 k0 * BasisKind.exp.hilbertBasis.repr gExpPolyB k1 *
        BasisKind.cos.hilbertBasis.repr gCos1 k2 * BasisKind.cos.hilbertBasis.repr gCos1 k3 +
      BasisKind.exp.hilbertBasis.repr gExp1 k0 * BasisKind.exp.hilbertBasis.repr gExp1 k1 *
        BasisKind.cos.hilbertBasis.repr gCos3 k2 * BasisKind.cos.hilbertBasis.repr gCos1 k3 = _
  rw [repr_gCos1 k3, repr_gCos1 k2, repr_gExp1 k1, repr_gExp1 k0, repr_gExp4 k0,
    repr_gExpPolyA k0, repr_gExpPolyB k1]
  by_cases hk3 : k3 = 0
  · by_cases hk1 : k1 = 0
    · by_cases hk2 : k2 = 0
      · by_cases hk0 : k0 = 0
        · have hk_zero : k = 0 := by
            ext j; fin_cases j <;> simp [k0, k1, k2, k3, hk0, hk1, hk2, hk3]
          rw [hk0, hk1, hk2, hk3, repr_gCos2_zero, repr_gCos3_zero]
          simp only [hk_zero, ↓reduceIte]; norm_num; ring
        · have hk_ne : k ≠ 0 := fun h ↦ hk0 (congrFun h 0)
          rw [hk1, hk2, hk3, repr_gCos2_zero]
          by_cases hk0_1 : k0 = 1
          · simp only [hk_ne, ↓reduceIte, hk0_1, hk1, hk2, hk3, k0, k1, k2, k3, and_self]; norm_num
            ring
          · by_cases hk0_m1 : k0 = -1
            · simp only [hk_ne, ↓reduceIte, hk0_m1, hk1, hk2, hk3, k0, k1, k2, k3, and_self,
                Int.reduceNeg]; norm_num; ring
            · have hge2 : 2 ≤ Int.natAbs k0 := by omega
              simp only [hk_ne, ↓reduceIte, hk0, hk0_1, hk0_m1, hk1, hk2, hk3, hge2, k0, k1, k2,
                k3, and_self, false_and]; ring
      · rw [hk1, hk3, repr_gCos2_of_ne_zero hk2, repr_gCos3_of_ne_zero hk2]
        by_cases hk0 : k0 = 0
        · simp only [show k ≠ 0 from fun h ↦ hk2 (congrFun h 2), ↓reduceIte, hk0, hk1, hk2, hk3,
            k0, k1, k2, k3, ne_eq, not_false_eq_true, and_self, false_and, and_false]; ring
        · simp only [show k ≠ 0 from fun h ↦ hk0 (congrFun h 0), ↓reduceIte, hk0, hk1, hk2, hk3,
            k0, k1, k2, k3, ne_eq, not_false_eq_true, and_self, false_and, and_false]; ring
    · have hk_ne : k ≠ 0 := fun h ↦ hk1 (congrFun h 1)
      by_cases hk2 : k2 = 0
      · by_cases hk0_1 : k0 = 1
        · simp only [hk_ne, ↓reduceIte, hk0_1, hk1, hk2, hk3, k0, k1, k2, k3, ne_eq,
            not_false_eq_true, and_self, false_and]; norm_num; ring
        · by_cases hk0_m1 : k0 = -1
          · simp only [hk_ne, ↓reduceIte, hk0_m1, hk1, hk2, hk3, k0, k1, k2, k3, ne_eq,
              not_false_eq_true, and_self, false_and, Int.reduceNeg]; norm_num; ring
          · simp only [hk_ne, ↓reduceIte, hk0_1, hk0_m1, hk1, hk2, hk3, k0, k1, k2, k3, ne_eq,
              not_false_eq_true, false_and, and_false]; ring
      · simp only [hk_ne, ↓reduceIte, hk1, hk2, hk3, k0, k1, k2, k3, ne_eq, false_and,
          and_false]; ring
  · simp only [show k ≠ 0 from fun h ↦ hk3 (congrFun h 3), ↓reduceIte, hk3, k0, k1, k2, k3,
      and_false, false_and]; ring

/-- Sign verification at `(1, 0, 0, 0)`: the true mixed coefficient of `nfmtF2Lp` equals
`1/\pi^2 - \frac{5}{12}\mathrm{i}`, not `-1/\pi^2 - \frac{5}{12}\mathrm{i}`. -/
theorem erratum_appendix_c1_f2_coeff_sign :
    (mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (mixedIndex2 1 0 0 0) ≠
      -(1 / (Real.pi : ℂ) ^ 2) - (5 / 12 : ℂ) * Complex.I := by
  rw [repr_nfmtF2Lp]
  have hne0 : mixedIndex2 1 0 0 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp at h0
  simp only [hne0, ↓reduceIte, mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two,
    mixedIndex2_three, and_self]
  intro heq
  have h2 : (2 : ℂ) / (Real.pi : ℂ) ^ 2 = 0 := by linear_combination heq
  have hpi : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact two_ne_zero ((div_eq_zero_iff.mp h2).resolve_right hpi)

/-- Coefficient verification at `(0, 0, 1, 0)`: the true mixed coefficient of `nfmtF2Lp`
carries the `1/3` factor on `\sqrt{2}((-1)^1 - 1)/\pi^2`. -/
theorem erratum_appendix_c1_f2_coeff_x3_factor :
    (mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (mixedIndex2 0 0 1 0) ≠
      (Real.sqrt 2 : ℂ) *
          (((-1 : ℂ) ^ (1 : ℕ) - 1) / ((Real.pi : ℂ) ^ 2 * (1 : ℂ) ^ 2)) +
        (Real.sqrt 2 : ℂ) *
          (((-1 : ℂ) ^ (1 : ℕ) * Real.exp 1 - 1) / ((Real.pi : ℂ) ^ 2 * (1 : ℂ) ^ 2 + 1)) := by
  rw [repr_nfmtF2Lp]
  have hne0 : mixedIndex2 0 0 1 0 ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp at h2
  simp only [hne0, ↓reduceIte, mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two,
    mixedIndex2_three, zero_ne_one, Nat.cast_one, one_pow, mul_one, ne_eq, one_ne_zero,
    not_false_eq_true, and_true, and_false, false_and, Int.reduceNeg, Int.natAbs_zero]
  norm_num

/-! #### Exact `L²` Norm, Variance, ANOVA Term Variances, and Analytic GSIs of `f_2` -/

private lemma inner_self_liftIco_real (p : Lp ℂ 2 BasisKind.exp.measure) (f : ℝ → ℝ)
    (hp : (p : AddCircle (1 : ℝ) → ℂ) =ᵐ[BasisKind.exp.measure]
      AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ (f t : ℂ))) :
    inner ℂ p p = ((∫ t in (0 : ℝ)..1, f t ^ 2 : ℝ) : ℂ) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  rw [L2.inner_def]
  have heq : ∫ x, inner ℂ (p x) (p x) ∂BasisKind.exp.measure = ∫ x : AddCircle (1 : ℝ),
      ((AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f t ^ 2) x : ℝ) : ℂ)
        ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [hp] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply]
    dsimp only [AddCircle.liftIco, Set.domRestrict_apply, Function.comp_apply]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
  rw [heq, AddCircle.integral_haarAddCircle_one_eq_intervalIntegral]
  have hint : ∫ t in (0 : ℝ)..1,
      ((AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ ↦ f t ^ 2) (t : AddCircle (1 : ℝ)) : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, ((f t ^ 2 : ℝ) : ℂ) := intervalIntegral.integral_congr_Ioo_of_le
    zero_le_one fun t ht ↦ by rw [AddCircle.liftIco_zero_coe_apply (Set.Ioo_subset_Ico_self ht)]
  rw [hint, intervalIntegral.integral_ofReal]

private lemma inner_cos_real (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℂ (ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
        { toFun := fun x : unitInterval ↦ (f x : ℂ), continuous_toFun := by fun_prop })
      (ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
        { toFun := fun x : unitInterval ↦ (g x : ℂ), continuous_toFun := by fun_prop }) =
      ((∫ t in (0 : ℝ)..1, f t * g t : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℂ ((ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
          { toFun := fun y : unitInterval ↦ (f y : ℂ), continuous_toFun := by fun_prop }) x)
        ((ContinuousMap.toLp 2 BasisKind.cos.measure ℂ
          { toFun := fun y : unitInterval ↦ (g y : ℂ), continuous_toFun := by fun_prop }) x)
        ∂BasisKind.cos.measure =
      ∫ x : unitInterval, ((f x * g x : ℝ) : ℂ) ∂unitInterval.unitUniformMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure
        { toFun := fun y : unitInterval ↦ (f y : ℂ), continuous_toFun := by fun_prop },
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) BasisKind.cos.measure
        { toFun := fun y : unitInterval ↦ (g y : ℂ), continuous_toFun := by fun_prop }]
      with x hx1 hx2
    rw [hx1, hx2]; simp [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [h1, unitInterval.integral_unitUniformMeasure]
  have heq : ∫ t in (0 : ℝ)..1, ((f (Set.projIcc 0 1 zero_le_one t) *
        g (Set.projIcc 0 1 zero_le_one t) : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1, ((f t * g t : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; rw [Set.projIcc_of_mem zero_le_one ht]
  rw [heq, intervalIntegral.integral_ofReal]

/-- Exact squared `L²` norm of `nfmtF2Lp`: `‖nfmtF2Lp‖^2 = 103/120 + e^2 / 2`. -/
theorem norm_sq_nfmtF2Lp : ‖nfmtF2Lp‖ ^ 2 = 103 / 120 + (Real.exp 1) ^ 2 / 2 := by
  have hg1e_eq : gExp1 = BasisKind.exp.hilbertBasis 0 := by
    rw [gExp1_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.modeFun_zero]
  have hg1e : inner ℂ gExp1 gExp1 = 1 := by
    rw [hg1e_eq, orthonormal_iff_ite.mp BasisKind.exp.hilbertBasis.orthonormal 0 0]; simp
  have hg1c : inner ℂ gCos1 gCos1 = 1 := by
    have h : gCos1 = BasisKind.cos.hilbertBasis 0 := by
      rw [gCos1_def, BasisKind.hilbertBasis_eq_toLp, BasisKind.modeFun_zero]
    rw [h, orthonormal_iff_ite.mp BasisKind.cos.hilbertBasis.orthonormal 0 0]; simp
  have hg41 : inner ℂ gExp4 gExp1 = 0 := by
    rw [gExp4_eq_basis_combo, hg1e_eq, inner_add_left, inner_smul_left, inner_smul_left,
      orthonormal_iff_ite.mp BasisKind.exp.hilbertBasis.orthonormal 1 0,
      orthonormal_iff_ite.mp BasisKind.exp.hilbertBasis.orthonormal (-1) 0]; simp
  have hg44 : inner ℂ gExp4 gExp4 = (1 / 2 : ℂ) := by
    have ho := orthonormal_iff_ite.mp BasisKind.exp.hilbertBasis.orthonormal
    rw [gExp4_eq_basis_combo]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, ho, map_div₀,
      map_neg, Complex.conj_I, map_ofNat, ↓reduceIte, show (-1 : ℤ) = 1 ↔ False by decide,
      show (1 : ℤ) = -1 ↔ False by decide]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (norm := ring) (-1 / 2 : ℂ) * hi2
  have hgA1 : inner ℂ gExpPolyA gExp1 = (1 / 3 : ℂ) := by
    rw [hg1e_eq, show inner ℂ gExpPolyA (BasisKind.exp.hilbertBasis 0) =
      star (inner ℂ (BasisKind.exp.hilbertBasis 0) gExpPolyA) from (inner_conj_symm _ _).symm,
      ← HilbertBasis.repr_apply_apply, repr_gExpPolyA]
    simp [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num]
  have hgA4 : inner ℂ gExpPolyA gExp4 = 0 := by
    rw [gExp4_eq_basis_combo, inner_add_right, inner_smul_right, inner_smul_right,
      show inner ℂ gExpPolyA (BasisKind.exp.hilbertBasis 1) =
        star (inner ℂ (BasisKind.exp.hilbertBasis 1) gExpPolyA) from (inner_conj_symm _ _).symm,
      show inner ℂ gExpPolyA (BasisKind.exp.hilbertBasis (-1)) =
        star (inner ℂ (BasisKind.exp.hilbertBasis (-1)) gExpPolyA) from (inner_conj_symm _ _).symm,
      ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, repr_gExpPolyA,
      repr_gExpPolyA]; simp
  have hgAA : inner ℂ gExpPolyA gExpPolyA = (1 / 5 : ℂ) := by
    rw [inner_self_liftIco_real gExpPolyA (fun t : ℝ ↦ (2 * t - 1) ^ 2)
        (by filter_upwards [gExpPolyA_ae_eq] with x hx; rw [hx]; simp [AddCircle.liftIco]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t : ℝ ↦ ((2 * t - 1) ^ 2) ^ 2)
        (fun t _ ↦ ((((((hasDerivAt_id t).const_mul 2).sub_const 1).pow 5).div_const
          10).congr_deriv (by simp; ring)))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hgBB : inner ℂ gExpPolyB gExpPolyB = (5 / 4 : ℂ) := by
    rw [inner_self_liftIco_real gExpPolyB (fun t : ℝ ↦ 10 * (t - 1 / 2) ^ 2)
        (by filter_upwards [gExpPolyB_ae_eq] with x hx; rw [hx]; simp [AddCircle.liftIco]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f' := fun t : ℝ ↦ (10 * (t - 1 / 2) ^ 2) ^ 2)
        (fun t _ ↦ (((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 5).const_mul
          20).congr_deriv (by simp; ring)))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hgC22 : inner ℂ gCos2 gCos2 = (1 / 3 : ℂ) := by
    rw [gCos2_def, inner_cos_real (fun t : ℝ ↦ t) (fun t : ℝ ↦ t) continuous_id continuous_id,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t : ℝ ↦ t * t)
        (fun t _ ↦ (((hasDerivAt_id t).pow 3).div_const 3).congr_deriv (by simp [sq]))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hgC23 : inner ℂ gCos2 gCos3 = (1 : ℂ) := by
    rw [gCos2_def, gCos3_def,
      inner_cos_real (fun t : ℝ ↦ t) Real.exp continuous_id Real.continuous_exp,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun t : ℝ ↦ t * Real.exp t)
        (fun t _ ↦ ((((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)).congr_deriv
          (by simp; ring)))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
  have hgC33 : inner ℂ gCos3 gCos3 = (((Real.exp 1) ^ 2 - 1) / 2 : ℂ) := by
    rw [gCos3_def, inner_cos_real Real.exp Real.exp Real.continuous_exp Real.continuous_exp,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.exp (2 * s) / 2) (f' := fun t : ℝ ↦ Real.exp t * Real.exp t)
        (fun t _ ↦ by
          refine (((Real.hasDerivAt_exp (2 * t)).comp t
            (by simpa using (hasDerivAt_id t).const_mul 2)).div_const 2).congr_deriv ?_
          rw [← Real.exp_add, two_mul]; ring)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), mul_one, mul_zero, Real.exp_zero,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; push_cast; ring
  have hg1A : inner ℂ gExp1 gExpPolyA = (1 / 3 : ℂ) := by
    rw [← inner_conj_symm, hgA1, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  have hg14 : inner ℂ gExp1 gExp4 = 0 := by rw [← inner_conj_symm, hg41, map_zero]
  have hg4A : inner ℂ gExp4 gExpPolyA = 0 := by rw [← inner_conj_symm, hgA4, map_zero]
  have hgC32 : inner ℂ gCos3 gCos2 = 1 := by rw [← inner_conj_symm, hgC23, map_one]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) nfmtF2Lp, nfmtF2Lp_eq_tensor_sum]
  have hsum_inner :
      inner ℂ (tensor2 gExpPolyA gExp1 gCos2 gCos1 + tensor2 gExp4 gExpPolyB gCos1 gCos1 +
          tensor2 gExp1 gExp1 gCos3 gCos1)
        (tensor2 gExpPolyA gExp1 gCos2 gCos1 + tensor2 gExp4 gExpPolyB gCos1 gCos1 +
          tensor2 gExp1 gExp1 gCos3 gCos1) = ((103 / 120 + (Real.exp 1) ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_tensor2, hgAA, hgBB, hg1e, hg1c, hgC22,
      hgC23, hgC32, hgC33, hgA1, hg1A, hgA4, hg4A, hg41, hg14, hg44]; push_cast; ring
  rw [hsum_inner, RCLike.re_to_complex, Complex.ofReal_re]

/-- Expectation of `nfmtF2Lp`: `\mathbb{E}[f_2] = e - 5/6`. -/
theorem probMean_nfmtF2Lp :
    probMean (mixedMeasure nfmtSig2) nfmtF2Lp = (Real.exp 1 : ℂ) - 5 / 6 := by
  rw [← repr_piHilbertBasis_zero_eq_probMean (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) (fun j ↦ (nfmtSig2 j).hilbertBasis_zero_ae_one),
    ← mixedHilbertBasis_def, repr_nfmtF2Lp]
  simp

/-- Exact total variance of `nfmtF2Lp`: `\sigma^2(f_2) = 59/360 + \frac{5}{3}e - e^2/2`. -/
theorem probVariance_nfmtF2Lp :
    probVariance (mixedMeasure nfmtSig2) nfmtF2Lp =
      59 / 360 + (5 / 3) * Real.exp 1 - (Real.exp 1) ^ 2 / 2 := by
  rw [probVariance_eq_norm_sq_sub_norm_probMean_sq, norm_sq_nfmtF2Lp, probMean_nfmtF2Lp]
  rw [show ‖(Real.exp 1 : ℂ) - 5 / 6‖ ^ 2 = (Real.exp 1 - 5 / 6) ^ 2 by
    rw [show (Real.exp 1 : ℂ) - 5 / 6 = ((Real.exp 1 - 5 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.sq_norm, Complex.normSq_ofReal, sq]]; ring

/-- Total variance of `nfmtF2Lp` is strictly positive. -/
theorem probVariance_nfmtF2Lp_pos : 0 < probVariance (mixedMeasure nfmtSig2) nfmtF2Lp := by
  rw [probVariance_nfmtF2Lp]; nlinarith [Real.exp_one_gt_two, Real.exp_one_lt_three]

private lemma hasSum_int_inv_pow_four :
    HasSum (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 4) (Real.pi ^ 4 / 45) := by
  have h1 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℤ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    simpa only [Int.cast_natCast] using hasSum_zeta_four
  have h2 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((-n : ℤ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    rw [show (fun n : ℕ ↦ (1 : ℝ) / ((-n : ℤ) : ℝ) ^ 4) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℤ) : ℝ) ^ 4 by ext n; rw [Int.cast_neg]; ring]; exact h1
  have h := HasSum.of_nat_of_neg (f := fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 4) h1 h2
  rw [show Real.pi ^ 4 / 90 + Real.pi ^ 4 / 90 - (1 : ℝ) / ((0 : ℤ) : ℝ) ^ 4 = Real.pi ^ 4 / 45
    by norm_num; ring] at h; exact h

private lemma hasSum_odd_nat_inv_pow_four :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 96) := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 4
  have hsumm : Summable f := hasSum_zeta_four.summable
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hsumm.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hsumm.comp_injective fun a b hab ↦ by omega
  have hsum_even : ∑' k : ℕ, f (2 * k) = Real.pi ^ 4 / 1440 := by
    rw [show (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦ (1 / 16 : ℝ) * f k by
      ext k; dsimp [f]; push_cast; ring, tsum_mul_left, hasSum_zeta_four.tsum_eq]; ring
  have hsplit := tsum_even_add_odd heven hodd
  rw [hsum_even, hasSum_zeta_four.tsum_eq] at hsplit
  have h := hodd.hasSum; rw [show ∑' k : ℕ, f (2 * k + 1) = Real.pi ^ 4 / 96 by linarith] at h
  exact h

private lemma tsum_subtype_eq_of_hasSum {α : Type*} {p : α → Prop} {g : α → ℝ} {s : ℝ}
    (hsupp : ∀ a, ¬ p a → g a = 0) (hs : HasSum g s) : ∑' a : {a : α // p a}, g a.1 = s :=
  ((hasSum_subtype_iff_of_support_subset (fun a ha ↦ by
    by_contra hpa; exact ha (hsupp a hpa))).mpr hs).tsum_eq

private lemma hasSum_one_or_neg_one :
    HasSum (fun m : ℤ ↦ if m = 1 ∨ m = -1 then (1 : ℝ) else 0) 2 := by
  have h := (hasSum_ite_eq (1 : ℤ) (1 : ℝ)).add (hasSum_ite_eq (-1 : ℤ) (1 : ℝ))
  rw [show (fun m : ℤ ↦ (if m = 1 then (1 : ℝ) else 0) + (if m = -1 then 1 else 0)) =
    fun m : ℤ ↦ if m = 1 ∨ m = -1 then (1 : ℝ) else 0 by
    ext m; by_cases h1 : m = 1 <;> by_cases h2 : m = -1 <;> simp_all] at h
  norm_num at h; exact h

private lemma summable_mul_of_nonneg {α β : Type*} {f1 : α → ℝ} {f2 : β → ℝ}
    (hf1 : Summable f1) (hf2 : Summable f2) (h1 : ∀ a, 0 ≤ f1 a) (h2 : ∀ b, 0 ≤ f2 b) :
    Summable (fun p : α × β ↦ f1 p.1 * f2 p.2) :=
  summable_mul_of_summable_norm (by simpa only [Real.norm_of_nonneg (h1 _)] using hf1)
    (by simpa only [Real.norm_of_nonneg (h2 _)] using hf2)

private lemma norm_sq_re_add_im (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

private lemma hasSum_int_div_pi4 (c : ℝ) :
    HasSum (fun m : ℤ ↦ c / (Real.pi ^ 4 * (m : ℝ) ^ 4)) (c / 45) := by
  have hmul := hasSum_int_inv_pow_four.mul_left (c / Real.pi ^ 4)
  rw [show (fun m : ℤ ↦ c / Real.pi ^ 4 * ((1 : ℝ) / (m : ℝ) ^ 4)) =
      fun m : ℤ ↦ c / (Real.pi ^ 4 * (m : ℝ) ^ 4) by ext m; ring,
    show c / Real.pi ^ 4 * (Real.pi ^ 4 / 45) = c / 45 by
      field_simp [pow_ne_zero 4 Real.pi_ne_zero]] at hmul
  exact hmul

private lemma coeffSupp_eq_zero_of_not_mem {k : MixedIndex nfmtSig2} {u : Finset (Fin 4)}
    (hk : Function.coeffSupp k = u) (j : Fin 4) (hj : j ∉ u) : 0 = k j :=
  (not_not.mp ((Function.mem_coeffSupp_iff k j).not.mp (hk ▸ hj))).symm

private lemma probVariance_anovaTerm_nfmtF2_eq {β : Type*} (u : Finset (Fin 4)) (hu : u ≠ ∅)
    (e : {k : MixedIndex nfmtSig2 // Function.coeffSupp k = u} ≃ β) (g : β → ℝ)
    (hg : ∀ b, ‖(mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (e.symm b).1‖ ^ 2 = g b)
    {s : ℝ} (hs : ∑' b, g b = s) :
    probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) u nfmtF2Lp) = s := by
  rw [probVariance_anovaTerm_of_ne_empty _ _ (fun j ↦ (nfmtSig2 j).hilbertBasis_zero_ae_one) hu,
    norm_sq_anovaTerm_eq_tsum, ← mixedHilbertBasis_def, ← e.symm.tsum_eq]
  simp_rw [hg]; exact hs

/-- Variance of the `{0}` ANOVA term of `nfmtF2Lp`: `\sigma^2(f_{\{1\}}) = 133/360`. -/
theorem probVariance_anovaTerm_nfmtF2_0 :
    probVariance (mixedMeasure nfmtSig2)
        (anovaTerm (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
          {0} nfmtF2Lp) = 133 / 360 := by
  let e : {k : MixedIndex nfmtSig2 // Function.coeffSupp k = {0}} ≃ {m : ℤ // m ≠ 0} :=
    { toFun := fun k ↦ ⟨k.1 0, fun h ↦ (Function.mem_coeffSupp_iff k.1 0).mp (by rw [k.2]; simp) h⟩
      invFun := fun m ↦ ⟨mixedIndex2 m.1 0 0 0, by ext j; fin_cases j <;> simp [m.2]⟩
      left_inv := fun k ↦ by
        ext j; fin_cases j
        · rfl
        · exact coeffSupp_eq_zero_of_not_mem k.2 1 (by decide)
        · exact coeffSupp_eq_zero_of_not_mem k.2 2 (by decide)
        · exact coeffSupp_eq_zero_of_not_mem k.2 3 (by decide)
      right_inv := fun m ↦ by ext; rfl }
  let f : ℤ → ℝ := fun m ↦ (if m = 1 ∨ m = -1 then (25 / 144 : ℝ) else 0) +
    (if m = 0 then (0 : ℝ) else 1 / (Real.pi ^ 4 * (m : ℝ) ^ 4))
  have hterm : ∀ m : {m : ℤ // m ≠ 0},
      ‖(mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (e.symm m).1‖ ^ 2 = f m.1 := by
    intro m; dsimp [e, f]; rw [repr_nfmtF2Lp]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h0 ↦ m.2 (congrFun h0 0))]
    by_cases hm1 : m.1 = 1
    · simp only [mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two, mixedIndex2_three, hm1,
        and_self, ↓reduceIte, true_or, one_ne_zero]
      rw [show (1 / (Real.pi : ℂ) ^ 2 - (5 / 12 : ℂ) * Complex.I) = ((1 / Real.pi ^ 2 : ℝ) : ℂ) +
        ((-5 / 12 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_sq_re_add_im]; ring
    · by_cases hmm1 : m.1 = -1
      · simp only [mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two, mixedIndex2_three, hmm1,
          and_self, or_true, Int.reduceNeg, ↓reduceIte,
          show ((-1 : ℤ) = 1 ∧ True) ↔ False by decide]
        rw [show (1 / (Real.pi : ℂ) ^ 2 + (5 / 12 : ℂ) * Complex.I) = ((1 / Real.pi ^ 2 : ℝ) : ℂ) +
          ((5 / 12 : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_sq_re_add_im]; norm_num; ring
      · have hge2 : 2 ≤ Int.natAbs m.1 := by have := m.2; omega
        simp only [mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two, mixedIndex2_three, hm1,
          hmm1, m.2, hge2, and_self, false_and, ↓reduceIte, or_self, zero_add]
        rw [show (1 / ((Real.pi : ℂ) ^ 2 * (m.1 : ℂ) ^ 2)) = ((1 / (Real.pi ^ 2 * (m.1 : ℝ) ^ 2) :
          ℝ) : ℂ) + (0 : ℝ) * Complex.I by push_cast; ring, norm_sq_re_add_im]; ring
  have hf_fin : HasSum (fun m : ℤ ↦ if m = 1 ∨ m = -1 then (25 / 144 : ℝ) else 0) (25 / 72) := by
    have hmul := hasSum_one_or_neg_one.mul_left (25 / 144 : ℝ)
    rw [show (fun m : ℤ ↦ (25 / 144 : ℝ) * if m = 1 ∨ m = -1 then (1 : ℝ) else 0) =
      fun m : ℤ ↦ if m = 1 ∨ m = -1 then (25 / 144 : ℝ) else 0 by ext m; split_ifs <;> simp,
      show (25 / 144 : ℝ) * 2 = 25 / 72 by norm_num] at hmul; exact hmul
  have hf_tail : HasSum (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else 1 / (Real.pi ^ 4 * (m : ℝ) ^ 4))
      (1 / 45) := by
    have h := hasSum_int_div_pi4 1
    rw [show (fun m : ℤ ↦ (1 : ℝ) / (Real.pi ^ 4 * (m : ℝ) ^ 4)) =
      fun m : ℤ ↦ if m = 0 then (0 : ℝ) else 1 / (Real.pi ^ 4 * (m : ℝ) ^ 4) by
      ext m; by_cases hm : m = 0 <;> simp [hm]] at h; exact h
  refine probVariance_anovaTerm_nfmtF2_eq {0} (by decide) e (fun m ↦ f m.1) hterm ?_
  rw [tsum_subtype_eq_of_hasSum (fun m hm ↦ by simp [not_not.mp hm]) (hf_fin.add hf_tail)]; norm_num

/-- Variance of the `{0, 1}` ANOVA term of `nfmtF2Lp`: `\sigma^2(f_{\{1,2\}}) = 5/18`. -/
theorem probVariance_anovaTerm_nfmtF2_01 :
    probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) {0, 1} nfmtF2Lp) = 5 / 18 := by
  let e : {k : MixedIndex nfmtSig2 // Function.coeffSupp k = {0, 1}} ≃
      {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    { toFun := fun k ↦ ⟨(k.1 0, k.1 1), (Function.mem_coeffSupp_iff k.1 0).mp (by rw [k.2]; decide),
        (Function.mem_coeffSupp_iff k.1 1).mp (by rw [k.2]; decide)⟩
      invFun := fun p ↦ ⟨mixedIndex2 p.1.1 p.1.2 0 0, by ext j; fin_cases j <;> simp [p.2.1, p.2.2]⟩
      left_inv := fun k ↦ by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact coeffSupp_eq_zero_of_not_mem k.2 2 (by decide)
        · exact coeffSupp_eq_zero_of_not_mem k.2 3 (by decide)
      right_inv := fun p ↦ by ext <;> rfl }
  let f1 : ℤ → ℝ := fun m ↦ if m = 1 ∨ m = -1 then 1 else 0
  let f2 : ℤ → ℝ := fun n ↦ 25 / (4 * Real.pi ^ 4 * (n : ℝ) ^ 4)
  have hterm : ∀ p : {p : ℤ × ℤ // p.1 ≠ 0 ∧ p.2 ≠ 0},
      ‖(mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (e.symm p).1‖ ^ 2 = f1 p.1.1 * f2 p.1.2 := by
    intro p; dsimp [e, f1, f2]; rw [repr_nfmtF2Lp]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (fun h0 ↦ p.2.1 (congrFun h0 0))]
    by_cases hp1 : p.1.1 = 1
    · simp only [mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two, mixedIndex2_three, hp1,
        p.2.2, ne_eq, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, true_or,
        one_mul]
      rw [show -(5 / (2 * (Real.pi : ℂ) ^ 2 * (p.1.2 : ℂ) ^ 2)) * Complex.I = ((0 : ℝ) : ℂ) +
        (-(5 / (2 * Real.pi ^ 2 * (p.1.2 : ℝ) ^ 2)) : ℝ) * Complex.I by push_cast; ring,
        norm_sq_re_add_im]; ring
    · by_cases hpm1 : p.1.1 = -1
      · simp only [mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two, mixedIndex2_three, hpm1,
          p.2.2, ne_eq, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, or_true,
          one_mul, Int.reduceNeg]; norm_num; ring
      · simp [hp1, hpm1, p.2.2]
  have hf2 : HasSum f2 (5 / 36) := by
    have h := hasSum_int_div_pi4 (25 / 4)
    rw [show (fun n : ℤ ↦ (25 / 4 : ℝ) / (Real.pi ^ 4 * (n : ℝ) ^ 4)) = f2 by
      ext n; dsimp [f2]; ring, show (25 / 4 : ℝ) / 45 = 5 / 36 by norm_num] at h; exact h
  have hmul_sum := summable_mul_of_nonneg hasSum_one_or_neg_one.summable hf2.summable
    (fun m ↦ by split_ifs <;> norm_num) (fun n ↦ by positivity)
  refine probVariance_anovaTerm_nfmtF2_eq {0, 1} (by decide) e (fun p ↦ f1 p.1.1 * f2 p.1.2)
    hterm ?_
  have h := tsum_subtype_eq_of_hasSum (p := fun p : ℤ × ℤ ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)
    (fun p hp ↦ by rcases not_and_or.mp hp with ha | hb <;> [simp [not_not.mp ha];
      simp [f2, not_not.mp hb]]) (hasSum_one_or_neg_one.mul hf2 hmul_sum)
  rw [h]; norm_num

/-- Variance of the `{0, 2}` ANOVA term of `nfmtF2Lp`: `\sigma^2(f_{\{1,3\}}) = 1/135`. -/
theorem probVariance_anovaTerm_nfmtF2_02 :
    probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) {0, 2} nfmtF2Lp) = 1 / 135 := by
  let e : {k : MixedIndex nfmtSig2 // Function.coeffSupp k = {0, 2}} ≃
      {p : ℤ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    { toFun := fun k ↦ ⟨(k.1 0, k.1 2), (Function.mem_coeffSupp_iff k.1 0).mp (by rw [k.2]; decide),
        (Function.mem_coeffSupp_iff k.1 2).mp (by rw [k.2]; decide)⟩
      invFun := fun p ↦ ⟨mixedIndex2 p.1.1 0 p.1.2 0, by ext j; fin_cases j <;> simp [p.2.1, p.2.2]⟩
      left_inv := fun k ↦ by
        ext j; fin_cases j
        · rfl
        · exact coeffSupp_eq_zero_of_not_mem k.2 1 (by decide)
        · rfl
        · exact coeffSupp_eq_zero_of_not_mem k.2 3 (by decide)
      right_inv := fun p ↦ by ext <;> rfl }
  let f1 : ℤ → ℝ := fun m ↦ (1 : ℝ) / (m : ℝ) ^ 4
  let f2 : ℕ → ℝ := fun j ↦ 8 * ((-1 : ℝ) ^ j - 1) ^ 2 / (Real.pi ^ 8 * (j : ℝ) ^ 4)
  have hterm : ∀ p : {p : ℤ × ℕ // p.1 ≠ 0 ∧ p.2 ≠ 0},
      ‖(mixedHilbertBasis nfmtSig2).repr nfmtF2Lp (e.symm p).1‖ ^ 2 = f1 p.1.1 * f2 p.1.2 := by
    intro p; dsimp [e, f1, f2]; rw [repr_nfmtF2Lp]
    have hne : mixedIndex2 p.1.1 0 p.1.2 0 ≠ 0 := fun h ↦ p.2.1 (congrFun h 0)
    simp only [hne, ↓reduceIte, mixedIndex2_zero, mixedIndex2_one, mixedIndex2_two,
      mixedIndex2_three, p.2.1, p.2.2, ne_eq, not_false_eq_true, and_self, and_false, false_and]
    rw [show 2 * (Real.sqrt 2 : ℂ) * ((-1 : ℂ) ^ p.1.2 - 1) /
        ((Real.pi : ℂ) ^ 4 * (p.1.1 : ℂ) ^ 2 * (p.1.2 : ℂ) ^ 2) =
      ((2 * Real.sqrt 2 * ((-1 : ℝ) ^ p.1.2 - 1) / (Real.pi ^ 4 * (p.1.1 : ℝ) ^ 2 *
        (p.1.2 : ℝ) ^ 2) : ℝ) : ℂ) + (0 : ℝ) * Complex.I by push_cast; ring,
      norm_sq_re_add_im, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have hf2_tsum : HasSum f2 (Real.pi ^ 4 / (3 * Real.pi ^ 8)) := by
    have hsumm : Summable f2 := by
      refine (hasSum_zeta_four.summable.mul_left (32 / Real.pi ^ 8 : ℝ)).of_nonneg_of_le
        (fun j ↦ by dsimp [f2]; positivity) (fun j ↦ ?_)
      have hbd : ((-1 : ℝ) ^ j - 1) ^ 2 ≤ 4 := by
        rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num
      have hpow : 0 ≤ (Real.pi ^ 8 * (j : ℝ) ^ 4) := by positivity
      calc 8 * ((-1 : ℝ) ^ j - 1) ^ 2 / (Real.pi ^ 8 * (j : ℝ) ^ 4)
          ≤ 8 * 4 / (Real.pi ^ 8 * (j : ℝ) ^ 4) := by gcongr
        _ = 32 / Real.pi ^ 8 * ((1 : ℝ) / (j : ℝ) ^ 4) := by ring
    have heven : Summable (fun k : ℕ ↦ f2 (2 * k)) :=
      hsumm.comp_injective (mul_right_injective₀ two_ne_zero)
    have hodd : Summable (fun k : ℕ ↦ f2 (2 * k + 1)) :=
      hsumm.comp_injective fun a b hab ↦ by omega
    have hev0 : ∑' k : ℕ, f2 (2 * k) = 0 := by
      rw [show (fun k : ℕ ↦ f2 (2 * k)) = fun _ ↦ 0 by ext k; simp [f2, pow_mul], tsum_zero]
    have hodd_val : ∑' k : ℕ, f2 (2 * k + 1) = Real.pi ^ 4 / (3 * Real.pi ^ 8) := by
      have hterm_odd : (fun k : ℕ ↦ f2 (2 * k + 1)) =
          fun k : ℕ ↦ (32 / Real.pi ^ 8) * ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 4) := by
        ext k; dsimp [f2]; rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [hterm_odd, tsum_mul_left, hasSum_odd_nat_inv_pow_four.tsum_eq]; ring
    have hsplit := tsum_even_add_odd heven hodd
    rw [hev0, zero_add, hodd_val] at hsplit
    have hs := hsumm.hasSum; rw [hsplit]; exact hs
  have hmul_sum := summable_mul_of_nonneg hasSum_int_inv_pow_four.summable hf2_tsum.summable
    (fun m ↦ by positivity) (fun j ↦ by positivity)
  refine probVariance_anovaTerm_nfmtF2_eq {0, 2} (by decide) e (fun p ↦ f1 p.1.1 * f2 p.1.2)
    hterm ?_
  have h := tsum_subtype_eq_of_hasSum (p := fun p : ℤ × ℕ ↦ p.1 ≠ 0 ∧ p.2 ≠ 0)
    (fun p hp ↦ by rcases not_and_or.mp hp with ha | hb <;> [simp [not_not.mp ha];
      simp [f2, not_not.mp hb]]) (hasSum_int_inv_pow_four.mul hf2_tsum hmul_sum)
  rw [h]; field_simp [Real.pi_ne_zero]; norm_num

private lemma coeffSupp_mem_of_repr_nfmtF2Lp_ne_zero (k : MixedIndex nfmtSig2)
    (hk : (mixedHilbertBasis nfmtSig2).repr nfmtF2Lp k ≠ 0) :
    Function.coeffSupp k ∈ ({∅, ({0} : Finset (Fin 4)), {2}, {0, 1}, {0, 2}} :
      Finset (Finset (Fin 4))) := by
  rw [repr_nfmtF2Lp] at hk
  by_cases h0 : k = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte] at hk
    split_ifs at hk with h1 h2 h3 h4 h5 h6 h7
    · simp [show Function.coeffSupp k = {0} by
        ext j; fin_cases j <;> simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]]
    · simp [show Function.coeffSupp k = {0} by
        ext j; fin_cases j <;> simp [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]]
    · let k0 : ℤ := k 0
      have hk0 : k0 ≠ 0 := by have : 2 ≤ Int.natAbs k0 := h3.2.2.2; omega
      simp [show Function.coeffSupp k = {0} by
        ext j; fin_cases j <;> simp [k0, hk0, h3.1, h3.2.1, h3.2.2.1]]
    · simp [show Function.coeffSupp k = {2} by
        ext j; fin_cases j <;> simp [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]]
    · simp [show Function.coeffSupp k = {0, 1} by
        ext j; fin_cases j <;> simp [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2]]
    · simp [show Function.coeffSupp k = {0, 1} by
        ext j; fin_cases j <;> simp [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2]]
    · simp [show Function.coeffSupp k = {0, 2} by
        ext j; fin_cases j <;> simp [h7.1, h7.2.1, h7.2.2.1, h7.2.2.2]]
    · exact absurd rfl hk

/-- Variance of every ANOVA term of `nfmtF2Lp` outside `{ {0}, {2}, {0, 1}, {0, 2} }` is zero. -/
theorem probVariance_anovaTerm_nfmtF2_zero_of_notMem {u : Finset (Fin 4)}
    (hu : u ∉ ({({0} : Finset (Fin 4)), {2}, {0, 1}, {0, 2}} : Finset (Finset (Fin 4)))) :
    probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) u nfmtF2Lp) = 0 := by
  by_cases hu0 : u = ∅
  · subst hu0
    exact probVariance_anovaTerm_empty _ _ (fun j ↦ (nfmtSig2 j).hilbertBasis_zero_ae_one) nfmtF2Lp
  · have hterm_zero : anovaTerm (fun j ↦ (nfmtSig2 j).measure)
        (fun j ↦ (nfmtSig2 j).hilbertBasis) u nfmtF2Lp = 0 := by
      refine (mixedHilbertBasis nfmtSig2).repr.injective (lp.ext (funext fun k ↦ ?_))
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, mixedHilbertBasis_def, repr_anovaTerm]
      split_ifs with hku
      · by_contra hne
        have hmem := coeffSupp_mem_of_repr_nfmtF2Lp_ne_zero k
          (by rw [mixedHilbertBasis_def]; exact hne)
        rw [hku] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hu
        rcases hmem with rfl | hmem <;> [exact hu0 rfl; exact hu hmem]
      · rfl
    rw [hterm_zero, probVariance_zero]

/-- Variance of the `{2}` ANOVA term of `nfmtF2Lp` via Parseval subtraction:
`\sigma^2(f_{\{3\}}) = -53/108 + \frac{5}{3}e - e^2/2`. -/
theorem probVariance_anovaTerm_nfmtF2_2 :
    probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦ (nfmtSig2 j).measure)
      (fun j ↦ (nfmtSig2 j).hilbertBasis) {2} nfmtF2Lp) =
      -53 / 108 + (5 / 3) * Real.exp 1 - (Real.exp 1) ^ 2 / 2 := by
  have hsum := sum_probVariance_anovaTerm_eq (fun j ↦ (nfmtSig2 j).measure)
    (fun j ↦ (nfmtSig2 j).hilbertBasis) (fun j ↦ (nfmtSig2 j).hilbertBasis_zero_ae_one) nfmtF2Lp
  let S : Finset (Finset (Fin 4)) := {{0}, {2}, {0, 1}, {0, 2}}
  rw [(Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦
    probVariance_anovaTerm_nfmtF2_zero_of_notMem hu).symm] at hsum
  dsimp [S] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, probVariance_anovaTerm_nfmtF2_0,
    probVariance_anovaTerm_nfmtF2_01, probVariance_anovaTerm_nfmtF2_02, probVariance_nfmtF2Lp]
    at hsum
  linarith

private lemma gsi_nfmtF2_eq (u : Finset (Fin 4)) :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        u nfmtF2Lp = 360 * probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦
      (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis) u nfmtF2Lp) /
      (59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2) := by
  have hmul : probVariance (mixedMeasure nfmtSig2) nfmtF2Lp =
      (59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2) / 360 := by rw [probVariance_nfmtF2Lp]; ring
  rw [globalSensitivityIndex_def, ite_eq_right_iff.mpr fun h ↦ absurd h
    probVariance_nfmtF2Lp_pos.ne', hmul, div_div_eq_mul_div, mul_comm _ 360]

private lemma gsi_nfmtF2_eq_three (u : Finset (Fin 4)) :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        u nfmtF2Lp = 1080 * probVariance (mixedMeasure nfmtSig2) (anovaTerm (fun j ↦
      (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis) u nfmtF2Lp) /
      (177 + 1800 * Real.exp 1 - 540 * Real.exp 1 ^ 2) := by
  have hne : 59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2 ≠ 0 := by
    have hpos := probVariance_nfmtF2Lp_pos; rw [probVariance_nfmtF2Lp] at hpos; linarith
  rw [gsi_nfmtF2_eq, show (177 + 1800 * Real.exp 1 - 540 * Real.exp 1 ^ 2) =
    3 * (59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2) by ring]; field_simp [hne]; ring

/-- Analytic global sensitivity index `\rho(\{1\}, f_2) = 133 / (59 + 600e - 180e^2)`. -/
theorem globalSensitivityIndex_nfmtF2_0 :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        {0} nfmtF2Lp = 133 / (59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2) := by
  rw [gsi_nfmtF2_eq, probVariance_anovaTerm_nfmtF2_0]; ring

/-- Analytic global sensitivity index
`\rho(\{3\}, f_2) = (-530 + 1800e - 540e^2) / (177 + 1800e - 540e^2)`. -/
theorem globalSensitivityIndex_nfmtF2_2 :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        {2} nfmtF2Lp = (-530 + 1800 * Real.exp 1 - 540 * Real.exp 1 ^ 2) /
      (177 + 1800 * Real.exp 1 - 540 * Real.exp 1 ^ 2) := by
  rw [gsi_nfmtF2_eq_three, probVariance_anovaTerm_nfmtF2_2]; ring

/-- Analytic global sensitivity index `\rho(\{1, 2\}, f_2) = 100 / (59 + 600e - 180e^2)`. -/
theorem globalSensitivityIndex_nfmtF2_01 :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        {0, 1} nfmtF2Lp = 100 / (59 + 600 * Real.exp 1 - 180 * Real.exp 1 ^ 2) := by
  rw [gsi_nfmtF2_eq, probVariance_anovaTerm_nfmtF2_01]; ring

/-- Analytic global sensitivity index `\rho(\{1, 3\}, f_2) = 8 / (177 + 1800e - 540e^2)`. -/
theorem globalSensitivityIndex_nfmtF2_02 :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        {0, 2} nfmtF2Lp = 8 / (177 + 1800 * Real.exp 1 - 540 * Real.exp 1 ^ 2) := by
  rw [gsi_nfmtF2_eq_three, probVariance_anovaTerm_nfmtF2_02]; ring

/-- Every analytic global sensitivity index of `nfmtF2Lp` outside `{ {0}, {2}, {0, 1}, {0, 2} }` is
zero. -/
theorem globalSensitivityIndex_nfmtF2_zero_of_notMem {u : Finset (Fin 4)}
    (hu : u ∉ ({({0} : Finset (Fin 4)), {2}, {0, 1}, {0, 2}} : Finset (Finset (Fin 4)))) :
    globalSensitivityIndex (fun j ↦ (nfmtSig2 j).measure) (fun j ↦ (nfmtSig2 j).hilbertBasis)
        u nfmtF2Lp = 0 := by
  rw [globalSensitivityIndex_def, probVariance_anovaTerm_nfmtF2_zero_of_notMem hu, zero_div,
    ite_self]

end AnalyticSensitivityValues

end Papers.arxiv_2306_09174

end
