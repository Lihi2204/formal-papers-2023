module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "Meromorphic Continuation Of
   Global Zeta Function For Number Fields", arXiv:2307.12007 (v3),
   https://arxiv.org/abs/2307.12007v3, DOI: https://doi.org/10.51483/IJPAMR.4.1.2024.109-125.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_2.LocalTamagawa
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.IdelicZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.IdelicZetaDistribution
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Papers.arxiv_2307_12007.PoissonAndRiemannRoch
public import Papers.arxiv_2307_12007.ValuationsAndAdeles

/-!
# Global Zeta Function, Truncated Functional Equation, and Meromorphic Continuation

This module formalizes Sections 2 and 4 of Subham De, *Meromorphic Continuation Of Global Zeta
Function For Number Fields* (`arXiv:2307.12007v3`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_12007.globalZeta`,
  `Papers.arxiv_2307_12007.globalZeta_eq_integral_of_one_lt`,
  `Papers.arxiv_2307_12007.differentiableOn_globalZeta_of_one_lt`: the global Tate zeta function
  $Z(f, \chi)$ of a number field $K$, its integral representation on the half-plane
  $\mathrm{Re}(s) > 1$, and its holomorphicity there.
* `Papers.arxiv_2307_12007.localMultHaarFactor`,
  `Papers.arxiv_2307_12007.localFiniteMulTamagawa_eq_localMultHaarFactor_smul_withDensity`,
  `Papers.arxiv_2307_12007.localUnitRingVolume`,
  `Papers.arxiv_2307_12007.eventually_localUnitRingVolume_eq_one`,
  `Papers.arxiv_2307_12007.localMultHaarFactor_rat_prime`,
  `Papers.arxiv_2307_12007.localUnitRingVolume_rat`: local multiplicative Haar normalization
  $c_v = q_v / (q_v - 1)$, the local unit-ring volume
  $\mathrm{Vol}(\mathcal{O}_v^\times) = \mathcal{N}(\mathcal{D}_v)^{-1/2} = q_v^{-d_v/2}$,
  cofinite triviality $d_v = 0$, and explicit evaluations over $\mathbb{Q}$.
* `Papers.arxiv_2307_12007.truncatedZeta`,
  `Papers.arxiv_2307_12007.globalZeta_eq_mellin_of_one_lt`,
  `Papers.arxiv_2307_12007.truncatedZeta_functional_eq`: the truncated zeta integral
  $\zeta_t(f, \chi)$, the Mellin decomposition
  $Z(f, \chi) = \int_0^\infty \zeta_t(f, \chi)\,t^{-1}\,dt$ for $\mathrm{Re}(s) > 1$, and the
  truncated functional equation with boundary integrals over $\mathcal{C}_K^1$.
* `Papers.arxiv_2307_12007.globalZetaPolarErrorTerm`,
  `Papers.arxiv_2307_12007.globalZeta_split_upper_lower`,
  `Papers.arxiv_2307_12007.globalZeta_meromorphic`,
  `Papers.arxiv_2307_12007.globalZeta_entire_of_ne_one`,
  `Papers.arxiv_2307_12007.globalZeta_holomorphic_away_from_poles`,
  `Papers.arxiv_2307_12007.globalZeta_residue_at_iy`,
  `Papers.arxiv_2307_12007.globalZeta_residue_at_one_add_iy`,
  `Papers.arxiv_2307_12007.globalZeta_functional_eq`,
  `Papers.arxiv_2307_12007.globalZeta_main_theorem`: the upper/lower Mellin split, polar error
  term $\mathcal{E}(f, \chi)$, meromorphic continuation to $\mathbb{C}$, holomorphy locus, exact
  simple-pole residues $-\kappa f(0)$ at $s = iy$ and $+\kappa \hat{f}(0)$ at $s = 1 + iy$, and
  the global functional equation $Z(f, \chi) = Z(\hat{f}, \check{\chi})$.
* `Papers.arxiv_2307_12007.normOneClassGroupVolume`,
  `Papers.arxiv_2307_12007.ideleClassNormOneVolume_eq_dedekindZeta_residue`,
  `Papers.arxiv_2307_12007.normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue`,
  `Papers.arxiv_2307_12007.tendsto_sub_one_mul_dedekindZeta_nhdsGT_normOneTamagawa`,
  `Papers.arxiv_2307_12007.tendsto_sub_one_mul_dedekindZetaC_normOneTamagawa`,
  `Papers.arxiv_2307_12007.globalZeta_residue_at_one_normOneTamagawa`,
  `Papers.arxiv_2307_12007.dedekindZeta_residue_pos_ne_neg`,
  `Papers.arxiv_2307_12007.dedekindZeta_residue_rat_and_gaussian_witness`,
  `Papers.arxiv_2307_12007.exists_nonarch_place_scaling_not_surjective`,
  `Papers.arxiv_2307_12007.not_isFiniteMeasure_ideleClassHaar`,
  `Papers.arxiv_2307_12007.riemannZeta_residue_pos_ne_neg`: volume
  $\kappa = \mathrm{Vol}(\mathcal{C}_K^1)$, arbitrary-number-field identification
  $\mathrm{Vol}(\mathcal{C}_K^1) = \mathrm{Res}_{s=1}\zeta_K(s)$ under `normOneTamagawa K`,
  intended-domain Gaussian witness on $\mathbb{Q}$, a $\mathcal{C}_K$ vs. $\mathcal{C}_K^1$ Haar
  measure comparison (`not_isFiniteMeasure_ideleClassHaar`), and the Section 4 scaling and
  residue-sign formalization-note counterexamples (`exists_nonarch_place_scaling_not_surjective`,
  `dedekindZeta_residue_pos_ne_neg`, `riemannZeta_residue_pos_ne_neg`).

## Source correspondence

* Section 2 (`arXiv:2307.12007v3`, lines 478–502):
  - Definition 2.0.1 (eq. (2.1) & line 502): `globalZeta`, `globalZeta_eq_integral_of_one_lt`,
    `differentiableOn_globalZeta_of_one_lt`.
  - Remark 2.0.2 (lines 487–501): `localMultHaarFactor`,
    `localFiniteMulTamagawa_eq_localMultHaarFactor_smul_withDensity`, `localUnitRingVolume`,
    `eventually_localUnitRingVolume_eq_one`, `localMultHaarFactor_rat_prime`,
    `localUnitRingVolume_rat`.
* Section 4 (`arXiv:2307.12007v3`, lines 638–860):
  - Eq. (4.2) (line 662): `globalZeta_eq_mellin_of_one_lt`.
  - Eq. (4.3) (line 666): `truncatedZeta`.
  - Proposition 4.0.2 (eq. (4.4), lines 682–715): `truncatedZeta_functional_eq`,
    `not_isFiniteMeasure_ideleClassHaar` (explaining `\Ck := \mathcal{C}_K^1` at `main.tex:49`,
    so `\int_{\Ck}` already integrates over $\mathcal{C}_K^1$).
  - Eqs. (4.5)–(4.10) (lines 718–775): `globalZetaPolarErrorTerm`, `globalZeta_split_upper_lower`,
    `globalZetaPolarErrorTerm_of_ne_one`, `globalZetaPolarErrorTerm_of_eq_one`,
    `globalZetaPolarErrorTerm_invariant`.
  - Theorem 4.0.1 (eq. (4.1), lines 640–655 & 717–846): `globalZeta_meromorphic`,
    `globalZeta_entire_of_ne_one`, `globalZeta_holomorphic_away_from_poles`,
    `globalZeta_residue_at_iy`, `globalZeta_residue_at_one_add_iy`,
    `globalZeta_functional_eq`, `globalZeta_main_theorem`.
  - Remark 4.0.3 (lines 848–850): `normOneClassGroupVolume`,
    `normOneTamagawa_real_univ_eq_normOneClassGroupVolume`.
  - Remark 4.0.4 (lines 851–857): `ideleClassNormOneVolume_eq_dedekindZeta_residue`,
    `normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue`,
    `tendsto_sub_one_mul_dedekindZeta_nhdsGT_normOneTamagawa`,
    `tendsto_sub_one_mul_dedekindZetaC_normOneTamagawa`,
    `globalZeta_residue_at_one_normOneTamagawa`, `dedekindZeta_residue_pos_ne_neg`,
    `dedekindZeta_residue_rat_and_gaussian_witness`.

## Formalization notes

* In Section 4 (eq. (4.3), lines 668–680 of `arXiv:2307.12007v3`), the scaling $tx$
  for $t \in \mathbb{R}$ is defined by multiplying only a single non-archimedean coordinate
  $x_{\nu'}$ by $t$. At a finite place $\nu'$, local norms take values only in the discrete group
  $q_{\nu'}^{\mathbb{Z}}$, so single-place finite scaling cannot parametrize $(0, \infty)$;
  `truncatedZeta` scales along a global norm section $\tau : \mathbb{R}_{>0} \to \mathbb{I}_K$,
  and `exists_nonarch_place_scaling_not_surjective` proves that no single finite place hits all of
  $(0, \infty)$.
* In Section 4 (Remark 4.0.4, line 854 of `arXiv:2307.12007v3`), the residue relation is
  printed with a minus sign as $\mathrm{Vol}(\mathcal{C}_K^1) = -\mathrm{Res}_{s=1}\zeta_K(s)$.
  Since $\zeta_K(s) > 0$ for real $s > 1$ and $\mathrm{Vol}(\mathcal{C}_K^1) > 0$, the residue at
  $s = 1$ is positive and equals $+\mathrm{Vol}(\mathcal{C}_K^1)$ for every number field $K$ under
  `GlobalNumberFields.normOneTamagawa K`
  (`normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue`,
  `tendsto_sub_one_mul_dedekindZetaC_normOneTamagawa`, `dedekindZeta_residue_pos_ne_neg`, and
  `riemannZeta_residue_pos_ne_neg` over $K = \mathbb{Q}$).
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Measure NumberField NumberField.IdelicZeta
  Set TauCeti TauCeti.GlobalNumberFields Topology
open scoped BigOperators ENNReal NNReal NumberField Pointwise Real

namespace Papers.arxiv_2307_12007

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Global Zeta Function and Local Haar -/

section GlobalZetaDefAndLocalHaar

variable (K : Type*) [Field K] [NumberField K]

/-- The **Global Zeta Function** $Z(f, \chi)$ of a number field $K$ (Definition 2.0.1, eq. (2.1)),
defined for an idele norm section `τ`, finite Haar measure `μ₁` on $\mathcal{C}_K^1$, adelic
Schwartz–Bruhat function `f : NumberField.IdelicZeta.AdelicSchwartz K`, and idele class
quasi-character `χ : HeckeCharacter K`. On the half-plane $\mathrm{Re}(s) > 1$ it agrees with
the quotient-unfolded idelic Mellin integral over $\mathcal{C}_K$, and across $\mathbb{C}$ it
gives its meromorphic continuation. -/
@[nolint defsWithUnderscore]
def globalZeta (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) : ℂ :=
  globalIdelicZeta K τ μ₁ f χ

theorem globalZeta_def (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) :
    globalZeta K τ μ₁ f χ = globalIdelicZeta K τ μ₁ f χ := by
  rfl

/-- Integral representation of `globalZeta` on the convergence half-plane
$\Omega(\mathcal{C}_K)_{>1}$ (Definition 2.0.1, eq. (2.1)). -/
theorem globalZeta_eq_integral_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsMulLeftInvariant] [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) {χ : HeckeCharacter K}
    (hχ : χ ∈ quasiCharHalfPlane K 1) :
    globalZeta K τ μ₁ f χ = idelicZetaIntegral K τ μ₁ f χ :=
  globalIdelicZeta_eq_idelicZetaIntegral_of_one_lt τ μ₁ f hχ

/-- Holomorphicity of $s \mapsto Z(f, \omega \otimes |\cdot|^s)$ on the half-plane
$\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$ (Definition 2.0.1, line 502). -/
theorem differentiableOn_globalZeta_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsMulLeftInvariant] [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω s))
      {s : ℂ | 1 < s.re} := by
  refine (differentiableOn_idelicZetaIntegral_of_one_lt τ μ₁ f ω).congr fun s hs ↦ ?_
  exact globalZeta_eq_integral_of_one_lt K τ μ₁ f
    (by rw [mem_quasiCharHalfPlane_iff, shift_quasiCharOfSection]; exact hs)

variable {K}

/-- The local multiplicative Haar normalizing constant $c_v = \frac{q_v}{q_v - 1}$ at a finite
place $v$ of $K$, where $q_v = |\mathcal{O}_K / \mathfrak{p}_v|$. -/
@[nolint defsWithUnderscore]
def localMultHaarFactor (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) / ((Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) - 1)

theorem localMultHaarFactor_eq_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    localMultHaarFactor v =
      (v.asIdeal.absNorm : ℝ) / ((v.asIdeal.absNorm : ℝ) - 1) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp [localMultHaarFactor, Ideal.absNorm_eq_natCard]

/-- At every finite place $v$, $1 < c_v$. -/
theorem one_lt_localMultHaarFactor (v : HeightOneSpectrum (𝓞 K)) :
    1 < localMultHaarFactor v := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [localMultHaarFactor_eq_absNorm]
  have h1 : 1 < Nat.card (𝓞 K ⧸ v.asIdeal) := Finite.one_lt_card
  rw [← Ideal.absNorm_eq_natCard] at h1
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := Nat.one_lt_cast.mpr h1
  rw [one_lt_div (by linarith)]
  linarith

/-- At every finite place $v$, $0 < c_v$. -/
theorem localMultHaarFactor_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < localMultHaarFactor v :=
  zero_lt_one.trans (one_lt_localMultHaarFactor v)

/-- Density formula $d^\times x_v = c_v \frac{dx_v}{|x_v|_v}$ relating the local multiplicative
Haar measure on $K_v^\times$ to the local additive Haar measure on $K_v$. -/
theorem localFiniteMulTamagawa_eq_localMultHaarFactor_smul_withDensity
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    localFiniteMulTamagawa v =
      ENNReal.ofReal (localMultHaarFactor v) •
        ((localFiniteAddTamagawa v).withDensity
          (fun x : v.adicCompletion K ↦ ENNReal.ofReal ‖x‖⁻¹)).comap Units.val := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [localFiniteMulTamagawa_eq_withDensity, localMultHaarFactor_eq_absNorm]
  congr 1
  have h1 : 1 < Nat.card (𝓞 K ⧸ v.asIdeal) := Finite.one_lt_card
  rw [← Ideal.absNorm_eq_natCard] at h1
  have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := Nat.one_lt_cast.mpr h1
  have hsub_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) - 1 := by linarith
  rw [ENNReal.ofReal_div_of_pos hsub_pos, ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- The local unit-ring volume $\mathrm{Vol}(\mathcal{O}_v^\times) =
\sqrt{\mathcal{N}(\mathcal{D}_v)^{-1}} = q_v^{-d_v/2}$ at a finite place $v$, where
$d_v = \mathrm{ord}_v(\mathfrak{d}_K)$ is the local different exponent. -/
@[nolint defsWithUnderscore]
def localUnitRingVolume (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (Real.sqrt ((Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^
    multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹

theorem localUnitRingVolume_eq_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    localUnitRingVolume v =
      (Real.sqrt ((v.asIdeal.absNorm : ℝ) ^
        multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹ := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  simp [localUnitRingVolume, Ideal.absNorm_eq_natCard]

/-- Power-of-residue-cardinality expression $\mathrm{Vol}(\mathcal{O}_v^\times) = q_v^{-d_v/2}$. -/
theorem localUnitRingVolume_eq_rpow (v : HeightOneSpectrum (𝓞 K)) :
    localUnitRingVolume v =
      (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^
        (-(multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) : ℝ) / 2) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  rw [localUnitRingVolume_eq_absNorm, Ideal.absNorm_eq_natCard]
  have hq : (0 : ℝ) ≤ (Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) := Nat.cast_nonneg _
  set d : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1
  ring

/-- The local multiplicative Tamagawa measure assigns volume `localUnitRingVolume v` to the
compact open unit group $\mathcal{O}_v^\times$. -/
theorem localFiniteMulTamagawa_integralUnits_eq_localUnitRingVolume
    (v : HeightOneSpectrum (𝓞 K))
    [MeasurableSpace (v.adicCompletion K)ˣ] [BorelSpace (v.adicCompletion K)ˣ] :
    localFiniteMulTamagawa v
      ((Submonoid.ofClass (v.adicCompletionIntegers K)).units : Set (v.adicCompletion K)ˣ) =
      ENNReal.ofReal (localUnitRingVolume v) := by
  rw [localFiniteMulTamagawa_integralUnits, localDiscrFactor_def,
    localUnitRingVolume_eq_absNorm]

/-- At all but finitely many finite places $v$ of $K$, the local different exponent $d_v$ vanishes
(Remark 2.0.2, line 500). -/
theorem eventually_localDifferentMultiplicity_eq_zero :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) = 0 := by
  refine (eventually_localDiscrFactor_eq_one (K := K)).mono fun v hv ↦ ?_
  rw [localDiscrFactor_def, ENNReal.ofReal_eq_one] at hv
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have h1 : 1 < Nat.card (𝓞 K ⧸ v.asIdeal) := Finite.one_lt_card
    rw [← Ideal.absNorm_eq_natCard] at h1
    exact Nat.one_lt_cast.mpr h1
  by_contra hne
  have hpow : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) ^
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K)) :=
    one_lt_pow₀ hq hne
  have hsqrt : (1 : ℝ) < Real.sqrt ((v.asIdeal.absNorm : ℝ) ^
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hinv : (Real.sqrt ((v.asIdeal.absNorm : ℝ) ^
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 K))))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hsqrt
  linarith

/-- Consequently, $\mathrm{Vol}(\mathcal{O}_v^\times) = 1$ for all but finitely many finite
places $v$. -/
theorem eventually_localUnitRingVolume_eq_one :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      localUnitRingVolume v = 1 := by
  refine (eventually_localDifferentMultiplicity_eq_zero (K := K)).mono fun v hv ↦ ?_
  simp [localUnitRingVolume_eq_absNorm, hv]

/-- Over $K = \mathbb{Q}$, $\mathrm{Vol}(\mathbb{Z}_p^\times) = 1$ at every finite place $v$. -/
theorem localUnitRingVolume_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    localUnitRingVolume v = 1 := by
  have h1 := localDiscrFactor_rat v
  rw [localDiscrFactor_def, ENNReal.ofReal_eq_one] at h1
  rwa [localUnitRingVolume_eq_absNorm]

/-- The prime ideal $(p)$ of $\mathcal{O}_{\mathbb{Q}}$ associated to a rational prime $p$. -/
@[nolint defsWithUnderscore]
def ratPrimeSpectrum (p : ℕ) [Fact p.Prime] : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(p : 𝓞 ℚ)}
  isPrime := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    let φ : 𝓞 ℚ →+* ℤ := (Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ).toRingHom
    have hmap : Ideal.span {(p : 𝓞 ℚ)} = (Ideal.span {(p : ℤ)}).comap φ := by
      ext x
      simp only [Ideal.mem_span_singleton, Ideal.mem_comap]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨φ y, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨Rat.ringOfIntegersEquiv.symm z, ?_⟩⟩
      · have hy' := congrArg φ hy
        simpa only [map_mul, map_natCast] using hy'
      · apply Rat.ringOfIntegersEquiv.injective
        rw [map_mul, map_natCast, Rat.ringOfIntegersEquiv.apply_symm_apply]
        exact hz
    rw [hmap]
    exact (Ideal.span_singleton_prime hp.ne_zero).mpr hp |>.comap _
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- The residue cardinality (absolute norm) of `ratPrimeSpectrum p` equals $p$. -/
theorem absNorm_ratPrimeSpectrum (p : ℕ) [Fact p.Prime] :
    (ratPrimeSpectrum p).asIdeal.absNorm = p := by
  let _ : Finite (𝓞 ℚ ⧸ (ratPrimeSpectrum p).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeSpectrum p).ne_bot
  rw [Ideal.absNorm_eq_natCard]
  have heq : Ideal.map (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (ratPrimeSpectrum p).asIdeal =
      Ideal.span {(p : ℤ)} := by
    rw [ratPrimeSpectrum, Ideal.map_span, Set.image_singleton, map_natCast]
  have hquot : (𝓞 ℚ ⧸ (ratPrimeSpectrum p).asIdeal) ≃+* (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
    Ideal.quotientEquiv (ratPrimeSpectrum p).asIdeal (Ideal.span {(p : ℤ)})
      Rat.ringOfIntegersEquiv heq.symm
  rw [Nat.card_congr hquot.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod]

/-- Over $K = \mathbb{Q}$, the local multiplicative Haar constant at a prime $p$ equals
$c_p = \frac{p}{p - 1}$. -/
theorem localMultHaarFactor_rat_prime (p : ℕ) [Fact p.Prime] :
    localMultHaarFactor (ratPrimeSpectrum p) = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [localMultHaarFactor_eq_absNorm, absNorm_ratPrimeSpectrum]

end GlobalZetaDefAndLocalHaar

/-! ### Part 2: Truncated Zeta Integral and Functional Equation -/

section TruncatedZeta

variable (K : Type*) [Field K] [NumberField K]

private lemma ideleClassGroup_mul_comm (x y : IdeleClassGroup (𝓞 K) K) :
    x * y = y * x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]

/-- The **truncated zeta integral** $\zeta_t(f, \chi)$ along a global norm section `τ`
(Section 4, eq. (4.3), line 666):
$$\zeta_t(f, \chi) = \int_{u \in \mathcal{C}_K^1} \Phi_K(f)(u \cdot \tau(t))\,
\chi(\tau(t) \cdot u)\,\mathrm{d}\mu_1(u).$$ -/
@[nolint defsWithUnderscore]
def truncatedZeta (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (t : ℝ) (χ : HeckeCharacter K) : ℂ :=
  ∫ u : IdeleClassGroup.normOne K,
    adelicThetaClass K f
      ((u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t)) *
      ((χ (τ.toClassHom (realToNNRealUnits t) *
        (u : IdeleClassGroup (𝓞 K) K)) : ℂˣ) : ℂ) ∂μ₁

/-- Factorization of `truncatedZeta` into the $\omega$-isotypic theta function and $t^s$ for
$t > 0$, where $\omega = \chi|_{\mathcal{C}_K^1}$ and $\chi = \omega \otimes |\cdot|^s$. -/
theorem truncatedZeta_eq_isotypicAdelicTheta_mul_cpow (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) {t : ℝ} (ht : 0 < t)
    (χ : HeckeCharacter K) :
    truncatedZeta K τ μ₁ f t χ =
      isotypicAdelicTheta K μ₁ f (quasiCharNormOneRestriction χ)
        (τ.toClassHom (realToNNRealUnits t)) *
        (t : ℂ) ^ (quasiCharParam τ χ) := by
  set ω := quasiCharNormOneRestriction χ
  set s := quasiCharParam τ χ
  have hχ : χ = quasiCharOfSection τ ω s := eq_quasiCharOfSection_quasiCharParam τ χ
  rw [truncatedZeta, isotypicAdelicTheta_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hcomm :
      τ.toClassHom (realToNNRealUnits t) * (u : IdeleClassGroup (𝓞 K) K) =
        (u : IdeleClassGroup (𝓞 K) K) * τ.toClassHom (realToNNRealUnits t) :=
    ideleClassGroup_mul_comm K _ _
  rw [hcomm, hχ, map_mul, Units.val_mul, quasiCharOfSection_apply_normOne,
    quasiCharOfSection_apply_section, coe_realToNNRealUnits ht]
  ring

private lemma integral_multHaar_eq_setIntegral_Ioi (g : ℝ → ℂ) :
    (∫ t : ℝ, g t ∂TauCeti.multHaar) =
      ∫ t in Set.Ioi (0 : ℝ), g t * (t : ℂ)⁻¹ := by
  rw [← TauCeti.map_volume_exp]
  have h_emb : MeasurableEmbedding Real.exp :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
      Real.expOrderIso.toHomeomorph.measurableEmbedding
  rw [h_emb.integral_map]
  have h_jac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
    (fun t : ℝ ↦ g t * (t : ℂ)⁻¹)
  rw [Set.image_univ, Real.range_exp] at h_jac
  rw [h_jac, setIntegral_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp_ne : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, mul_comm (Real.exp x : ℂ),
    mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

/-- **Mellin integral representation** (Section 4, eq. (4.2), line 662): for
$\chi \in \Omega(\mathcal{C}_K)_{>1}$,
$$Z(f, \chi) = \int_0^\infty \zeta_t(f, \chi)\,t^{-1}\,\mathrm{d}t.$$ -/
theorem globalZeta_eq_mellin_of_one_lt (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsMulLeftInvariant] [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) {χ : HeckeCharacter K}
    (hχ : χ ∈ quasiCharHalfPlane K 1) :
    globalZeta K τ μ₁ f χ =
      ∫ t in Set.Ioi (0 : ℝ), truncatedZeta K τ μ₁ f t χ * (t : ℂ)⁻¹ := by
  set ω := quasiCharNormOneRestriction χ
  set s := quasiCharParam τ χ
  have hχ_eq : χ = quasiCharOfSection τ ω s := eq_quasiCharOfSection_quasiCharParam τ χ
  rw [globalZeta_eq_integral_of_one_lt K τ μ₁ f hχ, hχ_eq,
    idelicZetaIntegral_eq_isotypicMellinIntegral τ μ₁ f ω s
      (by rw [← hχ_eq]; exact integrable_idelicZetaIntegrand_of_one_lt τ μ₁ f hχ),
    isotypicMellinIntegral_def, integral_multHaar_eq_setIntegral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [← hχ_eq, truncatedZeta_eq_isotypicAdelicTheta_mul_cpow K τ μ₁ f ht χ]

private lemma realToNNRealUnits_inv {t : ℝ} (ht : 0 < t) :
    realToNNRealUnits t⁻¹ = (realToNNRealUnits t)⁻¹ := by
  apply Units.ext
  apply NNReal.eq
  rw [Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_realToNNRealUnits (inv_pos.mpr ht),
    coe_realToNNRealUnits ht]

private lemma quasiCharNormOneRestriction_dualQuasiChar
    (τ : IdeleNormSection K) (χ : HeckeCharacter K) :
    quasiCharNormOneRestriction (dualQuasiChar χ) =
      (quasiCharNormOneRestriction χ)⁻¹ := by
  have hχ := eq_quasiCharOfSection_quasiCharParam τ χ
  conv_lhs => rw [hχ, dualQuasiChar_quasiCharOfSection,
    quasiCharNormOneRestriction_quasiCharOfSection]

/-- **Proposition 4.0.2 (eq. (4.4), lines 682–715)**: exact functional equation for the
truncated zeta integral $\zeta_t(f, \chi)$ ($t > 0$) with boundary integrals over the compact
norm-$1$ idele class group $\mathcal{C}_K^1$:
$$\zeta_t(f, \chi) = \zeta_{t^{-1}}(\hat{f}, \check{\chi}) +
\hat{f}(0) \int_{u \in \mathcal{C}_K^1} \check{\chi}(\tau(t)^{-1} u)\,\mathrm{d}\mu_1(u) -
f(0) \int_{u \in \mathcal{C}_K^1} \chi(\tau(t) u)\,\mathrm{d}\mu_1(u).$$ -/
theorem truncatedZeta_functional_eq (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) {t : ℝ} (ht : 0 < t) (χ : HeckeCharacter K) :
    truncatedZeta K τ μ₁ f t χ =
      truncatedZeta K τ μ₁ f.fourier t⁻¹ (dualQuasiChar χ) +
        f.fourier 0 * ∫ u : IdeleClassGroup.normOne K,
          ((dualQuasiChar χ (τ.toClassHom (realToNNRealUnits t)⁻¹ *
            (u : IdeleClassGroup (𝓞 K) K)) : ℂˣ) : ℂ) ∂μ₁ -
        f 0 * ∫ u : IdeleClassGroup.normOne K,
          ((χ (τ.toClassHom (realToNNRealUnits t) *
            (u : IdeleClassGroup (𝓞 K) K)) : ℂˣ) : ℂ) ∂μ₁ := by
  set ω := quasiCharNormOneRestriction χ
  set s := quasiCharParam τ χ
  have hχ : χ = quasiCharOfSection τ ω s := eq_quasiCharOfSection_quasiCharParam τ χ
  have hdual : dualQuasiChar χ = quasiCharOfSection τ ω⁻¹ (1 - s) := by
    rw [hχ, dualQuasiChar_quasiCharOfSection]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_inv_ne : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr ht).ne'
  have hbdry1 :
      (∫ u : IdeleClassGroup.normOne K,
        ((χ (τ.toClassHom (realToNNRealUnits t) *
          (u : IdeleClassGroup (𝓞 K) K)) : ℂˣ) : ℂ) ∂μ₁) =
        (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) * (t : ℂ) ^ s := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ideleClassGroup_mul_comm K, hχ, map_mul, Units.val_mul,
      quasiCharOfSection_apply_normOne, quasiCharOfSection_apply_section,
      coe_realToNNRealUnits ht]
  have hbdry2 :
      (∫ u : IdeleClassGroup.normOne K,
        ((dualQuasiChar χ (τ.toClassHom (realToNNRealUnits t)⁻¹ *
          (u : IdeleClassGroup (𝓞 K) K)) : ℂˣ) : ℂ) ∂μ₁) =
        (∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) *
          ((t⁻¹ : ℝ) : ℂ) ^ (1 - s) := by
    have hinv_int :
        (∫ u : IdeleClassGroup.normOne K, ((ω⁻¹ u : Circle) : ℂ) ∂μ₁) =
          ∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁ := by
      rw [← integral_inv_eq_self _ μ₁]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      change ((((ω u⁻¹)⁻¹ : Circle) : ℂ)) = _
      rw [map_inv, inv_inv]
    rw [← hinv_int, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [ideleClassGroup_mul_comm K, hdual, ← realToNNRealUnits_inv ht, map_mul, Units.val_mul,
      quasiCharOfSection_apply_normOne, quasiCharOfSection_apply_section,
      coe_realToNNRealUnits (inv_pos.mpr ht)]
  have hcpow_rel : ((t : ℂ)⁻¹) * (t : ℂ) ^ s = ((t⁻¹ : ℝ) : ℂ) ^ (1 - s) := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht_inv_ne,
      ← Complex.ofReal_log ht.le, ← Complex.ofReal_log (inv_pos.mpr ht).le, Real.log_inv,
      ← Complex.exp_log ht_ne, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.ofReal_log ht.le]
    congr 1
    push_cast
    ring
  have hinv := isotypicAdelicTheta_inversion μ₁ f ω (τ.toClassHom (realToNNRealUnits t))
  have hnorm_t : ideleClassNormReal K (τ.toClassHom (realToNNRealUnits t)) = t := by
    rw [ideleClassNormReal_def, IdeleNormSection.ideleClassNorm_toClassHom,
      coe_realToNNRealUnits ht]
  have hclass_inv : (τ.toClassHom (realToNNRealUnits t))⁻¹ =
      τ.toClassHom (realToNNRealUnits t⁻¹) := by
    rw [← map_inv, realToNNRealUnits_inv ht]
  rw [hnorm_t, hclass_inv] at hinv
  have hmul_ts := congrArg (fun z : ℂ ↦ z * (t : ℂ) ^ s) hinv
  rw [truncatedZeta_eq_isotypicAdelicTheta_mul_cpow K τ μ₁ f ht χ,
    truncatedZeta_eq_isotypicAdelicTheta_mul_cpow K τ μ₁ f.fourier (inv_pos.mpr ht)
      (dualQuasiChar χ),
    quasiCharNormOneRestriction_dualQuasiChar K τ χ, quasiCharParam_dualQuasiChar,
    hbdry1, hbdry2]
  change isotypicAdelicTheta K μ₁ f ω (τ.toClassHom (realToNNRealUnits t)) * (t : ℂ) ^ s =
    isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t⁻¹)) *
      ((t⁻¹ : ℝ) : ℂ) ^ (1 - s) +
    f.fourier 0 * ((∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) *
      ((t⁻¹ : ℝ) : ℂ) ^ (1 - s)) -
    f 0 * ((∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) * (t : ℂ) ^ s)
  have hrearrange :
      isotypicAdelicTheta K μ₁ f.fourier ω⁻¹ (τ.toClassHom (realToNNRealUnits t⁻¹)) *
        ((t⁻¹ : ℝ) : ℂ) ^ (1 - s) +
      f.fourier 0 * ((∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁) *
        ((t⁻¹ : ℝ) : ℂ) ^ (1 - s)) =
      ((t : ℂ)⁻¹ * (isotypicAdelicTheta K μ₁ f.fourier ω⁻¹
          (τ.toClassHom (realToNNRealUnits t⁻¹)) +
        f.fourier 0 * ∫ u : IdeleClassGroup.normOne K, ((ω u : Circle) : ℂ) ∂μ₁)) *
        (t : ℂ) ^ s := by
    rw [← hcpow_rel]
    ring
  rw [hrearrange, ← hmul_ts]
  ring

end TruncatedZeta

/-! ### Part 3: Upper/Lower Mellin Decomposition and Polar Error Term (`main.tex:720–774`) -/

section PolarErrorTerm

variable (K : Type*) [Field K] [NumberField K]

/-- The **polar error term** $\mathcal{E}(f, \chi)$ arising from the boundary integrals on
$(0, 1]$ (Section 4, eqs. (4.9)–(4.10), lines 744–774): zero when $\chi|_{\mathcal{C}_K^1} \ne 1$,
and equal to $\mu_1(\mathcal{C}_K^1)\bigl(\frac{\hat{f}(0)}{s' - 1} - \frac{f(0)}{s'}\bigr)$
when $\chi = |\cdot|_K^{s'}$. -/
@[nolint defsWithUnderscore]
def globalZetaPolarErrorTerm (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) : ℂ :=
  let _ := Classical.propDecidable
  if quasiCharNormOneRestriction χ = 1 then
    (μ₁.real Set.univ : ℂ) *
      (f.fourier 0 / (quasiCharParam τ χ - 1) - f 0 / quasiCharParam τ χ)
  else 0

/-- Split decomposition $Z(f, \chi) = I_{\ge 1}(f, \chi) + I_{\ge 1}(\hat{f}, \check{\chi}) +
\mathcal{E}(f, \chi)$ (Section 4, eqs. (4.5)–(4.10), lines 720–748). -/
theorem globalZeta_split_upper_lower (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) :
    globalZeta K τ μ₁ f χ =
      idelicZetaUpper K τ μ₁ f χ +
        idelicZetaUpper K τ μ₁ f.fourier (dualQuasiChar χ) +
        globalZetaPolarErrorTerm K τ μ₁ f χ := by
  by_cases hω : quasiCharNormOneRestriction χ = 1
  · simp only [globalZeta_def, globalIdelicZeta_of_eq_one τ μ₁ f hω,
      globalZetaPolarErrorTerm, hω, ↓reduceIte]
  · simp only [globalZeta_def, globalIdelicZeta_of_ne_one τ μ₁ f hω,
      globalZetaPolarErrorTerm, hω, ↓reduceIte, add_zero]

/-- When $\chi$ is nontrivial on $\mathcal{C}_K^1$, the polar error term $\mathcal{E}(f, \chi)$
vanishes identically (Section 4, line 759). -/
theorem globalZetaPolarErrorTerm_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) {χ : HeckeCharacter K}
    (hω : quasiCharNormOneRestriction χ ≠ 1) :
    globalZetaPolarErrorTerm K τ μ₁ f χ = 0 := by
  simp [globalZetaPolarErrorTerm, hω]

/-- When $\chi = |\cdot|_K^{s'}$ is trivial on $\mathcal{C}_K^1$, the polar error term evaluates to
$\kappa\bigl(\frac{\hat{f}(0)}{s' - 1} - \frac{f(0)}{s'}\bigr)$ with
$\kappa = \mu_1(\mathcal{C}_K^1)$ (Section 4, lines 772–774). -/
theorem globalZetaPolarErrorTerm_of_eq_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (s' : ℂ) :
    globalZetaPolarErrorTerm K τ μ₁ f (quasiCharOfSection τ 1 s') =
      (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (s' - 1) - f 0 / s') := by
  simp [globalZetaPolarErrorTerm]

/-- Invariance of the polar error term $\mathcal{E}(\hat{f}, \check{\chi}) = \mathcal{E}(f, \chi)$
under $(f, \chi) \mapsto (\hat{f}, \check{\chi})$ (Section 4, lines 810–828). -/
theorem globalZetaPolarErrorTerm_invariant (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) :
    globalZetaPolarErrorTerm K τ μ₁ f.fourier (dualQuasiChar χ) =
      globalZetaPolarErrorTerm K τ μ₁ f χ := by
  have hω_iff : quasiCharNormOneRestriction (dualQuasiChar χ) = 1 ↔
      quasiCharNormOneRestriction χ = 1 := by
    rw [quasiCharNormOneRestriction_dualQuasiChar K τ χ, inv_eq_one]
  by_cases hω : quasiCharNormOneRestriction χ = 1
  · have hω' : quasiCharNormOneRestriction (dualQuasiChar χ) = 1 := hω_iff.mpr hω
    simp only [globalZetaPolarErrorTerm, hω, hω', ↓reduceIte,
      NumberField.IdelicZeta.AdelicSchwartz.fourier_fourier_apply, neg_zero,
      quasiCharParam_dualQuasiChar]
    set s := quasiCharParam τ χ
    have h1 : 1 - s - 1 = -s := by ring
    have h2 : f 0 / (-s) - f.fourier 0 / (1 - s) = f.fourier 0 / (s - 1) - f 0 / s := by
      have hsub : -(1 - s) = s - 1 := by ring
      rw [div_neg, ← neg_div_neg_eq (f.fourier 0) (1 - s), hsub]
      ring
    rw [h1, h2]
  · have hω' : quasiCharNormOneRestriction (dualQuasiChar χ) ≠ 1 := mt hω_iff.mp hω
    simp [globalZetaPolarErrorTerm, hω, hω']

end PolarErrorTerm

/-! ### Part 4: Main Theorem: Meromorphic Continuation and Functional Equation -/

section MainTheorem

variable (K : Type*) [Field K] [NumberField K]

/-- **Main Theorem (Theorem 4.0.1, Part 1 — Meromorphic Continuation)**: for every
`f : NumberField.IdelicZeta.AdelicSchwartz K` and every unitary character $\omega$ of
$\mathcal{C}_K^1$, the function $s \mapsto Z(f, \omega \otimes |\cdot|^s)$ extends
meromorphically to all of $\mathbb{C}$. -/
theorem globalZeta_meromorphic (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K)
    (ω : PontryaginDual (IdeleClassGroup.normOne K)) :
    MeromorphicOn (fun s : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω s)) Set.univ := by
  intro s _
  have heq : (fun z : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω z)) =
      fun z : ℂ ↦
        idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω z) +
          idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ ω⁻¹ (1 - z)) +
          globalZetaPolarErrorTerm K τ μ₁ f (quasiCharOfSection τ ω z) := by
    funext z
    rw [globalZeta_split_upper_lower, dualQuasiChar_quasiCharOfSection]
  rw [heq]
  have hm1 : MeromorphicAt (fun z : ℂ ↦
      idelicZetaUpper K τ μ₁ f (quasiCharOfSection τ ω z)) s :=
    ((differentiable_idelicZetaUpper τ μ₁ f ω).analyticAt s).meromorphicAt
  have hm2 : MeromorphicAt (fun z : ℂ ↦
      idelicZetaUpper K τ μ₁ f.fourier (quasiCharOfSection τ ω⁻¹ (1 - z))) s :=
    (((differentiable_idelicZetaUpper τ μ₁ f.fourier ω⁻¹).comp
      (differentiable_const (1 : ℂ) |>.sub differentiable_id)).analyticAt s).meromorphicAt
  have hm3 : MeromorphicAt (fun z : ℂ ↦
      globalZetaPolarErrorTerm K τ μ₁ f (quasiCharOfSection τ ω z)) s := by
    by_cases hω : ω = 1
    · subst hω
      have herr : (fun z : ℂ ↦
          globalZetaPolarErrorTerm K τ μ₁ f (quasiCharOfSection τ 1 z)) =
          fun z : ℂ ↦
            (μ₁.real Set.univ : ℂ) * (f.fourier 0 / (z - 1) - f 0 / z) :=
        funext (globalZetaPolarErrorTerm_of_eq_one K τ μ₁ f)
      rw [herr]
      exact (MeromorphicAt.const _ s).mul
        (((MeromorphicAt.const _ s).div
            ((MeromorphicAt.id s).sub (MeromorphicAt.const 1 s))) |>.sub
          ((MeromorphicAt.const _ s).div (MeromorphicAt.id s)))
    · have herr : (fun z : ℂ ↦
          globalZetaPolarErrorTerm K τ μ₁ f (quasiCharOfSection τ ω z)) =
          fun _ : ℂ ↦ (0 : ℂ) :=
        funext fun z ↦ globalZetaPolarErrorTerm_of_ne_one K τ μ₁ f
          (by simpa [quasiCharNormOneRestriction_quasiCharOfSection] using hω)
      rw [herr]
      exact MeromorphicAt.const 0 s
  exact (hm1.add hm2).add hm3

/-- **Main Theorem (Theorem 4.0.1, Part 2a — Holomorphy on Non-Trivial Components)**: when
$\omega \ne 1$ (i.e., $\mu \ne |\cdot|^{-iy}$ for $y \in \mathbb{R}$),
$s \mapsto Z(f, \omega \otimes |\cdot|^s)$ is entire on $\mathbb{C}$. -/
theorem globalZeta_entire_of_ne_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsMulLeftInvariant] [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K)
    {ω : PontryaginDual (IdeleClassGroup.normOne K)} (hω : ω ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω s)) :=
  differentiable_globalIdelicZeta_of_ne_one τ μ₁ f hω

/-- **Main Theorem (Theorem 4.0.1, Part 2b — Holomorphy Locus on the Principal Component)**:
when $\mu = |\cdot|^{-iy}$ ($y \in \mathbb{R}$), so that $\chi = |\cdot|^{s - iy}$, the function
$s \mapsto Z(f, |\cdot|^{s - iy})$ is holomorphic at every $s \notin \{iy, 1 + iy\}$. -/
theorem globalZeta_holomorphic_away_from_poles (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (y : ℝ) {s : ℂ}
    (hs0 : s ≠ Complex.I * (y : ℂ)) (hs1 : s ≠ 1 + Complex.I * (y : ℂ)) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (z - Complex.I * (y : ℂ)))) s := by
  have hz0 : s - Complex.I * (y : ℂ) ≠ 0 := sub_ne_zero.mpr hs0
  have hz1 : s - Complex.I * (y : ℂ) ≠ 1 := by
    intro h
    apply hs1
    linear_combination h
  have hd : DifferentiableAt ℂ
      (fun z : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 z))
      (s - Complex.I * (y : ℂ)) :=
    differentiableAt_globalIdelicZeta_one τ μ₁ f hz0 hz1
  have hcomp : DifferentiableAt ℂ
      ((fun z : ℂ ↦ globalIdelicZeta K τ μ₁ f (quasiCharOfSection τ 1 z)) ∘
        (fun z : ℂ ↦ z - Complex.I * (y : ℂ))) s :=
    hd.comp s (differentiableAt_id.sub (differentiableAt_const _))
  exact hcomp

/-- **Main Theorem (Theorem 4.0.1, Part 2c — Simple Pole and Residue at $s = iy$)**:
$$\lim_{s \to iy} (s - iy)\,Z(f, |\cdot|^{s - iy}) = -\kappa\,f(0),$$
where $\kappa = \mu_1(\mathcal{C}_K^1)$. -/
theorem globalZeta_residue_at_iy (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (y : ℝ) :
    Tendsto
      (fun s : ℂ ↦ (s - Complex.I * (y : ℂ)) *
        globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (s - Complex.I * (y : ℂ))))
      (𝓝[≠] (Complex.I * (y : ℂ)))
      (𝓝 (-(μ₁.real Set.univ : ℂ) * f 0)) := by
  have hshift : Tendsto (fun s : ℂ ↦ s - Complex.I * (y : ℂ))
      (𝓝[≠] (Complex.I * (y : ℂ))) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ s - Complex.I * (y : ℂ)) (Complex.I * (y : ℂ)) :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.mpr hs
  exact (globalIdelicZeta_residue_zero τ μ₁ f).comp hshift

/-- **Main Theorem (Theorem 4.0.1, Part 2d — Simple Pole and Residue at $s = 1 + iy$)**:
$$\lim_{s \to 1 + iy} (s - (1 + iy))\,Z(f, |\cdot|^{s - iy}) = +\kappa\,\hat{f}(0),$$
where $\kappa = \mu_1(\mathcal{C}_K^1)$. -/
theorem globalZeta_residue_at_one_add_iy (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (y : ℝ) :
    Tendsto
      (fun s : ℂ ↦ (s - (1 + Complex.I * (y : ℂ))) *
        globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (s - Complex.I * (y : ℂ))))
      (𝓝[≠] (1 + Complex.I * (y : ℂ)))
      (𝓝 ((μ₁.real Set.univ : ℂ) * f.fourier 0)) := by
  have hshift : Tendsto (fun s : ℂ ↦ s - Complex.I * (y : ℂ))
      (𝓝[≠] (1 + Complex.I * (y : ℂ))) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun s : ℂ ↦ s - Complex.I * (y : ℂ))
          (1 + Complex.I * (y : ℂ)) :=
        continuousAt_id.sub continuousAt_const
      have hsub : (1 + Complex.I * (y : ℂ)) - Complex.I * (y : ℂ) = 1 := by ring
      simpa [hsub] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h1
      rw [Set.mem_singleton_iff] at h1
      apply hs
      rw [Set.mem_singleton_iff]
      linear_combination h1
  have hcomp := (globalIdelicZeta_residue_one τ μ₁ f).comp hshift
  refine hcomp.congr fun s ↦ ?_
  dsimp only [Function.comp_apply, globalZeta]
  congr 1
  ring

/-- Residue at $s = 0$ ($y = 0$ specialization of `globalZeta_residue_at_iy`). -/
theorem globalZeta_residue_at_zero (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) :
    Tendsto (fun s : ℂ ↦ s * globalZeta K τ μ₁ f (quasiCharOfSection τ 1 s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(μ₁.real Set.univ : ℂ) * f 0)) :=
  globalIdelicZeta_residue_zero τ μ₁ f

/-- Residue at $s = 1$ ($y = 0$ specialization of `globalZeta_residue_at_one_add_iy`). -/
theorem globalZeta_residue_at_one (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) :
    Tendsto (fun s : ℂ ↦ (s - 1) * globalZeta K τ μ₁ f (quasiCharOfSection τ 1 s))
      (𝓝[≠] (1 : ℂ)) (𝓝 ((μ₁.real Set.univ : ℂ) * f.fourier 0)) :=
  globalIdelicZeta_residue_one τ μ₁ f

/-- **Main Theorem (Theorem 4.0.1, Part 3 — Global Functional Equation, eq. (4.1))**:
$$Z(f, \chi) = Z(\hat{f}, \check{\chi})$$
for every `f : NumberField.IdelicZeta.AdelicSchwartz K` and every idele class quasi-character
`χ : HeckeCharacter K`. -/
theorem globalZeta_functional_eq (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K))
    (f : NumberField.IdelicZeta.AdelicSchwartz K) (χ : HeckeCharacter K) :
    globalZeta K τ μ₁ f χ = globalZeta K τ μ₁ f.fourier (dualQuasiChar χ) :=
  globalIdelicZeta_functional_eq τ μ₁ f χ

/-- **Main Theorem (Theorem 4.0.1, bundled Parts 1–3)**: meromorphic continuation on $\mathbb{C}$,
holomorphy locus and simple-pole residues, and global functional equation for `globalZeta`. -/
theorem globalZeta_main_theorem (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) [IsFiniteMeasure μ₁]
    [μ₁.IsMulLeftInvariant] [μ₁.IsInvInvariant]
    (f : NumberField.IdelicZeta.AdelicSchwartz K) :
    (∀ ω : PontryaginDual (IdeleClassGroup.normOne K),
      MeromorphicOn (fun s : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω s)) Set.univ) ∧
    (∀ {ω : PontryaginDual (IdeleClassGroup.normOne K)}, ω ≠ 1 →
      Differentiable ℂ (fun s : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ ω s))) ∧
    (∀ (y : ℝ) {s : ℂ}, s ≠ Complex.I * (y : ℂ) → s ≠ 1 + Complex.I * (y : ℂ) →
      DifferentiableAt ℂ
        (fun z : ℂ ↦ globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (z - Complex.I * (y : ℂ))))
        s) ∧
    (∀ y : ℝ,
      Tendsto
        (fun s : ℂ ↦ (s - Complex.I * (y : ℂ)) *
          globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (s - Complex.I * (y : ℂ))))
        (𝓝[≠] (Complex.I * (y : ℂ)))
        (𝓝 (-(μ₁.real Set.univ : ℂ) * f 0)) ∧
      Tendsto
        (fun s : ℂ ↦ (s - (1 + Complex.I * (y : ℂ))) *
          globalZeta K τ μ₁ f (quasiCharOfSection τ 1 (s - Complex.I * (y : ℂ))))
        (𝓝[≠] (1 + Complex.I * (y : ℂ)))
        (𝓝 ((μ₁.real Set.univ : ℂ) * f.fourier 0))) ∧
    (∀ χ : HeckeCharacter K,
      globalZeta K τ μ₁ f χ = globalZeta K τ μ₁ f.fourier (dualQuasiChar χ)) :=
  ⟨fun ω ↦ globalZeta_meromorphic K τ μ₁ f ω,
   fun hω ↦ globalZeta_entire_of_ne_one K τ μ₁ f hω,
   fun y {_} hs0 hs1 ↦ globalZeta_holomorphic_away_from_poles K τ μ₁ f y hs0 hs1,
   fun y ↦ ⟨globalZeta_residue_at_iy K τ μ₁ f y, globalZeta_residue_at_one_add_iy K τ μ₁ f y⟩,
   fun χ ↦ globalZeta_functional_eq K τ μ₁ f χ⟩

end MainTheorem

/-! ### Part 5: Remarks 4.0.3 & 4.0.4, Rational Witness, and Section 4 Notes -/

section RemarksWitnessesAndNotes

variable (K : Type*) [Field K] [NumberField K]

/-- The volume $\kappa = \mathrm{Vol}(\mathcal{C}_K^1)$ of the compact norm-$1$ idele class group
$\mathcal{C}_K^1 = \mathbb{I}_K^1 / K^\times$ with respect to a finite Haar measure `μ₁`
(Remark 4.0.3, lines 848–850). -/
@[nolint defsWithUnderscore]
def normOneClassGroupVolume (μ₁ : Measure (IdeleClassGroup.normOne K)) : ℝ :=
  μ₁.real Set.univ

/-- Under the probability Haar measure `normOneHaar K`,
$\kappa = \mathrm{Vol}(\mathcal{C}_K^1) = 1$. -/
@[simp]
theorem normOneClassGroupVolume_normOneHaar :
    normOneClassGroupVolume K (normOneHaar K) = 1 :=
  normOneHaar_real_univ K

/-- For any nontrivial finite left-invariant Haar measure `μ₁` on $\mathcal{C}_K^1$, the volume
$\kappa = \mathrm{Vol}(\mathcal{C}_K^1)$ is strictly positive. -/
theorem normOneClassGroupVolume_pos (μ₁ : Measure (IdeleClassGroup.normOne K))
    [IsFiniteMeasure μ₁] (hμ₁ : 0 < μ₁ Set.univ) :
    0 < normOneClassGroupVolume K μ₁ :=
  ENNReal.toReal_pos hμ₁.ne' (measure_ne_top μ₁ Set.univ)

/-- Under the quotient Haar measure `normOneTamagawa K` on
$\mathcal{C}_K^1 = \mathbb{I}_K^1 / K^\times$ induced by `ideleTamagawa K` and counting measure
on $K^\times$, $\kappa = \mathrm{Vol}(\mathcal{C}_K^1) = \mathrm{ideleClassNormOneVolume}\,K$. -/
theorem normOneTamagawa_real_univ_eq_normOneClassGroupVolume :
    normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) =
      ideleClassNormOneVolume K :=
  GlobalNumberFields.normOneTamagawa_real_univ K

/-- Exact equality between the Tamagawa volume constant `ideleClassNormOneVolume K` and the
analytic class number formula residue `NumberField.dedekindZeta_residue K` for any number field
$K$. -/
theorem ideleClassNormOneVolume_eq_dedekindZeta_residue :
    ideleClassNormOneVolume K = NumberField.dedekindZeta_residue K := by
  rw [ideleClassNormOneVolume_def, NumberField.dedekindZeta_residue_def]
  ring

/-- **Remark 4.0.4 (lines 851–857) for arbitrary number fields $K$**: under
`GlobalNumberFields.normOneTamagawa K`, the volume $\mathrm{Vol}(\mathcal{C}_K^1)$ equals
$+\mathrm{Res}_{s=1}\,\zeta_K(s) = \mathrm{dedekindZeta\_residue}\,K$. -/
theorem normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue :
    normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) =
      NumberField.dedekindZeta_residue K :=
  (normOneTamagawa_real_univ_eq_normOneClassGroupVolume K).trans
    (ideleClassNormOneVolume_eq_dedekindZeta_residue K)

/-- **Dirichlet class number formula / Remark 4.0.4 in the real limit $s \to 1^+$**:
for any number field $K$,
$\lim_{s \to 1^+} (s - 1)\zeta_K(s) = \mathrm{Vol}(\mathcal{C}_K^1)$ under
`GlobalNumberFields.normOneTamagawa K`. -/
theorem tendsto_sub_one_mul_dedekindZeta_nhdsGT_normOneTamagawa :
    Tendsto (fun s : ℝ ↦ (s - 1) * NumberField.dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K))) := by
  rw [normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue K]
  exact NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K

/-- **Remark 4.0.4 in the complex punctured limit $s \to 1$**: for any number
field $K$, the continued Dedekind zeta function `TauCeti.LFunctions.dedekindZetaC K` satisfies
$\lim_{s \to 1} (s - 1)\zeta_K(s) = \mathrm{Vol}(\mathcal{C}_K^1)$ under
`GlobalNumberFields.normOneTamagawa K`. -/
theorem tendsto_sub_one_mul_dedekindZetaC_normOneTamagawa :
    Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s) (𝓝[≠] (1 : ℂ))
      (𝓝 (normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) : ℂ)) := by
  have hcont : ContinuousAt (NumberField.Hecke.dedekindZetaMulSubOne K) 1 :=
    (NumberField.Hecke.differentiableOn_dedekindZetaMulSubOne (K := K)).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have htend : Tendsto (NumberField.Hecke.dedekindZetaMulSubOne K) (𝓝[≠] (1 : ℂ))
      (𝓝 (NumberField.dedekindZeta_residue K : ℂ)) := by
    rw [← NumberField.Hecke.dedekindZetaMulSubOne_one (K := K)]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue K]
  refine htend.congr' ?_
  have hre : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), 0 < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have hne0 : ∀ᶠ s : ℂ in 𝓝[≠] (1 : ℂ), s ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
  filter_upwards [hre, hne0, self_mem_nhdsWithin] with s hs_re hs0 hs1
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs1
  rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) hs0 hs1,
    NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs_re hs1]

/-- Residue of `globalZeta K τ (normOneTamagawa K) f` at $s = 1$ in terms of
`NumberField.dedekindZeta_residue K`. -/
theorem globalZeta_residue_at_one_normOneTamagawa (τ : IdeleNormSection K)
    (f : NumberField.IdelicZeta.AdelicSchwartz K) :
    Tendsto
      (fun s : ℂ ↦ (s - 1) * globalZeta K τ (GlobalNumberFields.normOneTamagawa K) f
        (quasiCharOfSection τ 1 s))
      (𝓝[≠] (1 : ℂ))
      (𝓝 ((NumberField.dedekindZeta_residue K : ℂ) * f.fourier 0)) := by
  have hres := globalZeta_residue_at_one K τ (GlobalNumberFields.normOneTamagawa K) f
  have hvol : (GlobalNumberFields.normOneTamagawa K).real Set.univ =
      NumberField.dedekindZeta_residue K :=
    normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue K
  simpa [hvol] using hres

/-- **Formalization note counterexample for Section 4 (Remark 4.0.4, line 854) for every
number field $K$**: $\mathrm{Vol}(\mathcal{C}_K^1) = \mathrm{Res}_{s=1}\,\zeta_K(s) > 0$,
refuting the minus sign in $\mathrm{Vol}(\mathcal{C}_K^1) = -\mathrm{Res}_{s=1}\,\zeta_K(s)$
both in the real limit $s \to 1^+$ and in the complex punctured limit $s \to 1$. -/
theorem dedekindZeta_residue_pos_ne_neg :
    0 < normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) ∧
      Tendsto (fun s : ℝ ↦ (s - 1) * NumberField.dedekindZeta K s) (𝓝[>] 1)
        (𝓝 (normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K))) ∧
      ¬ Tendsto (fun s : ℝ ↦ (s - 1) * NumberField.dedekindZeta K s) (𝓝[>] 1)
        (𝓝 (-normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K))) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s) (𝓝[≠] (1 : ℂ))
        (𝓝 (normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) : ℂ)) ∧
      ¬ Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.LFunctions.dedekindZetaC K s) (𝓝[≠] (1 : ℂ))
        (𝓝 (-(normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) : ℂ))) := by
  have hpos : 0 < normOneClassGroupVolume K (GlobalNumberFields.normOneTamagawa K) := by
    rw [normOneClassGroupVolume_normOneTamagawa_eq_dedekindZeta_residue K]
    exact NumberField.dedekindZeta_residue_pos K
  have hreal := tendsto_sub_one_mul_dedekindZeta_nhdsGT_normOneTamagawa K
  have hcplx := tendsto_sub_one_mul_dedekindZetaC_normOneTamagawa K
  refine ⟨hpos, hreal, fun hneg ↦ ?_, hcplx, fun hneg ↦ ?_⟩
  · have heq := tendsto_nhds_unique hreal hneg
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith
  · have heq := tendsto_nhds_unique hcplx hneg
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.neg_re] at hre
    linarith

/-- **Intended-domain instantiation on $K = \mathbb{Q}$ (Remark 4.0.4 & non-vacuity)**:
instantiating Theorem 4.0.1 on $K = \mathbb{Q}$ with the canonical norm section
`ideleNormSectionOfPlace ℚ Rat.infinitePlace`, the unit-volume Haar measure `normOneHaar ℚ`, and
the canonical Gaussian pure tensor `f = NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ`:
1. $\kappa = \mathrm{Vol}(\mathcal{C}_{\mathbb{Q}}^1) = 1 > 0$;
2. $f(0) = 1$ and $\hat{f}(0) = 1$;
3. $Z(f, |\cdot|_{\mathbb{Q}}^s)$ has simple poles at $s = 0$ and $s = 1$ with non-zero residues
   $-1$ and $+1$;
4. $\mathrm{Res}_{s=1} \zeta_{\mathbb{Q}}(s) = 1 = \kappa > 0$. -/
theorem dedekindZeta_residue_rat_and_gaussian_witness :
    let τ := ideleNormSectionOfPlace ℚ Rat.infinitePlace
    let μ₁ := normOneHaar ℚ
    let f := NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ
    normOneClassGroupVolume ℚ μ₁ = 1 ∧
      0 < normOneClassGroupVolume ℚ μ₁ ∧
      f 0 = 1 ∧
      f.fourier 0 = 1 ∧
      Tendsto (fun s : ℂ ↦ s * globalZeta ℚ τ μ₁ f (quasiCharOfSection τ 1 s))
        (𝓝[≠] (0 : ℂ)) (𝓝 (-1)) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * globalZeta ℚ τ μ₁ f (quasiCharOfSection τ 1 s))
        (𝓝[≠] (1 : ℂ)) (𝓝 1) ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
  dsimp only
  have hf0 : NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ 0 = 1 :=
    NumberField.IdelicZeta.AdelicSchwartz.gaussian_apply_zero
  have hfhat0 : (NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ).fourier 0 = 1 := by
    rw [NumberField.IdelicZeta.AdelicSchwartz.gaussian_fourier_apply_zero,
      Rat.numberField_discr]
    have hr2 : InfinitePlace.nrComplexPlaces ℚ = 0 := by
      simp [InfinitePlace.nrComplexPlaces]
    rw [hr2]
    norm_num
  have hres0 := globalZeta_residue_at_zero ℚ (ideleNormSectionOfPlace ℚ Rat.infinitePlace)
    (normOneHaar ℚ) (NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ)
  have hres1 := globalZeta_residue_at_one ℚ (ideleNormSectionOfPlace ℚ Rat.infinitePlace)
    (normOneHaar ℚ) (NumberField.IdelicZeta.AdelicSchwartz.gaussian ℚ)
  rw [normOneHaar_real_univ, hf0] at hres0
  rw [normOneHaar_real_univ, hfhat0] at hres1
  norm_num at hres0 hres1
  exact ⟨normOneClassGroupVolume_normOneHaar ℚ,
    by rw [normOneClassGroupVolume_normOneHaar]; exact zero_lt_one,
    hf0, hfhat0, hres0, hres1, riemannZeta_residue_one⟩

/-- **Formalization note counterexample for Section 4 (eq. (4.3), lines 668–680)**:
scaling at a single non-archimedean place $v'$ only attains idelic norms in the discrete cyclic
group $q_{v'}^{\mathbb{Z}}$, failing to parametrize $(0, \infty)$. -/
theorem exists_nonarch_place_scaling_not_surjective
    (v' : HeightOneSpectrum (𝓞 K)) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : (v'.adicCompletion K)ˣ,
      ((ideleNorm (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v' u) : ℝ≥0) : ℝ) ≠ r := by
  let _ : Finite (𝓞 K ⧸ v'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v'.ne_bot
  set q : ℝ := (v'.asIdeal.absNorm : ℝ)
  have hq1_nat : 1 < Nat.card (𝓞 K ⧸ v'.asIdeal) := Finite.one_lt_card
  rw [← Ideal.absNorm_eq_natCard] at hq1_nat
  have hq_gt : 1 < q := Nat.one_lt_cast.mpr hq1_nat
  refine ⟨(1 + q) / 2, by linarith, fun u heq ↦ ?_⟩
  rw [coe_ideleNorm_ofAdicCompletion,
    FinitePlace.norm_adicCompletion_eq_absNorm_zpow v' u.ne_zero] at heq
  set n : ℤ := (Valued.v (u : v'.adicCompletion K)).log
  change q ^ n = (1 + q) / 2 at heq
  rcases le_or_gt n 0 with hn | hn
  · have hle : q ^ n ≤ 1 := zpow_le_one_of_nonpos₀ hq_gt.le hn
    linarith
  · have hn1 : (1 : ℤ) ≤ n := hn
    have hge : q ≤ q ^ n := by
      simpa using zpow_le_zpow_right₀ hq_gt.le hn1
    linarith

/-- **Haar measure comparison on $\mathcal{C}_K$ vs. $\mathcal{C}_K^1$ (Proposition 4.0.2 &
Remark 4.0.3)**: the Haar measure `ideleClassHaar τ μ₁` on the full idele class group
$\mathcal{C}_K$ is infinite (`Set.univ` has measure $\top$), whereas `normOneHaar K` on the
compact norm-$1$ subgroup $\mathcal{C}_K^1$ is a probability measure (`Set.univ` has measure
$1 < \top$). This clarifies why the boundary integrals in Proposition 4.0.2 (`\int_{\Ck}`, with
`\Ck := \mathcal{C}_K^1` at `main.tex:49`) and $\kappa = \mathrm{Vol}(\mathcal{C}_K^1)$ in
Remark 4.0.3 converge over $\mathcal{C}_K^1$ while $\mathcal{C}_K$ has infinite Haar measure. -/
theorem not_isFiniteMeasure_ideleClassHaar (τ : IdeleNormSection K)
    (μ₁ : Measure (IdeleClassGroup.normOne K)) (hμ₁ : 0 < μ₁ Set.univ) :
    ideleClassHaar τ μ₁ Set.univ = ⊤ ∧
      ¬ IsFiniteMeasure (ideleClassHaar τ μ₁) ∧
      normOneHaar K Set.univ = 1 := by
  have hmult_top : TauCeti.multHaar (Set.univ : Set ℝ) = ⊤ := by
    rw [← TauCeti.map_volume_exp,
      Measure.map_apply Real.measurable_exp MeasurableSet.univ, Set.preimage_univ,
      Real.volume_univ]
  have hnnreal_top : nnrealUnitsHaar (Set.univ : Set ℝ≥0ˣ) = ⊤ := by
    by_contra hne
    have _ : IsFiniteMeasure nnrealUnitsHaar := ⟨lt_top_iff_ne_top.mpr hne⟩
    let s₀ : Set ℝ≥0ˣ :=
      {t : ℝ≥0ˣ | (1 : ℝ) ≤ ((t : ℝ≥0) : ℝ) ∧ ((t : ℝ≥0) : ℝ) ≤ Real.exp 1}
    have hint1 : (∫ _ : ℝ≥0ˣ, (1 : ℝ) ∂nnrealUnitsHaar) = 0 := by
      rw [integral_nnrealUnitsHaar (fun _ : ℝ≥0ˣ ↦ (1 : ℝ)), integral_const, smul_eq_mul,
        mul_one, Measure.real_def, hmult_top, ENNReal.toReal_top]
    have hzero : nnrealUnitsHaar Set.univ = 0 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
        ENNReal.toReal_eq_zero_iff] at hint1
      exact hint1.resolve_right hne
    have hmeas_s₀ : MeasurableSet s₀ :=
      (isClosed_le continuous_const
          (NNReal.continuous_coe.comp Units.continuous_val)).measurableSet.inter
        (isClosed_le (NNReal.continuous_coe.comp Units.continuous_val)
          continuous_const).measurableSet
    have hint_s₀ : (∫ t : ℝ≥0ˣ, s₀.indicator (fun _ ↦ (1 : ℝ)) t ∂nnrealUnitsHaar) = 1 := by
      rw [integral_nnrealUnitsHaar]
      have hae : (fun t : ℝ ↦ s₀.indicator (fun _ ↦ (1 : ℝ)) (realToNNRealUnits t)) =ᵐ[
          TauCeti.multHaar]
          (Set.Icc (1 : ℝ) (Real.exp 1)).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        by_cases hmem : t ∈ Set.Icc (1 : ℝ) (Real.exp 1)
        · have hmem' : realToNNRealUnits t ∈ s₀ := by
            change (1 : ℝ) ≤ ((realToNNRealUnits t : ℝ≥0) : ℝ) ∧
              ((realToNNRealUnits t : ℝ≥0) : ℝ) ≤ Real.exp 1
            rwa [coe_realToNNRealUnits ht]
          rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
        · have hnot' : realToNNRealUnits t ∉ s₀ := by
            intro h
            apply hmem
            change (1 : ℝ) ≤ ((realToNNRealUnits t : ℝ≥0) : ℝ) ∧
              ((realToNNRealUnits t : ℝ≥0) : ℝ) ≤ Real.exp 1 at h
            rwa [coe_realToNNRealUnits ht] at h
          rw [Set.indicator_of_notMem hnot', Set.indicator_of_notMem hmem]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def,
        TauCeti.multHaar_Icc zero_lt_one (Real.one_le_exp zero_le_one),
        Real.log_exp, Real.log_one, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
    have hzero_int : (∫ t : ℝ≥0ˣ, s₀.indicator (fun _ ↦ (1 : ℝ)) t ∂nnrealUnitsHaar) = 0 := by
      rw [integral_indicator hmeas_s₀, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, measure_mono_null (Set.subset_univ _) hzero, ENNReal.toReal_zero]
    linarith
  have huniv_top : ideleClassHaar τ μ₁ Set.univ = ⊤ := by
    rw [← (measurePreserving_normOneProdEquiv_symm τ μ₁).measure_preimage
        MeasurableSet.univ.nullMeasurableSet,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, hnnreal_top,
      ENNReal.mul_top hμ₁.ne']
  exact ⟨huniv_top, fun hfin ↦ hfin.measure_univ_lt_top.ne huniv_top, normOneHaar_univ K⟩

/-- **Formalization note counterexample for Section 4 (Remark 4.0.4, line 854)**: for
$K = \mathbb{Q}$, $\mathrm{Res}_{s=1} \zeta_{\mathbb{Q}}(s) = 1 > 0$ and
$\mathrm{Vol}(\mathcal{C}_{\mathbb{Q}}^1) = 1$, refuting the minus sign in
$\mathrm{Vol}(\mathcal{C}_K^1) = -\mathrm{Res}_{s=1}\zeta_K(s)$. -/
theorem riemannZeta_residue_pos_ne_neg :
    Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 (1 : ℂ)) ∧
      ¬ Tendsto (fun s : ℂ ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 (-1 : ℂ)) ∧
      normOneClassGroupVolume ℚ (normOneHaar ℚ) = 1 := by
  refine ⟨riemannZeta_residue_one, fun hneg ↦ ?_, normOneClassGroupVolume_normOneHaar ℚ⟩
  have h1 : (1 : ℂ) = -1 := tendsto_nhds_unique riemannZeta_residue_one hneg
  norm_num at h1

end RemarksWitnessesAndNotes

end Papers.arxiv_2307_12007
