module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Caterina Consani,
   "Riemann-Roch for the ring $\mathbb Z$", arXiv:2306.00456, https://arxiv.org/abs/2306.00456,
   DOI: https://doi.org/10.5802/crmath.543. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Arakelov.Divisor.Degree
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Papers.arxiv_2306_00456.IntIntervalGenerator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Adelic $H^0_{\mathbb{S}}(D)$ and Dimension Formula (Theorem 3.3)

Formalizes Section 3 (`\label{RRZ}`, `\eqref{rrforz}`) of Connes and Consani, *Riemann--Roch for the
ring $\mathbb{Z}$* (`arXiv:2306.00456`, lines 299--305):

- **Adelic $D$-box $\mathcal{O}_{\mathbb{A}}(D) \subset \mathbb{A}_{\mathbb{Q}}$**: for an
  Arakelov divisor $D \in \mathrm{Div}_{\mathrm{Ar}}(\mathbb{Q})$ on
  $\overline{\mathrm{Spec}\,\mathbb{Z}}$, defines the finite-place valuation ball
  `finiteAdeleBall D` and the full adelic box `adeleBox D`, showing that
  $\iota^{-1}(\mathcal{O}_{\mathbb{A}}(D)) = H^0_{\mathrm{Ar}}(D) = r_D \mathbb{Z} \cap
  [-e^{\deg D} r_D, e^{\deg D} r_D]$ where $r_D = \mathrm{N}(\mathcal{O}_{\mathbb{Q}}(D)) > 0$.
- **Isomorphism $H^0_{\mathbb{S}}(D) \cong (H\mathbb{Z})_{[-\lfloor e^{\deg D} \rfloor,
  \lfloor e^{\deg D} \rfloor]}$**: defines the adelic zeroth cohomology $\mathbb{S}$-module
  $H^0_{\mathbb{S}}(D) = \iota^{-1}((H\mathbb{A}_{\mathbb{Q}})_{\mathcal{O}_{\mathbb{A}}(D)})$
  and constructs the explicit $\mathbb{S}$-module isomorphism `H0SModuleIsoIntIcc D`.
- **Theorem 3.3 (`\label{RRZ}`, `\eqref{rrforz}`)**: proves
  $$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil + 1$$
  for $\deg D \ge 0$ (where $\lceil x \rceil = \lfloor x \rfloor + 1$ is the strict ceiling
  function) and $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = 0$ for $\deg D < 0$.

## Main declarations
- `Papers.arxiv_2306_00456.ratScale`, `Papers.arxiv_2306_00456.ratScale_pos`,
  `Papers.arxiv_2306_00456.valuation_ratScale`,
  `Papers.arxiv_2306_00456.valuation_le_exp_finPart_iff_mul_inv_mem_integers`.
- `Papers.arxiv_2306_00456.finiteAdeleBall`, `Papers.arxiv_2306_00456.adeleBox`,
  `Papers.arxiv_2306_00456.algebraMap_mem_finiteAdeleBall_iff`,
  `Papers.arxiv_2306_00456.algebraMap_mem_adeleBox_iff_mem_globalSections`,
  `Papers.arxiv_2306_00456.algebraMap_mem_adeleBox_iff_int_and_Icc`.
- `Papers.arxiv_2306_00456.H0SubSModule`, `Papers.arxiv_2306_00456.H0SModule`,
  `Papers.arxiv_2306_00456.H0SSpace`, `Papers.arxiv_2306_00456.H0SModuleIsoIntIcc`,
  `Papers.arxiv_2306_00456.H0SSpaceIsoIntIcc`.
- `Papers.arxiv_2306_00456.deg₂`, `Papers.arxiv_2306_00456.strictCeil`,
  `Papers.arxiv_2306_00456.sDim_H0SSpace_of_nonneg`,
  `Papers.arxiv_2306_00456.sDim_H0SSpace_toNat_of_nonneg`,
  `Papers.arxiv_2306_00456.sDim_H0SSpace_of_neg`.

## Source correspondence
From `RRZ.tex` Section 3 (lines 299--305):
- Theorem 3.3 (`\label{RRZ}`, `\eqref{rrforz}`, lines 299--305).
-/

@[expose] public section

namespace Papers.arxiv_2306_00456

open CategoryTheory IsDedekindDomain NumberField
open scoped nonZeroDivisors

/-! ### Section 1: Ideal Scale $r_D$ and Finite-Place Valuation Bounds -/

section RatScale

/-- The positive rational scale $r_D := \mathrm{N}(\mathcal{O}_{\mathbb{Q}}(D)) \in \mathbb{Q}_{>0}$
generating the fractional ideal $\mathcal{O}_{\mathbb{Q}}(D) = r_D \mathbb{Z}$. -/
noncomputable def ratScale (D : NumberField.ArakelovDivisor ℚ) : ℚ :=
  FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ)

lemma ratScale_def (D : NumberField.ArakelovDivisor ℚ) :
    ratScale D = FractionalIdeal.absNorm (D.fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := rfl

/-- Product expansion
$r_D = \prod_{\mathfrak{p}} (\mathrm{N}\mathfrak{p})^{-D_{\mathrm{fin}}(\mathfrak{p})}$. -/
theorem ratScale_eq_finPart_prod (D : NumberField.ArakelovDivisor ℚ) :
    ratScale D = D.finPart.prod fun p n ↦ (Ideal.absNorm p.asIdeal : ℚ) ^ (-n) := by
  have hcoe : (D.fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      D.finPart.prod fun p n ↦ (p.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ^ (-n) := by
    rw [ArakelovDivisor.fractionalIdeal_def, Finsupp.prod, ← Units.coeHom_apply, map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  rw [ratScale_def, hcoe, Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [map_zpow₀, FractionalIdeal.coeIdeal_absNorm]

/-- Positivity $r_D > 0$ of the ideal scale of any Arakelov divisor over $\mathbb{Q}$. -/
theorem ratScale_pos (D : NumberField.ArakelovDivisor ℚ) : 0 < ratScale D := by
  rw [ratScale_eq_finPart_prod, Finsupp.prod]
  refine Finset.prod_pos fun p _ ↦ zpow_pos ?_ _
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm p).pos

lemma ratScale_ne_zero (D : NumberField.ArakelovDivisor ℚ) : ratScale D ≠ 0 :=
  (ratScale_pos D).ne'

/-- At every height-one prime $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}}$, the $\mathfrak{p}$-adic
valuation of $r_D$ is $\exp(D_{\mathrm{fin}}(\mathfrak{p}))$. -/
theorem valuation_ratScale (D : NumberField.ArakelovDivisor ℚ) (p : HeightOneSpectrum (𝓞 ℚ)) :
    p.valuation ℚ (ratScale D) = WithZero.exp (D.finPart p) := by
  classical
  rw [ratScale_eq_finPart_prod, Finsupp.prod, map_prod]
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert p D.finPart.support
  have hprod_S : (∏ q ∈ D.finPart.support,
      p.valuation ℚ ((Ideal.absNorm q.asIdeal : ℚ) ^ (-D.finPart q))) =
      ∏ q ∈ S, p.valuation ℚ ((Ideal.absNorm q.asIdeal : ℚ) ^ (-D.finPart q)) := by
    refine Finset.prod_subset (Finset.subset_insert p D.finPart.support) fun q _ hq_not ↦ ?_
    have hq0 : D.finPart q = 0 := Finsupp.notMem_support_iff.mp hq_not
    simp [hq0]
  rw [hprod_S, ← Finset.mul_prod_erase S _ (Finset.mem_insert_self p _)]
  have hp_term : p.valuation ℚ ((Ideal.absNorm p.asIdeal : ℚ) ^ (-D.finPart p)) =
      WithZero.exp (D.finPart p) := by
    rw [map_zpow₀, Rat.HeightOneSpectrum.absNorm_asIdeal,
      Rat.HeightOneSpectrum.valuation_natGenerator, ← WithZero.exp_zsmul, smul_eq_mul]
    congr 1; ring
  have hother_term : (∏ q ∈ S.erase p,
      p.valuation ℚ ((Ideal.absNorm q.asIdeal : ℚ) ^ (-D.finPart q))) = 1 := by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    rw [map_zpow₀, Rat.HeightOneSpectrum.absNorm_asIdeal,
      Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hne, one_zpow]
  rw [hp_term, hother_term, mul_one]

/-- A local finite adele $x \in \mathbb{Q}_{\mathfrak{p}}$ satisfies
$\lvert x \rvert_{\mathfrak{p}} \le \exp(D_{\mathrm{fin}}(\mathfrak{p}))$ if and only if
$x \cdot r_D^{-1} \in \mathcal{O}_{\mathbb{Q}, \mathfrak{p}}$. -/
theorem valuation_le_exp_finPart_iff_mul_inv_mem_integers (D : NumberField.ArakelovDivisor ℚ)
    (p : HeightOneSpectrum (𝓞 ℚ)) (x : p.adicCompletion ℚ) :
    Valued.v x ≤ WithZero.exp (D.finPart p) ↔
      x * algebraMap ℚ (p.adicCompletion ℚ) (ratScale D)⁻¹ ∈ p.adicCompletionIntegers ℚ := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, map_inv₀]
  have hval : Valued.v ((algebraMap ℚ (p.adicCompletion ℚ)) (ratScale D)) =
      WithZero.exp (D.finPart p) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' p (ratScale D)).trans
      (valuation_ratScale D p)
  rw [hval]
  constructor
  · intro hx
    calc Valued.v x * (WithZero.exp (D.finPart p))⁻¹
        ≤ WithZero.exp (D.finPart p) * (WithZero.exp (D.finPart p))⁻¹ :=
          mul_le_mul_left hx _
      _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero
  · intro hx
    calc Valued.v x
        = (Valued.v x * (WithZero.exp (D.finPart p))⁻¹) * WithZero.exp (D.finPart p) := by
          rw [mul_assoc, inv_mul_cancel₀ WithZero.exp_ne_zero, mul_one]
      _ ≤ 1 * WithZero.exp (D.finPart p) := mul_le_mul_left hx _
      _ = WithZero.exp (D.finPart p) := one_mul _

end RatScale

/-! ### Section 2: Adelic $D$-Box $\mathcal{O}_{\mathbb{A}}(D)$ and Global Sections -/

section AdelicBox

/-- The finite-adele ball $\widehat{\mathcal{O}}(D) := \{ a \in \mathbb{A}_{\mathbb{Q}}^f \mid
\forall \mathfrak{p},\; \lvert a_{\mathfrak{p}} \rvert_{\mathfrak{p}} \le
\exp(D_{\mathrm{fin}}(\mathfrak{p})) \}$. -/
def finiteAdeleBall (D : NumberField.ArakelovDivisor ℚ) : Set (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
  {a | ∀ p : HeightOneSpectrum (𝓞 ℚ), Valued.v (a p) ≤ WithZero.exp (D.finPart p)}

lemma finiteAdeleBall_def (D : NumberField.ArakelovDivisor ℚ) :
    finiteAdeleBall D =
      {a | ∀ p : HeightOneSpectrum (𝓞 ℚ), Valued.v (a p) ≤ WithZero.exp (D.finPart p)} := rfl

@[simp, grind =] lemma mem_finiteAdeleBall_iff (D : NumberField.ArakelovDivisor ℚ)
    (a : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    a ∈ finiteAdeleBall D ↔
      ∀ p : HeightOneSpectrum (𝓞 ℚ), Valued.v (a p) ≤ WithZero.exp (D.finPart p) := Iff.rfl

/-- Characterization of `finiteAdeleBall D` via scaling by `(ratScale D)⁻¹` into
`FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ`. -/
theorem mem_finiteAdeleBall_iff_mul_inv_mem_integralAdeles (D : NumberField.ArakelovDivisor ℚ)
    (a : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    a ∈ finiteAdeleBall D ↔
      a * algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (ratScale D)⁻¹ ∈
        FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ := by
  simp only [mem_finiteAdeleBall_iff, FiniteAdeleRing.mem_integralAdeles,
    FiniteAdeleRing.mul_apply, valuation_le_exp_finPart_iff_mul_inv_mem_integers]
  rfl

lemma zero_mem_finiteAdeleBall (D : NumberField.ArakelovDivisor ℚ) :
    (0 : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ finiteAdeleBall D := fun p ↦ by
  simp

/-- The full adelic box $\mathcal{O}_{\mathbb{A}}(D) \subset \mathbb{A}_{\mathbb{Q}}$ of an
Arakelov divisor $D$ on $\overline{\mathrm{Spec}\,\mathbb{Z}}$. -/
def adeleBox (D : NumberField.ArakelovDivisor ℚ) : Set (NumberField.AdeleRing (𝓞 ℚ) ℚ) :=
  {a | a.2 ∈ finiteAdeleBall D ∧ ∀ w : InfinitePlace ℚ, ‖a.1 w‖ * Real.exp (-D.infPart w) ≤ 1}

lemma adeleBox_def (D : NumberField.ArakelovDivisor ℚ) :
    adeleBox D =
      {a | a.2 ∈ finiteAdeleBall D ∧
        ∀ w : InfinitePlace ℚ, ‖a.1 w‖ * Real.exp (-D.infPart w) ≤ 1} := rfl

@[simp, grind =] lemma mem_adeleBox_iff (D : NumberField.ArakelovDivisor ℚ)
    (a : NumberField.AdeleRing (𝓞 ℚ) ℚ) :
    a ∈ adeleBox D ↔
      a.2 ∈ finiteAdeleBall D ∧
        ∀ w : InfinitePlace ℚ, ‖a.1 w‖ * Real.exp (-D.infPart w) ≤ 1 := Iff.rfl

lemma zero_mem_adeleBox (D : NumberField.ArakelovDivisor ℚ) :
    (0 : NumberField.AdeleRing (𝓞 ℚ) ℚ) ∈ adeleBox D :=
  ⟨zero_mem_finiteAdeleBall D, fun w ↦ by
    change ‖(0 : w.Completion)‖ * Real.exp (-D.infPart w) ≤ 1
    simp⟩

/-- A rational number $q \in \mathbb{Q}$ lies in $\widehat{\mathcal{O}}(D)$ if and only if
$q \in r_D \mathbb{Z}$. -/
theorem algebraMap_mem_finiteAdeleBall_iff (D : NumberField.ArakelovDivisor ℚ) (q : ℚ) :
    algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q ∈ finiteAdeleBall D ↔
      ∃ n : ℤ, q = (n : ℚ) * ratScale D := by
  rw [mem_finiteAdeleBall_iff_mul_inv_mem_integralAdeles, ← map_mul,
    FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Rat.ringOfIntegersEquiv z, ?_⟩
    have hz' : ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) = q * (ratScale D)⁻¹ := by
      rw [Rat.ringOfIntegersEquiv_apply_coe, hz]
    calc q = (q * (ratScale D)⁻¹) * ratScale D :=
          (div_mul_cancel₀ q (ratScale_ne_zero D)).symm
      _ = ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) * ratScale D := by rw [hz']
  · rintro ⟨n, rfl⟩
    refine ⟨Rat.ringOfIntegersEquiv.symm n, ?_⟩
    change ((Rat.ringOfIntegersEquiv.symm n : 𝓞 ℚ) : ℚ) = (n : ℚ) * ratScale D * (ratScale D)⁻¹
    rw [Rat.ringOfIntegersEquiv_symm_apply_coe, mul_inv_cancel_right₀ (ratScale_ne_zero D)]

/-- Exact archimedean exponential identity $\exp(D_\infty(w_\infty)) = r_D \exp(\deg D)$ over
$\mathbb{Q}$. -/
theorem exp_infPart_rat_eq_ratScale_mul_exp_degree (D : NumberField.ArakelovDivisor ℚ) :
    Real.exp (D.infPart Rat.infinitePlace) = (ratScale D : ℝ) * Real.exp D.degree := by
  have hsum : (∑ w : InfinitePlace ℚ, (w.mult : ℝ) * D.infPart w) =
      D.infPart Rat.infinitePlace := by
    have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
      ext w
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w Rat.infinitePlace),
        fun _ ↦ Finset.mem_univ w⟩
    have hmult : Rat.infinitePlace.mult = 1 :=
      InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
    rw [huniv, Finset.sum_singleton, hmult, Nat.cast_one, one_mul]
  rw [← hsum, ← D.absNorm_fractionalIdeal_mul_norm, ratScale_def, ArakelovDivisor.norm_def]

/-- Principal fractional ideal representation
$\mathcal{O}_{\mathbb{Q}}(D) = r_D \mathcal{O}_{\mathbb{Q}}$. -/
theorem coe_fractionalIdeal_eq_spanSingleton_ratScale (D : NumberField.ArakelovDivisor ℚ) :
    (D.fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (ratScale D) := by
  have hcoe : (D.fractionalIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      D.finPart.prod fun p n ↦ (p.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) ^ (-n) := by
    rw [ArakelovDivisor.fractionalIdeal_def, Finsupp.prod, ← Units.coeHom_apply, map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  have hp_span : ∀ p : HeightOneSpectrum (𝓞 ℚ),
      (p.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Ideal.absNorm p.asIdeal : ℚ) := fun p ↦ by
    calc (p.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
        = ((Ideal.span {(Ideal.absNorm p.asIdeal : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) :
            FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
          rw [Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
      _ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Ideal.absNorm p.asIdeal : ℚ) := by
          rw [FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  rw [hcoe, ratScale_eq_finPart_prod, Finsupp.prod, Finsupp.prod,
    map_prod (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ : ℚ →*₀ FractionalIdeal (𝓞 ℚ)⁰ ℚ)]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hp_span p, map_zpow₀ (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ : ℚ →*₀ FractionalIdeal (𝓞 ℚ)⁰ ℚ)]

private lemma norm_adele_rat_fst (w : InfinitePlace ℚ) (q : ℚ) :
    ‖(algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 w‖ = |(q : ℝ)| := by
  have h1 : (algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 w = (q : w.Completion) :=
    map_ratCast (algebraMap ℚ w.Completion) q
  rw [h1, InfinitePlace.Completion.Rat.norm_infinitePlace_completion, Rat.cast_abs]

/-- Rational elements in `adeleBox D` coincide with the Arakelov global sections
`D.globalSections`. -/
theorem algebraMap_mem_adeleBox_iff_mem_globalSections (D : NumberField.ArakelovDivisor ℚ) (q : ℚ) :
    algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q ∈ adeleBox D ↔ q ∈ D.globalSections := by
  rw [mem_adeleBox_iff, AdeleRing.algebraMap_snd_def, algebraMap_mem_finiteAdeleBall_iff,
    ArakelovDivisor.mem_globalSections, coe_fractionalIdeal_eq_spanSingleton_ratScale]
  have harch : (∀ w : InfinitePlace ℚ,
      ‖(algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q).1 w‖ * Real.exp (-D.infPart w) ≤ 1) ↔
      ∀ w : InfinitePlace ℚ, D.archNormAt w q ≤ 1 := by
    refine forall_congr' fun w ↦ ?_
    rw [norm_adele_rat_fst, ArakelovDivisor.archNormAt_def, Rat.infinitePlace_apply, Rat.cast_abs]
  rw [harch]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨n, rfl⟩
    refine (FractionalIdeal.mem_spanSingleton (𝓞 ℚ)⁰).mpr ⟨Rat.ringOfIntegersEquiv.symm n, ?_⟩
    rw [Algebra.smul_def]
    change ((Rat.ringOfIntegersEquiv.symm n : 𝓞 ℚ) : ℚ) * ratScale D = _
    rw [Rat.ringOfIntegersEquiv_symm_apply_coe, mul_comm]
  · intro hq
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 ℚ)⁰).mp hq
    refine ⟨Rat.ringOfIntegersEquiv r, ?_⟩
    rw [← hr, Algebra.smul_def, Rat.ringOfIntegersEquiv_apply_coe, mul_comm]

/-- Explicit lattice-and-interval characterization of rational elements in `adeleBox D`:
$q \in \iota^{-1}(\mathcal{O}_{\mathbb{A}}(D))$ iff $q = n \cdot r_D$ with
$n \in [-\lfloor e^{\deg D} \rfloor, \lfloor e^{\deg D} \rfloor]$. -/
theorem algebraMap_mem_adeleBox_iff_int_and_Icc (D : NumberField.ArakelovDivisor ℚ) (q : ℚ) :
    algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) q ∈ adeleBox D ↔
      ∃ n : ℤ, q = (n : ℚ) * ratScale D ∧
        n ∈ Set.Icc (-⌊Real.exp D.degree⌋) ⌊Real.exp D.degree⌋ := by
  rw [mem_adeleBox_iff, AdeleRing.algebraMap_snd_def, algebraMap_mem_finiteAdeleBall_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩, harch⟩
    refine ⟨n, rfl, ?_⟩
    have hw := harch Rat.infinitePlace
    have hr_pos : 0 < (ratScale D : ℝ) := Rat.cast_pos.mpr (ratScale_pos D)
    rw [norm_adele_rat_fst, Rat.cast_mul, Rat.cast_intCast, abs_mul,
      abs_of_pos hr_pos, mul_assoc] at hw
    have hle2 : |(n : ℝ)| ≤ Real.exp D.degree := by
      have hmul : |(n : ℝ)| * (ratScale D : ℝ) ≤ Real.exp (D.infPart Rat.infinitePlace) := by
        calc |(n : ℝ)| * (ratScale D : ℝ)
            = |(n : ℝ)| * ((ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace)) *
                Real.exp (D.infPart Rat.infinitePlace) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 1 * Real.exp (D.infPart Rat.infinitePlace) :=
              mul_le_mul_of_nonneg_right hw (Real.exp_nonneg _)
          _ = Real.exp (D.infPart Rat.infinitePlace) := one_mul _
      rw [exp_infPart_rat_eq_ratScale_mul_exp_degree, mul_comm (ratScale D : ℝ)] at hmul
      exact le_of_mul_le_mul_right hmul hr_pos
    rw [← Int.cast_abs] at hle2
    exact abs_le.mp (Int.le_floor.mpr hle2)
  · rintro ⟨n, rfl, hn⟩
    refine ⟨⟨n, rfl⟩, fun w ↦ ?_⟩
    have hr_pos : 0 < (ratScale D : ℝ) := Rat.cast_pos.mpr (ratScale_pos D)
    rw [norm_adele_rat_fst, Subsingleton.elim w Rat.infinitePlace, Rat.cast_mul, Rat.cast_intCast,
      abs_mul, abs_of_pos hr_pos]
    have habs : |(n : ℝ)| ≤ Real.exp D.degree := by
      rw [← Int.cast_abs]
      exact Int.le_floor.mp (abs_le.mpr hn)
    calc |(n : ℝ)| * (ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace)
        ≤ Real.exp D.degree * (ratScale D : ℝ) * Real.exp (-D.infPart Rat.infinitePlace) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs hr_pos.le) (Real.exp_nonneg _)
      _ = ((ratScale D : ℝ) * Real.exp D.degree) * Real.exp (-D.infPart Rat.infinitePlace) := by
          ring
      _ = Real.exp (D.infPart Rat.infinitePlace) * Real.exp (-D.infPart Rat.infinitePlace) := by
          rw [← exp_infPart_rat_eq_ratScale_mul_exp_degree]
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end AdelicBox

/-! ### Section 3: Adelic $H^0_{\mathbb{S}}(D)$ and Theorem 3.3 -/

section ZeroCohomology

/-- The sub-$\mathbb{S}$-module $H^0_{\mathbb{S}}(D) =
\iota^{-1}((H\mathbb{A}_{\mathbb{Q}})_{\mathcal{O}_{\mathbb{A}}(D)}) \subseteq H\mathbb{Q}$
of an Arakelov divisor $D$ on $\overline{\mathrm{Spec}\,\mathbb{Z}}$. -/
noncomputable def H0SubSModule (D : NumberField.ArakelovDivisor ℚ) : SubSModule (emSModule ℚ) :=
  subsetSumSubSModule ℚ
    ((algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ)) ⁻¹' adeleBox D)
    (by simpa using zero_mem_adeleBox D)

lemma H0SubSModule_def (D : NumberField.ArakelovDivisor ℚ) :
    H0SubSModule D =
      subsetSumSubSModule ℚ
        ((algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ)) ⁻¹' adeleBox D)
        (by simpa using zero_mem_adeleBox D) := rfl

/-- Adelic subset-sum characterization of $H^0_{\mathbb{S}}(D)(k_+)$: a tuple $q \in \mathbb{Q}^k$
belongs to $H^0_{\mathbb{S}}(D)(k_+)$ iff all subset sums $\sum_{i \in Z} \iota(q_i)$ lie in
$\mathcal{O}_{\mathbb{A}}(D)$. -/
theorem mem_H0SubSModule_iff_subsetSum_adeleBox (D : NumberField.ArakelovDivisor ℚ) {k : ℕ}
    {q : Fin k → ℚ} :
    q ∈ (H0SubSModule D).carrier k ↔
      IsSubsetSumIn (adeleBox D)
        (fun i ↦ algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ) (q i)) := by
  change IsSubsetSumIn ((algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ)) ⁻¹' adeleBox D) q ↔ _
  simp only [isSubsetSumIn_iff, Set.mem_preimage, map_sum]

/-- The zeroth cohomology $\mathbb{S}$-module $H^0_{\mathbb{S}}(D)$ of an Arakelov divisor $D$. -/
noncomputable def H0SModule (D : NumberField.ArakelovDivisor ℚ) : SModule.{0} :=
  (H0SubSModule D).toSModule

lemma H0SModule_def (D : NumberField.ArakelovDivisor ℚ) :
    H0SModule D = (H0SubSModule D).toSModule := rfl

/-- The diagonally tolerant $\mathbb{S}$-module $\Delta(H^0_{\mathbb{S}}(D))$. -/
noncomputable def H0SSpace (D : NumberField.ArakelovDivisor ℚ) : GammaTolerance.{0} :=
  diagGammaTolerance.obj (H0SModule D)

lemma H0SSpace_def (D : NumberField.ArakelovDivisor ℚ) :
    H0SSpace D = diagGammaTolerance.obj (H0SModule D) := rfl

lemma mem_H0SubSModule_iff_int_and_Icc (D : NumberField.ArakelovDivisor ℚ) {k : ℕ}
    {q : Fin k → ℚ} :
    q ∈ (H0SubSModule D).carrier k ↔
      (∀ i : Fin k, ∃ n : ℤ, q i = (n : ℚ) * ratScale D) ∧
        IsSubsetSumIn (Set.Icc (-⌊Real.exp D.degree⌋) ⌊Real.exp D.degree⌋)
          (fun i ↦ (q i / ratScale D).num) := by
  change IsSubsetSumIn ((algebraMap ℚ (NumberField.AdeleRing (𝓞 ℚ) ℚ)) ⁻¹' adeleBox D) q ↔ _
  simp only [isSubsetSumIn_iff, Set.mem_preimage]
  constructor
  · intro hq
    have hlat : ∀ i : Fin k, ∃ n : ℤ, q i = (n : ℚ) * ratScale D := fun i ↦ by
      have hi := hq {i}
      simp only [Finset.sum_singleton] at hi
      exact ((algebraMap_mem_adeleBox_iff_int_and_Icc D (q i)).mp hi).imp fun _ hn ↦ hn.1
    refine ⟨hlat, fun Z ↦ ?_⟩
    obtain ⟨m, hm_eq, hm_Icc⟩ :=
      (algebraMap_mem_adeleBox_iff_int_and_Icc D (∑ i ∈ Z, q i)).mp (hq Z)
    have hnum_eq : (∑ i ∈ Z, (q i / ratScale D).num) = m := by
      have hqZ : (∑ i ∈ Z, q i) = ((∑ i ∈ Z, (q i / ratScale D).num : ℤ) : ℚ) * ratScale D := by
        push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨ni, hni⟩ := hlat i
        rw [hni, mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast]
      rw [hqZ] at hm_eq
      exact Int.cast_injective (mul_right_cancel₀ (ratScale_ne_zero D) hm_eq)
    rwa [hnum_eq]
  · rintro ⟨hlat, hIcc⟩ Z
    rw [algebraMap_mem_adeleBox_iff_int_and_Icc]
    refine ⟨∑ i ∈ Z, (q i / ratScale D).num, ?_, hIcc Z⟩
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨ni, hni⟩ := hlat i
    rw [hni, mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast]

/-- Additive homomorphism $n \mapsto n \cdot r_D : \mathbb{Z} \to+ \mathbb{Q}$. -/
noncomputable def intToRatScaleHom (D : NumberField.ArakelovDivisor ℚ) : ℤ →+ ℚ where
  toFun n := (n : ℚ) * ratScale D
  map_zero' := by simp
  map_add' a b := by push_cast; ring

/-- Canonical isomorphism of $\mathbb{S}$-modules
$$H^0_{\mathbb{S}}(D) \cong (H\mathbb{Z})_{[-\lfloor \exp(\deg D) \rfloor,
  \lfloor \exp(\deg D) \rfloor]},$$
obtained by rescaling the lattice $r_D \mathbb{Z}$ by
$r_D = \mathrm{N}(\mathcal{O}_{\mathbb{Q}}(D))$. -/
noncomputable def H0SModuleIsoIntIcc (D : NumberField.ArakelovDivisor ℚ) :
    H0SModule D ≅
      intIccSModule ⌊Real.exp D.degree⌋
        (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le) where
  hom :=
    { app := fun k (q : (H0SModule D).obj k) ↦
        Subtype.mk (fun i ↦ ((Subtype.val q : Fin k → ℚ) i / ratScale D).num)
          ((mem_H0SubSModule_iff_int_and_Icc D).mp (Subtype.property q)).2
      app_zero' := fun k ↦ Subtype.ext (funext fun i ↦ by
        change (((0 : Fin k → ℚ) i) / ratScale D).num = (0 : Fin k → ℤ) i
        simp)
      naturality' := fun {k l} f (q : (H0SModule D).obj k) ↦ Subtype.ext (funext fun j ↦ by
        have hlat := ((mem_H0SubSModule_iff_int_and_Icc D).mp (Subtype.property q)).1
        have hq_eq : (Subtype.val q : Fin k → ℚ) =
            fun i ↦ intToRatScaleHom D (((Subtype.val q : Fin k → ℚ) i / ratScale D).num) :=
          funext fun i ↦ by
            obtain ⟨ni, hni⟩ := hlat i
            change _ = (((Subtype.val q : Fin k → ℚ) i / ratScale D).num : ℚ) * ratScale D
            rw [hni, mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast]
        have hnat : intToRatScaleHom D
            (emMapFun f (fun i ↦ ((Subtype.val q : Fin k → ℚ) i / ratScale D).num) j) =
            emMapFun f (fun i ↦ intToRatScaleHom D
              (((Subtype.val q : Fin k → ℚ) i / ratScale D).num)) j :=
          congrFun (SModule.naturality (emMap (intToRatScaleHom D)) f
            (fun i ↦ ((Subtype.val q : Fin k → ℚ) i / ratScale D).num)) j
        change ((emMapFun f (Subtype.val q : Fin k → ℚ) j) / ratScale D).num =
          emMapFun f (fun i ↦ ((Subtype.val q : Fin k → ℚ) i / ratScale D).num) j
        conv_lhs => rw [hq_eq]
        rw [← hnat]
        change (((emMapFun f (fun i ↦
          ((Subtype.val q : Fin k → ℚ) i / ratScale D).num) j : ℤ) : ℚ) *
          ratScale D / ratScale D).num = _
        rw [mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast]) }
  inv :=
    { app := fun k
        (m : (intIccSModule ⌊Real.exp D.degree⌋
          (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le)).obj k) ↦
        Subtype.mk (fun i ↦ ((Subtype.val m : Fin k → ℤ) i : ℚ) * ratScale D)
          ((mem_H0SubSModule_iff_int_and_Icc D).mpr ⟨fun i ↦
            ⟨(Subtype.val m : Fin k → ℤ) i, rfl⟩,
            fun Z ↦ by
              have hsim : (∑ i ∈ Z,
                  ((((Subtype.val m : Fin k → ℤ) i : ℚ) * ratScale D) / ratScale D).num) =
                  ∑ i ∈ Z, (Subtype.val m : Fin k → ℤ) i :=
                Finset.sum_congr rfl fun i _ ↦ by
                  rw [mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast]
              rw [hsim]
              exact Subtype.property m Z⟩)
      app_zero' := fun k ↦ Subtype.ext (funext fun i ↦ by
        change (((0 : Fin k → ℤ) i : ℚ) * ratScale D) = (0 : Fin k → ℚ) i
        simp)
      naturality' := fun {k l} f
        (m : (intIccSModule ⌊Real.exp D.degree⌋
          (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le)).obj k) ↦ Subtype.ext
        (SModule.naturality (emMap (intToRatScaleHom D)) f (Subtype.val m : Fin k → ℤ)) }
  hom_inv_id := SModule.hom_ext fun k q ↦ Subtype.ext (funext fun i ↦ by
    obtain ⟨ni, hni⟩ := ((mem_H0SubSModule_iff_int_and_Icc D).mp (Subtype.property q)).1 i
    change (((Subtype.val q : Fin k → ℚ) i / ratScale D).num : ℚ) * ratScale D =
      (Subtype.val q : Fin k → ℚ) i
    rw [hni, mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast])
  inv_hom_id := SModule.hom_ext fun k m ↦ Subtype.ext (funext fun i ↦ by
    change ((((Subtype.val m : Fin k → ℤ) i : ℚ) * ratScale D) / ratScale D).num =
      (Subtype.val m : Fin k → ℤ) i
    rw [mul_div_cancel_right₀ _ (ratScale_ne_zero D), Rat.num_intCast])

/-- Canonical isomorphism of tolerant $\mathbb{S}$-modules
$\Delta(H^0_{\mathbb{S}}(D)) \cong \Delta((H\mathbb{Z})_{[-\lfloor \exp(\deg D) \rfloor,
\lfloor \exp(\deg D) \rfloor]})$. -/
noncomputable def H0SSpaceIsoIntIcc (D : NumberField.ArakelovDivisor ℚ) :
    H0SSpace D ≅
      intIccSpace ⌊Real.exp D.degree⌋ (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le) :=
  diagGammaTolerance.mapIso (H0SModuleIsoIntIcc D)

/-- Reduction of $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D)$ to
$\dim_{\mathbb{S}}((H\mathbb{Z})_{[-\lfloor \exp(\deg D) \rfloor,
\lfloor \exp(\deg D) \rfloor]})$. -/
theorem sDim_H0SSpace_eq_intIcc (D : NumberField.ArakelovDivisor ℚ) :
    sDim (H0SSpace D) =
      sDim (intIccSpace ⌊Real.exp D.degree⌋
        (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le)) :=
  sDim_eq_of_iso (H0SSpaceIsoIntIcc D)

/-- The base-$2$ Arakelov degree $\deg_2(D) = \deg(D) / \log 2$ (`RRZ.tex` line 170). -/
noncomputable def deg₂ (D : NumberField.ArakelovDivisor ℚ) : ℝ := D.degree / Real.log 2

lemma deg₂_def (D : NumberField.ArakelovDivisor ℚ) : deg₂ D = D.degree / Real.log 2 := rfl

@[simp, grind =] lemma deg₂_zero : deg₂ 0 = 0 := by simp [deg₂]

@[simp, grind =] lemma deg₂_add (D E : NumberField.ArakelovDivisor ℚ) :
    deg₂ (D + E) = deg₂ D + deg₂ E := by
  simp [deg₂, map_add, add_div]

@[simp, grind =] lemma deg₂_neg (D : NumberField.ArakelovDivisor ℚ) :
    deg₂ (-D) = -deg₂ D := by
  simp [deg₂, map_neg, neg_div]

@[simp, grind =] lemma deg₂_sub (D E : NumberField.ArakelovDivisor ℚ) :
    deg₂ (D - E) = deg₂ D - deg₂ E := by
  simp [deg₂, map_sub, sub_div]

/-- The strict ceiling function $\lceil x \rceil = \lfloor x \rfloor + 1$ (`RRZ.tex` line 264:
"the ceiling function which associates to $x$ the smallest integer $> x$"). -/
noncomputable def strictCeil (x : ℝ) : ℤ := ⌊x⌋ + 1

lemma strictCeil_def (x : ℝ) : strictCeil x = ⌊x⌋ + 1 := rfl

/-- Characterization of `strictCeil x = n`: $n - 1 \le x < n$. -/
theorem strictCeil_eq_iff (x : ℝ) (n : ℤ) :
    strictCeil x = n ↔ (n : ℝ) - 1 ≤ x ∧ x < n := by
  rw [strictCeil_def]
  constructor
  · intro h
    have hfl : ⌊x⌋ = n - 1 := by omega
    rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel] at hfl
    exact hfl
  · rintro ⟨h1, h2⟩
    have hfl : ⌊x⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

/-- `strictCeil x` is the least integer strictly greater than $x$ (`RRZ.tex` line 264). -/
theorem lt_strictCeil_and_le (x : ℝ) :
    (x < strictCeil x) ∧ ∀ m : ℤ, x < m → strictCeil x ≤ m := by
  have h := (strictCeil_eq_iff x (strictCeil x)).mp rfl
  refine ⟨h.2, fun m hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hm_le : (m : ℝ) ≤ (strictCeil x : ℝ) - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt hlt
  linarith [h.1]

/-- **Theorem 3.3 (`\label{RRZ}`, `\eqref{rrforz}`)**: for every Arakelov divisor $D$ on
$\overline{\mathrm{Spec}\,\mathbb{Z}}$ with $\deg(D) \ge 0$,
$$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil + 1,$$
where $\lceil x \rceil = \lfloor x \rfloor + 1$ is the strict ceiling function. -/
theorem sDim_H0SSpace_of_nonneg (D : NumberField.ArakelovDivisor ℚ) (hD : 0 ≤ D.degree) :
    sDim (H0SSpace D) = ((strictCeil (deg₂ D) + 1).toNat : ENat) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdeg2_nonneg : 0 ≤ deg₂ D := div_nonneg hD hlog2.le
  set n : ℕ := ⌊deg₂ D⌋.toNat + 1
  have hn_pos : 1 ≤ n := by omega
  have hn_cast : (n : ℤ) = strictCeil (deg₂ D) := by
    rw [strictCeil_def]
    have hfl0 : 0 ≤ ⌊deg₂ D⌋ := Int.floor_nonneg.mpr hdeg2_nonneg
    omega
  have hbounds : ((n : ℝ) - 1) ≤ deg₂ D ∧ deg₂ D < (n : ℝ) :=
    (strictCeil_eq_iff (deg₂ D) n).mp hn_cast.symm
  have hexp_eq : Real.exp D.degree = (2 : ℝ) ^ (deg₂ D) := by
    rw [deg₂_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ hlog2.ne']
  have hlow_R : ((2 : ℝ) ^ (n - 1 : ℕ)) ≤ Real.exp D.degree := by
    rw [hexp_eq, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    exact hbounds.1
  have hhigh_R : Real.exp D.degree < ((2 : ℝ) ^ n) := by
    rw [hexp_eq, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hbounds.2
  have ha_low : (2 : ℤ) ^ (n - 1) ≤ ⌊Real.exp D.degree⌋ := by
    refine Int.le_floor.mpr ?_
    exact_mod_cast hlow_R
  have ha_high : ⌊Real.exp D.degree⌋ < (2 : ℤ) ^ n := by
    have hfl_le : (⌊Real.exp D.degree⌋ : ℝ) ≤ Real.exp D.degree := Int.floor_le _
    exact_mod_cast hfl_le.trans_lt hhigh_R
  rw [sDim_H0SSpace_eq_intIcc D, sDim_intIccSpace_eq_succ _ ha_low ha_high, ← hn_cast]
  norm_cast

/-- Integer-valued version of Theorem 3.3 (`\label{RRZ}`, `\eqref{rrforz}`): for $\deg D \ge 0$,
$$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil + 1 \in \mathbb{Z}.$$ -/
theorem sDim_H0SSpace_toNat_of_nonneg (D : NumberField.ArakelovDivisor ℚ) (hD : 0 ≤ D.degree) :
    ((sDim (H0SSpace D)).toNat : ℤ) = strictCeil (deg₂ D) + 1 := by
  rw [sDim_H0SSpace_of_nonneg D hD, ENat.toNat_natCast, Int.toNat_of_nonneg]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl : 0 ≤ ⌊deg₂ D⌋ := Int.floor_nonneg.mpr (div_nonneg hD hlog2.le)
  rw [strictCeil_def]; omega

/-- Vanishing of $H^0_{\mathbb{S}}(D)$ in negative degree (`RRZ.tex` line 350): when $\deg D < 0$,
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = 0$. -/
theorem sDim_H0SSpace_of_neg (D : NumberField.ArakelovDivisor ℚ) (hD : D.degree < 0) :
    sDim (H0SSpace D) = 0 := by
  rw [sDim_H0SSpace_eq_intIcc D, intIccSpace_def, sDim_diag_zero_iff]
  have hexp_lt : Real.exp D.degree < 1 := Real.exp_lt_one_iff.mpr hD
  have hfl0 : ⌊Real.exp D.degree⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast (Real.exp_pos D.degree).le, by simpa using hexp_lt⟩
  refine ⟨fun (x y : (intIccSModule ⌊Real.exp D.degree⌋
      (Int.floor_nonneg.mpr (Real.exp_pos D.degree).le)).obj 1) ↦
    Subtype.ext (funext fun r ↦ ?_)⟩
  rw [Subsingleton.elim r (0 : Fin 1)]
  have hx := forall_mem_of_isSubsetSumIn (Subtype.property x) 0
  have hy := forall_mem_of_isSubsetSumIn (Subtype.property y) 0
  rw [Set.mem_Icc] at hx hy
  linarith [hx.1, hx.2, hy.1, hy.2, hfl0]

/-- Finiteness of $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D)$ for every Arakelov divisor $D$ on
$\overline{\mathrm{Spec}\,\mathbb{Z}}$. -/
theorem sDim_H0SSpace_ne_top (D : NumberField.ArakelovDivisor ℚ) : sDim (H0SSpace D) ≠ ⊤ := by
  by_cases hD : 0 ≤ D.degree
  · rw [sDim_H0SSpace_of_nonneg D hD]
    exact ENat.natCast_ne_top _
  · push Not at hD
    rw [sDim_H0SSpace_of_neg D hD]
    exact ENat.natCast_ne_top 0

end ZeroCohomology

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: for the trivial divisor $D = 0$,
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(0) = 2$ (generated by $\{-1, 1\}$). -/
theorem sDim_H0SSpace_zero : sDim (H0SSpace 0) = 2 := by
  rw [sDim_H0SSpace_of_nonneg 0 (by simp)]
  have hsc : strictCeil (deg₂ 0) = 1 := by simp [strictCeil]
  rw [hsc]
  rfl

/-- Non-vacuity witness: for the purely archimedean divisor $D = \mathrm{ofInfinite}(w \mapsto -1)$
of negative degree, $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = 0$. -/
theorem sDim_H0SSpace_ofInfinite_neg_one :
    sDim (H0SSpace (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ))) = 0 := by
  apply sDim_H0SSpace_of_neg
  rw [ArakelovDivisor.degree_ofInfinite]
  have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} := by
    ext w
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim w Rat.infinitePlace),
      fun _ ↦ Finset.mem_univ w⟩
  have hmult : Rat.infinitePlace.mult = 1 :=
    InfinitePlace.mult_isReal ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
  rw [huniv, Finset.sum_singleton, hmult]
  norm_num

end Witnesses

end Papers.arxiv_2306_00456
