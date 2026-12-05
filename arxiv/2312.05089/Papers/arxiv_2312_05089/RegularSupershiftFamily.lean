module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.EntireSupershift

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Uniform-in-Family Regular Supershift and Algebraic Closure

Formalizes the relationship between $({\rm TCSP})_{\mathscr F}$, $({\rm SP})_{\mathscr F}$,
and `IsRegularSupershift`, together with the uniform-in-family regular supershift theorem for
restrictions of entire functions and additive closure of regular $\mathbb{C}$-supershifts in
F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift with irregular
sampling* (`arXiv:2312.05089`):

1. **Implications among supershift properties**:
   `HasTranslationCommutingSupershiftProperty.hasSupershiftProperty`, `IsRegularSupershift.hasTCSP`,
   `IsRegularSupershift.hasSupershiftProperty`, and `entire_restriction_hasSupershiftProperty`
   connect Definition 1.2 / `\label{sect1-def1}`–`\label{sect2new-def1}` and provide non-trivial
   domain witnesses for `HasSupershiftProperty`.
2. **Uniform-in-family convergence for regular trigonometric polynomials**:
   `regularTrigPoly_family_tendstoUniformlyOn` proves uniform convergence of
   $(i, a, z) \mapsto \sum_{\nu=0}^{n+1} C_{n+1,\nu}(a)
   \exp(i h_{n+1,\nu}^{\boldsymbol{\epsilon}_i} z)$ to $\exp(i a z)$ on
   $\iota \times K_{\mathbb{R}} \times K_{\mathbb{C}}$ whenever $\epsilon_{i,n} \to 0$ uniformly
   in $i \in \iota$.
3. **Entire restrictions and additive closure**:
   `entire_restriction_regular_tcsp_uniform`, `entire_restriction_isRegularSupershift`,
   `isRegularSupershift_of_tcsp_uniform`, and `IsRegularSupershift.add`.

## Main declarations

* `HasTranslationCommutingSupershiftProperty.hasSupershiftProperty`, `IsRegularSupershift.hasTCSP`,
  `IsRegularSupershift.hasSupershiftProperty`, `entire_restriction_hasSupershiftProperty`:
  bridges between $({\rm TCSP})_{\mathscr F}$, $({\rm SP})_{\mathscr F}$, and regular
  $\mathbb{C}$-supershifts.
* `regularTrigPoly_family_tendstoUniformlyOn`: uniform-in-family $\mathrm{Exp}(\mathbb{C})$
  convergence of regular superoscillating sequences.
* `entire_restriction_regular_tcsp_uniform`, `entire_restriction_isRegularSupershift`:
  uniform-in-family regular $\mathbb{C}$-supershift for restrictions of entire functions.
* `isRegularSupershift_of_tcsp_uniform`, `IsRegularSupershift.add`: constructor and additive
  closure for regular $\mathbb{C}$-supershifts.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 1, Definitions `\label{sect1-def1}`–`\label{sect2new-def1}` —
  `HasTranslationCommutingSupershiftProperty.hasSupershiftProperty`, `IsRegularSupershift.hasTCSP`,
  `IsRegularSupershift.hasSupershiftProperty`.
* Section 2, Theorem 2.8 prerequisites —
  `regularTrigPoly_family_tendstoUniformlyOn`, `entire_restriction_regular_tcsp_uniform`,
  `entire_restriction_isRegularSupershift`, `IsRegularSupershift.add`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-! ### 1. Bridges Between TCSP, SP, and Regular Supershifts -/

/-- The Translation-Commuting Supershift Property $({\rm TCSP})_{\mathscr F}$ implies the
Supershift Property $({\rm SP})_{\mathscr F}$ by specializing $a' = 0 \in [-1, 1] \subseteq A$. -/
theorem HasTranslationCommutingSupershiftProperty.hasSupershiftProperty {F : Type*}
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] {A : Set ℝ} {H : FreqArray}
    {coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ} {ψ : ℝ → F}
    (h : HasTranslationCommutingSupershiftProperty A H coeff ψ) :
    HasSupershiftProperty A H coeff ψ := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun K hKA hK ↦ ?_⟩
  let K' : Set (ℝ × ℝ) := K ×ˢ ({0} : Set ℝ)
  have hK' : K' ⊆ supershiftDomain A := by
    rintro ⟨a, a'⟩ ⟨ha, ha'⟩
    rcases mem_singleton_iff.mp ha' with rfl
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨h.2.2.1 h0, fun u hu ↦ ?_, ?_⟩
    · simpa using h.2.2.1 hu
    · simpa using hKA ha
  have hunif := h.2.2.2.2.2 K' hK' (hK.prod isCompact_singleton)
  intro u hu
  filter_upwards [hunif u hu] with n hn a ha
  simpa using hn (a, 0) ⟨ha, mem_singleton 0⟩

/-- Every restriction $\psi = F|_{\mathbb{R}}$ of an entire function $F : \mathbb{C} \to \mathbb{C}$
satisfies the Supershift Property $({\rm SP})_{\mathbb{C}}$ on $\mathbb{R}$ with respect to any
sequence converging locally uniformly in $\mathrm{Exp}(\mathbb{C})$ to $e^{i a z}$. -/
theorem entire_restriction_hasSupershiftProperty {H : FreqArray}
    {coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ} (hH : IsParamTrigSeq univ H coeff)
    (hexp : ∀ KR : Set ℝ, IsCompact KR →
      TendstoUniformlyInExpC
        (fun n (a : KR) (z : ℂ) ↦
          ∑ ν : Fin (H.deg n + 1), coeff n ν a.1 * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z))
        (fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    HasSupershiftProperty univ H coeff (fun a : ℝ ↦ F a) :=
  (entire_restriction_hasTCSP hH hexp hF).hasSupershiftProperty

/-- A regular $\mathbb{C}$-supershift on an interval $A \supseteq [-1, 1]$ satisfies
$({\rm TCSP})_{\mathbb{C}}$ with respect to every regular superoscillating sequence
$\{T_{n+1}^{\boldsymbol{\epsilon}}[\lambda]\}$. -/
theorem IsRegularSupershift.hasTCSP.{u} {A : Set ℝ} {ψ : ℝ → ℂ}
    (hψ : IsRegularSupershift.{u} A ψ) (hIcc : Icc (-1 : ℝ) 1 ⊆ A)
    {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    HasTranslationCommutingSupershiftProperty A (regularFreqArray hε.1) regularCoeff ψ :=
  ⟨hψ.isOpen_A, hψ.ordConnected_A, hIcc, hψ.continuousOn_ψ,
    ⟨univ, regularTrigPoly_isSuperoscillating hε⟩, fun K hKA hK ↦ by
      have htcsp := hψ.tcsp_single hε K hKA hK
      simpa only [smul_eq_mul] using show
        TendstoUniformlyOn
          (fun n (p : ℝ × ℝ) ↦
            ∑ ν : Fin ((regularFreqArray hε.1).deg n + 1),
              regularCoeff n ν p.1 * ψ (p.2 + (regularFreqArray hε.1).freq n ν))
          (fun p ↦ ψ (p.1 + p.2)) atTop K from htcsp⟩

/-- A regular $\mathbb{C}$-supershift on an interval $A \supseteq [-1, 1]$ satisfies the
Supershift Property $({\rm SP})_{\mathbb{C}}$ with respect to every regular superoscillating
sequence $\{T_{n+1}^{\boldsymbol{\epsilon}}[\lambda]\}$. -/
theorem IsRegularSupershift.hasSupershiftProperty.{u} {A : Set ℝ} {ψ : ℝ → ℂ}
    (hψ : IsRegularSupershift.{u} A ψ) (hIcc : Icc (-1 : ℝ) 1 ⊆ A)
    {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    HasSupershiftProperty A (regularFreqArray hε.1) regularCoeff ψ :=
  (hψ.hasTCSP hIcc hε).hasSupershiftProperty

/-! ### 2. Uniform-in-Family Regular Supershift for Entire Restrictions -/

/-- Embedding a single convergent offset sequence as a constant `PUnit`-indexed uniformly null
family. -/
theorem tendstoUniformlyOn_unit_of_tendsto.{u} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    TendstoUniformlyOn (fun (n : ℕ) (_ : PUnit.{u + 1}) ↦ ε n) (fun _ ↦ 0) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε δ hδ
  exact Filter.eventually_atTop.mpr ⟨N, fun n hn _ _ ↦ (dist_comm 0 (ε n)).trans_lt (hN n hn)⟩

/-- A family of non-negative sequences tending uniformly to `0` eventually satisfies `c * ε i n < b`
uniformly across `i`. -/
theorem tendstoUniformlyOn_eps_mul_lt {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_nn : ∀ i n, 0 ≤ ε i n)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ i : ι, c * ε i n < b := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hε_unif (b / c) (div_pos hb hc)] with n hn i
  have hdist := hn i (mem_univ i)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hε_nn i n)] at hdist
  exact (mul_lt_mul_of_pos_left hdist hc).trans_eq (mul_div_cancel₀ b hc.ne')

private theorem regularTrigPoly_complex_closed_form (ε : ℕ → ℝ) (n : ℕ) (a : ℝ) (z : ℂ) :
    (∑ ν : Fin (n + 2),
      regularCoeff n ν a * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z)) =
    Complex.exp (-(Complex.I * (ε n : ℂ) * z)) *
      (Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ)) +
        Complex.I * (a : ℂ) *
          Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ))) ^ (n + 1) := by
  set N : ℕ := n + 1
  set w : ℂ := z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hbin := add_pow ((((1 - a) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w))
    ((((1 + a) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w)) (n + 1)
  rw [show (((1 - a) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w) +
        (((1 + a) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w) =
      Complex.cos w + Complex.I * (a : ℂ) * Complex.sin w by
    rw [show -Complex.I * w = (-w) * Complex.I by ring,
      show Complex.I * w = w * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring] at hbin
  rw [hbin, Finset.mul_sum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_lt : ν < n + 2 := Finset.mem_range.mp hν
  simp only [dite_eq_left, hν_lt, regularCoeff_def, mul_pow, ← Complex.exp_nat_mul]
  rw [← show -(Complex.I * (ε n : ℂ) * z) +
        ((ν : ℂ) * (-Complex.I * w) + (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w))) =
      Complex.I * (regularFreq ε n ⟨ν, hν_lt⟩ : ℂ) * z by
    rw [regularFreq_def, Nat.cast_sub (Nat.le_of_lt_succ hν_lt)]
    dsimp [w, N]
    push_cast
    field_simp [hN_ne]
    ring, Complex.exp_add, Complex.exp_add]
  push_cast
  ring

private theorem regularTrigPoly_complex_exp_bound {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1)
    {Ma : ℝ} (n : ℕ) {a : ℝ} (ha : |a| ≤ Ma) (z : ℂ) :
    ‖∑ ν : Fin (n + 2),
      regularCoeff n ν a * Complex.exp (Complex.I * (regularFreq ε n ν : ℂ) * z)‖ ≤
    Real.exp ((Ma + 1) * ‖z‖) := by
  rw [regularTrigPoly_complex_closed_form, norm_mul, norm_pow, Complex.norm_exp]
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1m_nn : 0 ≤ 1 - ε n := sub_nonneg.mpr (hε n).2.le
  have hphase_le : Real.exp (-(Complex.I * (ε n : ℂ) * z)).re ≤ Real.exp (ε n * ‖z‖) := by
    apply Real.exp_le_exp.mpr
    rw [show (-(Complex.I * (ε n : ℂ) * z)).re = ε n * z.im by simp [Complex.mul_re]]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm z)) (hε n).1
  have hcos_le :
      ‖Complex.cos (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)) +
        Complex.I * (a : ℂ) * Complex.sin (z * ((1 - ε n : ℝ) : ℂ) / (N : ℂ))‖ ^ N ≤
      Real.exp ((Ma + 1) * (1 - ε n) * ‖z‖) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cos_add_I_mul_sin_le_exp a _) N).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1m_nn,
      Complex.norm_natCast, show (N : ℝ) * ((|a| + 1) * (‖z‖ * (1 - ε n) / (N : ℝ))) =
        (|a| + 1) * (1 - ε n) * ‖z‖ by field_simp [ne_of_gt hN_pos]]
    gcongr
  refine ((mul_le_mul hphase_le hcos_le (pow_nonneg (norm_nonneg _) N)
    (Real.exp_pos _).le).trans (by rw [← Real.exp_add])).trans (Real.exp_le_exp.mpr ?_)
  have hexp_le : ε n + (Ma + 1) * (1 - ε n) ≤ Ma + 1 := by nlinarith [(hε n).1, abs_nonneg a]
  calc ε n * ‖z‖ + (Ma + 1) * (1 - ε n) * ‖z‖
    _ = (ε n + (Ma + 1) * (1 - ε n)) * ‖z‖ := by ring
    _ ≤ (Ma + 1) * ‖z‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg z)

private theorem norm_iteratedDeriv_zero_le_of_exp_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {B : ℝ} (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (B * ‖z‖)) (κ : ℕ) :
    ‖iteratedDeriv κ f 0‖ ≤ Real.exp B * (Real.exp B) ^ κ := by
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
    (by positivity : (0 : ℝ) < (κ : ℝ) + 1) hf.diffContOnCl fun z hz ↦ by
      rw [mem_sphere_iff_norm, sub_zero] at hz
      exact (hgrowth z).trans_eq (by
        rw [hz, show B * ((κ : ℝ) + 1) = B + (κ : ℝ) * B by ring, Real.exp_add, Real.exp_nat_mul])
  have hfac_le_pow : (κ ! : ℝ) ≤ ((κ : ℝ) + 1) ^ κ := by
    have h1 : (κ ! : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) ^ κ := by
      exact_mod_cast (Nat.factorial_le_pow κ).trans (Nat.pow_le_pow_left (Nat.le_succ κ) κ)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine hcauchy.trans ?_
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hfac_le_pow (by positivity)).trans_eq (by ring)

/-- Uniform-in-family convergence of the regular superoscillating trigonometric polynomials
$(i, a, z) \mapsto \sum_{\nu=0}^{n+1} C_{n+1,\nu}(a) \exp(i h_{n+1,\nu}^{\boldsymbol{\epsilon}_i}
z)$ to $\exp(i a z)$ on $\iota \times K_{\mathbb{R}} \times K_{\mathbb{C}}$ whenever
$\{\boldsymbol{\epsilon}_i : i \in \iota\} \subseteq [0, 1)^{\mathbb{N}^*}$ tends to $0$
uniformly in $i$. -/
theorem regularTrigPoly_family_tendstoUniformlyOn {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {KR : Set ℝ} (hKR : IsCompact KR) {KC : Set ℂ} (hKC : IsCompact KC) :
    TendstoUniformlyOn
      (fun n (q : ι × KR × KC) ↦
        ∑ ν : Fin (n + 2),
          regularCoeff n ν q.2.1.1 *
            Complex.exp (Complex.I * (regularFreq (ε q.1) n ν : ℂ) * q.2.2.1))
      (fun q ↦ Complex.exp (Complex.I * (q.2.1.1 : ℂ) * q.2.2.1)) atTop (univ ×ˢ univ) := by
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hKR.isBounded
  let Ma : ℝ := max M₀ 1
  have ha_le : ∀ a : KR, |a.1| ≤ Ma := fun a ↦ by
    have h := (hM₀ a.1 a.2).trans (le_max_left M₀ 1)
    rwa [Real.norm_eq_abs] at h
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp hKC.isBounded
  let Mz : ℝ := max M₁ 1
  have hMz_ge1 : 1 ≤ Mz := le_max_right M₁ 1
  have hz_le : ∀ z : KC, ‖z.1‖ ≤ Mz := fun z ↦ (hM₁ z.1 z.2).trans (le_max_left M₁ 1)
  let B : ℝ := Real.exp ((Ma + 1) * Mz)
  let C₂ : ℝ := Real.cosh Mz + Ma * Real.cosh Mz + Ma ^ 2 * Real.exp (Ma * Mz)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let c₀ : ℝ := B * ((Ma + 1) * Mz)
  have h_eps := tendstoUniformlyOn_eps_mul_lt (fun i n ↦ (hε_mem i n).1) hε_unif
    (by positivity : 0 < c₀) (half_pos hδ)
  have h_inv : ∀ᶠ n in atTop,
      Real.exp Mz * B * C₂ * Mz ^ 2 / ((n + 1 : ℕ) : ℝ) < δ / 2 := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact (tendsto_order.mp (tendsto_const_nhds.div_atTop ht)).2 (δ / 2) (half_pos hδ)
  filter_upwards [h_eps, h_inv] with n hn_eps hn_inv ⟨i, a, z⟩ _
  rw [dist_eq_norm, norm_sub_rev, regularTrigPoly_complex_closed_form]
  have ha := ha_le a
  have hz := hz_le z
  set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1m_nn : 0 ≤ 1 - ε i n := sub_nonneg.mpr (hε_mem i n).2.le
  set w : ℂ := z.1 * ((1 - ε i n : ℝ) : ℂ) / (N : ℂ)
  have hw_norm : ‖w‖ ≤ Mz / (N : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg h1m_nn]
    gcongr
    nlinarith [norm_nonneg z.1, (hε_mem i n).1]
  have hw_le_Mz : ‖w‖ ≤ Mz := hw_norm.trans (div_le_self (zero_le_one.trans hMz_ge1)
    (by exact_mod_cast Nat.le_add_left 1 n))
  let Bstep : ℝ := Real.exp ((Ma + 1) * Mz / (N : ℝ))
  have hBstep_pow : Bstep ^ N = B := by
    dsimp [Bstep, B]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hN_pos]
  let u : Fin N → ℂ := fun _ ↦ Complex.cos w + Complex.I * (a.1 : ℂ) * Complex.sin w
  let v : Fin N → ℂ := fun _ ↦ Complex.exp (Complex.I * (a.1 : ℂ) * w)
  have hprod := norm_prod_fin_sub_prod_fin_le N u v (B := Bstep) (δ := C₂ * (Mz / (N : ℝ)) ^ 2)
    (Real.one_le_exp (by positivity)) (by positivity)
    (fun _ ↦ (norm_cos_add_I_mul_sin_le_exp a.1 w).trans (Real.exp_le_exp.mpr (by
      have : (|a.1| + 1) * ‖w‖ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by gcongr
      linarith [show (Ma + 1) * (Mz / (N : ℝ)) = (Ma + 1) * Mz / (N : ℝ) by ring])))
    (fun _ ↦ by
      dsimp [v]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |a.1| * ‖w‖ ≤ (Ma + 1) * (Mz / (N : ℝ)) := by
        gcongr
        linarith
      linarith [show (Ma + 1) * (Mz / (N : ℝ)) = (Ma + 1) * Mz / (N : ℝ) by ring])
    (fun _ ↦ (norm_cos_add_I_mul_sin_sub_exp_le a.1 hw_le_Mz).trans <|
      mul_le_mul (by dsimp [C₂]; gcongr) (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2)
        (sq_nonneg _) (by positivity))
  have hprod_u : (∏ _k : Fin N, u _k) = (u 0) ^ N := by
    dsimp [u]
    simp
  have hprod_v : (∏ _k : Fin N, v _k) =
      Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε i n : ℝ) : ℂ)) := by
    simp only [v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
    congr 1
    dsimp [w]
    field_simp [hN_ne]
  rw [hprod_u, hprod_v, hBstep_pow,
    show (N : ℝ) * B * (C₂ * (Mz / (N : ℝ)) ^ 2) = B * C₂ * Mz ^ 2 / (N : ℝ) by
      field_simp [ne_of_gt hN_pos]] at hprod
  have hphase_norm : ‖Complex.exp (-(Complex.I * (ε i n : ℂ) * z.1))‖ ≤ Real.exp Mz := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [show (-(Complex.I * (ε i n : ℂ) * z.1)).re = ε i n * z.1.im by simp [Complex.mul_re]]
    have h1 : ε i n * z.1.im ≤ ε i n * ‖z.1‖ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm z.1)) (hε_mem i n).1
    nlinarith [norm_nonneg z.1, (hε_mem i n).2.le]
  let z₁ : ℂ := -(Complex.I * (ε i n : ℂ) * z.1) +
    Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε i n : ℝ) : ℂ)
  let z₂ : ℂ := Complex.I * (a.1 : ℂ) * z.1
  have hre1 : z₁.re ≤ (Ma + 1) * Mz := by
    refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hε_mem i n).1, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1m_nn]
    have h1 : ε i n * ‖z.1‖ + |a.1| * ‖z.1‖ * (1 - ε i n) ≤
        ε i n * Mz + Ma * Mz * (1 - ε i n) := by
      gcongr
      exact (hε_mem i n).1
    have hMa_nn : 0 ≤ Ma := zero_le_one.trans (le_max_right M₀ 1)
    have hcoeff : ε i n + Ma * (1 - ε i n) ≤ Ma + 1 := by
      nlinarith [hMa_nn, (hε_mem i n).1, (hε_mem i n).2.le]
    have h2 : ε i n * Mz + Ma * Mz * (1 - ε i n) ≤ (Ma + 1) * Mz :=
      calc ε i n * Mz + Ma * Mz * (1 - ε i n)
        _ = (ε i n + Ma * (1 - ε i n)) * Mz := by ring
        _ ≤ (Ma + 1) * Mz := mul_le_mul_of_nonneg_right hcoeff (by linarith)
    exact h1.trans h2
  have hre2 : z₂.re ≤ (Ma + 1) * Mz := by
    refine (Complex.re_le_norm _).trans ?_
    dsimp [z₂]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hMa_nn : 0 ≤ Ma := zero_le_one.trans (le_max_right M₀ 1)
    exact mul_le_mul (ha.trans (by linarith)) hz (norm_nonneg _) (by linarith)
  have hexp_diff : ‖Complex.exp z₁ - Complex.exp z₂‖ ≤ c₀ * ε i n := by
    refine (norm_exp_sub_exp_le z₁ z₂).trans ?_
    have hmax : Real.exp (max z₁.re z₂.re) ≤ B := Real.exp_le_exp.mpr (max_le hre1 hre2)
    have hdiff : z₁ - z₂ =
        -(Complex.I * ((ε i n : ℝ) : ℂ) * (((a.1 + 1 : ℝ) : ℂ) * z.1)) := by
      dsimp [z₁, z₂]
      push_cast
      ring
    rw [hdiff, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hε_mem i n).1]
    have ha1 : |a.1 + 1| ≤ Ma + 1 := (abs_add_le a.1 1).trans (by rw [abs_one]; linarith)
    have h1 : ε i n * (|a.1 + 1| * ‖z.1‖) ≤ ε i n * ((Ma + 1) * Mz) := by
      gcongr
      exact (hε_mem i n).1
    exact (mul_le_mul hmax h1
      (mul_nonneg (hε_mem i n).1 (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      (Real.exp_pos _).le).trans_eq (by dsimp [c₀]; ring)
  rw [show Complex.exp (-(Complex.I * (ε i n : ℂ) * z.1)) * (u 0) ^ N -
        Complex.exp (Complex.I * (a.1 : ℂ) * z.1) =
      Complex.exp (-(Complex.I * (ε i n : ℂ) * z.1)) *
        ((u 0) ^ N - Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε i n : ℝ) : ℂ))) +
      (Complex.exp z₁ - Complex.exp z₂) by
    dsimp [z₁, z₂]
    rw [Complex.exp_add]
    ring]
  refine ((norm_add_le _ _).trans (by rw [norm_mul])).trans_lt ?_
  have h1 : ‖Complex.exp (-(Complex.I * (ε i n : ℂ) * z.1))‖ *
      ‖(u 0) ^ N - Complex.exp (Complex.I * (a.1 : ℂ) * z.1 * ((1 - ε i n : ℝ) : ℂ))‖ ≤
      Real.exp Mz * B * C₂ * Mz ^ 2 / (N : ℝ) :=
    (mul_le_mul hphase_norm hprod (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  linarith [hn_inv, hn_eps i]

private theorem entire_taylor_summable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a' w : ℂ) :
    Summable (fun κ : ℕ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * w ^ κ) := by
  let r : ℝ := ‖w‖ + 1
  obtain ⟨M_w, hM_w⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_sphere a' r).image hF.continuous).isBounded
  let Mw : ℝ := max M_w 1
  refine Summable.of_norm_bounded (g := fun κ : ℕ ↦ Mw * (‖w‖ / r) ^ κ)
    ((summable_geometric_of_lt_one (by positivity)
      (by change ‖w‖ / (‖w‖ + 1) < 1; rw [div_lt_one (by positivity)]; linarith)).mul_left Mw)
    fun κ ↦ ?_
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
    (by positivity : (0 : ℝ) < r) hF.diffContOnCl fun z hz ↦
      (hM_w (F z) ⟨z, hz, rfl⟩).trans (le_max_left M_w 1)
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
    (by positivity)).trans_eq (by rw [div_pow]; dsimp [Mw]; field_simp [hfac_pos.ne'])

/-- Uniform-in-family translation-commuting supershift convergence for restrictions of entire
functions: for any entire function $F : \mathbb{C} \to \mathbb{C}$, any uniformly null family
$\{\boldsymbol{\epsilon}_i : i \in \iota\}$ in $[0, 1)^{\mathbb{N}^*}$, and any compact set
$K \subseteq \mathbb{R}^2$, the regular Bernstein–supershift sums converge uniformly on
$\iota \times K$. -/
theorem entire_restriction_regular_tcsp_uniform {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (q : ι × ℝ × ℝ) ↦
        ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * F ((q.2.2 + regularFreq (ε q.1) n ν : ℝ) : ℂ))
      (fun q ↦ F ((q.2.1 + q.2.2 : ℝ) : ℂ)) atTop (univ ×ˢ K) := by
  let K₁ : Set ℝ := Prod.fst '' K
  let K₂ : Set ℝ := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  obtain ⟨M₁₀, hM₁₀⟩ := isBounded_iff_forall_norm_le.mp hK₁.isBounded
  let Ma : ℝ := max M₁₀ 1
  have ha_le : ∀ a : K₁, |a.1| ≤ Ma := fun a ↦ by
    have h := (hM₁₀ a.1 a.2).trans (le_max_left M₁₀ 1)
    rwa [Real.norm_eq_abs] at h
  obtain ⟨M₂₀, hM₂₀⟩ := isBounded_iff_forall_norm_le.mp hK₂.isBounded
  let M₂ : ℝ := max M₂₀ 1
  have ha'_le : ∀ a' ∈ K₂, |a'| ≤ M₂ := fun a' ha' ↦ by
    have h := (hM₂₀ a' ha').trans (le_max_left M₂₀ 1)
    rwa [Real.norm_eq_abs] at h
  let B : ℝ := Ma + 1
  let RB : ℝ := 2 * Real.exp B
  obtain ⟨MF₀, hMF₀⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_closedBall (0 : ℂ) (M₂ + RB)).image hF.continuous).isBounded
  let MF : ℝ := max MF₀ 1
  have hMF_pos : 0 < MF := zero_lt_one.trans_le (le_max_right MF₀ 1)
  let Φ : ℕ → ι → K₁ → ℂ → ℂ := fun n i a z ↦
    ∑ ν : Fin (n + 2),
      regularCoeff n ν a.1 * Complex.exp (Complex.I * (regularFreq (ε i) n ν : ℂ) * z)
  let PhiInf : K₁ → ℂ → ℂ := fun a z ↦ Complex.exp (Complex.I * (a.1 : ℂ) * z)
  have hΦ_diff : ∀ n i (a : K₁), Differentiable ℂ (Φ n i a) := fun _ _ _ ↦
    Differentiable.fun_sum fun _ _ ↦ by fun_prop
  have hPhiInf_diff : ∀ (a : K₁), Differentiable ℂ (PhiInf a) := fun _ ↦ by
    dsimp only [PhiInf]
    fun_prop
  have hF_deriv_bound : ∀ a' ∈ K₂, ∀ κ : ℕ,
      ‖iteratedDeriv κ F (a' : ℂ)‖ ≤ (κ ! : ℝ) * MF / RB ^ κ := fun a' ha' κ ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
      (by positivity) hF.diffContOnCl fun z hz ↦ by
      rw [mem_sphere_iff_norm] at hz
      refine (hMF₀ (F z) ⟨z, ?_, rfl⟩).trans (le_max_left MF₀ 1)
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖z - (a' : ℂ)‖ + ‖(a' : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (a' : ℂ)) (a' : ℂ)
      rw [hz, Complex.norm_real, Real.norm_eq_abs] at htri
      linarith [ha'_le a' ha']
  let C₀ : ℝ := MF * Real.exp B
  have hC₀_pos : 0 < C₀ := mul_pos hMF_pos (Real.exp_pos B)
  have hterm_bound : ∀ (f : ℂ → ℂ),
      (∀ κ : ℕ, ‖iteratedDeriv κ f 0‖ ≤ Real.exp B * (Real.exp B) ^ κ) →
      ∀ {a' : ℝ}, a' ∈ K₂ → ∀ κ : ℕ,
        ‖(κ ! : ℂ)⁻¹ * iteratedDeriv κ F (a' : ℂ) * (Complex.I ^ κ)⁻¹ *
          iteratedDeriv κ f 0‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ := fun f hf_bd a' ha' κ ↦ by
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_I, one_pow, inv_one, mul_one]
    have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hF_deriv_bound a' ha' κ) (by positivity))
      (hf_bd κ) (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp [C₀, RB]
    rw [mul_pow, one_div, inv_pow]
    field_simp [hfac_pos.ne', Real.exp_ne_zero B]
  have htaylor : ∀ a' w : ℂ, F (a' + w) = ∑' κ : ℕ, (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * w ^ κ :=
    fun a' w ↦ by simpa [add_sub_cancel_left] using (Complex.taylorSeries_eq_of_entire' hF (c := a')
      (z := a' + w)).symm
  have hsum_n : ∀ n i (a : K₁) (a' : ℂ),
      (∑ ν : Fin (n + 2), regularCoeff n ν a.1 * F (a' + (regularFreq (ε i) n ν : ℂ))) =
        ∑' κ : ℕ, (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * (Complex.I ^ κ)⁻¹ *
          iteratedDeriv κ (Φ n i a) 0 := fun n i a a' ↦ by
    have hterm_hasSum : ∀ ν : Fin (n + 2),
        HasSum (fun κ : ℕ ↦ regularCoeff n ν a.1 * ((κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' *
            (regularFreq (ε i) n ν : ℂ) ^ κ))
          (regularCoeff n ν a.1 * F (a' + (regularFreq (ε i) n ν : ℂ))) := fun ν ↦ by
      have ht := ((entire_taylor_summable hF a' (regularFreq (ε i) n ν : ℂ)).hasSum).mul_left
        (regularCoeff n ν a.1)
      rwa [← htaylor] at ht
    rw [← (hasSum_sum fun ν (_ : ν ∈ Finset.univ) ↦ hterm_hasSum ν).tsum_eq]
    refine tsum_congr fun κ ↦ ?_
    have hΦd : iteratedDeriv κ (Φ n i a) 0 =
        ∑ ν : Fin (n + 2),
          regularCoeff n ν a.1 * (Complex.I * (regularFreq (ε i) n ν : ℂ)) ^ κ := by
      dsimp [Φ]
      rw [iteratedDeriv_fun_sum (fun _ _ ↦ by fun_prop)]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul]
        simp
    rw [hΦd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [mul_pow]
    field_simp [pow_ne_zero κ Complex.I_ne_zero]
  have hsum_inf : ∀ (a : K₁) (a' : ℂ), F ((a.1 : ℂ) + a') =
      ∑' κ : ℕ, (κ ! : ℂ)⁻¹ * iteratedDeriv κ F a' * (Complex.I ^ κ)⁻¹ *
        iteratedDeriv κ (PhiInf a) 0 := fun a a' ↦ by
    rw [add_comm, htaylor]
    refine tsum_congr fun κ ↦ ?_
    have hd : iteratedDeriv κ (PhiInf a) 0 = (Complex.I * (a.1 : ℂ)) ^ κ := by
      dsimp [PhiInf]
      rw [iteratedDeriv_exp_mul]
      simp
    rw [hd, mul_pow]
    field_simp [pow_ne_zero κ Complex.I_ne_zero]
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hgeom : Tendsto (fun N₀ : ℕ ↦ 4 * C₀ * (1 / 2 : ℝ) ^ N₀) atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * C₀))
  obtain ⟨N₀, hN₀⟩ := Eventually.exists ((tendsto_order.mp hgeom).2 (δ / 2) (half_pos hδ))
  have hunif_sphere := Metric.tendstoUniformlyOn_iff.mp
    (regularTrigPoly_family_tendstoUniformlyOn hε_mem hε_unif hK₁ (isCompact_sphere (0 : ℂ) 1))
  let denom : ℝ := (N₀ + 1 : ℝ) * ((N₀ ! : ℝ) * (MF + 1))
  filter_upwards [hunif_sphere (δ / (2 * denom)) (by positivity)] with n hn q hq
  rw [dist_eq_norm]
  let a : K₁ := ⟨q.2.1, mem_image_of_mem Prod.fst hq.2⟩
  have ha' : q.2.2 ∈ K₂ := mem_image_of_mem Prod.snd hq.2
  rw [Complex.ofReal_add, show (∑ ν : Fin (n + 2),
        regularCoeff n ν q.2.1 * F ((q.2.2 + regularFreq (ε q.1) n ν : ℝ) : ℂ)) =
      ∑ ν : Fin (n + 2), regularCoeff n ν a.1 * F ((q.2.2 : ℂ) + (regularFreq (ε q.1) n ν : ℂ)) by
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_add],
    hsum_n n q.1 a (q.2.2 : ℂ), hsum_inf a (q.2.2 : ℂ)]
  let gn : ℕ → ℂ := fun κ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (q.2.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
    iteratedDeriv κ (Φ n q.1 a) 0
  let ginf : ℕ → ℂ := fun κ ↦ (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (q.2.2 : ℂ) * (Complex.I ^ κ)⁻¹ *
    iteratedDeriv κ (PhiInf a) 0
  have hbn : ∀ κ, ‖gn κ‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ :=
    hterm_bound (Φ n q.1 a) (norm_iteratedDeriv_zero_le_of_exp_bound (hΦ_diff n q.1 a)
      (fun z ↦ regularTrigPoly_complex_exp_bound (hε_mem q.1) n (ha_le a) z)) ha'
  have hbinf : ∀ κ, ‖ginf κ‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ :=
    hterm_bound (PhiInf a) (norm_iteratedDeriv_zero_le_of_exp_bound (hPhiInf_diff a) fun z ↦ by
      dsimp [PhiInf]
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      dsimp [B]
      gcongr
      linarith [ha_le a]) ha'
  have hsumm_n : Summable gn := Summable.of_norm_bounded ((summable_geometric_two).mul_left C₀) hbn
  have hsumm_inf : Summable ginf :=
    Summable.of_norm_bounded ((summable_geometric_two).mul_left C₀) hbinf
  rw [← hsumm_n.sum_add_tsum_nat_add N₀, ← hsumm_inf.sum_add_tsum_nat_add N₀]
  have htail : ∀ {g : ℕ → ℂ}, Summable g → (∀ κ : ℕ, ‖g κ‖ ≤ C₀ * (1 / 2 : ℝ) ^ κ) →
      ‖∑' m : ℕ, g (m + N₀)‖ ≤ 2 * C₀ * (1 / 2 : ℝ) ^ N₀ := fun hg hgb ↦ by
    refine (norm_tsum_le_tsum_norm (hg.norm.comp_injective (add_left_injective N₀))).trans ?_
    refine (Summable.tsum_le_tsum (g := fun m : ℕ ↦ (C₀ * (1 / 2 : ℝ) ^ N₀) * (1 / 2 : ℝ) ^ m)
      (fun m ↦ (hgb (m + N₀)).trans_eq (by rw [pow_add]; ring))
      (hg.norm.comp_injective (add_left_injective N₀))
      ((summable_geometric_two).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  have hhead : ‖∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ‖ < δ / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    refine (Finset.sum_le_sum
      (g := fun _ ↦ (MF + 1) * ((N₀ ! : ℝ) * (δ / (2 * denom)))) fun κ hκ ↦ ?_).trans_lt ?_
    · have hsub_term : gn κ - ginf κ = (κ ! : ℂ)⁻¹ * iteratedDeriv κ F (q.2.2 : ℂ) *
          (Complex.I ^ κ)⁻¹ * iteratedDeriv κ (Φ n q.1 a - PhiInf a) 0 := by
        dsimp [gn, ginf]
        rw [iteratedDeriv_sub ((hΦ_diff n q.1 a).contDiff.contDiffAt)
          ((hPhiInf_diff a).contDiff.contDiffAt)]
        ring
      rw [hsub_term, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
        Complex.norm_natCast, Complex.norm_I, one_pow, inv_one, mul_one]
      have hcauchy_diff := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le κ
        zero_lt_one ((hΦ_diff n q.1 a).sub (hPhiInf_diff a)).diffContOnCl fun z hz ↦ by
          have hspec := hn (q.1, a, ⟨z, hz⟩) ⟨mem_univ _, mem_univ _⟩
          rw [dist_eq_norm, norm_sub_rev] at hspec
          exact hspec.le
      have hfac_pos : (0 : ℝ) < (κ ! : ℝ) := by positivity
      have hRB_ge1 : (1 : ℝ) ≤ RB ^ κ :=
        one_le_pow₀ (by dsimp [RB]; linarith [Real.one_le_exp (by positivity : 0 ≤ B)])
      have hF_le : (κ ! : ℝ)⁻¹ * ‖iteratedDeriv κ F (q.2.2 : ℂ)‖ ≤ MF + 1 :=
        ((mul_le_mul_of_nonneg_left (hF_deriv_bound q.2.2 ha' κ) (by positivity)).trans_eq
          (by field_simp [hfac_pos.ne'])).trans
          ((div_le_self hMF_pos.le hRB_ge1).trans (by linarith))
      have hfac_le : (κ ! : ℝ) ≤ (N₀ ! : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_of_lt (Finset.mem_range.mp hκ)))
      rw [one_pow, div_one] at hcauchy_diff
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      have hdiff_le : ‖iteratedDeriv κ (Φ n q.1 a - PhiInf a) 0‖ ≤
          (N₀ ! : ℝ) * (δ / (2 * denom)) :=
        hcauchy_diff.trans (mul_le_mul_of_nonneg_right hfac_le (by positivity))
      exact (mul_le_mul hF_le hdiff_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      have hlhs : (N₀ : ℝ) * ((MF + 1) * ((N₀ ! : ℝ) * (δ / (2 * denom)))) =
          ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) * (δ / 2) := by
        dsimp [denom]
        field_simp [hdenom_pos.ne']
      rw [hlhs]
      have hfrac_lt : (N₀ : ℝ) / ((N₀ : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      nlinarith [half_pos hδ]
  rw [norm_sub_rev, show ((∑ κ ∈ Finset.range N₀, gn κ) + ∑' m : ℕ, gn (m + N₀)) -
      ((∑ κ ∈ Finset.range N₀, ginf κ) + ∑' m : ℕ, ginf (m + N₀)) =
      (∑ κ ∈ Finset.range N₀, gn κ - ∑ κ ∈ Finset.range N₀, ginf κ) +
        ((∑' m : ℕ, gn (m + N₀)) - ∑' m : ℕ, ginf (m + N₀)) by ring]
  refine ((norm_add_le _ _).trans (add_le_add_right
    ((norm_sub_le _ _).trans
      (add_le_add (htail hsumm_n hbn) (htail hsumm_inf hbinf))) _)).trans_lt ?_
  linarith [hhead, hN₀]

/-- Constructor building `IsRegularSupershift` directly from the uniform-in-family
`tcsp_uniform` condition (deriving `tcsp_single` via `PUnit`). -/
theorem isRegularSupershift_of_tcsp_uniform.{u} {A : Set ℝ}
    (hA_open : IsOpen A) (hA_ord : OrdConnected A) (hA_len : ∃ x ∈ A, ∃ y ∈ A, 2 < y - x)
    {ψ : ℝ → ℂ} (hψ_cont : ContinuousOn ψ A)
    (h_unif : ∀ {ι : Type u} {ε : ι → ℕ → ℝ},
      (∀ i n, ε i n ∈ Ico (0 : ℝ) 1) →
      TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ →
      ∀ K ⊆ supershiftDomain A, IsCompact K →
        TendstoUniformlyOn
          (fun n (q : ι × ℝ × ℝ) ↦
            ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * ψ (q.2.2 + regularFreq (ε q.1) n ν))
          (fun q ↦ ψ (q.2.1 + q.2.2)) atTop (univ ×ˢ K)) :
    IsRegularSupershift.{u} A ψ where
  isOpen_A := hA_open
  ordConnected_A := hA_ord
  length_gt_two := hA_len
  continuousOn_ψ := hψ_cont
  tcsp_single := fun {ε} hε K hKA hK ↦ by
    have hunif := h_unif (ι := PUnit.{u + 1}) (ε := fun _ ↦ ε)
      (fun _ ↦ hε.1) (tendstoUniformlyOn_unit_of_tendsto.{u} hε.2) K hKA hK
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro δ hδ
    filter_upwards [hunif δ hδ] with n hn p hp
    exact hn (⟨⟩, p) ⟨mem_univ (), hp⟩
  tcsp_uniform := fun hε_mem hε_unif K hKA hK ↦ h_unif hε_mem hε_unif K hKA hK

/-- For any entire function $F : \mathbb{C} \to \mathbb{C}$ and any open interval
$A \subseteq \mathbb{R}$ of diameter strictly greater than $2$, the restriction $a \mapsto F(a)$ is
a regular $\mathbb{C}$-supershift on $A$. -/
theorem entire_restriction_isRegularSupershift.{u} {A : Set ℝ}
    (hA_open : IsOpen A) (hA_ord : OrdConnected A) (hA_len : ∃ x ∈ A, ∃ y ∈ A, 2 < y - x)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) : IsRegularSupershift.{u} A (fun a : ℝ ↦ F a) :=
  isRegularSupershift_of_tcsp_uniform.{u} hA_open hA_ord hA_len
    (hF.continuous.comp Complex.continuous_ofReal).continuousOn
    fun hε_mem hε_unif _ _ hK ↦ entire_restriction_regular_tcsp_uniform hε_mem hε_unif hF hK

/-- The sum of two regular $\mathbb{C}$-supershifts on $A$ is a regular $\mathbb{C}$-supershift on
$A$. -/
theorem IsRegularSupershift.add.{u} {A : Set ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (h₁ : IsRegularSupershift.{u} A ψ₁) (h₂ : IsRegularSupershift.{u} A ψ₂) :
    IsRegularSupershift.{u} A (fun a ↦ ψ₁ a + ψ₂ a) :=
  isRegularSupershift_of_tcsp_uniform.{u} h₁.isOpen_A h₁.ordConnected_A h₁.length_gt_two
    (h₁.continuousOn_ψ.add h₂.continuousOn_ψ) fun {ι} {ε} hε_mem hε_unif K hKA hK ↦ by
      have hu1 := Metric.tendstoUniformlyOn_iff.mp (h₁.tcsp_uniform hε_mem hε_unif K hKA hK)
      have hu2 := Metric.tendstoUniformlyOn_iff.mp (h₂.tcsp_uniform hε_mem hε_unif K hKA hK)
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [hu1 (δ / 2) (half_pos hδ), hu2 (δ / 2) (half_pos hδ)] with n hn1 hn2 q hq
      have h1q := hn1 q hq
      have h2q := hn2 q hq
      rw [dist_eq_norm] at h1q h2q ⊢
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [show (ψ₁ (q.2.1 + q.2.2) + ψ₂ (q.2.1 + q.2.2)) -
          ((∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * ψ₁ (q.2.2 + regularFreq (ε q.1) n ν)) +
            (∑ ν : Fin (n + 2),
              regularCoeff n ν q.2.1 * ψ₂ (q.2.2 + regularFreq (ε q.1) n ν))) =
          (ψ₁ (q.2.1 + q.2.2) -
            ∑ ν : Fin (n + 2), regularCoeff n ν q.2.1 * ψ₁ (q.2.2 + regularFreq (ε q.1) n ν)) +
          (ψ₂ (q.2.1 + q.2.2) -
            ∑ ν : Fin (n + 2),
              regularCoeff n ν q.2.1 * ψ₂ (q.2.2 + regularFreq (ε q.1) n ν)) by ring]
      exact (norm_add_le _ _).trans_lt (by linarith)

end Papers.arxiv_2312_05089
