module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.KernelConv

import PaperLib.Analysis.Convolution.Titchmarsh.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-!
# Riemann–Liouville Operator $I_{a^+}^\alpha$, Titchmarsh Theorem, and Composition Continuity

Formalizes the remainder of Section 1 of Daniel Cao Labora, *"An extension of the
Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case"*,
`arXiv:2309.07148v1`:

1. Bundled operator $I_{a^+}^\alpha \in \mathcal{B}(L^p[a, b])$ ($1 \le p \le \infty$) with kernel
   identity $C_a(g_{a, \alpha}) = I_{a^+}^\alpha$, order-$1$ integral reduction, semigroup Index
   Law, and operator-norm continuity on $(0, \infty)$.
2. Titchmarsh's finite-interval convolution theorem on $L^1[a, b]$ (with zero-factor
   counterexample and sharp repaired forms) and injectivity of $C_a(g)$ and $I_{a^+}^\alpha$ on
   $L^p[a, b]$.
3. Operator-norm continuity of bilinear composition $\mathrm{Comp}(g, f) = f \circ g$ and its
   partial sections.

## Main declarations

* `Papers.«arxiv-2309.07148».riemannLiouvilleIntegral_eq_intervalConv`,
  `Papers.«arxiv-2309.07148».memLp_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2309.07148».riemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».coeFn_riemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».intervalConvCLM_riemannLiouvilleKernelL1`,
  `Papers.«arxiv-2309.07148».norm_riemannLiouvilleLpCLM_le`,
  `Papers.«arxiv-2309.07148».coeFn_riemannLiouvilleLpCLM_one`,
  `Papers.«arxiv-2309.07148».riemannLiouvilleLpCLM_add`,
  `Papers.«arxiv-2309.07148».continuous_riemannLiouvilleLpCLM`,
  `Papers.«arxiv-2309.07148».continuousOn_riemannLiouvilleLpCLM`
* `Papers.«arxiv-2309.07148».exists_counterexample_titchmarsh_pos_unguarded`,
  `Papers.«arxiv-2309.07148».exists_nonneg_ae_eq_zero_of_intervalConvCLM_eq_zero`,
  `Papers.«arxiv-2309.07148».exists_pos_ae_eq_zero_of_intervalConvCLM_eq_zero`,
  `Papers.«arxiv-2309.07148».injective_intervalConvCLM_of_forall_pos_not_ae_eq_zero`,
  `Papers.«arxiv-2309.07148».injective_riemannLiouvilleLpCLM`
* `Papers.«arxiv-2309.07148».compProd`, `Papers.«arxiv-2309.07148».continuous_compProd`,
  `Papers.«arxiv-2309.07148».compProdRight`, `Papers.«arxiv-2309.07148».continuous_compProdRight`,
  `Papers.«arxiv-2309.07148».compProdLeft`, `Papers.«arxiv-2309.07148».continuous_compProdLeft`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 1):
  * Prop. 1.2 (`\label{Prop}`, ll. 97–104): `riemannLiouvilleLpCLM`,
    `coeFn_riemannLiouvilleLpCLM`, `norm_riemannLiouvilleLpCLM_le`,
    `coeFn_riemannLiouvilleLpCLM_one`, `riemannLiouvilleLpCLM_add`,
    `continuous_riemannLiouvilleLpCLM`, `continuousOn_riemannLiouvilleLpCLM`.
  * Thm. 1.4 & injectivity (ll. 117–126): `exists_counterexample_titchmarsh_pos_unguarded`,
    `exists_nonneg_ae_eq_zero_of_intervalConvCLM_eq_zero`,
    `exists_pos_ae_eq_zero_of_intervalConvCLM_eq_zero`,
    `injective_intervalConvCLM_of_forall_pos_not_ae_eq_zero`, `injective_riemannLiouvilleLpCLM`.
  * Eq. (1.1) (`\label{Eq}`, ll. 128–131): `intervalConvCLM_riemannLiouvilleKernelL1`.
  * Lem. 1.5 (`\label{Lema}`, ll. 134–140) & Rem. 1.6 (`\label{Rema}`, ll. 142–143):
    `compProd`, `continuous_compProd`, `compProdRight`, `continuous_compProdRight`,
    `compProdLeft`, `continuous_compProdLeft`.

## Formalization notes

See `README.md#formalization-notes` for Theorem 1.4 (`\lambda, \mu > 0` zero-factor
counterexample) and Remark 1.6 (domain swap in $\mathrm{Comp}_{(g, \cdot)}$ and
$\mathrm{Comp}_{(\cdot, f)}$).
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

/-! ### The Riemann–Liouville Operator $I_{a^+}^\alpha \in \mathcal{B}(L^p[a, b])$ -/

/-- Pointwise identity relating `riemannLiouvilleIntegral` to `intervalConv` against
`riemannLiouvilleKernel`. -/
theorem riemannLiouvilleIntegral_eq_intervalConv (α a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral α a f t = intervalConv a (riemannLiouvilleKernel a α) f t := by
  rw [riemannLiouvilleIntegral_def, intervalConv_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [riemannLiouvilleKernel_apply, show t - s + a - a = t - s by ring, smul_eq_mul]

private lemma riemannLiouvilleIntegral_ae_eq_intervalConv_kernelL1 {p : ℝ≥0∞}
    {a b α : ℝ} (hα : 0 < α) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    riemannLiouvilleIntegral α a f =ᵐ[volume.restrict (Icc a b)]
      intervalConv a (riemannLiouvilleKernelL1 a b hα) f := by
  have hcongr := intervalConv_congr_left_Icc f (coeFn_riemannLiouvilleKernelL1 a b hα)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  rw [riemannLiouvilleIntegral_eq_intervalConv, hcongr ht]

/-- For $\alpha > 0$ and $f \in L^p[a, b]$, `riemannLiouvilleIntegral α a f` is in $L^p[a, b]$. -/
theorem memLp_riemannLiouvilleIntegral (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) {α : ℝ}
    (hα : 0 < α) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    MemLp (riemannLiouvilleIntegral α a f) p (volume.restrict (Icc a b)) :=
  (memLp_intervalConv p a b (riemannLiouvilleKernelL1 a b hα) f).1.ae_eq
    (riemannLiouvilleIntegral_ae_eq_intervalConv_kernelL1 hα f).symm

private lemma toLp_riemannLiouvilleIntegral_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b α : ℝ}
    (hα : 0 < α) (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (memLp_riemannLiouvilleIntegral p a b hα f).toLp (riemannLiouvilleIntegral α a f) =
      intervalConvCLM p a b (riemannLiouvilleKernelL1 a b hα) f := by
  refine Lp.ext ?_
  exact (memLp_riemannLiouvilleIntegral p a b hα f).coeFn_toLp.trans
    ((riemannLiouvilleIntegral_ae_eq_intervalConv_kernelL1 hα f).trans
      (coeFn_intervalConvCLM (riemannLiouvilleKernelL1 a b hα) f).symm)

/-- Bundled Riemann–Liouville fractional integral operator
$I_{a^+}^\alpha \in \mathcal{B}(L^p[a, b])$ defined directly from
`MeasureTheory.riemannLiouvilleIntegral` for $\alpha > 0$ (and $0$ for $\alpha \le 0$). -/
noncomputable def riemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b α : ℝ) :
    Lp ℝ p (volume.restrict (Icc a b)) →L[ℝ] Lp ℝ p (volume.restrict (Icc a b)) :=
  if hα : 0 < α then
    LinearMap.mkContinuous
      { toFun f := (memLp_riemannLiouvilleIntegral p a b hα f).toLp
          (riemannLiouvilleIntegral α a f)
        map_add' f₁ f₂ := by simp_rw [toLp_riemannLiouvilleIntegral_eq hα]; exact map_add _ f₁ f₂
        map_smul' c f := by
          simp_rw [RingHom.id_apply, toLp_riemannLiouvilleIntegral_eq hα]; exact map_smul _ c f }
      ‖riemannLiouvilleKernelL1 a b hα‖ fun f ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [toLp_riemannLiouvilleIntegral_eq hα]
        exact (intervalConvCLM p a b _).le_of_opNorm_le
          (norm_intervalConvCLM_apply_le p _) f
  else 0

/-- For $\alpha \le 0$, `riemannLiouvilleLpCLM p a b α = 0`. -/
theorem riemannLiouvilleLpCLM_of_nonpos (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) {α : ℝ}
    (hα : α ≤ 0) : riemannLiouvilleLpCLM p a b α = 0 := by
  simp only [riemannLiouvilleLpCLM, hα.not_gt, ↓reduceDIte]

/-- For $\alpha > 0$, `riemannLiouvilleLpCLM p a b α f` agrees almost everywhere on $[a, b]$ with
`riemannLiouvilleIntegral α a f`. -/
theorem coeFn_riemannLiouvilleLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b α : ℝ} (hα : 0 < α)
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (riemannLiouvilleLpCLM p a b α f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      riemannLiouvilleIntegral α a f := by
  simp only [riemannLiouvilleLpCLM, hα, ↓reduceDIte, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_riemannLiouvilleIntegral p a b hα f).coeFn_toLp

/-- Operator kernel identity $C_a(g_{a, \alpha}) = I_{a^+}^\alpha$ in $\mathcal{B}(L^p[a, b])$ for
$\alpha > 0$. -/
theorem intervalConvCLM_riemannLiouvilleKernelL1 (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ)
    {α : ℝ} (hα : 0 < α) :
    intervalConvCLM p a b (riemannLiouvilleKernelL1 a b hα) = riemannLiouvilleLpCLM p a b α := by
  ext1 f; refine Lp.ext ?_
  exact (coeFn_intervalConvCLM (riemannLiouvilleKernelL1 a b hα) f).trans
    ((riemannLiouvilleIntegral_ae_eq_intervalConv_kernelL1 hα f).symm.trans
      (coeFn_riemannLiouvilleLpCLM hα f).symm)

/-- Operator norm bound $\|I_{a^+}^\alpha\| \le \frac{(b - a)^\alpha}{\Gamma(\alpha + 1)}$ for
$a \le b$ and $\alpha > 0$. -/
theorem norm_riemannLiouvilleLpCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {a b α : ℝ}
    (hab : a ≤ b) (hα : 0 < α) :
    ‖riemannLiouvilleLpCLM p a b α‖ ≤ (b - a) ^ α / Real.Gamma (α + 1) := by
  rw [← intervalConvCLM_riemannLiouvilleKernelL1 p a b hα]
  exact (norm_intervalConvCLM_apply_le p (riemannLiouvilleKernelL1 a b hα)).trans_eq
    (norm_riemannLiouvilleKernelL1 hab hα)

/-- At order $\alpha = 1$, `riemannLiouvilleLpCLM p a b 1` is the classical integral operator
$f \mapsto (t \mapsto \int_a^t f(s)\,\mathrm{d}s)$ almost everywhere on $[a, b]$. -/
theorem coeFn_riemannLiouvilleLpCLM_one {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ}
    (f : Lp ℝ p (volume.restrict (Icc a b))) :
    (riemannLiouvilleLpCLM p a b 1 f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ∫ s in a..t, f s := by
  filter_upwards [coeFn_riemannLiouvilleLpCLM zero_lt_one f,
    ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht_coe ht
  rw [ht_coe, riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo]

/-- Semigroup identity $g_{a, \alpha} *_a g_{a, \beta} = g_{a, \alpha + \beta}$ in $L^1[a, b]$ for
$\alpha, \beta > 0$. -/
theorem intervalConvCLM_riemannLiouvilleKernelL1_add (a b : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    intervalConvCLM 1 a b (riemannLiouvilleKernelL1 a b hα) (riemannLiouvilleKernelL1 a b hβ) =
      riemannLiouvilleKernelL1 a b (add_pos hα hβ) := by
  refine Lp.ext ?_; have hsub := Ioo_subset_Icc_self (a := a) (b := b)
  have h3 := intervalConv_congr_right_Icc (riemannLiouvilleKernel a α)
    (coeFn_riemannLiouvilleKernelL1 a b hβ)
  have hae : ((intervalConvCLM 1 a b (riemannLiouvilleKernelL1 a b hα)
        (riemannLiouvilleKernelL1 a b hβ) : Lp ℝ 1 _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (riemannLiouvilleKernelL1 a b (add_pos hα hβ) : ℝ → ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (coeFn_intervalConvCLM (p := 1) _ _),
      ae_restrict_of_ae_restrict_of_subset hsub
        (riemannLiouvilleIntegral_ae_eq_intervalConv_kernelL1 hα (riemannLiouvilleKernelL1 a b hβ)),
      ae_restrict_of_ae_restrict_of_subset hsub
        (coeFn_riemannLiouvilleKernelL1 a b (add_pos hα hβ)),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht1 ht2 ht4 ht
    rw [ht1, ← ht2, riemannLiouvilleIntegral_eq_intervalConv, h3 (hsub ht),
      ← riemannLiouvilleIntegral_eq_intervalConv, ht4]
    have hcongr : riemannLiouvilleIntegral α a (riemannLiouvilleKernel a β) t =
        riemannLiouvilleIntegral α a ((Real.Gamma β)⁻¹ • fun s ↦ (s - a) ^ (β - 1)) t :=
      riemannLiouvilleIntegral_congr fun s _ ↦ by
        rw [riemannLiouvilleKernel_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht.1, riemannLiouvilleKernel_apply,
      show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne']
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae

/-- Semigroup Index Law $I_{a^+}^{\alpha + \beta} = I_{a^+}^\alpha \circ I_{a^+}^\beta$ on
$\mathcal{B}(L^p[a, b])$ for $\alpha, \beta > 0$, all $1 \le p \le \infty$, and $a, b \in
\mathbb{R}$. -/
theorem riemannLiouvilleLpCLM_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    riemannLiouvilleLpCLM p a b (α + β) =
      (riemannLiouvilleLpCLM p a b α).comp (riemannLiouvilleLpCLM p a b β) := by
  rw [← intervalConvCLM_riemannLiouvilleKernelL1 p a b (add_pos hα hβ),
    ← intervalConvCLM_riemannLiouvilleKernelL1 p a b hα,
    ← intervalConvCLM_riemannLiouvilleKernelL1 p a b hβ,
    intervalConvCLM_comp, intervalConvCLM_riemannLiouvilleKernelL1_add]

/-- Operator-norm continuity of $\alpha \mapsto I_{a^+}^\alpha$ on $(0, \infty)$ into
$\mathcal{B}(L^p[a, b])$. -/
theorem continuous_riemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    Continuous (fun α : Ioi (0 : ℝ) ↦ riemannLiouvilleLpCLM p a b α.1) := by
  have heq : (fun α : Ioi (0 : ℝ) ↦ riemannLiouvilleLpCLM p a b α.1) =
      fun α : Ioi (0 : ℝ) ↦ intervalConvCLM p a b (riemannLiouvilleKernelL1 a b α.2) :=
    funext fun α ↦ (intervalConvCLM_riemannLiouvilleKernelL1 p a b α.2).symm
  rw [heq]; exact (intervalConvCLM p a b).continuous.comp (continuous_riemannLiouvilleKernelL1 a b)

/-- Continuity of `riemannLiouvilleLpCLM p a b` on $(0, \infty)$ in the operator-norm topology. -/
theorem continuousOn_riemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) :
    ContinuousOn (riemannLiouvilleLpCLM p a b) (Ioi 0) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_riemannLiouvilleLpCLM p a b)

/-! ### Titchmarsh's Convolution Theorem on $[a, b]$ and Injectivity -/

/-- Counterexample showing that without excluding zero factors in $L^1[0, 1]$, $f *_0 g = 0$ does
not imply strictly positive vanishing lengths $\lambda, \mu > 0$ (witnessed by $f = 0, g = 1$). -/
theorem exists_counterexample_titchmarsh_pos_unguarded :
    ∃ f g : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)), intervalConvCLM 1 0 1 f g = 0 ∧
      (¬ ∃ lam > 0, ∃ mu > 0, (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (min 1 lam))] 0 ∧
        (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (min 1 mu))] 0 ∧ 1 - 0 ≤ lam + mu) ∧
      (¬ ∃ lam > 0, ∃ mu > 0, (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (0 + lam))] 0 ∧
        (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (0 + mu))] 0 ∧ 1 - 0 ≤ lam + mu) := by
  let g := Lp.const 1 (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ)
  have hg_ne {mu : ℝ} (hmu : 0 < mu)
      (hg0 : (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (min 1 mu))] 0) : False := by
    have hg1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (min_le_left 1 mu))
      (Lp.coeFn_const 1 (volume.restrict (Icc (0 : ℝ) 1)) (1 : ℝ))
    have hfalse : ∀ᵐ _ ∂volume.restrict (Icc 0 (min 1 mu)), False := by
      filter_upwards [hg1, hg0] with _ hx1 hx0; exact one_ne_zero (hx1.symm.trans hx0)
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero] at hfalse
    exact (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hmu)).ne' hfalse
  exact ⟨0, g, by simp, fun ⟨_, _, _, hmu, _, hg0, _⟩ ↦ hg_ne hmu hg0,
    fun ⟨_, _, mu, hmu, _, hg0, _⟩ ↦ hg_ne hmu (ae_restrict_of_ae_restrict_of_subset
      (Icc_subset_Icc_right ((min_le_right 1 mu).trans_eq (zero_add mu).symm)) hg0)⟩

/-- Titchmarsh's finite-interval convolution theorem on $L^1[a, b]$ ($a \le b$, nonnegative
parameters $\lambda, \mu \in [0, b - a]$). -/
theorem exists_nonneg_ae_eq_zero_of_intervalConvCLM_eq_zero {a b : ℝ} (hab : a ≤ b)
    {f g : Lp ℝ 1 (volume.restrict (Icc a b))} (hfg : intervalConvCLM 1 a b f g = 0) :
    ∃ lam ≥ 0, ∃ mu ≥ 0, lam ≤ b - a ∧ mu ≤ b - a ∧
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + lam))] 0 ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + mu))] 0 ∧ b - a ≤ lam + mu := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hmeas0 : (volume.restrict (Icc a (a + 0)) : Measure ℝ) = 0 := by
      rw [add_zero, Icc_self, Measure.restrict_eq_zero]; exact Real.volume_singleton
    exact ⟨0, le_rfl, 0, le_rfl, by simp, by simp, eventuallyEq_of_measure_eq_zero hmeas0 _ _,
      eventuallyEq_of_measure_eq_zero hmeas0 _ _, by simp⟩
  · let T := b - a; have hT : 0 < T := sub_pos.mpr hlt
    let f₀ : ℝ → ℝ := fun u ↦ (f : ℝ → ℝ) (u + a); let g₀ : ℝ → ℝ := fun u ↦ (g : ℝ → ℝ) (u + a)
    have hconv_zero : posConvolution f₀ g₀ (ContinuousLinearMap.mul ℝ ℝ) volume
        =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
      have h1 := coeFn_intervalConvCLM f g; rw [hfg] at h1
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Icc).mp
          (h1.symm.trans (Lp.coeFn_zero ℝ 1 _)))] with u hu hu_mem
      have hua : u + a ∈ Icc a b := ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
      have hpos := intervalConv_eq_posConvolution hua.1 (f : ℝ → ℝ) (g : ℝ → ℝ) (t := u + a)
      rw [add_sub_cancel_right] at hpos; exact hpos.symm.trans (hu hua)
    have h_int (u : Lp ℝ 1 (volume.restrict (Icc a b))) :
        Integrable ((Ioo 0 (b - a)).indicator fun s ↦ (u : ℝ → ℝ) (s + a)) volume := by
      have hsub : ((Ioo 0 (b - a)).indicator fun s ↦ (u : ℝ → ℝ) (s + a)) =
          fun s ↦ (Ioo a b).indicator (u : ℝ → ℝ) (s + a) := by
        ext s; by_cases hs : s ∈ Ioo 0 (b - a)
        · rw [indicator_of_mem hs, indicator_of_mem (s := Ioo a b)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩]
        · rw [indicator_of_notMem hs, indicator_of_notMem (fun h : s + a ∈ Ioo a b ↦
            hs ⟨by linarith [h.1], by linarith [h.2]⟩)]
      rw [hsub]
      exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        ((show IntegrableOn (u : ℝ → ℝ) (Icc a b) volume from
          (Lp.memLp u).integrable Fact.out).mono_set Ioo_subset_Icc_self)).comp_add_right a
    have hsum := (posConvolution_ae_eq_zero_Ioo_iff hT
      ((integrable_indicator_iff measurableSet_Ioo).mp (h_int f))
      ((integrable_indicator_iff measurableSet_Ioo).mp (h_int g))).mp
      hconv_zero
    have hshift_zero {w : ℝ → ℝ} {δ : ℝ}
        (hw : (fun u ↦ w (u + a)) =ᵐ[volume.restrict (Ioo 0 δ)] (0 : ℝ → ℝ)) :
        w =ᵐ[volume.restrict (Icc a (a + δ))] (0 : ℝ → ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, EventuallyEq,
        ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioo).mp hw)] with t ht ht_mem
      simpa only [sub_add_cancel, Pi.zero_apply] using
        ht ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    exact ⟨initialZeroLen T f₀, initialZeroLen_nonneg T f₀, initialZeroLen T g₀,
      initialZeroLen_nonneg T g₀, initialZeroLen_le hT.le f₀, initialZeroLen_le hT.le g₀,
      hshift_zero (ae_eq_zero_on_initialZeroLen T f₀),
      hshift_zero (ae_eq_zero_on_initialZeroLen T g₀), hsum⟩

/-- Titchmarsh's finite-interval convolution theorem on $L^1[a, b]$ ($a < b$, nonzero factors,
strictly positive $\lambda, \mu \in (0, b - a)$). -/
theorem exists_pos_ae_eq_zero_of_intervalConvCLM_eq_zero {a b : ℝ} (hab : a < b)
    {f g : Lp ℝ 1 (volume.restrict (Icc a b))} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : intervalConvCLM 1 a b f g = 0) :
    ∃ lam > 0, ∃ mu > 0, lam < b - a ∧ mu < b - a ∧
      (f : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + lam))] 0 ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + mu))] 0 ∧ b - a ≤ lam + mu := by
  obtain ⟨lam, _, mu, _, hlam_le, hmu_le, hf_zero, hg_zero, hsum⟩ :=
    exists_nonneg_ae_eq_zero_of_intervalConvCLM_eq_zero hab.le hfg
  have hlam_lt : lam < b - a := lt_of_le_of_ne hlam_le fun heq ↦ hf (Lp.ext <| by
    rw [heq, add_sub_cancel] at hf_zero; exact hf_zero.trans (Lp.coeFn_zero ℝ 1 _).symm)
  have hmu_lt : mu < b - a := lt_of_le_of_ne hmu_le fun heq ↦ hg (Lp.ext <| by
    rw [heq, add_sub_cancel] at hg_zero; exact hg_zero.trans (Lp.coeFn_zero ℝ 1 _).symm)
  exact ⟨lam, by linarith, mu, by linarith, hlam_lt, hmu_lt, hf_zero, hg_zero, hsum⟩

/-- Injectivity of $C_a(g)$ on $L^p[a, b]$ ($1 \le p \le \infty$, $a < b$) when $g \in L^1[a, b]$
does not vanish almost everywhere on any $[a, a + \delta]$ ($\delta \in (0, b - a]$). -/
theorem injective_intervalConvCLM_of_forall_pos_not_ae_eq_zero {a b : ℝ} (hab : a < b)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {g : Lp ℝ 1 (volume.restrict (Icc a b))}
    (hg : ∀ δ ∈ Ioc 0 (b - a), ¬ ((g : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0)) :
    Function.Injective (intervalConvCLM p a b g) := by
  let μ := volume.restrict (Icc a b)
  intro f₁ f₂ heq; rw [← sub_eq_zero]; by_contra hf_ne
  let f : Lp ℝ p μ := f₁ - f₂
  have hgf : intervalConvCLM p a b g f = 0 := by rw [map_sub, sub_eq_zero]; exact heq
  let fL1 : Lp ℝ 1 μ := Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) f
  have hfL1_coe : (fL1 : ℝ → ℝ) =ᵐ[μ] (f : ℝ → ℝ) :=
    EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL (Fact.out : 1 ≤ p) f)
  have hfL1_ne : fL1 ≠ 0 := fun h0 ↦ hf_ne <| Lp.ext <|
    (hfL1_coe.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 1 μ)).trans (Lp.coeFn_zero ℝ p μ).symm
  have hg_ne : g ≠ 0 := fun h0 ↦ hg (b - a) ⟨sub_pos.mpr hab, le_rfl⟩ <| by
    rw [add_sub_cancel, h0]; exact Lp.coeFn_zero ℝ 1 μ
  have hgf1 : intervalConvCLM 1 a b g fL1 = 0 := by
    refine Lp.ext ?_; have hcongr := intervalConv_congr_right_Icc g hfL1_coe
    have h2 := coeFn_intervalConvCLM g f; rw [hgf] at h2
    filter_upwards [coeFn_intervalConvCLM g fL1, h2, Lp.coeFn_zero ℝ p μ, Lp.coeFn_zero ℝ 1 μ,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht1 ht2 hzp hz1 ht
    rw [ht1, hcongr ht, ← ht2, hzp, hz1]
  obtain ⟨lam, hlam_pos, _, _, hlam_lt, _, hg_zero, _, _⟩ :=
    exists_pos_ae_eq_zero_of_intervalConvCLM_eq_zero hab hg_ne hfL1_ne hgf1
  exact hg lam ⟨hlam_pos, hlam_lt.le⟩ hg_zero

/-- Injectivity of $I_{a^+}^\alpha$ on $L^p[a, b]$ for all $\alpha > 0$, $1 \le p \le \infty$, and
$a, b \in \mathbb{R}$. -/
theorem injective_riemannLiouvilleLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (a b : ℝ) {α : ℝ}
    (hα : 0 < α) : Function.Injective (riemannLiouvilleLpCLM p a b α) := by
  rcases le_or_gt b a with hba | hab
  · intro f₁ f₂ _
    have hmeas0 : (volume.restrict (Icc a b) : Measure ℝ) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    exact Lp.ext (eventuallyEq_of_measure_eq_zero hmeas0 _ _)
  · rw [← intervalConvCLM_riemannLiouvilleKernelL1 p a b hα]
    refine injective_intervalConvCLM_of_forall_pos_not_ae_eq_zero hab p fun δ hδ hzero ↦ ?_
    have hsub : Ioo a (a + δ) ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans (by linarith [hδ.2])⟩
    have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo a (a + δ)), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
          (coeFn_riemannLiouvilleKernelL1 a b hα),
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hzero,
        ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht1 ht2 ht
      have hpos : 0 < riemannLiouvilleKernel a α t := by
        rw [riemannLiouvilleKernel_apply]
        exact div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) _) (Real.Gamma_pos_of_pos hα)
      exact hpos.ne' (ht1.symm.trans ht2)
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioo, add_sub_cancel_left] at hfalse
    exact (ENNReal.ofReal_pos.mpr hδ.1).ne' hfalse

/-! ### Continuity of Bounded Operator Composition -/

section CompProd

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable (X Y Z) in
/-- Uncurried composition $\mathrm{Comp}(g, f) = f \circ g$ on
$\mathcal{B}(X, Y) \times \mathcal{B}(Y, Z)$. -/
def compProd : (X →L[ℝ] Y) × (Y →L[ℝ] Z) → (X →L[ℝ] Z) := fun q ↦ q.2.comp q.1

variable (X Y Z) in
/-- Definitional formula for `compProd`. -/
lemma compProd_def : compProd X Y Z = fun q ↦ q.2.comp q.1 := by
  ext q x; rw [compProd]

/-- Evaluation formula for `compProd`. -/
@[simp, grind =] theorem compProd_apply (q : (X →L[ℝ] Y) × (Y →L[ℝ] Z)) :
    compProd X Y Z q = q.2.comp q.1 := by rw [compProd]

variable (X Y Z) in
/-- Joint operator-norm continuity of `compProd`. -/
theorem continuous_compProd : Continuous (compProd X Y Z) := by
  rw [continuous_iff_continuousAt]; intro q₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound (q : (X →L[ℝ] Y) × (Y →L[ℝ] Z)) :
      ‖compProd X Y Z q - compProd X Y Z q₀‖ ≤ ‖q₀.2‖ * ‖q.1 - q₀.1‖ + ‖q.2 - q₀.2‖ * ‖q.1‖ := by
    have hsplit : q.2.comp q.1 - q₀.2.comp q₀.1 =
        q₀.2.comp (q.1 - q₀.1) + (q.2 - q₀.2).comp q.1 := by
      ext x
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_sub]
      abel
    rw [compProd_apply, compProd_apply, hsplit]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le q₀.2 (q.1 - q₀.1))
      (ContinuousLinearMap.opNorm_comp_le (q.2 - q₀.2) q.1))
  have hc : Continuous fun q : (X →L[ℝ] Y) × (Y →L[ℝ] Z) ↦
      ‖q₀.2‖ * ‖q.1 - q₀.1‖ + ‖q.2 - q₀.2‖ * ‖q.1‖ := by fun_prop
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
    (by simpa using (hc.continuousAt (x := q₀)).tendsto)

/-- Right-slot partial composition $\mathrm{Comp}_{(g, \cdot)}(f) = f \circ g$. -/
def compProdRight (g : X →L[ℝ] Y) : (Y →L[ℝ] Z) → (X →L[ℝ] Z) := fun f ↦ compProd X Y Z (g, f)

/-- Definitional formula for `compProdRight`. -/
lemma compProdRight_def (g : X →L[ℝ] Y) :
    compProdRight (Z := Z) g = fun f ↦ compProd X Y Z (g, f) := by ext f x; rw [compProdRight]

/-- Evaluation formula for `compProdRight`. -/
@[simp, grind =] theorem compProdRight_apply (g : X →L[ℝ] Y) (f : Y →L[ℝ] Z) :
    compProdRight g f = f.comp g := by rw [compProdRight, compProd_apply]

/-- Operator-norm continuity of `compProdRight`. -/
theorem continuous_compProdRight (g : X →L[ℝ] Y) : Continuous (compProdRight (Z := Z) g) := by
  rw [compProdRight_def]; exact (continuous_compProd X Y Z).comp (Continuous.prodMk_right g)

/-- Left-slot partial composition $\mathrm{Comp}_{(\cdot, f)}(g) = f \circ g$. -/
def compProdLeft (f : Y →L[ℝ] Z) : (X →L[ℝ] Y) → (X →L[ℝ] Z) := fun g ↦ compProd X Y Z (g, f)

/-- Definitional formula for `compProdLeft`. -/
lemma compProdLeft_def (f : Y →L[ℝ] Z) :
    compProdLeft (X := X) f = fun g ↦ compProd X Y Z (g, f) := by ext g x; rw [compProdLeft]

/-- Evaluation formula for `compProdLeft`. -/
@[simp, grind =] theorem compProdLeft_apply (f : Y →L[ℝ] Z) (g : X →L[ℝ] Y) :
    compProdLeft f g = f.comp g := by rw [compProdLeft, compProd_apply]

/-- Operator-norm continuity of `compProdLeft`. -/
theorem continuous_compProdLeft (f : Y →L[ℝ] Z) : Continuous (compProdLeft (X := X) f) := by
  rw [compProdLeft_def]; exact (continuous_compProd X Y Z).comp (Continuous.prodMk_left f)

end CompProd

/-- Concrete Banach-space witness on $X = \mathbb{R}$, $Y = \mathbb{R} \times \mathbb{R}$, and
$Z = \mathbb{R}$ illustrating the domain swap in the partial composition formulas: for
$g = \mathrm{fst} \in \mathcal{B}(Y, Z)$ and $f = \mathrm{inl} \in \mathcal{B}(X, Y)$, the
well-typed composite $g \circ f \in \mathcal{B}(X, Z)$ is the identity on $\mathbb{R}$, whereas
$f \circ g$ acts on $Y = \mathbb{R} \times \mathbb{R}$ rather than $X = \mathbb{R}$ and is not
injective (`(f ∘ g)(0, 1) = 0`). -/
theorem exists_counterexample_remark_comp_swap :
    ∃ (g : (ℝ × ℝ) →L[ℝ] ℝ) (f : ℝ →L[ℝ] (ℝ × ℝ)),
      g.comp f = ContinuousLinearMap.id ℝ ℝ ∧
        f.comp g ≠ 0 ∧ ¬ Function.Injective (f.comp g) := by
  refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.inl ℝ ℝ ℝ, ?_, ?_, ?_⟩
  · ext; simp
  · intro h0
    have h1 := congrArg (fun T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ (T (1, 0)).1) h0
    simp at h1
  · intro hinj
    have h0 : (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) =
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      ext <;> simp
    have heq := congrArg Prod.snd (hinj h0)
    exact one_ne_zero heq

end Papers.arxiv_2309_07148
