module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08028.SmoothIcc
public import Papers.arxiv_2307_08028.IntDiffOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2307_08028.Preliminaries

/-!
# Separable-Kernel Integral-Differential Operator Representations

This module formalizes the characterization of the polynomial covariance commutation relation
$A B = B F(A)$ on the zero-boundary subspace $D_{[\alpha, \beta]}$ when $A$ is an integral
operator with separable smooth kernel $k(t, s) = a(t) c(s)$ and $(Bx)(t) = b(t) x'(t)$, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_08028.omegaA`, `Papers.arxiv_2307_08028.omegaC`: the relatively open
  nonvanishing sets $\Omega_a = \{t \in [\alpha, \beta] : a(t) \neq 0 \wedge a'(t) \neq 0\}$ and
  $\Omega_c = \{s \in [\alpha, \beta] : c(s) \neq 0\}$.
* `Papers.arxiv_2307_08028.innerProdIcc`, `Papers.arxiv_2307_08028.polyCoeffSum`, and
  `Papers.arxiv_2307_08028.separableLogIntegrand`: the pairing $Q_{[\alpha,\beta]}(a, c)$,
  scalar coefficient $k_1$, and logarithmic integrand appearing in the exponential representation.
* `Papers.arxiv_2307_08028.iteratedKernel_separable`,
  `Papers.arxiv_2307_08028.polyKernelSum_separable`, and
  `Papers.arxiv_2307_08028.cor_separable_pde_iff`: iterated kernels and kernel PDE
  specialization for separable kernels.
* `Papers.arxiv_2307_08028.cor_separable_rep_iff` and
  `Papers.arxiv_2307_08028.cor_separable_monomial_rep_iff`: repaired exact necessary and
  sufficient characterizations of $A B x = B F(A) x$ and $A B x = \delta B A^n x$ on
  $D_{[\alpha, \beta]}$.
* `Papers.arxiv_2307_08028.cor_separable_rep_orig_counterexample_zero_b`,
  `Papers.arxiv_2307_08028.cor_separable_rep_orig_counterexample_neg_c`,
  `Papers.arxiv_2307_08028.cor_separable_rep_orig_false`,
  `Papers.arxiv_2307_08028.cor_separable_monomial_orig_counterexample`, and
  `Papers.arxiv_2307_08028.cor_separable_monomial_orig_false`: explicit counterexamples refuting
  the literal statements of `\label{corCorrespondingthmIntDiffOp1.1}` and
  `\label{corCorrespondingthmIntDiffOpCaseOfMonomial}`.
* `Papers.arxiv_2307_08028.cor_separable_rep_nontrivial_witness`: nontrivial witness on $[0, 1]$
  with $a, b, c, F, k_1 \neq 0$ and $\Omega_a = \Omega_c = [0, 1]$.

## Source correspondence

Formalizes `\label{corCorrespondingthmIntDiffOp1.1}` (`main.tex` lines 322--446) and
`\label{corCorrespondingthmIntDiffOpCaseOfMonomial}` (`main.tex` lines 559--634) of
`arXiv:2307.08028v1`.

## Formalization Notes

* In `\label{corCorrespondingthmIntDiffOp1.1}` (`main.tex` lines 341--368) of `arXiv:2307.08028v1`:
  (i) condition 2(a) requires $\lambda \neq 0$, excluding valid $\lambda = 0$ representations where
  $b = 0$ on $\Omega_a$ and $b c$ is constant (`cor_separable_rep_orig_counterexample_zero_b`);
  (ii) condition 2(a) omits the initial factor $c(\xi_0)$ in $c(s) = c(\xi_0) \exp(\dots)$, forcing
  $c(s) > 0$ and excluding valid negative or scaled solutions
  (`cor_separable_rep_orig_counterexample_neg_c`); and on general $\Omega_a$, the exponential
  identity holds on closed subintervals $[\xi_0, s] \subseteq \Omega_a$ together with the constant
  product condition on $\mathrm{supp}\, a \setminus \mathrm{supp}\, a'$ (`cor_separable_rep_iff`).
* In `\label{corCorrespondingthmIntDiffOpCaseOfMonomial}` (`main.tex` lines 575--578) of
  `arXiv:2307.08028v1`: the case split between $Q_{[\alpha,\beta]}(a, c) = 0 \wedge n \neq 1$ and
  $Q_{[\alpha,\beta]}(a, c) \neq 0$ omits $Q_{[\alpha,\beta]}(a, c) = 0 \wedge n = 1$, where
  $k_1 = \delta \neq 0$ and both literal branches hold vacuously even when $A B x \neq \delta B A x$
  (`cor_separable_monomial_orig_counterexample`).
-/

public section

open MeasureTheory
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2307_08028

section SeparableDefs

variable {α β : ℝ}

/-- The subset `{t ∈ [α, β] | a(t) ≠ 0 ∧ a'(t) ≠ 0}` of `[α, β]`. -/
def omegaA (hab : α < β) (a : SmoothIcc α β) : Set ℝ :=
  {t ∈ Set.Icc α β | a.extend t ≠ 0 ∧ (a.deriv hab).extend t ≠ 0}

theorem omegaA_def (hab : α < β) (a : SmoothIcc α β) :
    omegaA hab a = {t ∈ Set.Icc α β | a.extend t ≠ 0 ∧ (a.deriv hab).extend t ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaA_iff (hab : α < β) (a : SmoothIcc α β) {t : ℝ} :
    t ∈ omegaA hab a ↔ t ∈ Set.Icc α β ∧ a.extend t ≠ 0 ∧ (a.deriv hab).extend t ≠ 0 := by rfl

theorem omegaA_subset_Icc (hab : α < β) (a : SmoothIcc α β) : omegaA hab a ⊆ Set.Icc α β :=
  fun _ ht ↦ ht.1

@[simp]
theorem omegaA_zero (hab : α < β) : omegaA hab (0 : SmoothIcc α β) = ∅ := by
  ext t
  simp

@[simp]
theorem omegaA_const (hab : α < β) (c : ℝ) : omegaA hab (SmoothIcc.const α β c) = ∅ := by
  ext t
  simp

/-- Relative openness of `omegaA hab a` inside `[α, β]`. -/
theorem isOpen_subtype_omegaA (hab : α < β) (a : SmoothIcc α β) :
    IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' omegaA hab a) := by
  have heq :
      (Subtype.val : Set.Icc α β → ℝ) ⁻¹' omegaA hab a =
        ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β ∩ Function.support a.extend)) ∩
          ((Subtype.val : Set.Icc α β → ℝ) ⁻¹'
            (Set.Icc α β ∩ Function.support (a.deriv hab).extend)) := by
    ext t
    simp [Function.mem_support, t.2]
  rw [heq]
  exact (isOpen_subtype_Icc_inter_support a.continuousOn_extend).inter
    (isOpen_subtype_Icc_inter_support (a.deriv hab).continuousOn_extend)

/-- The subset `{s ∈ [α, β] | c(s) ≠ 0}` of `[α, β]`. -/
def omegaC (c : SmoothIcc α β) : Set ℝ :=
  {s ∈ Set.Icc α β | c.extend s ≠ 0}

theorem omegaC_def (c : SmoothIcc α β) :
    omegaC c = {s ∈ Set.Icc α β | c.extend s ≠ 0} := by rfl

@[simp, grind =]
theorem mem_omegaC_iff (c : SmoothIcc α β) {s : ℝ} :
    s ∈ omegaC c ↔ s ∈ Set.Icc α β ∧ c.extend s ≠ 0 := by rfl

theorem omegaC_subset_Icc (c : SmoothIcc α β) : omegaC c ⊆ Set.Icc α β :=
  fun _ hs ↦ hs.1

@[simp]
theorem omegaC_zero : omegaC (0 : SmoothIcc α β) = ∅ := by
  ext s
  simp

theorem omegaC_eq_Icc_inter_support (c : SmoothIcc α β) :
    omegaC c = Set.Icc α β ∩ Function.support c.extend := by rfl

/-- Relative openness of `omegaC c` inside `[α, β]`. -/
theorem isOpen_subtype_omegaC (c : SmoothIcc α β) :
    IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' omegaC c) := by
  rw [omegaC_eq_Icc_inter_support]
  exact isOpen_subtype_Icc_inter_support c.continuousOn_extend

/-- The integral pairing `∫ s in α..β, a(s) * c(s) ds` on `[α, β]`. -/
noncomputable def innerProdIcc (α β : ℝ) (a c : SmoothIcc α β) : ℝ :=
  ∫ s in α..β, a.extend s * c.extend s

theorem innerProdIcc_def (α β : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β a c = ∫ s in α..β, a.extend s * c.extend s := by rfl

theorem innerProdIcc_comm (α β : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β a c = innerProdIcc α β c a := by
  simp only [innerProdIcc_def, mul_comm]

@[simp]
theorem innerProdIcc_zero_left (α β : ℝ) (c : SmoothIcc α β) :
    innerProdIcc α β 0 c = 0 := by
  simp [innerProdIcc_def]

@[simp]
theorem innerProdIcc_zero_right (α β : ℝ) (a : SmoothIcc α β) :
    innerProdIcc α β a 0 = 0 := by
  simp [innerProdIcc_def]

@[simp]
theorem innerProdIcc_neg_left (α β : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β (-a) c = -innerProdIcc α β a c := by
  simp [innerProdIcc_def, intervalIntegral.integral_neg]

@[simp]
theorem innerProdIcc_neg_right (α β : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β a (-c) = -innerProdIcc α β a c := by
  simp [innerProdIcc_def, intervalIntegral.integral_neg]

@[simp]
theorem innerProdIcc_smul_left (α β r : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β (r • a) c = r * innerProdIcc α β a c := by
  simp only [innerProdIcc_def, SmoothIcc.extend_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

@[simp]
theorem innerProdIcc_smul_right (α β r : ℝ) (a c : SmoothIcc α β) :
    innerProdIcc α β a (r • c) = r * innerProdIcc α β a c := by
  rw [innerProdIcc_comm, innerProdIcc_smul_left, innerProdIcc_comm]

/-- Scalar polynomial coefficient sum `∑ k ∈ [1, deg F], F.coeff k * q ^ (k - 1)`. -/
noncomputable def polyCoeffSum (F : Polynomial ℝ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 F.natDegree, F.coeff k * q ^ (k - 1)

theorem polyCoeffSum_def (F : Polynomial ℝ) (q : ℝ) :
    polyCoeffSum F q = ∑ k ∈ Finset.Icc 1 F.natDegree, F.coeff k * q ^ (k - 1) := by rfl

@[simp]
theorem polyCoeffSum_zero (q : ℝ) : polyCoeffSum 0 q = 0 := by
  simp [polyCoeffSum_def]

@[simp]
theorem polyCoeffSum_C (δ q : ℝ) : polyCoeffSum (Polynomial.C δ) q = 0 := by
  simp [polyCoeffSum_def]

@[simp]
theorem polyCoeffSum_X (q : ℝ) : polyCoeffSum Polynomial.X q = 1 := by
  simp [polyCoeffSum_def]

@[simp]
theorem polyCoeffSum_X_pow {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    polyCoeffSum (Polynomial.X ^ n) q = q ^ (n - 1) := by
  rw [polyCoeffSum_def, Polynomial.natDegree_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hk
    rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot

theorem polyCoeffSum_C_mul_X_pow {n : ℕ} (hn : 1 ≤ n) (δ q : ℝ) :
    polyCoeffSum (Polynomial.C δ * Polynomial.X ^ n) q = δ * q ^ (n - 1) := by
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [polyCoeffSum_def, Polynomial.natDegree_C_mul_X_pow n δ hδ]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot

theorem polyCoeffSum_C_mul_X_pow_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ≠ 0) (q : ℝ) :
    polyCoeffSum (Polynomial.C δ * Polynomial.X ^ n) q = 0 ↔ q = 0 ∧ n ≠ 1 := by
  rw [polyCoeffSum_C_mul_X_pow hn δ q, mul_eq_zero, or_iff_right hδ, pow_eq_zero_iff']
  constructor
  · rintro ⟨hq, hne⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hne⟩
    exact ⟨hq, by omega⟩

/-- Integrand `(-k₁ * a'(τ)^2 + a(τ) a''(τ) - a'(τ)^2) / (a(τ) a'(τ))` appearing in the
exponential formula for `c`. -/
noncomputable def separableLogIntegrand (hab : α < β) (a : SmoothIcc α β) (k₁ τ : ℝ) : ℝ :=
  (-k₁ * ((a.deriv hab).extend τ) ^ 2 + a.extend τ * ((a.deriv hab).deriv hab).extend τ -
    ((a.deriv hab).extend τ) ^ 2) / (a.extend τ * (a.deriv hab).extend τ)

theorem separableLogIntegrand_def (hab : α < β) (a : SmoothIcc α β) (k₁ τ : ℝ) :
    separableLogIntegrand hab a k₁ τ =
      (-k₁ * ((a.deriv hab).extend τ) ^ 2 + a.extend τ * ((a.deriv hab).deriv hab).extend τ -
        ((a.deriv hab).extend τ) ^ 2) / (a.extend τ * (a.deriv hab).extend τ) := by rfl

@[simp]
theorem separableLogIntegrand_zero (hab : α < β) (k₁ τ : ℝ) :
    separableLogIntegrand hab (0 : SmoothIcc α β) k₁ τ = 0 := by
  simp [separableLogIntegrand_def]

@[simp]
theorem separableLogIntegrand_const (hab : α < β) (c k₁ τ : ℝ) :
    separableLogIntegrand hab (SmoothIcc.const α β c) k₁ τ = 0 := by
  simp [separableLogIntegrand_def]

@[simp]
theorem separableLogIntegrand_apply_of_notMem (hab : α < β) (a : SmoothIcc α β) (k₁ : ℝ)
    {τ : ℝ} (hτ : τ ∉ Set.Icc α β) :
    separableLogIntegrand hab a k₁ τ = 0 := by
  simp [separableLogIntegrand_def, hτ]

theorem continuousOn_separableLogIntegrand (hab : α < β) (a : SmoothIcc α β) (k₁ : ℝ)
    {S : Set ℝ} (hS : S ⊆ omegaA hab a) :
    ContinuousOn (separableLogIntegrand hab a k₁) S := by
  have hsub : S ⊆ Set.Icc α β := hS.trans (omegaA_subset_Icc hab a)
  have ha : ContinuousOn a.extend S := a.continuousOn_extend.mono hsub
  have ha' : ContinuousOn (a.deriv hab).extend S := (a.deriv hab).continuousOn_extend.mono hsub
  have ha'' : ContinuousOn ((a.deriv hab).deriv hab).extend S :=
    ((a.deriv hab).deriv hab).continuousOn_extend.mono hsub
  have hnum : ContinuousOn
      (fun τ ↦ -k₁ * ((a.deriv hab).extend τ) ^ 2 +
        a.extend τ * ((a.deriv hab).deriv hab).extend τ -
        ((a.deriv hab).extend τ) ^ 2) S :=
    ((continuousOn_const.mul (ha'.pow 2)).add (ha.mul ha'')).sub (ha'.pow 2)
  have hden : ContinuousOn (fun τ ↦ a.extend τ * (a.deriv hab).extend τ) S := ha.mul ha'
  refine (hnum.div hden fun τ hτ ↦ ?_).congr fun τ _ ↦ by rfl
  exact mul_ne_zero (hS hτ).2.1 (hS hτ).2.2

end SeparableDefs

section IteratedKernelsAndPDE

variable {α β : ℝ}

/-- Iterated kernels of a separable kernel `a(t) c(s)` are scalar multiples by powers of
`innerProdIcc α β a c`. -/
theorem iteratedKernel_separable (hab : α < β) (a c : SmoothIcc α β) (m : ℕ) :
    iteratedKernel hab (SmoothIccSq.separable a c) m =
      innerProdIcc α β a c ^ m • SmoothIccSq.separable a c := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine SmoothIccSq.ext_extend fun t ht s hs ↦ ?_
    rw [iteratedKernel_succ_extend, ih]
    simp only [SmoothIccSq.extend_smul, Pi.smul_apply, smul_eq_mul, SmoothIccSq.separable_extend]
    have hcongr :
        (∫ τ in α..β, a.extend t * c.extend τ *
            (innerProdIcc α β a c ^ m * (a.extend τ * c.extend s))) =
          (a.extend t * c.extend s) * innerProdIcc α β a c ^ m *
            ∫ τ in α..β, a.extend τ * c.extend τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      ring
    rw [hcongr, ← innerProdIcc_def, pow_succ]
    ring

/-- Polynomial kernel sum specialization for a separable kernel `a(t) c(s)`. -/
theorem polyKernelSum_separable (hab : α < β) (a c : SmoothIcc α β) (F : Polynomial ℝ) :
    polyKernelSum hab (SmoothIccSq.separable a c) F F.natDegree =
      polyCoeffSum F (innerProdIcc α β a c) • SmoothIccSq.separable a c := by
  refine SmoothIccSq.ext_extend fun t ht s hs ↦ ?_
  rw [polyKernelSum_extend, polyCoeffSum_def, SmoothIccSq.extend_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedKernel_separable]
  simp only [SmoothIccSq.extend_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `F.coeff 0 = 0`, the commutation relation `A B x = B F(A) x` on `zeroBoundarySubmodule`
for a separable kernel `a(t) c(s)` is equivalent to the separable differential equation
`-a(t) (b(s) c(s))' = k₁ c(s) b(t) a'(t)` on `[α, β] × [α, β]`. -/
theorem cor_separable_pde_iff (hab : α < β) (a b c : SmoothIcc α β) (F : Polynomial ℝ)
    (hF₀ : F.coeff 0 = 0) :
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab (SmoothIccSq.separable a c) ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ
            Polynomial.aeval (integralKernelOp hab (SmoothIccSq.separable a c)) F) x) ↔
      ∀ t ∈ Set.Icc α β, ∀ s ∈ Set.Icc α β,
        -(a.extend t * ((b * c).deriv hab).extend s) =
          polyCoeffSum F (innerProdIcc α β a c) * c.extend s * b.extend t *
            (a.deriv hab).extend t := by
  rw [thm_int_diff_op_pde_kernel_iff hab (SmoothIccSq.separable a c) b F hF₀]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [mulRightKernel_separable, SmoothIccSq.partialDerivSnd_separable,
    SmoothIccSq.separable_extend, polyKernelSum_separable, SmoothIccSq.partialDerivFst_smul,
    SmoothIccSq.partialDerivFst_separable, SmoothIccSq.extend_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, SmoothIccSq.separable_extend]
  ring_nf

end IteratedKernelsAndPDE

section SeparableCharacterization

variable {α β : ℝ}

private theorem is_const_Icc_of_hasDerivWithinAt_zero {u v : ℝ} (huv : u < v) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc u v, HasDerivWithinAt f 0 (Set.Icc u v) x)
    {x y : ℝ} (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) : f x = f y := by
  refine (convex_Icc u v).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hf z hz).differentiableWithinAt) (fun z hz ↦ ?_) hx hy
  rw [(hf z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc huv z hz)]
  ext
  simp

private theorem const_on_Icc_iff_deriv_eq_zero (hab : α < β) (f : SmoothIcc α β) :
    (∀ s ∈ Set.Icc α β, (f.deriv hab).extend s = 0) ↔
      ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, f.extend s = γ₀ := by
  constructor
  · intro hderiv
    refine ⟨f.extend α, fun s hs ↦ ?_⟩
    refine is_const_Icc_of_hasDerivWithinAt_zero hab (fun x hx ↦ ?_) hs
      (Set.left_mem_Icc.mpr hab.le)
    have hd := f.hasDerivWithinAt_extend hab hx
    rwa [hderiv x hx] at hd
  · rintro ⟨γ₀, hconst⟩ s hs
    have hd : HasDerivWithinAt f.extend 0 (Set.Icc α β) s :=
      (hasDerivWithinAt_const s (Set.Icc α β) γ₀).congr (fun u hu ↦ hconst u hu) (hconst s hs)
    rw [SmoothIcc.deriv_extend_eq hab f hs, hd.derivWithin (uniqueDiffOn_Icc hab s hs)]

private theorem exists_ne_uIcc_subset_of_isOpen_Icc (hab : α < β) {Ω : Set ℝ}
    (hΩ_sub : Ω ⊆ Set.Icc α β) (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    {x : ℝ} (hx : x ∈ Ω) : ∃ w : ℝ, w ≠ x ∧ Set.uIcc x w ⊆ Ω := by
  have hxIcc : x ∈ Set.Icc α β := hΩ_sub hx
  rw [isOpen_induced_iff] at hΩ_open
  rcases hΩ_open with ⟨U, hU, hUeq⟩
  have hxU : x ∈ U := by
    have : (⟨x, hxIcc⟩ : Set.Icc α β) ∈ (Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω := hx
    rwa [← hUeq] at this
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨δ, hδ, hball⟩
  have hmem_Ω : ∀ y ∈ Set.Icc α β ∩ Metric.ball x δ, y ∈ Ω := fun y hy ↦ by
    have hyU : (⟨y, hy.1⟩ : Set.Icc α β) ∈ (Subtype.val : Set.Icc α β → ℝ) ⁻¹' U := hball hy.2
    rwa [hUeq] at hyU
  by_cases hxb : x < β
  · refine ⟨min β (x + δ / 2), (lt_min hxb (by linarith)).ne', fun y hy ↦ hmem_Ω y ⟨?_, ?_⟩⟩
    · rw [Set.uIcc_of_le (le_min hxb.le (by linarith))] at hy
      exact ⟨hxIcc.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
    · rw [Set.uIcc_of_le (le_min hxb.le (by linarith))] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      have hle : y ≤ x + δ / 2 := hy.2.trans (min_le_right _ _)
      linarith
  · have hax : α < x := by
      have : x = β := le_antisymm hxIcc.2 (not_lt.mp hxb)
      rwa [this]
    refine ⟨max α (x - δ / 2), (max_lt hax (by linarith)).ne, fun y hy ↦ hmem_Ω y ⟨?_, ?_⟩⟩
    · rw [Set.uIcc_of_ge (max_le hax.le (by linarith))] at hy
      exact ⟨(le_max_left _ _).trans hy.1, hy.2.trans hxIcc.2⟩
    · rw [Set.uIcc_of_ge (max_le hax.le (by linarith))] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
      have hle : x - δ / 2 ≤ y := (le_max_right _ _).trans hy.1
      linarith

private theorem hasDerivWithinAt_c_of_Icc (hab : α < β) (a b c : SmoothIcc α β)
    {k₁ lam u v : ℝ} (huv : u < v) (hk₁ : k₁ ≠ 0) (hlam : lam ≠ 0)
    (hsub : Set.Icc u v ⊆ omegaA hab a)
    (hbc_deriv : ∀ τ ∈ Set.Icc u v, ((b * c).deriv hab).extend τ = -lam * c.extend τ)
    (hb_eq : ∀ τ ∈ Set.Icc u v, b.extend τ = a.extend τ * lam / (k₁ * (a.deriv hab).extend τ))
    {τ : ℝ} (hτ : τ ∈ Set.Icc u v) :
    HasDerivWithinAt c.extend (separableLogIntegrand hab a k₁ τ * c.extend τ)
      (Set.Icc u v) τ := by
  have hsub_Icc : Set.Icc u v ⊆ Set.Icc α β := hsub.trans (omegaA_subset_Icc hab a)
  have hτA : τ ∈ omegaA hab a := hsub hτ
  have hτI : τ ∈ Set.Icc α β := hτA.1
  have haτ : a.extend τ ≠ 0 := hτA.2.1
  have ha'τ : (a.deriv hab).extend τ ≠ 0 := hτA.2.2
  have ha_d : HasDerivWithinAt a.extend ((a.deriv hab).extend τ) (Set.Icc u v) τ :=
    (a.hasDerivWithinAt_extend hab hτI).mono hsub_Icc
  have ha'_d :
      HasDerivWithinAt (a.deriv hab).extend (((a.deriv hab).deriv hab).extend τ)
        (Set.Icc u v) τ :=
    ((a.deriv hab).hasDerivWithinAt_extend hab hτI).mono hsub_Icc
  let g' : ℝ :=
    ((a.deriv hab).extend τ * lam * (k₁ * (a.deriv hab).extend τ) -
      a.extend τ * lam * (k₁ * ((a.deriv hab).deriv hab).extend τ)) /
      (k₁ * (a.deriv hab).extend τ) ^ 2
  have hg_d : HasDerivWithinAt b.extend g' (Set.Icc u v) τ := by
    have hdiv := (ha_d.mul_const lam).div (ha'_d.const_mul k₁) (mul_ne_zero hk₁ ha'τ)
    exact hdiv.congr (fun x hx ↦ hb_eq x hx) (hb_eq τ hτ)
  have hb_d : HasDerivWithinAt b.extend ((b.deriv hab).extend τ) (Set.Icc u v) τ :=
    (b.hasDerivWithinAt_extend hab hτI).mono hsub_Icc
  have hb'_eq : (b.deriv hab).extend τ = g' := by
    rw [← hb_d.derivWithin (uniqueDiffOn_Icc huv τ hτ),
      hg_d.derivWithin (uniqueDiffOn_Icc huv τ hτ)]
  have hprod : ((b * c).deriv hab).extend τ =
      (b.deriv hab).extend τ * c.extend τ + b.extend τ * (c.deriv hab).extend τ := by
    rw [SmoothIcc.deriv_mul, SmoothIcc.extend_add, Pi.add_apply, SmoothIcc.extend_mul,
      SmoothIcc.extend_mul, Pi.mul_apply, Pi.mul_apply]
  have hc'_eq : (c.deriv hab).extend τ = separableLogIntegrand hab a k₁ τ * c.extend τ := by
    have hrel := hbc_deriv τ hτ
    rw [hprod, hb'_eq, hb_eq τ hτ] at hrel
    dsimp only [g'] at hrel
    rw [separableLogIntegrand_def]
    have hden : a.extend τ * (a.deriv hab).extend τ * lam ≠ 0 :=
      mul_ne_zero (mul_ne_zero haτ ha'τ) hlam
    have hmul :
        a.extend τ * (a.deriv hab).extend τ * lam * ((c.deriv hab).extend τ) =
          a.extend τ * (a.deriv hab).extend τ * lam *
            ((-k₁ * (a.deriv hab).extend τ ^ 2 +
              a.extend τ * ((a.deriv hab).deriv hab).extend τ -
              (a.deriv hab).extend τ ^ 2) / (a.extend τ * (a.deriv hab).extend τ) *
              c.extend τ) := by
      have h1 :
          a.extend τ * (a.deriv hab).extend τ * lam *
              ((-k₁ * (a.deriv hab).extend τ ^ 2 +
                a.extend τ * ((a.deriv hab).deriv hab).extend τ -
                (a.deriv hab).extend τ ^ 2) / (a.extend τ * (a.deriv hab).extend τ) *
                c.extend τ) =
            lam * c.extend τ *
              (-k₁ * (a.deriv hab).extend τ ^ 2 +
                a.extend τ * ((a.deriv hab).deriv hab).extend τ -
                (a.deriv hab).extend τ ^ 2) := by
        field_simp [haτ, ha'τ]
      have h2 :
          k₁ * (a.deriv hab).extend τ ^ 2 *
              (((a.deriv hab).extend τ * lam * (k₁ * (a.deriv hab).extend τ) -
                a.extend τ * lam * (k₁ * ((a.deriv hab).deriv hab).extend τ)) /
                (k₁ * (a.deriv hab).extend τ) ^ 2 * c.extend τ +
              a.extend τ * lam / (k₁ * (a.deriv hab).extend τ) * (c.deriv hab).extend τ) =
            k₁ * (a.deriv hab).extend τ ^ 2 * (-lam * c.extend τ) := by
        rw [hrel]
      have h3 :
          k₁ * (a.deriv hab).extend τ ^ 2 *
              (((a.deriv hab).extend τ * lam * (k₁ * (a.deriv hab).extend τ) -
                a.extend τ * lam * (k₁ * ((a.deriv hab).deriv hab).extend τ)) /
                (k₁ * (a.deriv hab).extend τ) ^ 2 * c.extend τ +
              a.extend τ * lam / (k₁ * (a.deriv hab).extend τ) * (c.deriv hab).extend τ) =
            (a.deriv hab).extend τ ^ 2 * lam * c.extend τ -
              a.extend τ * ((a.deriv hab).deriv hab).extend τ * lam * c.extend τ +
              a.extend τ * (a.deriv hab).extend τ * lam * (c.deriv hab).extend τ := by
        field_simp [hk₁, ha'τ]
      rw [h1]
      linarith [h2, h3]
    exact mul_left_cancel₀ hden hmul
  have hc_d := (c.hasDerivWithinAt_extend hab hτI).mono hsub_Icc
  rwa [hc'_eq] at hc_d

private theorem exp_rep_on_Icc (hab : α < β) (a b c : SmoothIcc α β)
    {k₁ lam u v : ℝ} (huv : u < v) (hk₁ : k₁ ≠ 0) (hlam : lam ≠ 0)
    (hsub : Set.Icc u v ⊆ omegaA hab a)
    (hbc_deriv : ∀ τ ∈ Set.Icc u v, ((b * c).deriv hab).extend τ = -lam * c.extend τ)
    (hb_eq : ∀ τ ∈ Set.Icc u v, b.extend τ = a.extend τ * lam / (k₁ * (a.deriv hab).extend τ))
    {ξ₀ s : ℝ} (hξ₀ : ξ₀ ∈ Set.Icc u v) (hs : s ∈ Set.Icc u v) :
    c.extend s = c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ) := by
  let L := separableLogIntegrand hab a k₁
  have hL_cont : ContinuousOn L (Set.Icc u v) := continuousOn_separableLogIntegrand hab a k₁ hsub
  let Φ : ℝ → ℝ := fun x ↦ c.extend x * Real.exp (-∫ τ in ξ₀..x, L τ)
  have hΦ_deriv : ∀ x ∈ Set.Icc u v, HasDerivWithinAt Φ 0 (Set.Icc u v) x := by
    intro x hx
    have : Fact (x ∈ Set.Icc u v) := ⟨hx⟩
    have hL_int : IntervalIntegrable L volume ξ₀ x :=
      (hL_cont.mono (Set.uIcc_subset_Icc hξ₀ hx)).intervalIntegrable
    have hL_meas : StronglyMeasurableAtFilter L (𝓝[Set.Icc u v] x) volume :=
      hL_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hI : HasDerivWithinAt (fun w ↦ ∫ τ in ξ₀..w, L τ) (L x) (Set.Icc u v) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hL_int hL_meas (hL_cont x hx)
    have hExp : HasDerivWithinAt (fun w ↦ Real.exp (-∫ τ in ξ₀..w, L τ))
        (Real.exp (-∫ τ in ξ₀..x, L τ) * (-L x)) (Set.Icc u v) x :=
      hI.neg.exp
    have hc_d := hasDerivWithinAt_c_of_Icc hab a b c huv hk₁ hlam hsub hbc_deriv hb_eq hx
    have hmul := hc_d.mul hExp
    have hzero :
        L x * c.extend x * Real.exp (-∫ τ in ξ₀..x, L τ) +
          c.extend x * (Real.exp (-∫ τ in ξ₀..x, L τ) * (-L x)) = 0 := by ring
    rwa [hzero] at hmul
  have hconst : Φ s = Φ ξ₀ := is_const_Icc_of_hasDerivWithinAt_zero huv hΦ_deriv hs hξ₀
  dsimp only [Φ] at hconst
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hconst
  calc
    c.extend s = (c.extend s * Real.exp (-∫ τ in ξ₀..s, L τ)) * Real.exp (∫ τ in ξ₀..s, L τ) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, L τ) := by rw [hconst]

private theorem deriv_bc_on_omegaA (hab : α < β) (a b c : SmoothIcc α β)
    {k₁ lam : ℝ} (hk₁ : k₁ ≠ 0)
    (hb_eq : ∀ t ∈ omegaA hab a, b.extend t = a.extend t * lam / (k₁ * (a.deriv hab).extend t))
    (hc_eq : ∀ ξ₀ s : ℝ, Set.uIcc ξ₀ s ⊆ omegaA hab a →
      s ∈ omegaC c ∧
        c.extend s = c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ))
    {s₀ : ℝ} (hs₀ : s₀ ∈ omegaA hab a) :
    ((b * c).deriv hab).extend s₀ = -lam * c.extend s₀ := by
  rcases exists_ne_uIcc_subset_of_isOpen_Icc hab (omegaA_subset_Icc hab a)
    (isOpen_subtype_omegaA hab a) hs₀ with ⟨v, hv_ne, hv_sub⟩
  let u₁ := min s₀ v
  let v₁ := max s₀ v
  have huv₁ : u₁ < v₁ := min_lt_max.mpr hv_ne.symm
  have hIcc_eq : Set.Icc u₁ v₁ = Set.uIcc s₀ v := rfl
  have hsubA : Set.Icc u₁ v₁ ⊆ omegaA hab a := hIcc_eq ▸ hv_sub
  have hsubI : Set.Icc u₁ v₁ ⊆ Set.Icc α β := hsubA.trans (omegaA_subset_Icc hab a)
  have hs₀_mem : s₀ ∈ Set.Icc u₁ v₁ := ⟨min_le_left _ _, le_max_left _ _⟩
  let L := separableLogIntegrand hab a k₁
  have hL_cont : ContinuousOn L (Set.Icc u₁ v₁) := continuousOn_separableLogIntegrand hab a k₁ hsubA
  have hbc_eq : ∀ x ∈ Set.Icc u₁ v₁,
      (b * c).extend x =
        (a.extend x * lam / (k₁ * (a.deriv hab).extend x)) *
          (c.extend s₀ * Real.exp (∫ τ in s₀..x, L τ)) := by
    intro x hx
    rw [SmoothIcc.extend_mul, Pi.mul_apply, hb_eq x (hsubA hx),
      (hc_eq s₀ x ((Set.uIcc_subset_Icc hs₀_mem hx).trans hsubA)).2]
  have hs₀I : s₀ ∈ Set.Icc α β := (omegaA_subset_Icc hab a) hs₀
  have ha₀ : a.extend s₀ ≠ 0 := hs₀.2.1
  have ha'₀ : (a.deriv hab).extend s₀ ≠ 0 := hs₀.2.2
  have ha_d : HasDerivWithinAt a.extend ((a.deriv hab).extend s₀) (Set.Icc u₁ v₁) s₀ :=
    (a.hasDerivWithinAt_extend hab hs₀I).mono hsubI
  have ha'_d :
      HasDerivWithinAt (a.deriv hab).extend (((a.deriv hab).deriv hab).extend s₀)
        (Set.Icc u₁ v₁) s₀ :=
    ((a.deriv hab).hasDerivWithinAt_extend hab hs₀I).mono hsubI
  have hb_part :
      HasDerivWithinAt (fun x ↦ a.extend x * lam / (k₁ * (a.deriv hab).extend x))
        (((a.deriv hab).extend s₀ * lam * (k₁ * (a.deriv hab).extend s₀) -
          a.extend s₀ * lam * (k₁ * ((a.deriv hab).deriv hab).extend s₀)) /
          (k₁ * (a.deriv hab).extend s₀) ^ 2) (Set.Icc u₁ v₁) s₀ :=
    (ha_d.mul_const lam).div (ha'_d.const_mul k₁) (mul_ne_zero hk₁ ha'₀)
  have : Fact (s₀ ∈ Set.Icc u₁ v₁) := ⟨hs₀_mem⟩
  have hL_int : IntervalIntegrable L volume s₀ s₀ := IntervalIntegrable.refl
  have hL_meas : StronglyMeasurableAtFilter L (𝓝[Set.Icc u₁ v₁] s₀) volume :=
    hL_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s₀
  have hI : HasDerivWithinAt (fun w ↦ ∫ τ in s₀..w, L τ) (L s₀) (Set.Icc u₁ v₁) s₀ :=
    intervalIntegral.integral_hasDerivWithinAt_right hL_int hL_meas (hL_cont s₀ hs₀_mem)
  have hc_part :
      HasDerivWithinAt (fun x ↦ c.extend s₀ * Real.exp (∫ τ in s₀..x, L τ))
        (c.extend s₀ * (Real.exp (∫ τ in s₀..s₀, L τ) * L s₀)) (Set.Icc u₁ v₁) s₀ :=
    hI.exp.const_mul (c.extend s₀)
  have hprod_d :
      HasDerivWithinAt (b * c).extend
        (((a.deriv hab).extend s₀ * lam * (k₁ * (a.deriv hab).extend s₀) -
            a.extend s₀ * lam * (k₁ * ((a.deriv hab).deriv hab).extend s₀)) /
            (k₁ * (a.deriv hab).extend s₀) ^ 2 *
            (c.extend s₀ * Real.exp (∫ τ in s₀..s₀, L τ)) +
          (a.extend s₀ * lam / (k₁ * (a.deriv hab).extend s₀)) *
            (c.extend s₀ * (Real.exp (∫ τ in s₀..s₀, L τ) * L s₀)))
        (Set.Icc u₁ v₁) s₀ :=
    (hb_part.mul hc_part).congr (fun x hx ↦ hbc_eq x hx) (hbc_eq s₀ hs₀_mem)
  have hbc_d : HasDerivWithinAt (b * c).extend (((b * c).deriv hab).extend s₀) (Set.Icc u₁ v₁) s₀ :=
    ((b * c).hasDerivWithinAt_extend hab hs₀I).mono hsubI
  rw [← hbc_d.derivWithin (uniqueDiffOn_Icc huv₁ s₀ hs₀_mem),
    hprod_d.derivWithin (uniqueDiffOn_Icc huv₁ s₀ hs₀_mem), intervalIntegral.integral_same,
    Real.exp_zero, mul_one, one_mul]
  dsimp only [L]
  rw [separableLogIntegrand_def]
  field_simp [hk₁, ha₀, ha'₀]
  ring

/-- Repaired separable-kernel characterization of the commutation relation `A B = B F(A)` on the
zero-boundary submodule `zeroBoundarySubmodule α β` when `F.coeff 0 = 0` and
`symmDiff (omegaA hab a) (omegaC c)` is countable. -/
theorem cor_separable_rep_iff {α β : ℝ} (hab : α < β) (a b c : SmoothIcc α β)
    (F : Polynomial ℝ) (hF₀ : F.coeff 0 = 0)
    (hdiff : (symmDiff (omegaA hab a) (omegaC c)).Countable) :
    let k₁ := polyCoeffSum F (innerProdIcc α β a c)
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab (SmoothIccSq.separable a c) ∘ₗ mulDiffOp hab b) x =
          (mulDiffOp hab b ∘ₗ
            Polynomial.aeval (integralKernelOp hab (SmoothIccSq.separable a c)) F) x) ↔
      (k₁ = 0 → (∃ t ∈ Set.Icc α β, a.extend t ≠ 0) →
        ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀) ∧
      (k₁ ≠ 0 →
        (∃ lam : ℝ,
          (∀ t ∈ omegaA hab a, b.extend t = a.extend t * lam / (k₁ * (a.deriv hab).extend t)) ∧
          (lam = 0 → (omegaA hab a).Nonempty →
            ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀) ∧
          (lam ≠ 0 → ∀ ξ₀ s : ℝ, Set.uIcc ξ₀ s ⊆ omegaA hab a →
            s ∈ omegaC c ∧
              c.extend s =
                c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ))) ∧
        ((omegaA hab a).Nonempty →
          Set.Icc α β ∩ Function.support (c.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaC c) = ∅) ∧
        ((omegaC c).Nonempty →
          Set.Icc α β ∩ Function.support (a.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaA hab a) = ∅) ∧
        (((Set.Icc α β ∩ Function.support a.extend) \
          Function.support (a.deriv hab).extend).Nonempty →
            ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀)) := by
  dsimp only
  rw [cor_separable_pde_iff hab a b c F hF₀]
  set k₁ : ℝ := polyCoeffSum F (innerProdIcc α β a c)
  constructor
  · intro hpde
    refine ⟨?_, ?_⟩
    · intro hk₁ ⟨t₀, ht₀, ha₀⟩
      refine (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mp fun s hs ↦ ?_
      have hrel := hpde t₀ ht₀ s hs
      rw [hk₁, zero_mul, zero_mul, zero_mul, neg_eq_zero, mul_eq_zero] at hrel
      exact hrel.resolve_left ha₀
    · intro hk₁
      have h2b : (omegaA hab a).Nonempty →
          Set.Icc α β ∩ Function.support (c.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaC c) = ∅ := by
        rintro ⟨t₀, ht₀⟩
        ext s
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Function.mem_support,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨hsI, hc's⟩, hbs⟩, _, hnotC⟩
        have hcs : c.extend s = 0 := by
          by_contra hne
          exact hnotC ⟨hsI, hne⟩
        have hrel := hpde t₀ ht₀.1 s hsI
        rw [hcs, mul_zero, zero_mul, zero_mul, neg_eq_zero, mul_eq_zero] at hrel
        have hbc' : ((b * c).deriv hab).extend s = 0 := hrel.resolve_left ht₀.2.1
        rw [SmoothIcc.deriv_mul, SmoothIcc.extend_add, Pi.add_apply, SmoothIcc.extend_mul,
          SmoothIcc.extend_mul, Pi.mul_apply, Pi.mul_apply, hcs, mul_zero, zero_add] at hbc'
        exact mul_ne_zero hbs hc's hbc'
      have h2c : (omegaC c).Nonempty →
          Set.Icc α β ∩ Function.support (a.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaA hab a) = ∅ := by
        rintro ⟨s₀, hs₀⟩
        ext t
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Function.mem_support,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨htI, ha't⟩, hbt⟩, _, hnotA⟩
        have hat : a.extend t = 0 := by
          by_contra hne
          exact hnotA ⟨htI, hne, ha't⟩
        have hrel := hpde t htI s₀ hs₀.1
        rw [hat, zero_mul, neg_zero] at hrel
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁ hs₀.2) hbt) ha't hrel.symm
      have h2d : ((Set.Icc α β ∩ Function.support a.extend) \
          Function.support (a.deriv hab).extend).Nonempty →
          ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀ := by
        rintro ⟨t₀, ⟨ht₀I, ha₀⟩, ha'₀⟩
        have ha'₀_eq : (a.deriv hab).extend t₀ = 0 := by simpa [Function.mem_support] using ha'₀
        refine (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mp fun s hs ↦ ?_
        have hrel := hpde t₀ ht₀I s hs
        rw [ha'₀_eq, mul_zero, neg_eq_zero, mul_eq_zero] at hrel
        exact hrel.resolve_left (by simpa [Function.mem_support] using ha₀)
      refine ⟨?_, h2b, h2c, h2d⟩
      by_cases hA_ne : (omegaA hab a).Nonempty
      · have hAC_ne : (omegaA hab a ∩ omegaC c).Nonempty :=
          nonempty_inter_of_isOpen_Icc_of_countable_sdiff hab (omegaA_subset_Icc hab a)
            (isOpen_subtype_omegaA hab a) hA_ne (hdiff.mono Set.subset_union_left)
        rcases hAC_ne with ⟨t₀, ht₀A, ht₀C⟩
        let lam : ℝ := b.extend t₀ * (a.deriv hab).extend t₀ * k₁ / a.extend t₀
        have hb_omegaA : ∀ t ∈ omegaA hab a,
            b.extend t = a.extend t * lam / (k₁ * (a.deriv hab).extend t) := by
          intro t ht
          have hrel := hpde t ht.1 t₀ ht₀C.1
          have hrel₀ := hpde t₀ ht₀A.1 t₀ ht₀C.1
          have hc₀ : c.extend t₀ ≠ 0 := ht₀C.2
          have ha_t : a.extend t ≠ 0 := ht.2.1
          have ha'_t : (a.deriv hab).extend t ≠ 0 := ht.2.2
          have ha₀ : a.extend t₀ ≠ 0 := ht₀A.2.1
          have hratio :
              b.extend t * (a.deriv hab).extend t * k₁ / a.extend t = lam := by
            have hcross : -(a.extend t * ((b * c).deriv hab).extend t₀) * a.extend t₀ =
                -(a.extend t₀ * ((b * c).deriv hab).extend t₀) * a.extend t := by ring
            rw [hrel, hrel₀] at hcross
            have heq_mul : b.extend t * (a.deriv hab).extend t * k₁ * a.extend t₀ =
                b.extend t₀ * (a.deriv hab).extend t₀ * k₁ * a.extend t := by
              have hc_cancel :
                  c.extend t₀ * (b.extend t * (a.deriv hab).extend t * k₁ * a.extend t₀) =
                    c.extend t₀ * (b.extend t₀ * (a.deriv hab).extend t₀ * k₁ * a.extend t) := by
                linarith [hcross]
              exact mul_left_cancel₀ hc₀ hc_cancel
            dsimp only [lam]
            rw [div_eq_div_iff ha_t ha₀]
            linear_combination heq_mul
          dsimp only [lam] at hratio ⊢
          rw [← hratio]
          field_simp [hk₁, ha_t, ha'_t]
        have hbc_omegaC : ∀ s ∈ omegaC c, ((b * c).deriv hab).extend s = -lam * c.extend s := by
          intro s hs
          have hrel := hpde t₀ ht₀A.1 s hs.1
          have ha₀ : a.extend t₀ ≠ 0 := ht₀A.2.1
          dsimp only [lam]
          field_simp [ha₀]
          linarith [hrel]
        refine ⟨lam, hb_omegaA, ?_, ?_⟩
        · intro hlam0 _
          refine (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mp fun s hs ↦ ?_
          by_cases hsC : s ∈ omegaC c
          · rw [hbc_omegaC s hsC, hlam0, neg_zero, zero_mul]
          · have hcs : c.extend s = 0 := by
              by_contra hne
              exact hsC ⟨hs, hne⟩
            have hrel := hpde t₀ ht₀A.1 s hs
            rw [hcs, mul_zero, zero_mul, zero_mul, neg_eq_zero, mul_eq_zero] at hrel
            exact hrel.resolve_left ht₀A.2.1
        · intro hlam_ne
          have hIcc_ode : ∀ {u v : ℝ} (huv : u < v) (hsub : Set.Icc u v ⊆ omegaA hab a)
              {ξ₀ s : ℝ} (hξ₀ : ξ₀ ∈ Set.Icc u v) (hs : s ∈ Set.Icc u v),
              c.extend s =
                c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ) := by
            intro u v huv hsub ξ₀ s hξ₀ hs
            have hbc_Icc : ∀ τ ∈ Set.Icc u v, ((b * c).deriv hab).extend τ = -lam * c.extend τ := by
              refine eqOn_Icc_of_countable_diff huv
                ((b * c).deriv hab |>.continuousOn_extend.mono
                  (hsub.trans (omegaA_subset_Icc hab a)))
                (continuousOn_const.mul (c.continuousOn_extend.mono
                  (hsub.trans (omegaA_subset_Icc hab a)))) ?_
              have hsub_diff :
                  {τ ∈ Set.Icc u v | ((b * c).deriv hab).extend τ ≠ -lam * c.extend τ} ⊆
                    symmDiff (omegaA hab a) (omegaC c) := fun τ hτ ↦
                Set.mem_symmDiff.mpr (Or.inl ⟨hsub hτ.1, fun hC ↦ hτ.2 (hbc_omegaC τ hC)⟩)
              exact hdiff.mono hsub_diff
            exact exp_rep_on_Icc hab a b c huv hk₁ hlam_ne hsub hbc_Icc
              (fun τ hτ ↦ hb_omegaA τ (hsub hτ)) hξ₀ hs
          have hA_sub_C : ∀ x ∈ omegaA hab a, x ∈ omegaC c := by
            intro x hx
            rcases exists_ne_uIcc_subset_of_isOpen_Icc hab (omegaA_subset_Icc hab a)
              (isOpen_subtype_omegaA hab a) hx with ⟨w, hw_ne, hw_sub⟩
            let u₁ := min x w
            let v₁ := max x w
            have huv₁ : u₁ < v₁ := min_lt_max.mpr hw_ne.symm
            have hsub₁ : Set.Icc u₁ v₁ ⊆ omegaA hab a := hw_sub
            have hIcc_ne : (Set.Icc u₁ v₁ ∩ omegaC c).Nonempty := by
              refine nonempty_inter_of_isOpen_Icc_of_countable_sdiff huv₁ Set.Subset.rfl ?_
                ⟨u₁, Set.left_mem_Icc.mpr huv₁.le⟩ ?_
              · have heq : (Subtype.val : Set.Icc u₁ v₁ → ℝ) ⁻¹' Set.Icc u₁ v₁ = Set.univ := by
                  ext z
                  simp
                rw [heq]
                exact isOpen_univ
              · exact hdiff.mono fun z hz ↦ Set.mem_symmDiff.mpr (Or.inl ⟨hsub₁ hz.1, hz.2⟩)
            rcases hIcc_ne with ⟨τ₀, hτ₀_Icc, hτ₀_C⟩
            have hcexp := hIcc_ode huv₁ hsub₁ hτ₀_Icc ⟨min_le_left _ _, le_max_left _ _⟩
            refine ⟨(omegaA_subset_Icc hab a) hx, ?_⟩
            rw [hcexp]
            exact mul_ne_zero hτ₀_C.2 (Real.exp_ne_zero _)
          intro ξ₀ s hsub_uIcc
          have hs_C : s ∈ omegaC c := hA_sub_C s (hsub_uIcc Set.right_mem_uIcc)
          refine ⟨hs_C, ?_⟩
          by_cases hEq : ξ₀ = s
          · subst hEq
            simp
          · let u₁ := min ξ₀ s
            let v₁ := max ξ₀ s
            have huv₁ : u₁ < v₁ := min_lt_max.mpr hEq
            exact hIcc_ode huv₁ hsub_uIcc ⟨min_le_left _ _, le_max_left _ _⟩
              ⟨min_le_right _ _, le_max_right _ _⟩
      · have hA_empty : omegaA hab a = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
        refine ⟨0, fun t ht ↦ by rw [hA_empty] at ht; exact absurd ht (Set.notMem_empty t), ?_, ?_⟩
        · intro _ hne
          exact absurd hne hA_ne
        · intro h0
          exact absurd rfl h0
  · rintro ⟨hzero, hnonzero⟩ t ht s hs
    by_cases hk₁ : k₁ = 0
    · by_cases hat : a.extend t = 0
      · rw [hat, zero_mul, neg_zero, hk₁, zero_mul, zero_mul, zero_mul]
      · have hconst := hzero hk₁ ⟨t, ht, hat⟩
        have hder := (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mpr hconst
        rw [hder s hs, mul_zero, neg_zero, hk₁, zero_mul, zero_mul, zero_mul]
    · rcases hnonzero hk₁ with ⟨⟨lam, hb_eq, hlam0, hlam_ne⟩, h2b, h2c, h2d⟩
      by_cases htA : t ∈ omegaA hab a
      · by_cases hsC : s ∈ omegaC c
        · by_cases hlam : lam = 0
          · have hconst := hlam0 hlam ⟨t, htA⟩
            have hder := (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mpr hconst
            rw [hder s hs, hb_eq t htA, hlam]
            ring
          · have hbc_omegaA :
                ∀ u ∈ omegaA hab a, ((b * c).deriv hab).extend u = -lam * c.extend u :=
              fun u hu ↦ deriv_bc_on_omegaA hab a b c hk₁ hb_eq (hlam_ne hlam) hu
            have hbc_omegaC : ∀ u ∈ omegaC c, ((b * c).deriv hab).extend u = -lam * c.extend u := by
              have hfun : ∀ u ∈ omegaC c,
                  ((b * c).deriv hab).extend u + lam * c.extend u = 0 := by
                refine eqOn_zero_of_isOpen_of_symmDiff_countable hab
                  (f := fun u ↦ ((b * c).deriv hab).extend u + lam * c.extend u)
                  (((b * c).deriv hab).continuousOn_extend.add
                    (continuousOn_const.mul c.continuousOn_extend))
                  (omegaC_subset_Icc c) (isOpen_subtype_omegaC c)
                  (by simpa [symmDiff_comm] using hdiff) fun u hu ↦ ?_
                rw [hbc_omegaA u hu.2]
                ring
              intro u hu
              linarith [hfun u hu]
            have ha't : (a.deriv hab).extend t ≠ 0 := htA.2.2
            rw [hbc_omegaC s hsC, hb_eq t htA]
            field_simp [hk₁, ha't]
        · have hcs : c.extend s = 0 := by
            by_contra hne
            exact hsC ⟨hs, hne⟩
          have h2b_empty := h2b ⟨t, htA⟩
          have hnot : s ∉ Set.Icc α β ∩ Function.support (c.deriv hab).extend ∩
              Function.support b.extend ∩ (Set.Icc α β \ omegaC c) := by
            rw [h2b_empty]
            exact Set.notMem_empty s
          have hbc' : ((b * c).deriv hab).extend s = 0 := by
            rw [SmoothIcc.deriv_mul, SmoothIcc.extend_add, Pi.add_apply, SmoothIcc.extend_mul,
              SmoothIcc.extend_mul, Pi.mul_apply, Pi.mul_apply, hcs, mul_zero, zero_add]
            by_contra hmul
            rcases mul_ne_zero_iff.mp hmul with ⟨hbs, hc's⟩
            exact hnot ⟨⟨⟨hs, hc's⟩, hbs⟩, hs, hsC⟩
          rw [hbc', mul_zero, neg_zero, hcs, mul_zero, zero_mul, zero_mul]
      · by_cases hat : a.extend t = 0
        · by_cases hsC : s ∈ omegaC c
          · have h2c_empty := h2c ⟨s, hsC⟩
            have hnot : t ∉ Set.Icc α β ∩ Function.support (a.deriv hab).extend ∩
                Function.support b.extend ∩ (Set.Icc α β \ omegaA hab a) := by
              rw [h2c_empty]
              exact Set.notMem_empty t
            have hba' : b.extend t * (a.deriv hab).extend t = 0 := by
              by_contra hmul
              rcases mul_ne_zero_iff.mp hmul with ⟨hbt, ha't⟩
              exact hnot ⟨⟨⟨ht, ha't⟩, hbt⟩, ht, htA⟩
            rw [hat, zero_mul, neg_zero, mul_assoc, hba', mul_zero]
          · have hcs : c.extend s = 0 := by
              by_contra hne
              exact hsC ⟨hs, hne⟩
            rw [hat, zero_mul, neg_zero, hcs, mul_zero, zero_mul, zero_mul]
        · have ha't : (a.deriv hab).extend t = 0 := by
            by_contra hne
            exact htA ⟨ht, hat, hne⟩
          have hconst := h2d ⟨t, ⟨ht, hat⟩, by simpa [Function.mem_support] using ha't⟩
          have hder := (const_on_Icc_iff_deriv_eq_zero hab (b * c)).mpr hconst
          rw [hder s hs, mul_zero, neg_zero, ha't, mul_zero]

/-- Repaired monomial characterization of `A B x = δ B A ^ n x` on `zeroBoundarySubmodule α β`
for `1 ≤ n` and `δ ≠ 0`. -/
theorem cor_separable_monomial_rep_iff {α β : ℝ} (hab : α < β) (a b c : SmoothIcc α β)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : δ ≠ 0)
    (hdiff : (symmDiff (omegaA hab a) (omegaC c)).Countable) :
    let Q := innerProdIcc α β a c
    let k₁ := δ * Q ^ (n - 1)
    (∀ x ∈ zeroBoundarySubmodule α β,
        (integralKernelOp hab (SmoothIccSq.separable a c) ∘ₗ mulDiffOp hab b) x =
          δ • (mulDiffOp hab b ∘ₗ
            integralKernelOp hab (SmoothIccSq.separable a c) ^ n) x) ↔
      ((Q = 0 ∧ n ≠ 1) → (∃ t ∈ Set.Icc α β, a.extend t ≠ 0) →
        ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀) ∧
      ((Q ≠ 0 ∨ n = 1) →
        (∃ lam : ℝ,
          (∀ t ∈ omegaA hab a, b.extend t = a.extend t * lam / (k₁ * (a.deriv hab).extend t)) ∧
          (lam = 0 → (omegaA hab a).Nonempty →
            ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀) ∧
          (lam ≠ 0 → ∀ ξ₀ s : ℝ, Set.uIcc ξ₀ s ⊆ omegaA hab a →
            s ∈ omegaC c ∧
              c.extend s =
                c.extend ξ₀ * Real.exp (∫ τ in ξ₀..s, separableLogIntegrand hab a k₁ τ))) ∧
        ((omegaA hab a).Nonempty →
          Set.Icc α β ∩ Function.support (c.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaC c) = ∅) ∧
        ((omegaC c).Nonempty →
          Set.Icc α β ∩ Function.support (a.deriv hab).extend ∩ Function.support b.extend ∩
            (Set.Icc α β \ omegaA hab a) = ∅) ∧
        (((Set.Icc α β ∩ Function.support a.extend) \
          Function.support (a.deriv hab).extend).Nonempty →
            ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc α β, (b * c).extend s = γ₀)) := by
  let F : Polynomial ℝ := Polynomial.C δ * Polynomial.X ^ n
  have hF₀ : F.coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  have haeval :
      ∀ x : SmoothIcc α β,
        (mulDiffOp hab b ∘ₗ
          Polynomial.aeval (integralKernelOp hab (SmoothIccSq.separable a c)) F) x =
          δ • (mulDiffOp hab b ∘ₗ
            integralKernelOp hab (SmoothIccSq.separable a c) ^ n) x := by
    intro x
    rw [show F = δ • Polynomial.X ^ n from Polynomial.C_mul' δ (Polynomial.X ^ n),
      map_smul, Polynomial.aeval_X_pow, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul]
  have hk₁_eq : polyCoeffSum F (innerProdIcc α β a c) = δ * innerProdIcc α β a c ^ (n - 1) :=
    polyCoeffSum_C_mul_X_pow hn δ _
  have hzero_iff :
      polyCoeffSum F (innerProdIcc α β a c) = 0 ↔ innerProdIcc α β a c = 0 ∧ n ≠ 1 :=
    polyCoeffSum_C_mul_X_pow_eq_zero_iff hn hδ _
  have hnonzero_iff :
      polyCoeffSum F (innerProdIcc α β a c) ≠ 0 ↔ innerProdIcc α β a c ≠ 0 ∨ n = 1 := by
    rw [ne_eq, hzero_iff, not_and_or, ne_eq, not_not]
  have hbase := cor_separable_rep_iff hab a b c F hF₀ hdiff
  dsimp only at hbase ⊢
  simp only [haeval] at hbase
  rwa [hzero_iff, hnonzero_iff, hk₁_eq] at hbase

end SeparableCharacterization

section CounterexamplesAndWitness

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- Counterexample refuting the literal `λ ≠ 0` requirement of the separable-kernel
characterization: for `a(t) = t + 1`, `b = 0`, `c = 1`, `F = X` on `[0, 1]`, `A B x = B F(A) x`
holds on `zeroBoundarySubmodule 0 1`, `omegaA = omegaC = [0, 1]`, and `k₁ = 1 ≠ 0`, yet no
nonzero `lam` satisfies `b(t) = a(t) * lam / (k₁ * a'(t))` on `omegaA`. -/
theorem cor_separable_rep_orig_counterexample_zero_b :
    let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t + 1)
      (contDiff_id.add contDiff_const)
    let b : SmoothIcc 0 1 := 0
    let c : SmoothIcc 0 1 := 1
    let F : Polynomial ℝ := Polynomial.X
    F.coeff 0 = 0 ∧
      omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 ∧
      omegaC c = Set.Icc (0 : ℝ) 1 ∧
      (symmDiff (omegaA zero_lt_one a) (omegaC c)).Countable ∧
      polyCoeffSum F (innerProdIcc 0 1 a c) ≠ 0 ∧
      (∀ x ∈ zeroBoundarySubmodule 0 1,
        (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ mulDiffOp zero_lt_one b) x =
          (mulDiffOp zero_lt_one b ∘ₗ
            Polynomial.aeval (integralKernelOp zero_lt_one (SmoothIccSq.separable a c)) F) x) ∧
      ¬ ∃ lam : ℝ, lam ≠ 0 ∧
        ∀ t ∈ omegaA zero_lt_one a,
          b.extend t = a.extend t * lam /
            (polyCoeffSum F (innerProdIcc 0 1 a c) * (a.deriv zero_lt_one).extend t) := by
  dsimp only
  set a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t + 1)
    (contDiff_id.add contDiff_const)
  have ha_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.extend t = t + 1 := fun t ht ↦
    SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht
  have ha'_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a.deriv zero_lt_one).extend t = 1 := by
    intro t ht
    have hd : HasDerivWithinAt a.extend 1 (Set.Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id t).add_const 1).hasDerivWithinAt.congr
        (fun u hu ↦ ha_ext u hu) (ha_ext t ht)
    rw [SmoothIcc.deriv_extend_eq zero_lt_one a ht,
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hA : omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_omegaA_iff, and_iff_left_iff_imp]
    intro ht
    exact ⟨by rw [ha_ext t ht]; linarith [ht.1], by rw [ha'_ext t ht]; exact one_ne_zero⟩
  have hC : omegaC (1 : SmoothIcc 0 1) = Set.Icc (0 : ℝ) 1 := by
    ext s
    simp only [mem_omegaC_iff, and_iff_left_iff_imp]
    intro hs
    rw [SmoothIcc.extend_one_of_mem hs]
    exact one_ne_zero
  refine ⟨Polynomial.coeff_X_zero, hA, hC, ?_, ?_, ?_, ?_⟩
  · rw [hA, hC, symmDiff_self]
    exact Set.countable_empty
  · simp
  · intro x _
    refine SmoothIcc.ext_extend fun t _ ↦ ?_
    simp [SmoothIcc.extend_zero]
  · rintro ⟨lam, hlam, hformula⟩
    have h0 : (0 : ℝ) ∈ omegaA zero_lt_one a := by
      rw [hA]
      exact ⟨le_rfl, zero_le_one⟩
    have hval := hformula 0 h0
    rw [SmoothIcc.extend_zero, Pi.zero_apply, ha_ext 0 ⟨le_rfl, zero_le_one⟩,
      ha'_ext 0 ⟨le_rfl, zero_le_one⟩, polyCoeffSum_X] at hval
    norm_num at hval
    exact hlam hval.symm

/-- Counterexample refuting the missing initial-value factor `c(ξ₀)` in the literal exponential
formula for `c`: for `a(t) = t + 1`, `b(t) = t + 1`, `c(s) = -1 / (s + 1)^2`, `F = X` on `[0, 1]`,
the commutation relation holds on `zeroBoundarySubmodule 0 1` with `omegaA = omegaC = [0, 1]` and
`k₁ = 1 ≠ 0`, yet `c(0) = -1 < 0` cannot equal `exp(...)`. -/
theorem cor_separable_rep_orig_counterexample_neg_c :
    let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t + 1)
      (contDiff_id.add contDiff_const)
    let c : SmoothIcc 0 1 := SmoothIcc.ofContDiffOn
      (f := fun s : ℝ ↦ -1 / (s + 1) ^ 2)
      ((contDiffOn_const (c := (-1 : ℝ))).div
        ((contDiff_id.add contDiff_const).pow 2).contDiffOn
        fun s hs ↦ pow_ne_zero 2 (by simp only [id_eq]; linarith [hs.1]))
    let F : Polynomial ℝ := Polynomial.X
    F.coeff 0 = 0 ∧
      omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 ∧
      omegaC c = Set.Icc (0 : ℝ) 1 ∧
      (symmDiff (omegaA zero_lt_one a) (omegaC c)).Countable ∧
      polyCoeffSum F (innerProdIcc 0 1 a c) ≠ 0 ∧
      (∀ x ∈ zeroBoundarySubmodule 0 1,
        (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ mulDiffOp zero_lt_one a) x =
          (mulDiffOp zero_lt_one a ∘ₗ
            Polynomial.aeval (integralKernelOp zero_lt_one (SmoothIccSq.separable a c)) F) x) ∧
      ¬ ∃ (ξ₀ : ℝ) (f : ℝ → ℝ), ξ₀ ∈ omegaA zero_lt_one a ∩ omegaC c ∧
        ∀ s ∈ omegaC c, c.extend s = Real.exp (f s) := by
  dsimp only
  set a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t + 1)
    (contDiff_id.add contDiff_const)
  set c : SmoothIcc 0 1 := SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ -1 / (s + 1) ^ 2)
    ((contDiffOn_const (c := (-1 : ℝ))).div
      ((contDiff_id.add contDiff_const).pow 2).contDiffOn
      fun s hs ↦ pow_ne_zero 2 (by simp only [id_eq]; linarith [hs.1]))
  have ha_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.extend t = t + 1 := fun t ht ↦
    SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht
  have hc_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, c.extend s = -1 / (s + 1) ^ 2 := fun s hs ↦
    SmoothIcc.ofContDiffOn_extend_of_mem _ hs
  have ha'_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a.deriv zero_lt_one).extend t = 1 := by
    intro t ht
    have hd : HasDerivWithinAt a.extend 1 (Set.Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id t).add_const 1).hasDerivWithinAt.congr
        (fun u hu ↦ ha_ext u hu) (ha_ext t ht)
    rw [SmoothIcc.deriv_extend_eq zero_lt_one a ht,
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hA : omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_omegaA_iff, and_iff_left_iff_imp]
    intro ht
    exact ⟨by rw [ha_ext t ht]; linarith [ht.1], by rw [ha'_ext t ht]; exact one_ne_zero⟩
  have hC : omegaC c = Set.Icc (0 : ℝ) 1 := by
    ext s
    simp only [mem_omegaC_iff, and_iff_left_iff_imp]
    intro hs
    rw [hc_ext s hs]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [hs.1]))
  refine ⟨Polynomial.coeff_X_zero, hA, hC, ?_, ?_, ?_, ?_⟩
  · rw [hA, hC, symmDiff_self]
    exact Set.countable_empty
  · simp
  · rw [cor_separable_pde_iff zero_lt_one a a c Polynomial.X Polynomial.coeff_X_zero]
    intro t ht s hs
    have hac_ext : ∀ u ∈ Set.Icc (0 : ℝ) 1, (a * c).extend u = -1 / (u + 1) := by
      intro u hu
      rw [SmoothIcc.extend_mul, Pi.mul_apply, ha_ext u hu, hc_ext u hu]
      have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
      field_simp [hu1]
    have hd_num : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) / (u + 1))
        ((0 * (s + 1) - (-1) * 1) / (s + 1) ^ 2) s :=
      (hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id s).add_const 1) (by linarith [hs.1])
    have hd_within : HasDerivWithinAt (a * c).extend (1 / (s + 1) ^ 2) (Set.Icc (0 : ℝ) 1) s := by
      have hd_eq : (0 * (s + 1) - (-1 : ℝ) * 1) / (s + 1) ^ 2 = 1 / (s + 1) ^ 2 := by ring
      rw [← hd_eq]
      exact hd_num.hasDerivWithinAt.congr (fun u hu ↦ hac_ext u hu) (hac_ext s hs)
    have hderiv : ((a * c).deriv zero_lt_one).extend s = 1 / (s + 1) ^ 2 := by
      rw [SmoothIcc.deriv_extend_eq zero_lt_one (a * c) hs,
        hd_within.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    rw [hderiv, ha_ext t ht, hc_ext s hs, ha'_ext t ht, polyCoeffSum_X]
    ring
  · rintro ⟨ξ₀, f, -, hf⟩
    have h0C : (0 : ℝ) ∈ omegaC c := by
      rw [hC]
      exact ⟨le_rfl, zero_le_one⟩
    have hval := hf 0 h0C
    rw [hc_ext 0 ⟨le_rfl, zero_le_one⟩] at hval
    have hpos : 0 < Real.exp (f 0) := Real.exp_pos (f 0)
    linarith

/-- Direct refutation of the literal statement of the separable-kernel representation theorem on
`[0, 1]`. -/
theorem cor_separable_rep_orig_false :
    ¬ ∀ (a b c : SmoothIcc 0 1) (F : Polynomial ℝ),
      F.coeff 0 = 0 → (symmDiff (omegaA zero_lt_one a) (omegaC c)).Countable →
      let k₁ := polyCoeffSum F (innerProdIcc 0 1 a c)
      ((∀ x ∈ zeroBoundarySubmodule 0 1,
          (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ
            mulDiffOp zero_lt_one b) x =
            (mulDiffOp zero_lt_one b ∘ₗ
              Polynomial.aeval (integralKernelOp zero_lt_one (SmoothIccSq.separable a c)) F) x) ↔
        (k₁ = 0 → (∃ t ∈ Set.Icc (0 : ℝ) 1, a.extend t ≠ 0) →
          ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (b * c).extend s = γ₀) ∧
        (k₁ ≠ 0 →
          (∃ lam : ℝ, lam ≠ 0 ∧ ∃ ξ₀ ∈ omegaA zero_lt_one a ∩ omegaC c,
            ∀ t ∈ omegaA zero_lt_one a, ∀ s ∈ omegaC c,
              b.extend t = a.extend t * lam / (k₁ * (a.deriv zero_lt_one).extend t) ∧
              c.extend s =
                Real.exp (∫ τ in (Set.uIcc ξ₀ s ∩ omegaA zero_lt_one a ∩ omegaC c),
                  separableLogIntegrand zero_lt_one a k₁ τ)) ∧
          ((omegaA zero_lt_one a).Nonempty → (Set.Icc (0 : ℝ) 1 \ omegaC c).Nonempty →
            Set.Icc (0 : ℝ) 1 ∩ Function.support (c.deriv zero_lt_one).extend ∩
              Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaC c) = ∅) ∧
          ((omegaC c).Nonempty → (Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a).Nonempty →
            Set.Icc (0 : ℝ) 1 ∩ Function.support (a.deriv zero_lt_one).extend ∩
                Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a) = ∅ ∨
              ((Function.support (a.deriv zero_lt_one).extend \
                  Function.support a.extend).Nonempty →
                ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (b * c).extend s = γ₀)) ∧
          ((Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a).Nonempty →
            (Set.Icc (0 : ℝ) 1 \ omegaC c).Nonempty →
            (Function.support (a.deriv zero_lt_one).extend \ Function.support a.extend).Nonempty →
              Set.Icc (0 : ℝ) 1 ∩ Function.support (c.deriv zero_lt_one).extend ∩
                Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaC c) = ∅))) := by
  intro h
  have hce := cor_separable_rep_orig_counterexample_zero_b
  dsimp only at hce
  rcases hce with ⟨hF₀, _, hC, hdiff, hk₁, hcomm, hno⟩
  set a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t + 1)
    (contDiff_id.add contDiff_const)
  have hrhs := ((h a 0 1 Polynomial.X hF₀ hdiff).mp hcomm).2 hk₁
  rcases hrhs.1 with ⟨lam, hlam, _, _, hfor⟩
  refine hno ⟨lam, hlam, fun t ht ↦ (hfor t ht 0 ?_).1⟩
  rw [hC]
  exact ⟨le_rfl, zero_le_one⟩

/-- Counterexample refuting the literal `Q = 0 ∧ n ≠ 1` vs `Q ≠ 0` dichotomy for monomials:
with `a(t) = t - 1/2`, `b = 1`, `c = 1`, `n = 1`, `δ = 1` on `[0, 1]`, we have `Q = 0` and
`n = 1`, `symmDiff omegaA omegaC = {1/2}` is countable, yet at `x(s) = s * (1 - s)` we have
`A B x ≠ B A x`. -/
theorem cor_separable_monomial_orig_counterexample :
    let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t - 1 / 2)
      (contDiff_id.sub contDiff_const)
    let b : SmoothIcc 0 1 := 1
    let c : SmoothIcc 0 1 := 1
    let x : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
      (contDiff_id.mul (contDiff_const.sub contDiff_id))
    innerProdIcc 0 1 a c = 0 ∧
      (symmDiff (omegaA zero_lt_one a) (omegaC c)).Countable ∧
      x ∈ zeroBoundarySubmodule 0 1 ∧
      (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ mulDiffOp zero_lt_one b) x ≠
        (1 : ℝ) • (mulDiffOp zero_lt_one b ∘ₗ
          integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ^ 1) x := by
  dsimp only
  set a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t - 1 / 2)
    (contDiff_id.sub contDiff_const)
  set x : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
    (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have ha_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.extend t = t - 1 / 2 := fun t ht ↦
    SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht
  have hx_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, x.extend s = s * (1 - s) := fun s hs ↦
    SmoothIcc.ofContDiff_extend_of_mem 0 1 _ hs
  have ha'_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a.deriv zero_lt_one).extend t = 1 := by
    intro t ht
    have hd : HasDerivWithinAt a.extend 1 (Set.Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).hasDerivWithinAt.congr
        (fun u hu ↦ ha_ext u hu) (ha_ext t ht)
    rw [SmoothIcc.deriv_extend_eq zero_lt_one a ht,
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have hQ : innerProdIcc 0 1 a 1 = 0 := by
    rw [innerProdIcc_def]
    have hcongr : (∫ s in (0 : ℝ)..1, a.extend s * (1 : SmoothIcc 0 1).extend s) =
        ∫ s in (0 : ℝ)..1, (s - 1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [ha_ext s hs, SmoothIcc.extend_one_of_mem hs, mul_one]
    rw [hcongr,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hdiff : (symmDiff (omegaA zero_lt_one a) (omegaC (1 : SmoothIcc 0 1))).Countable := by
    have hsub : symmDiff (omegaA zero_lt_one a) (omegaC (1 : SmoothIcc 0 1)) ⊆ {(1 / 2 : ℝ)} := by
      intro t ht
      rcases Set.mem_symmDiff.mp ht with ⟨htA, htC⟩ | ⟨htC, htA⟩
      · exfalso
        exact htC ⟨htA.1, by rw [SmoothIcc.extend_one_of_mem htA.1]; exact one_ne_zero⟩
      · have hzero : a.extend t = 0 := by
          by_contra hne
          exact htA ⟨htC.1, hne, by rw [ha'_ext t htC.1]; exact one_ne_zero⟩
        rw [ha_ext t htC.1] at hzero
        exact Set.mem_singleton_iff.mpr (by linarith)
    exact (Set.countable_singleton (1 / 2 : ℝ)).mono hsub
  have hx_mem : x ∈ zeroBoundarySubmodule 0 1 := by
    rw [mem_zeroBoundarySubmodule_iff]
    refine ⟨?_, ?_⟩
    · rw [hx_ext 0 ⟨le_rfl, zero_le_one⟩]; ring
    · rw [hx_ext 1 ⟨zero_le_one, le_rfl⟩]; ring
  refine ⟨hQ, hdiff, hx_mem, fun heq ↦ ?_⟩
  have hext :
      ((integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ∘ₗ
        mulDiffOp zero_lt_one 1) x).extend 0 =
        ((1 : ℝ) • (mulDiffOp zero_lt_one 1 ∘ₗ
          integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ^ 1) x).extend 0 := by
    rw [heq]
  have hL :
      ((integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ∘ₗ
        mulDiffOp zero_lt_one 1) x).extend 0 = 0 := by
    rw [integralKernelOp_mulDiffOp_extend_kernel]
    have hmem0 := (mem_zeroBoundarySubmodule_iff.mp hx_mem).1
    have hmem1 := (mem_zeroBoundarySubmodule_iff.mp hx_mem).2
    rw [hmem0, hmem1, mul_zero, mul_zero, sub_self, zero_sub, mulRightKernel_separable, mul_one,
      SmoothIccSq.partialDerivSnd_separable, SmoothIcc.deriv_one]
    simp
  have hR :
      ((1 : ℝ) • (mulDiffOp zero_lt_one 1 ∘ₗ
        integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ^ 1) x).extend 0 = 1 / 6 := by
    rw [one_smul, LinearMap.comp_apply, pow_one, mulDiffOp_integralKernelOp_extend,
      SmoothIcc.extend_one_of_mem ⟨le_rfl, zero_le_one⟩, one_mul,
      SmoothIccSq.partialDerivFst_separable]
    have hcongr :
        (∫ s in (0 : ℝ)..1,
          (SmoothIccSq.separable (a.deriv zero_lt_one) 1).extend 0 s * x.extend s) =
          ∫ s in (0 : ℝ)..1, (s - s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [SmoothIccSq.separable_extend, ha'_ext 0 ⟨le_rfl, zero_le_one⟩,
        SmoothIcc.extend_one_of_mem hs, mul_one, one_mul, hx_ext s hs]
      ring
    rw [hcongr, intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]
    norm_num
  rw [hL, hR] at hext
  norm_num at hext

/-- Direct refutation of the literal monomial characterization on `[0, 1]`. -/
theorem cor_separable_monomial_orig_false :
    ¬ ∀ (a b c : SmoothIcc 0 1) (n : ℕ) (δ : ℝ),
      1 ≤ n → δ ≠ 0 → (symmDiff (omegaA zero_lt_one a) (omegaC c)).Countable →
      let Q := innerProdIcc 0 1 a c
      ((∀ x ∈ zeroBoundarySubmodule 0 1,
          (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ
            mulDiffOp zero_lt_one b) x =
            δ • (mulDiffOp zero_lt_one b ∘ₗ
              integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ^ n) x) ↔
        (Q = 0 ∧ n ≠ 1 → (∃ t ∈ Set.Icc (0 : ℝ) 1, a.extend t ≠ 0) →
          ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (b * c).extend s = γ₀) ∧
        (Q ≠ 0 →
          (∃ lam : ℝ, lam ≠ 0 ∧ ∃ ξ₀ ∈ omegaA zero_lt_one a ∩ omegaC c,
            ∀ t ∈ omegaA zero_lt_one a, ∀ s ∈ omegaC c,
              b.extend t = a.extend t * lam / (δ * Q ^ (n - 1) * (a.deriv zero_lt_one).extend t) ∧
              c.extend s =
                Real.exp (∫ τ in (Set.uIcc ξ₀ s ∩ omegaA zero_lt_one a ∩ omegaC c),
                  separableLogIntegrand zero_lt_one a (δ * Q ^ (n - 1)) τ)) ∧
          ((omegaA zero_lt_one a).Nonempty → (Set.Icc (0 : ℝ) 1 \ omegaC c).Nonempty →
            Set.Icc (0 : ℝ) 1 ∩ Function.support (c.deriv zero_lt_one).extend ∩
              Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaC c) = ∅) ∧
          ((omegaC c).Nonempty → (Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a).Nonempty →
            Set.Icc (0 : ℝ) 1 ∩ Function.support (a.deriv zero_lt_one).extend ∩
                Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a) = ∅ ∨
              ((Function.support (a.deriv zero_lt_one).extend \
                  Function.support a.extend).Nonempty →
                ∃ γ₀ : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, (b * c).extend s = γ₀)) ∧
          ((Set.Icc (0 : ℝ) 1 \ omegaA zero_lt_one a).Nonempty →
            (Set.Icc (0 : ℝ) 1 \ omegaC c).Nonempty →
            (Function.support (a.deriv zero_lt_one).extend \ Function.support a.extend).Nonempty →
              Set.Icc (0 : ℝ) 1 ∩ Function.support (c.deriv zero_lt_one).extend ∩
                Function.support b.extend ∩ (Set.Icc (0 : ℝ) 1 \ omegaC c) = ∅))) := by
  intro h
  have hce := cor_separable_monomial_orig_counterexample
  dsimp only at hce
  rcases hce with ⟨hQ, hdiff, hx, hne⟩
  set a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ t - 1 / 2)
    (contDiff_id.sub contDiff_const)
  set x : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun s : ℝ ↦ s * (1 - s))
    (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hiff := h a 1 1 1 1 le_rfl one_ne_zero hdiff
  have hlhs :
      ∀ y ∈ zeroBoundarySubmodule 0 1,
        (integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ∘ₗ mulDiffOp zero_lt_one 1) y =
          (1 : ℝ) • (mulDiffOp zero_lt_one 1 ∘ₗ
            integralKernelOp zero_lt_one (SmoothIccSq.separable a 1) ^ 1) y :=
    hiff.mpr ⟨fun h0 _ ↦ absurd rfl h0.2, fun h0 ↦ absurd hQ h0⟩
  exact hne (hlhs x hx)

/-- Nontrivial witness on `[0, 1]` satisfying the separable-kernel commutation relation
`A B x = B F(A) x` on `zeroBoundarySubmodule 0 1` with `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, `F ≠ 0`,
`k₁ ≠ 0`, and `omegaA = omegaC = [0, 1]`. -/
theorem cor_separable_rep_nontrivial_witness :
    ∃ (a b c : SmoothIcc 0 1) (F : Polynomial ℝ),
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ F ≠ 0 ∧ F.coeff 0 = 0 ∧
        polyCoeffSum F (innerProdIcc 0 1 a c) ≠ 0 ∧
        omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 ∧
        omegaC c = Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ zeroBoundarySubmodule 0 1,
          (integralKernelOp zero_lt_one (SmoothIccSq.separable a c) ∘ₗ mulDiffOp zero_lt_one b) x =
            (mulDiffOp zero_lt_one b ∘ₗ
              Polynomial.aeval (integralKernelOp zero_lt_one (SmoothIccSq.separable a c)) F) x := by
  let L : ℝ := Real.log 2
  have hL : L ≠ 0 := log_two_pos.ne'
  let a : SmoothIcc 0 1 := SmoothIcc.ofContDiff (f := fun t : ℝ ↦ (t + 1) * L)
    ((contDiff_id.add contDiff_const).mul contDiff_const)
  let b : SmoothIcc 0 1 := -a
  let c : SmoothIcc 0 1 := SmoothIcc.ofContDiffOn
    (f := fun s : ℝ ↦ 1 / (L ^ 2 * (s + 1) ^ 2))
    ((contDiffOn_const (c := (1 : ℝ))).div
      (contDiffOn_const.mul ((contDiff_id.add contDiff_const).pow 2).contDiffOn)
      fun s hs ↦ mul_ne_zero (pow_ne_zero 2 hL)
        (pow_ne_zero 2 (by simp only [id_eq]; linarith [hs.1])))
  let F : Polynomial ℝ := Polynomial.X ^ 2
  have ha_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, a.extend t = (t + 1) * L := fun t ht ↦
    SmoothIcc.ofContDiff_extend_of_mem 0 1 _ ht
  have hc_ext : ∀ s ∈ Set.Icc (0 : ℝ) 1, c.extend s = 1 / (L ^ 2 * (s + 1) ^ 2) := fun s hs ↦
    SmoothIcc.ofContDiffOn_extend_of_mem _ hs
  have ha'_ext : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a.deriv zero_lt_one).extend t = L := by
    intro t ht
    have hd : HasDerivWithinAt a.extend L (Set.Icc (0 : ℝ) 1) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u + 1) * L) (1 * L) t :=
        ((hasDerivAt_id t).add_const 1).mul_const L
      rw [one_mul] at h1
      exact h1.hasDerivWithinAt.congr (fun u hu ↦ ha_ext u hu) (ha_ext t ht)
    rw [SmoothIcc.deriv_extend_eq zero_lt_one a ht,
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  have ha_ne : a ≠ 0 := by
    intro ha
    have h0 : a.extend 0 = 0 := by rw [ha, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [ha_ext 0 ⟨le_rfl, zero_le_one⟩] at h0
    linarith [h0, log_two_pos]
  have hb_ne : b ≠ 0 := neg_ne_zero.mpr ha_ne
  have hc_ne : c ≠ 0 := by
    intro hc
    have h0 : c.extend 0 = 0 := by rw [hc, SmoothIcc.extend_zero, Pi.zero_apply]
    rw [hc_ext 0 ⟨le_rfl, zero_le_one⟩] at h0
    have hpos : (0 : ℝ) < 1 / (L ^ 2 * (0 + 1) ^ 2) :=
      div_pos one_pos (mul_pos (sq_pos_of_ne_zero hL) (by norm_num))
    linarith
  have hF_ne : F ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hF₀ : F.coeff 0 = 0 := by simp [F]
  have hQ : innerProdIcc 0 1 a c = 1 := by
    rw [innerProdIcc_def]
    have hcongr :
        (∫ s in (0 : ℝ)..1, a.extend s * c.extend s) = ∫ s in (0 : ℝ)..1, L⁻¹ * (s + 1)⁻¹ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [ha_ext s hs, hc_ext s hs]
      have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
      field_simp [hL, hs1]
    have hlog_int : ∫ s in (0 : ℝ)..1, (s + 1)⁻¹ = L := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ Real.log (u + 1)) ((s + 1)⁻¹) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        simpa using ((hasDerivAt_id s).add_const 1).log (by simp only [id_eq]; linarith [hs.1])
      have hint : IntervalIntegrable (fun s : ℝ ↦ (s + 1)⁻¹) volume 0 1 := by
        refine (ContinuousOn.inv₀ (continuous_id'.add continuous_const).continuousOn
          fun s hs ↦ ?_).intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one] at hs
        simp only [Pi.add_apply]
        linarith [hs.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num [L]
    rw [hcongr, intervalIntegral.integral_const_mul, hlog_int, inv_mul_cancel₀ hL]
  have hk₁_eq : polyCoeffSum F (innerProdIcc 0 1 a c) = 1 := by
    rw [hQ]
    simp [F]
  have hA : omegaA zero_lt_one a = Set.Icc (0 : ℝ) 1 := by
    ext t
    simp only [mem_omegaA_iff, and_iff_left_iff_imp]
    intro ht
    rw [ha_ext t ht, ha'_ext t ht]
    exact ⟨mul_ne_zero (by linarith [ht.1]) hL, hL⟩
  have hC : omegaC c = Set.Icc (0 : ℝ) 1 := by
    ext s
    simp only [mem_omegaC_iff, and_iff_left_iff_imp]
    intro hs
    rw [hc_ext s hs]
    exact div_ne_zero one_ne_zero
      (mul_ne_zero (pow_ne_zero 2 hL) (pow_ne_zero 2 (by linarith [hs.1])))
  refine ⟨a, b, c, F, ha_ne, hb_ne, hc_ne, hF_ne, hF₀, ?_, hA, hC, ?_⟩
  · rw [hk₁_eq]
    exact one_ne_zero
  · rw [cor_separable_pde_iff zero_lt_one a b c F hF₀]
    intro t ht s hs
    have hbc_ext : ∀ u ∈ Set.Icc (0 : ℝ) 1, (b * c).extend u = -1 / (L * (u + 1)) := by
      intro u hu
      dsimp only [b]
      rw [SmoothIcc.extend_mul, Pi.mul_apply, SmoothIcc.extend_neg, Pi.neg_apply, ha_ext u hu,
        hc_ext u hu]
      have hu1 : u + 1 ≠ 0 := by linarith [hu.1]
      field_simp [hL, hu1]
    have hd_num : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) / (L * (u + 1)))
        ((0 * (L * (s + 1)) - (-1) * (L * 1)) / (L * (s + 1)) ^ 2) s :=
      (hasDerivAt_const s (-1 : ℝ)).div (((hasDerivAt_id s).add_const 1).const_mul L)
        (mul_ne_zero hL (by linarith [hs.1]))
    have hd_within :
        HasDerivWithinAt (b * c).extend (1 / (L * (s + 1) ^ 2)) (Set.Icc (0 : ℝ) 1) s := by
      have hd_eq : (0 * (L * (s + 1)) - (-1 : ℝ) * (L * 1)) / (L * (s + 1)) ^ 2 =
          1 / (L * (s + 1) ^ 2) := by
        field_simp [hL]
        ring
      rw [← hd_eq]
      exact hd_num.hasDerivWithinAt.congr (fun u hu ↦ hbc_ext u hu) (hbc_ext s hs)
    have hderiv : ((b * c).deriv zero_lt_one).extend s = 1 / (L * (s + 1) ^ 2) := by
      rw [SmoothIcc.deriv_extend_eq zero_lt_one (b * c) hs,
        hd_within.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    have hb_ext : b.extend t = -((t + 1) * L) := by
      dsimp only [b]
      rw [SmoothIcc.extend_neg, Pi.neg_apply, ha_ext t ht]
    rw [hderiv, ha_ext t ht, hk₁_eq, hc_ext s hs, hb_ext, ha'_ext t ht]
    field_simp [hL]

end CounterexamplesAndWitness

end Papers.arxiv_2307_08028
