module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.SeparableKernel

/-!
# Basic Pairings, Uniqueness, and Separable Integral Operators in $L^p$

This module introduces the restricted $L^p$–$L^q$ integral pairing $Q_G$, the $\sigma$-finite
two-set $L^p$–$L^q$ integral equality criterion (Lemma 1), 1-index and 3-index finite-rank
separable linear integral operators on `Lp ℝ p μ`, and their left-recursive chain coefficients
from Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».pairingQ`: the $L^p$–$L^q$ set integral pairing
  $Q_G(u, v) = \int_G u(t) v(t)\,d\mu(t)$, together with symmetry, bilinearity, and
  almost-everywhere congruence lemmas.
* `Papers.«arxiv-2305.04144».lemma_allowInfSetsEqLp`,
  `Papers.«arxiv-2305.04144».lemma_allowInfSetsEqLp_same`,
  `Papers.«arxiv-2305.04144».lemma_allowInfSetsEqLp_zero`: two-set and single-set $\sigma$-finite
  $L^p$–$L^q$ integral equality characterizations across all Hölder conjugate exponents
  $1 \le p, q \le \infty$.
* `Papers.«arxiv-2305.04144».sepIntOp`, `Papers.«arxiv-2305.04144».sepIntOp3`: 1-index and 3-index
  finite-rank separable integral operators on `Lp ℝ p μ` with sum/integral representations and
  operator-norm bounds.
* `Papers.«arxiv-2305.04144».iterGamma`, `Papers.«arxiv-2305.04144».iterGamma3`: left-recursive
  chain coefficients for iterated separable operators and explicit finite-product formulas.

## Source correspondence

* Section 2 (`\label{QGpairingDefinition}`, `\label{LemmaAllowInfSetsEqLp}`): `pairingQ`,
  `lemma_allowInfSetsEqLp`, `lemma_allowInfSetsEqLp_same`, `lemma_allowInfSetsEqLp_zero`.
* Section 3 (`\label{OpeqnsSKthmSupGenSeparedKnlsA}`, `\label{OpeqnsSKthmGenSeparedKnlsAB}`):
  `sepIntOp`, `sepIntOp3`, `iterGamma`, `iterGamma3`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2305_04144

/-! ### Section 1: The $Q_G$ pairing and $\sigma$-finite two-set $L^p$ uniqueness -/

section PairingQ

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (G : Set α)

/-- The restricted $L^p$–$L^q$ integral pairing $Q_G(u, v) = \int_G u(t) v(t)\,d\mu(t)$. -/
@[expose]
def pairingQ (u v : α → ℝ) : ℝ :=
  ∫ t in G, u t * v t ∂μ

/-- Definitional unfolding lemma for `pairingQ`. -/
theorem pairingQ_def (u v : α → ℝ) :
    pairingQ μ G u v = ∫ t in G, u t * v t ∂μ :=
  rfl

/-- Symmetry of `pairingQ`. -/
theorem pairingQ_comm (u v : α → ℝ) :
    pairingQ μ G u v = pairingQ μ G v u := by
  simp_rw [pairingQ_def, mul_comm]

/-- Left additivity of `pairingQ` for integrable products. -/
theorem pairingQ_add_left {u₁ u₂ v : α → ℝ}
    (hu₁ : IntegrableOn (fun t ↦ u₁ t * v t) G μ)
    (hu₂ : IntegrableOn (fun t ↦ u₂ t * v t) G μ) :
    pairingQ μ G (u₁ + u₂) v = pairingQ μ G u₁ v + pairingQ μ G u₂ v := by
  simp only [pairingQ_def, Pi.add_apply, add_mul]
  exact integral_add hu₁ hu₂

/-- Right additivity of `pairingQ` for integrable products. -/
theorem pairingQ_add_right {u v₁ v₂ : α → ℝ}
    (hv₁ : IntegrableOn (fun t ↦ u t * v₁ t) G μ)
    (hv₂ : IntegrableOn (fun t ↦ u t * v₂ t) G μ) :
    pairingQ μ G u (v₁ + v₂) = pairingQ μ G u v₁ + pairingQ μ G u v₂ := by
  simp only [pairingQ_def, Pi.add_apply, mul_add]
  exact integral_add hv₁ hv₂

/-- Left scalar homogeneity of `pairingQ`. -/
theorem pairingQ_smul_left (c : ℝ) (u v : α → ℝ) :
    pairingQ μ G (c • u) v = c * pairingQ μ G u v := by
  simp only [pairingQ_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c (fun t ↦ u t * v t)

/-- Right scalar homogeneity of `pairingQ`. -/
theorem pairingQ_smul_right (c : ℝ) (u v : α → ℝ) :
    pairingQ μ G u (c • v) = c * pairingQ μ G u v := by
  rw [pairingQ_comm, pairingQ_smul_left, pairingQ_comm]

/-- Left negation of `pairingQ`. -/
theorem pairingQ_neg_left (u v : α → ℝ) :
    pairingQ μ G (-u) v = -pairingQ μ G u v := by
  simp only [pairingQ_def, Pi.neg_apply, neg_mul]
  exact integral_neg (fun t ↦ u t * v t)

/-- Right negation of `pairingQ`. -/
theorem pairingQ_neg_right (u v : α → ℝ) :
    pairingQ μ G u (-v) = -pairingQ μ G u v := by
  rw [pairingQ_comm, pairingQ_neg_left, pairingQ_comm]

/-- Left subtraction of `pairingQ` for integrable products. -/
theorem pairingQ_sub_left {u₁ u₂ v : α → ℝ}
    (hu₁ : IntegrableOn (fun t ↦ u₁ t * v t) G μ)
    (hu₂ : IntegrableOn (fun t ↦ u₂ t * v t) G μ) :
    pairingQ μ G (u₁ - u₂) v = pairingQ μ G u₁ v - pairingQ μ G u₂ v := by
  simp only [pairingQ_def, Pi.sub_apply, sub_mul]
  exact integral_sub hu₁ hu₂

/-- Right subtraction of `pairingQ` for integrable products. -/
theorem pairingQ_sub_right {u v₁ v₂ : α → ℝ}
    (hv₁ : IntegrableOn (fun t ↦ u t * v₁ t) G μ)
    (hv₂ : IntegrableOn (fun t ↦ u t * v₂ t) G μ) :
    pairingQ μ G u (v₁ - v₂) = pairingQ μ G u v₁ - pairingQ μ G u v₂ := by
  simp only [pairingQ_def, Pi.sub_apply, mul_sub]
  exact integral_sub hv₁ hv₂

@[simp]
theorem pairingQ_zero_left (v : α → ℝ) : pairingQ μ G 0 v = 0 := by
  simp [pairingQ_def]

@[simp]
theorem pairingQ_zero_right (u : α → ℝ) : pairingQ μ G u 0 = 0 := by
  simp [pairingQ_def]

/-- Almost-everywhere congruence in the left argument of `pairingQ`. -/
theorem pairingQ_congr_ae_left {u₁ u₂ : α → ℝ} (h : u₁ =ᵐ[μ.restrict G] u₂) (v : α → ℝ) :
    pairingQ μ G u₁ v = pairingQ μ G u₂ v := by
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- Almost-everywhere congruence in the right argument of `pairingQ`. -/
theorem pairingQ_congr_ae_right (u : α → ℝ) {v₁ v₂ : α → ℝ} (h : v₁ =ᵐ[μ.restrict G] v₂) :
    pairingQ μ G u v₁ = pairingQ μ G u v₂ := by
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- Hölder integrability on `G` for `u ∈ L^q(μ|_G)` and `x : Lp ℝ p μ`. -/
theorem pairingQ_integrableOn_lp {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {u : α → ℝ} (hu : MemLp u q (μ.restrict G)) (x : Lp ℝ p μ) :
    IntegrableOn (fun t ↦ u t * x t) G μ :=
  integrableOn_mul_of_memLp hu x

/-- Expanding `pairingQ` over a finite linear combination in the left argument against `Lp`. -/
theorem pairingQ_finset_sum_mul_left {ι : Type*} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (s : Finset ι) (c : ι → ℝ) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    pairingQ μ G (fun t ↦ ∑ i ∈ s, c i * f i t) u =
      ∑ i ∈ s, c i * pairingQ μ G (f i) u := by
  simp only [pairingQ_def, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc]
    exact integral_const_mul (c i) (fun t ↦ f i t * u t)
  · intro i hi
    simpa only [mul_assoc] using (integrableOn_mul_of_memLp (hf i hi) u).const_mul (c i)

/-- Expanding `pairingQ` over a `Fintype` linear combination in the left argument against `Lp`. -/
theorem pairingQ_sum_mul_left {ι : Type*} [Fintype ι] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (c : ι → ℝ) {f : ι → α → ℝ} (hf : ∀ i, MemLp (f i) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    pairingQ μ G (fun t ↦ ∑ i : ι, c i * f i t) u =
      ∑ i : ι, c i * pairingQ μ G (f i) u :=
  pairingQ_finset_sum_mul_left μ G Finset.univ c (fun i _ ↦ hf i) u

end PairingQ

section TwoSetUniqueness

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Two-set $\sigma$-finite $L^p$–$L^q$ integral equality characterization across all Hölder
conjugate exponents $1 \le p, q \le \infty$: `Q_{G₁}(f, x) = Q_{G₂}(g, x)` for all `x : Lp ℝ p μ`
if and only if `f =ᵐ g` on `G₁ ∩ G₂`, `f =ᵐ 0` on `G₁ \ (G₁ ∩ G₂)`, and `g =ᵐ 0` on
`G₂ \ (G₁ ∩ G₂)`. -/
theorem lemma_allowInfSetsEqLp [SigmaFinite μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {G₁ G₂ : Set α} (hG₁ : MeasurableSet G₁)
    (hG₂ : MeasurableSet G₂) {f g : α → ℝ} (hf : MemLp f q (μ.restrict G₁))
    (hg : MemLp g q (μ.restrict G₂)) :
    (∀ x : Lp ℝ p μ, pairingQ μ G₁ f x = pairingQ μ G₂ g x) ↔
      (f =ᵐ[μ.restrict (G₁ ∩ G₂)] g) ∧
      (f =ᵐ[μ.restrict (G₁ \ (G₁ ∩ G₂))] 0) ∧
      (g =ᵐ[μ.restrict (G₂ \ (G₁ ∩ G₂))] 0) :=
  forall_lp_setIntegral_eq_iff_of_sigmaFinite hG₁ hG₂ hf hg

/-- Single-set specialization of `lemma_allowInfSetsEqLp`: on a $\sigma$-finite measure space,
`Q_G(f, x) = Q_G(g, x)` for all `x : Lp ℝ p μ` if and only if `f =ᵐ[μ.restrict G] g`. -/
theorem lemma_allowInfSetsEqLp_same [SigmaFinite μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {G : Set α} (hG : MeasurableSet G)
    {f g : α → ℝ} (hf : MemLp f q (μ.restrict G)) (hg : MemLp g q (μ.restrict G)) :
    (∀ x : Lp ℝ p μ, pairingQ μ G f x = pairingQ μ G g x) ↔
      f =ᵐ[μ.restrict G] g := by
  have h := lemma_allowInfSetsEqLp (p := p) hG hG hf hg
  have hempty : ∀ u v : α → ℝ, u =ᵐ[(0 : Measure α)] v := fun _ _ ↦ by
    simp [Filter.EventuallyEq]
  simpa only [Set.inter_self, Set.sdiff_self, Measure.restrict_empty, hempty, and_true] using h

/-- Zero specialization of `lemma_allowInfSetsEqLp`: on a $\sigma$-finite measure space,
`Q_G(f, x) = 0` for all `x : Lp ℝ p μ` if and only if `f =ᵐ[μ.restrict G] 0`. -/
theorem lemma_allowInfSetsEqLp_zero [SigmaFinite μ] {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {G : Set α} (hG : MeasurableSet G)
    {f : α → ℝ} (hf : MemLp f q (μ.restrict G)) :
    (∀ x : Lp ℝ p μ, pairingQ μ G f x = 0) ↔
      f =ᵐ[μ.restrict G] 0 :=
  forall_lp_setIntegral_eq_zero_iff_of_sigmaFinite hG hf

end TwoSetUniqueness

/-! ### Section 2: 1-index and 3-index separable integral operators -/

section SeparableOperators

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]

/-- 1-index finite-rank separable linear integral operator on `Lp ℝ p μ` with kernel
`∑ i, a i t * c i s` integrated over `G`. -/
@[expose]
def sepIntOp {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  restrictedSeparableKernelCLM (G := G) Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hc i)

/-- Definitional unfolding lemma for `sepIntOp`. -/
theorem sepIntOp_def {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    sepIntOp G ha hc =
      restrictedSeparableKernelCLM (G := G) Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hc i) :=
  rfl

/-- `sepIntOp` acts almost everywhere as the finite sum `t ↦ ∑ i, a i t * pairingQ μ G (c i) u`. -/
theorem coeFn_sepIntOp_sum {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    (sepIntOp G ha hc u : α → ℝ) =ᵐ[μ]
      fun t ↦ ∑ i : ι, a i t * pairingQ μ G (c i) u :=
  coeFn_restrictedSeparableKernelCLM_sum Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hc i) u

/-- `sepIntOp` acts almost everywhere as the set integral
`t ↦ ∫ s in G, (∑ i, a i t * c i s) * u s ∂μ`. -/
theorem coeFn_sepIntOp {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    (sepIntOp G ha hc u : α → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G, (∑ i : ι, a i t * c i s) * u s ∂μ :=
  coeFn_restrictedSeparableKernelCLM Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hc i) u

/-- Operator-norm bound for `sepIntOp`. -/
theorem norm_sepIntOp_le {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G)) :
    ‖sepIntOp G ha hc‖ ≤
      ∑ i : ι, (eLpNorm (a i) p μ * eLpNorm (c i) q (μ.restrict G)).toReal :=
  norm_restrictedSeparableKernelCLM_le Finset.univ (fun i _ ↦ ha i) (fun i _ ↦ hc i)

/-- 3-index finite-rank separable linear integral operator on `Lp ℝ p μ` with kernel
`∑ k, ∑ i, ∑ l, γ k i l * a k l t * c i l s` integrated over `G`. -/
@[expose]
def sepIntOp3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G)) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  sepIntOp G
    (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
    (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2)

/-- Definitional unfolding lemma for `sepIntOp3`. -/
theorem sepIntOp3_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G)) :
    sepIntOp3 G γ ha hc =
      sepIntOp G
        (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
        (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2) :=
  rfl

/-- `sepIntOp3` acts almost everywhere as the triple sum
`t ↦ ∑ k, ∑ i, ∑ l, γ k i l * a k l t * pairingQ μ G (c i l) u`. -/
theorem coeFn_sepIntOp3_sum {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    (sepIntOp3 G γ ha hc u : α → ℝ) =ᵐ[μ]
      fun t ↦ ∑ k : ι₁, ∑ i : ι₂, ∑ l : ι₃, γ k i l * a k l t * pairingQ μ G (c i l) u := by
  rw [sepIntOp3_def]
  filter_upwards [coeFn_sepIntOp_sum G
    (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
    (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2) u] with t ht
  rw [ht]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- `sepIntOp3` acts almost everywhere as the set integral
`t ↦ ∫ s in G, (∑ k, ∑ i, ∑ l, γ k i l * a k l t * c i l s) * u s ∂μ`. -/
theorem coeFn_sepIntOp3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G))
    (u : Lp ℝ p μ) :
    (sepIntOp3 G γ ha hc u : α → ℝ) =ᵐ[μ]
      fun t ↦ ∫ s in G,
        (∑ k : ι₁, ∑ i : ι₂, ∑ l : ι₃, γ k i l * a k l t * c i l s) * u s ∂μ := by
  rw [sepIntOp3_def]
  filter_upwards [coeFn_sepIntOp G
    (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
    (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2) u] with t ht
  rw [ht]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- Operator-norm bound for `sepIntOp3`. -/
theorem norm_sepIntOp3_le {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G)) :
    ‖sepIntOp3 G γ ha hc‖ ≤
      ∑ k : ι₁, ∑ i : ι₂, ∑ l : ι₃,
        |γ k i l| * (eLpNorm (a k l) p μ * eLpNorm (c i l) q (μ.restrict G)).toReal := by
  refine (norm_sepIntOp_le G
    (fun idx : ι₁ × ι₂ × ι₃ ↦ (ha idx.1 idx.2.2).const_smul (γ idx.1 idx.2.1 idx.2.2))
    (fun idx : ι₁ × ι₂ × ι₃ ↦ hc idx.2.1 idx.2.2)).trans_eq ?_
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  change (eLpNorm (γ k i l • a k l) p μ * eLpNorm (c i l) q (μ.restrict G)).toReal = _
  rw [eLpNorm_const_smul, mul_assoc, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end SeparableOperators

/-! ### Section 3: Chain coefficients for 1-index and 3-index separable operators -/

section ChainCoefficients

variable {α : Type*} [MeasurableSpace α]

/-- Left-recursive chain coefficient $\gamma_{i_0, \dots, i_m}$ for 1-index separable kernels:
`iterGamma μ G a c 0 idx = 1` and
`iterGamma μ G a c (m + 1) idx = iterGamma μ G a c m (init idx) * Q_G(a (idx (m+1)), c (idx m))`. -/
@[expose]
def iterGamma {ι : Type*} (μ : Measure α) (G : Set α) (a c : ι → α → ℝ) :
    (m : ℕ) → (Fin (m + 1) → ι) → ℝ
  | 0, _ => 1
  | m + 1, idx =>
      iterGamma μ G a c m (fun v ↦ idx v.castSucc) *
        pairingQ μ G (a (idx (Fin.last (m + 1)))) (c (idx (Fin.last m).castSucc))

@[simp, grind =]
theorem iterGamma_zero {ι : Type*} (μ : Measure α) (G : Set α) (a c : ι → α → ℝ)
    (idx : Fin 1 → ι) :
    iterGamma μ G a c 0 idx = 1 :=
  rfl

@[simp, grind =]
theorem iterGamma_succ {ι : Type*} (μ : Measure α) (G : Set α) (a c : ι → α → ℝ)
    (m : ℕ) (idx : Fin (m + 2) → ι) :
    iterGamma μ G a c (m + 1) idx =
      iterGamma μ G a c m (fun v ↦ idx v.castSucc) *
        pairingQ μ G (a (idx (Fin.last (m + 1)))) (c (idx (Fin.last m).castSucc)) :=
  rfl

/-- Product representation for `iterGamma`. -/
theorem iterGamma_eq_prod {ι : Type*} (μ : Measure α) (G : Set α) (a c : ι → α → ℝ)
    (m : ℕ) (idx : Fin (m + 1) → ι) :
    iterGamma μ G a c m idx =
      ∏ v : Fin m, pairingQ μ G (a (idx v.succ)) (c (idx v.castSucc)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterGamma_succ, Fin.prod_univ_castSucc, ih]
    rfl

/-- Left-recursive chain coefficient $\tilde{\gamma}_{m+1}$ for 3-index separable kernels. -/
@[expose]
def iterGamma3 {ι₁ ι₂ ι₃ : Type*} (μ : Measure α) (G : Set α)
    (a : ι₁ → ι₃ → α → ℝ) (c : ι₂ → ι₃ → α → ℝ) :
    (m : ℕ) → (Fin (m + 1) → ι₁ × ι₂ × ι₃) → ℝ
  | 0, _ => 1
  | m + 1, idx =>
      iterGamma3 μ G a c m (fun v ↦ idx v.castSucc) *
        pairingQ μ G (a (idx (Fin.last (m + 1))).1 (idx (Fin.last (m + 1))).2.2)
          (c (idx (Fin.last m).castSucc).2.1 (idx (Fin.last m).castSucc).2.2)

@[simp, grind =]
theorem iterGamma3_zero {ι₁ ι₂ ι₃ : Type*} (μ : Measure α) (G : Set α)
    (a : ι₁ → ι₃ → α → ℝ) (c : ι₂ → ι₃ → α → ℝ)
    (idx : Fin 1 → ι₁ × ι₂ × ι₃) :
    iterGamma3 μ G a c 0 idx = 1 :=
  rfl

@[simp, grind =]
theorem iterGamma3_succ {ι₁ ι₂ ι₃ : Type*} (μ : Measure α) (G : Set α)
    (a : ι₁ → ι₃ → α → ℝ) (c : ι₂ → ι₃ → α → ℝ) (m : ℕ)
    (idx : Fin (m + 2) → ι₁ × ι₂ × ι₃) :
    iterGamma3 μ G a c (m + 1) idx =
      iterGamma3 μ G a c m (fun v ↦ idx v.castSucc) *
        pairingQ μ G (a (idx (Fin.last (m + 1))).1 (idx (Fin.last (m + 1))).2.2)
          (c (idx (Fin.last m).castSucc).2.1 (idx (Fin.last m).castSucc).2.2) :=
  rfl

/-- Product representation for `iterGamma3`. -/
theorem iterGamma3_eq_prod {ι₁ ι₂ ι₃ : Type*} (μ : Measure α) (G : Set α)
    (a : ι₁ → ι₃ → α → ℝ) (c : ι₂ → ι₃ → α → ℝ) (m : ℕ)
    (idx : Fin (m + 1) → ι₁ × ι₂ × ι₃) :
    iterGamma3 μ G a c m idx =
      ∏ v : Fin m,
        pairingQ μ G (a (idx v.succ).1 (idx v.succ).2.2)
          (c (idx v.castSucc).2.1 (idx v.castSucc).2.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterGamma3_succ, Fin.prod_univ_castSucc, ih]
    rfl

end ChainCoefficients

end Papers.arxiv_2305_04144
