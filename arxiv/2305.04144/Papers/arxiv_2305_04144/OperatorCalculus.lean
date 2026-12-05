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

public import Papers.arxiv_2305_04144.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Composition, Iterated Powers, and Polynomial Calculus for Separable Integral Operators

This module establishes Fubini composition formulas, recursive power identities, polynomial
functional calculus (`Polynomial.aeval`), and almost-everywhere kernel equality criteria for
1-index and 3-index finite-rank separable integral operators on `Lp ℝ p μ` from Djinja,
Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04144».coeFn_sepIntOp_comp_sum`,
  `Papers.«arxiv-2305.04144».coeFn_sepIntOp_comp`,
  `Papers.«arxiv-2305.04144».coeFn_sepIntOp3_comp`: Fubini composition formulas for 1-index and
  3-index separable integral operators.
* `Papers.«arxiv-2305.04144».coeFn_sepIntOp_pow_succ`,
  `Papers.«arxiv-2305.04144».coeFn_sepIntOp3_pow_succ`: iterated operator power formulas in terms
  of `iterGamma` and `iterGamma3`.
* `Papers.«arxiv-2305.04144».coeFn_aeval_sepIntOp`,
  `Papers.«arxiv-2305.04144».coeFn_comp_sepIntOp_pow_succ`,
  `Papers.«arxiv-2305.04144».coeFn_comp_aeval_sepIntOp`,
  `Papers.«arxiv-2305.04144».coeFn_aeval_sepIntOp3`,
  `Papers.«arxiv-2305.04144».coeFn_comp_aeval_sepIntOp3`: polynomial functional calculus and
  composed polynomial representations $B F(A)$.
* `Papers.«arxiv-2305.04144».sepIntOp_eq_of_ae_kernel_eq`,
  `Papers.«arxiv-2305.04144».sepIntOp_eq_zero_of_ae_kernel_eq_zero`: bounded operator equality and
  vanishing criteria from almost-everywhere kernel agreement.

## Source correspondence

* Section 3 (proofs of Theorems 1 and 2, `\label{thmBothIntOPSupGenSeptedKernels}`,
  `\label{thmBothIntOPGenSeptedKernels}`): `coeFn_sepIntOp_comp`, `coeFn_sepIntOp3_comp`,
  `coeFn_sepIntOp_pow_succ`, `coeFn_sepIntOp3_pow_succ`, `coeFn_aeval_sepIntOp`,
  `coeFn_comp_aeval_sepIntOp`, `coeFn_aeval_sepIntOp3`, `coeFn_comp_aeval_sepIntOp3`,
  `sepIntOp_eq_of_ae_kernel_eq`, `sepIntOp_eq_zero_of_ae_kernel_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section CompositionPowersAndAeval

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]

private theorem sum_mul_pairingQ_eq {ι : Type*} (μ : Measure α) (G : Set α) (s : Finset ι)
    (c : ι → ℝ) (g : ι → α → ℝ) (u : α → ℝ)
    (hg : ∀ k ∈ s, IntegrableOn (fun x ↦ g k x * u x) G μ) :
    ∑ k ∈ s, c k * pairingQ μ G (g k) u =
      pairingQ μ G (fun x ↦ ∑ k ∈ s, c k * g k x) u := by
  simp only [pairingQ_def, Finset.sum_mul]
  rw [integral_finsetSum s fun k hk ↦ by
    simpa only [mul_assoc] using (hg k hk).const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_assoc, integral_const_mul]

private theorem iterGamma_prod3_coeff {ι₁ ι₂ ι₃ : Type*} (μ : Measure α) (G : Set α)
    (γ : ι₁ → ι₂ → ι₃ → ℝ) (a : ι₁ → ι₃ → α → ℝ) (c : ι₂ → ι₃ → α → ℝ)
    (m : ℕ) (idx : Fin (m + 1) → ι₁ × ι₂ × ι₃) :
    iterGamma μ G (fun p t ↦ γ p.1 p.2.1 p.2.2 * a p.1 p.2.2 t)
        (fun p s ↦ c p.2.1 p.2.2 s) m idx *
        γ (idx 0).1 (idx 0).2.1 (idx 0).2.2 =
      (∏ v : Fin (m + 1), γ (idx v).1 (idx v).2.1 (idx v).2.2) *
        iterGamma3 μ G a c m idx := by
  have h1 : iterGamma μ G (fun p t ↦ γ p.1 p.2.1 p.2.2 * a p.1 p.2.2 t)
      (fun p s ↦ c p.2.1 p.2.2 s) m idx =
      (∏ v : Fin m, γ (idx v.succ).1 (idx v.succ).2.1 (idx v.succ).2.2) *
        iterGamma3 μ G a c m idx := by
    rw [iterGamma_eq_prod, iterGamma3_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ ↦ pairingQ_smul_left μ G _ _ _
  rw [h1, mul_comm _ (γ (idx 0).1 (idx 0).2.1 (idx 0).2.2), ← mul_assoc, ← Fin.prod_univ_succ
    (fun v : Fin (m + 1) ↦ γ (idx v).1 (idx v).2.1 (idx v).2.2)]

private def finOneEquiv (ι : Type*) : ι ≃ (Fin 1 → ι) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun v ↦ by rw [Fin.eq_zero v]

private def finSnocEquiv (ι : Type*) (m : ℕ) : ((Fin (m + 1) → ι) × ι) ≃ (Fin (m + 2) → ι) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (fun v ↦ f v.castSucc, f (Fin.last (m + 1)))
  left_inv p := by ext v <;> simp
  right_inv f := by
    ext v
    refine Fin.lastCases ?_ (fun k ↦ ?_) v <;> simp

/-- Sum-expansion composition formula for two 1-index separable integral operators. -/
theorem coeFn_sepIntOp_comp_sum {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set α} {aA cA : ιA → α → ℝ}
    (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {aB cB : ιB → α → ℝ}
    (haB : ∀ j, MemLp (aB j) p μ) (hcB : ∀ j, MemLp (cB j) q (μ.restrict G_B))
    (u : Lp ℝ p μ) :
    ((sepIntOp G_A haA hcA ∘L sepIntOp G_B haB hcB) u : α → ℝ) =ᵐ[μ]
      fun t ↦ ∑ i : ιA, ∑ j : ιB,
        aA i t * pairingQ μ G_A (cA i) (aB j) * pairingQ μ G_B (cB j) u := by
  rw [sepIntOp_def, sepIntOp_def]
  filter_upwards [coeFn_restrictedSeparableKernelCLM_comp_sum Finset.univ
    (fun i _ ↦ haA i) (fun i _ ↦ hcA i) Finset.univ
    (fun j _ ↦ haB j) (fun j _ ↦ hcB j) u] with t ht
  rw [ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [pairingQ_def, mul_assoc]

/-- Fubini composition formula for two 1-index separable integral operators in `pairingQ` form. -/
theorem coeFn_sepIntOp_comp {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set α} {aA cA : ιA → α → ℝ}
    (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {aB cB : ιB → α → ℝ}
    (haB : ∀ j, MemLp (aB j) p μ) (hcB : ∀ j, MemLp (cB j) q (μ.restrict G_B))
    (u : Lp ℝ p μ) :
    ((sepIntOp G_A haA hcA ∘L sepIntOp G_B haB hcB) u : α → ℝ) =ᵐ[μ]
      fun t ↦ pairingQ μ G_B
        (fun s ↦ ∑ i : ιA, ∑ j : ιB, aA i t * pairingQ μ G_A (cA i) (aB j) * cB j s) u := by
  filter_upwards [coeFn_sepIntOp_comp_sum haA hcA haB hcB u] with t ht
  rw [ht]
  have hswap : (fun s ↦ ∑ i : ιA, ∑ j : ιB, aA i t * pairingQ μ G_A (cA i) (aB j) * cB j s) =
      fun s ↦ ∑ j : ιB, (∑ i : ιA, aA i t * pairingQ μ G_A (cA i) (aB j)) * cB j s := by
    ext s; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
  rw [hswap, pairingQ_sum_mul_left μ G_B _ hcB u, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]

/-- Fubini composition formula for two 3-index separable integral operators in `pairingQ` form. -/
theorem coeFn_sepIntOp3_comp {ιA₁ ιA₂ ιA₃ ιB₁ ιB₂ ιB₃ : Type*}
    [Fintype ιA₁] [Fintype ιA₂] [Fintype ιA₃] [Fintype ιB₁] [Fintype ιB₂] [Fintype ιB₃]
    {G_A G_B : Set α} (γA : ιA₁ → ιA₂ → ιA₃ → ℝ)
    {aA : ιA₁ → ιA₃ → α → ℝ} {cA : ιA₂ → ιA₃ → α → ℝ}
    (haA : ∀ k l, MemLp (aA k l) p μ) (hcA : ∀ i l, MemLp (cA i l) q (μ.restrict G_A))
    (γB : ιB₁ → ιB₂ → ιB₃ → ℝ)
    {aB : ιB₁ → ιB₃ → α → ℝ} {cB : ιB₂ → ιB₃ → α → ℝ}
    (haB : ∀ u₀ r₀, MemLp (aB u₀ r₀) p μ) (hcB : ∀ w₀ r₀, MemLp (cB w₀ r₀) q (μ.restrict G_B))
    (u : Lp ℝ p μ) :
    ((sepIntOp3 G_A γA haA hcA ∘L sepIntOp3 G_B γB haB hcB) u : α → ℝ) =ᵐ[μ]
      fun t ↦ pairingQ μ G_B
        (fun s ↦ ∑ k : ιA₁, ∑ i : ιA₂, ∑ l : ιA₃,
          ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
            γA k i l * γB u₀ w₀ r₀ * aA k l t *
              pairingQ μ G_A (cA i l) (aB u₀ r₀) * cB w₀ r₀ s) u := by
  rw [sepIntOp3_def, sepIntOp3_def]
  filter_upwards [coeFn_sepIntOp_comp
    (fun idx : ιA₁ × ιA₂ × ιA₃ ↦ (haA idx.1 idx.2.2).const_smul (γA idx.1 idx.2.1 idx.2.2))
    (fun idx : ιA₁ × ιA₂ × ιA₃ ↦ hcA idx.2.1 idx.2.2)
    (fun idx : ιB₁ × ιB₂ × ιB₃ ↦ (haB idx.1 idx.2.2).const_smul (γB idx.1 idx.2.1 idx.2.2))
    (fun idx : ιB₁ × ιB₂ × ιB₃ ↦ hcB idx.2.1 idx.2.2) u] with t ht
  rw [ht]
  congr 1
  ext s
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun u₀ _ ↦
      Finset.sum_congr rfl fun w₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
  change (γA k i l * aA k l t) *
      pairingQ μ G_A (cA i l) (γB u₀ w₀ r₀ • aB u₀ r₀) * cB w₀ r₀ s = _
  rw [pairingQ_smul_right]
  ring

/-- Iterated power representation for `sepIntOp` in terms of `iterGamma`. -/
theorem coeFn_sepIntOp_pow_succ {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (m : ℕ) (u : Lp ℝ p μ) :
    (((sepIntOp G ha hc ^ (m + 1)) u : Lp ℝ p μ) : α → ℝ) =ᵐ[μ]
      fun t ↦ ∑ idx : Fin (m + 1) → ι,
        iterGamma μ G a c m idx * a (idx 0) t * pairingQ μ G (c (idx (Fin.last m))) u := by
  set A := sepIntOp G ha hc
  induction m generalizing u with
  | zero =>
    filter_upwards [coeFn_sepIntOp_sum G ha hc u] with t ht
    rw [pow_one, ht]
    refine Fintype.sum_equiv (finOneEquiv ι)
      (fun i ↦ a i t * pairingQ μ G (c i) u)
      (fun idx : Fin 1 → ι ↦
        iterGamma μ G a c 0 idx * a (idx 0) t * pairingQ μ G (c (idx (Fin.last 0))) u)
      fun i ↦ ?_
    simp [finOneEquiv]
  | succ m ih =>
    have hpow : (A ^ (m + 2)) u = (A ^ (m + 1)) (A u) := by rw [pow_succ]; rfl
    rw [hpow]
    filter_upwards [ih (A u)] with t ht
    rw [ht]
    have hAu : ∀ idx : Fin (m + 1) → ι,
        pairingQ μ G (c (idx (Fin.last m))) (A u) =
          ∑ j : ι, pairingQ μ G (a j) (c (idx (Fin.last m))) * pairingQ μ G (c j) u := by
      intro idx
      rw [pairingQ_def]
      have hcongr : ∫ τ in G, c (idx (Fin.last m)) τ * (A u) τ ∂μ =
          ∫ τ in G, ∑ j : ι, (pairingQ μ G (c j) u) * (c (idx (Fin.last m)) τ * a j τ) ∂μ := by
        refine integral_congr_ae ((ae_restrict_of_ae (coeFn_sepIntOp_sum G ha hc u)).mono
          fun τ hτ ↦ ?_)
        dsimp only
        rw [hτ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcongr, integral_finsetSum _ fun j _ ↦
        ((integrableOn_mul_of_memLp' ((ha j).restrict G)
          (hc (idx (Fin.last m)))).congr_fun_ae (.of_forall fun τ ↦ mul_comm _ _)).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, ← pairingQ_def,
          pairingQ_comm μ G (c (idx (Fin.last m))) (a j), mul_comm]
    simp_rw [hAu, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finSnocEquiv ι m) _ _ fun ⟨idx, j⟩ ↦ ?_
    simp only [finSnocEquiv, Equiv.coe_fn_mk, iterGamma_succ, Fin.snoc_castSucc, Fin.snoc_last]
    have h0 : Fin.snoc (α := fun _ ↦ ι) idx j (0 : Fin (m + 2)) = idx 0 := by simp
    rw [h0]
    ring

/-- Iterated power representation for `sepIntOp3` in terms of `iterGamma3`. -/
theorem coeFn_sepIntOp3_pow_succ {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G))
    (m : ℕ) (u : Lp ℝ p μ) :
    (((sepIntOp3 G γ ha hc ^ (m + 1)) u : Lp ℝ p μ) : α → ℝ) =ᵐ[μ]
      fun t ↦ ∑ idx : Fin (m + 1) → ι₁ × ι₂ × ι₃,
        (∏ v : Fin (m + 1), γ (idx v).1 (idx v).2.1 (idx v).2.2) *
          iterGamma3 μ G a c m idx * a (idx 0).1 (idx 0).2.2 t *
          pairingQ μ G (c (idx (Fin.last m)).2.1 (idx (Fin.last m)).2.2) u := by
  rw [sepIntOp3_def]
  filter_upwards [coeFn_sepIntOp_pow_succ G
    (fun p : ι₁ × ι₂ × ι₃ ↦ (ha p.1 p.2.2).const_smul (γ p.1 p.2.1 p.2.2))
    (fun p : ι₁ × ι₂ × ι₃ ↦ hc p.2.1 p.2.2) m u] with t ht
  rw [ht]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  change iterGamma μ G (fun p t ↦ γ p.1 p.2.1 p.2.2 * a p.1 p.2.2 t)
      (fun p s ↦ c p.2.1 p.2.2 s) m idx *
      (γ (idx 0).1 (idx 0).2.1 (idx 0).2.2 * a (idx 0).1 (idx 0).2.2 t) *
      pairingQ μ G (c (idx (Fin.last m)).2.1 (idx (Fin.last m)).2.2) u = _
  rw [← mul_assoc (iterGamma _ _ _ _ _ _), iterGamma_prod3_coeff]

private theorem pairingQ_sepIntOp_pow_succ {ι : Type*} [Fintype ι]
    {G_A G_B : Set α} {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {f : α → ℝ} (hf : MemLp f q (μ.restrict G_B)) (m : ℕ) (u : Lp ℝ p μ) :
    pairingQ μ G_B f ((sepIntOp G_A ha hc ^ (m + 1)) u) =
      ∑ idx : Fin (m + 1) → ι,
        pairingQ μ G_B f (a (idx 0)) * iterGamma μ G_A a c m idx *
          pairingQ μ G_A (c (idx (Fin.last m))) u := by
  rw [pairingQ_def]
  have hcongr : ∫ τ in G_B, f τ * ((sepIntOp G_A ha hc ^ (m + 1)) u) τ ∂μ =
      ∫ τ in G_B, ∑ idx : Fin (m + 1) → ι,
        (iterGamma μ G_A a c m idx * pairingQ μ G_A (c (idx (Fin.last m))) u) *
          (f τ * a (idx 0) τ) ∂μ := by
    refine integral_congr_ae ((ae_restrict_of_ae (coeFn_sepIntOp_pow_succ G_A ha hc m u)).mono
      fun τ hτ ↦ ?_)
    dsimp only
    rw [hτ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hcongr, integral_finsetSum _ fun idx _ ↦
    ((integrableOn_mul_of_memLp' ((ha (idx 0)).restrict G_B) hf).congr_fun_ae
      (.of_forall fun τ ↦ mul_comm _ _)).const_mul _]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    rw [integral_const_mul, ← pairingQ_def]
    ring

private theorem aeval_eq_coeff_zero_add_sum {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x : A) (F : R[X]) :
    Polynomial.aeval x F =
      F.coeff 0 • (1 : A) + ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) • x ^ (k + 1) := by
  conv_lhs => rw [F.as_sum_range, Finset.sum_range_succ']
  rw [add_comm, map_add, map_sum, Polynomial.aeval_monomial, pow_zero, mul_one,
    Algebra.algebraMap_eq_smul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Polynomial functional calculus `Polynomial.aeval (sepIntOp G ha hc) F u` in terms of
`iterGamma`. -/
theorem coeFn_aeval_sepIntOp {ι : Type*} [Fintype ι] (G : Set α) {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (F : ℝ[X]) (u : Lp ℝ p μ) :
    ((Polynomial.aeval (sepIntOp G ha hc) F u : Lp ℝ p μ) : α → ℝ) =ᵐ[μ]
      fun t ↦ F.coeff 0 * u t +
        ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) *
          ∑ idx : Fin (k + 1) → ι,
            iterGamma μ G a c k idx * a (idx 0) t *
              pairingQ μ G (c (idx (Fin.last k))) u := by
  set A := sepIntOp G ha hc
  have haeval : Polynomial.aeval A F u =
      F.coeff 0 • u + ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) • ((A ^ (k + 1)) u) := by
    rw [aeval_eq_coeff_zero_add_sum, add_apply, smul_apply, one_apply_eq_self, sum_apply]
    simp_rw [smul_apply]
  have hall : ∀ᵐ t ∂μ, ∀ k ∈ Finset.range F.natDegree,
      (F.coeff (k + 1) • ((A ^ (k + 1)) u) : Lp ℝ p μ) t =
        F.coeff (k + 1) *
          ∑ idx : Fin (k + 1) → ι,
            iterGamma μ G a c k idx * a (idx 0) t * pairingQ μ G (c (idx (Fin.last k))) u := by
    refine (Finset.eventually_all (I := Finset.range F.natDegree)).mpr fun k _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (F.coeff (k + 1)) ((A ^ (k + 1)) u),
      coeFn_sepIntOp_pow_succ G ha hc k u] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  rw [haeval]
  filter_upwards [Lp.coeFn_add (F.coeff 0 • u)
      (∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) • ((A ^ (k + 1)) u)),
    Lp.coeFn_smul (F.coeff 0) u,
    Lp.coeFn_fun_finsetSum (Finset.range F.natDegree)
      (fun k ↦ F.coeff (k + 1) • ((A ^ (k + 1)) u)),
    hall] with t hadd hsmul hsum hk
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_congr rfl hk]

omit [Fact (1 ≤ p)] in
private theorem integrableOn_sum2_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Set α) (w : ι₁ → ι₂ → ℝ) (f : ι₁ → ι₂ → α → ℝ)
    (hf : ∀ j idx, MemLp (f j idx) q (μ.restrict G)) (u : Lp ℝ p μ) :
    IntegrableOn (fun s ↦ (∑ j : ι₁, ∑ idx : ι₂, w j idx * f j idx s) * u s) G μ := by
  have hsw : (fun s ↦ (∑ j : ι₁, ∑ idx : ι₂, w j idx * f j idx s) * u s) =
      fun s ↦ ∑ j : ι₁, ∑ idx : ι₂, w j idx * (f j idx s * u s) := by
    ext s; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hsw]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun idx _ ↦
      (integrableOn_mul_of_memLp (hf j idx) u).const_mul _

omit [Fact (1 ≤ p)] in
private theorem sum2_mul_pairingQ_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : Set α) (w : ι₁ → ι₂ → ℝ) (f : ι₁ → ι₂ → α → ℝ)
    (hf : ∀ j idx, MemLp (f j idx) q (μ.restrict G)) (u : Lp ℝ p μ) :
    ∑ j : ι₁, ∑ idx : ι₂, w j idx * pairingQ μ G (f j idx) u =
      pairingQ μ G (fun s ↦ ∑ j : ι₁, ∑ idx : ι₂, w j idx * f j idx s) u := by
  have h1 : ∀ j : ι₁, ∑ idx : ι₂, w j idx * pairingQ μ G (f j idx) u =
      pairingQ μ G (fun s ↦ ∑ idx : ι₂, w j idx * f j idx s) u := fun j ↦
    sum_mul_pairingQ_eq μ G Finset.univ (w j) (f j) u fun idx _ ↦
      integrableOn_mul_of_memLp (hf j idx) u
  simp_rw [h1]
  simpa only [one_mul] using sum_mul_pairingQ_eq μ G Finset.univ (fun _ ↦ 1)
    (fun j s ↦ ∑ idx : ι₂, w j idx * f j idx s) u fun j _ ↦ by
      simpa only [Fintype.sum_unique] using integrableOn_sum2_mul G
        (fun (_ : Unit) idx ↦ w j idx) (fun (_ : Unit) idx ↦ f j idx)
        (fun (_ : Unit) idx ↦ hf j idx) u

/-- Fubini composition `B ∘L sepIntOp G_A haA hcA ^ (m + 1)` in `pairingQ` form. -/
theorem coeFn_comp_sepIntOp_pow_succ {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set α} {aA cA : ιA → α → ℝ}
    (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {aB cB : ιB → α → ℝ}
    (haB : ∀ j, MemLp (aB j) p μ) (hcB : ∀ j, MemLp (cB j) q (μ.restrict G_B))
    (m : ℕ) (u : Lp ℝ p μ) :
    ((sepIntOp G_B haB hcB ∘L (sepIntOp G_A haA hcA ^ (m + 1))) u : α → ℝ) =ᵐ[μ]
      fun t ↦ pairingQ μ G_A
        (fun s ↦ ∑ j : ιB, ∑ idx : Fin (m + 1) → ιA,
          aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) *
            iterGamma μ G_A aA cA m idx * cA (idx (Fin.last m)) s) u := by
  set A := sepIntOp G_A haA hcA
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_sepIntOp_sum G_B haB hcB ((A ^ (m + 1)) u)] with t ht
  rw [ht]
  have hinner : ∀ j : ιB,
      pairingQ μ G_B (cB j) ((A ^ (m + 1)) u) =
        ∑ idx : Fin (m + 1) → ιA,
          pairingQ μ G_B (cB j) (aA (idx 0)) *
            iterGamma μ G_A aA cA m idx * pairingQ μ G_A (cA (idx (Fin.last m))) u :=
    fun j ↦ pairingQ_sepIntOp_pow_succ haA hcA (hcB j) m u
  simp_rw [hinner, Finset.mul_sum]
  rw [← sum2_mul_pairingQ_eq G_A
    (fun j idx ↦ aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) * iterGamma μ G_A aA cA m idx)
    (fun _ idx ↦ cA (idx (Fin.last m))) (fun _ idx ↦ hcA (idx (Fin.last m))) u]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Fubini composition `B ∘L Polynomial.aeval A F` for 1-index separable operators in `pairingQ`
form. -/
theorem coeFn_comp_aeval_sepIntOp {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G_A G_B : Set α} {aA cA : ιA → α → ℝ}
    (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G_A))
    {aB cB : ιB → α → ℝ}
    (haB : ∀ j, MemLp (aB j) p μ) (hcB : ∀ j, MemLp (cB j) q (μ.restrict G_B))
    (F : ℝ[X]) (u : Lp ℝ p μ) :
    ((sepIntOp G_B haB hcB ∘L Polynomial.aeval (sepIntOp G_A haA hcA) F) u : α → ℝ) =ᵐ[μ]
      fun t ↦
        pairingQ μ G_B (fun s ↦ F.coeff 0 * ∑ j : ιB, aB j t * cB j s) u +
        pairingQ μ G_A (fun s ↦
          ∑ k ∈ Finset.range F.natDegree, ∑ j : ιB, ∑ idx : Fin (k + 1) → ιA,
            F.coeff (k + 1) * aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) *
              iterGamma μ G_A aA cA k idx * cA (idx (Fin.last k)) s) u := by
  set A := sepIntOp G_A haA hcA
  set B := sepIntOp G_B haB hcB
  have hcomp : (B ∘L Polynomial.aeval A F) u =
      F.coeff 0 • (B u) +
        ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) • ((B ∘L (A ^ (k + 1))) u) := by
    rw [aeval_eq_coeff_zero_add_sum, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, sum_apply, map_add, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_apply, map_smul, ContinuousLinearMap.comp_apply]
  have hall : ∀ᵐ t ∂μ, ∀ k ∈ Finset.range F.natDegree,
      (F.coeff (k + 1) • ((B ∘L (A ^ (k + 1))) u) : Lp ℝ p μ) t =
        F.coeff (k + 1) * pairingQ μ G_A
          (fun s ↦ ∑ j : ιB, ∑ idx : Fin (k + 1) → ιA,
            aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) *
              iterGamma μ G_A aA cA k idx * cA (idx (Fin.last k)) s) u := by
    refine (Finset.eventually_all (I := Finset.range F.natDegree)).mpr fun k _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (F.coeff (k + 1)) ((B ∘L (A ^ (k + 1))) u),
      coeFn_comp_sepIntOp_pow_succ haA hcA haB hcB k u] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  rw [hcomp]
  filter_upwards [Lp.coeFn_add (F.coeff 0 • (B u))
      (∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) • ((B ∘L (A ^ (k + 1))) u)),
    Lp.coeFn_smul (F.coeff 0) (B u), coeFn_sepIntOp_sum G_B haB hcB u,
    Lp.coeFn_fun_finsetSum (Finset.range F.natDegree)
      (fun k ↦ F.coeff (k + 1) • ((B ∘L (A ^ (k + 1))) u)),
    hall] with t hadd hsmul hBu hsum hk
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hBu, hsum, Finset.sum_congr rfl hk]
  congr 1
  · have h0 : (fun s ↦ F.coeff 0 * ∑ j : ιB, aB j t * cB j s) =
        fun s ↦ ∑ j : ιB, (F.coeff 0 * aB j t) * cB j s :=
      funext fun s ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h0, pairingQ_sum_mul_left μ G_B _ hcB u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [sum_mul_pairingQ_eq μ G_A (Finset.range F.natDegree) (fun k ↦ F.coeff (k + 1))
      (fun k s ↦ ∑ j : ιB, ∑ idx : Fin (k + 1) → ιA,
        aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) *
          iterGamma μ G_A aA cA k idx * cA (idx (Fin.last k)) s) u
      (fun k _ ↦ integrableOn_sum2_mul G_A
        (fun j idx ↦ aB j t * pairingQ μ G_B (cB j) (aA (idx 0)) * iterGamma μ G_A aA cA k idx)
        (fun _ idx ↦ cA (idx (Fin.last k))) (fun _ idx ↦ hcA (idx (Fin.last k))) u)]
    congr 1; ext s
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.mul_sum, mul_assoc]

/-- Polynomial functional calculus `Polynomial.aeval (sepIntOp3 G γ ha hc) F u` in terms of
`iterGamma3`. -/
theorem coeFn_aeval_sepIntOp3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : Set α) (γ : ι₁ → ι₂ → ι₃ → ℝ) {a : ι₁ → ι₃ → α → ℝ} {c : ι₂ → ι₃ → α → ℝ}
    (ha : ∀ k l, MemLp (a k l) p μ) (hc : ∀ i l, MemLp (c i l) q (μ.restrict G))
    (F : ℝ[X]) (u : Lp ℝ p μ) :
    ((Polynomial.aeval (sepIntOp3 G γ ha hc) F u : Lp ℝ p μ) : α → ℝ) =ᵐ[μ]
      fun t ↦ F.coeff 0 * u t +
        ∑ k ∈ Finset.range F.natDegree, F.coeff (k + 1) *
          ∑ idx : Fin (k + 1) → ι₁ × ι₂ × ι₃,
            (∏ v : Fin (k + 1), γ (idx v).1 (idx v).2.1 (idx v).2.2) *
              iterGamma3 μ G a c k idx * a (idx 0).1 (idx 0).2.2 t *
              pairingQ μ G (c (idx (Fin.last k)).2.1 (idx (Fin.last k)).2.2) u := by
  rw [sepIntOp3_def]
  filter_upwards [coeFn_aeval_sepIntOp G
    (fun p : ι₁ × ι₂ × ι₃ ↦ (ha p.1 p.2.2).const_smul (γ p.1 p.2.1 p.2.2))
    (fun p : ι₁ × ι₂ × ι₃ ↦ hc p.2.1 p.2.2) F u] with t ht
  rw [ht]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  change iterGamma μ G (fun p t ↦ γ p.1 p.2.1 p.2.2 * a p.1 p.2.2 t)
      (fun p s ↦ c p.2.1 p.2.2 s) k idx *
      (γ (idx 0).1 (idx 0).2.1 (idx 0).2.2 * a (idx 0).1 (idx 0).2.2 t) *
      pairingQ μ G (c (idx (Fin.last k)).2.1 (idx (Fin.last k)).2.2) u = _
  rw [← mul_assoc (iterGamma _ _ _ _ _ _), iterGamma_prod3_coeff]

/-- Fubini composition `B ∘L Polynomial.aeval A F` for 3-index separable operators in `pairingQ`
form. -/
theorem coeFn_comp_aeval_sepIntOp3 {ιA₁ ιA₂ ιA₃ ιB₁ ιB₂ ιB₃ : Type*}
    [Fintype ιA₁] [Fintype ιA₂] [Fintype ιA₃] [Fintype ιB₁] [Fintype ιB₂] [Fintype ιB₃]
    {G_A G_B : Set α} (γA : ιA₁ → ιA₂ → ιA₃ → ℝ)
    {aA : ιA₁ → ιA₃ → α → ℝ} {cA : ιA₂ → ιA₃ → α → ℝ}
    (haA : ∀ k l, MemLp (aA k l) p μ) (hcA : ∀ i l, MemLp (cA i l) q (μ.restrict G_A))
    (γB : ιB₁ → ιB₂ → ιB₃ → ℝ)
    {aB : ιB₁ → ιB₃ → α → ℝ} {cB : ιB₂ → ιB₃ → α → ℝ}
    (haB : ∀ u₀ r₀, MemLp (aB u₀ r₀) p μ) (hcB : ∀ w₀ r₀, MemLp (cB w₀ r₀) q (μ.restrict G_B))
    (F : ℝ[X]) (u : Lp ℝ p μ) :
    ((sepIntOp3 G_B γB haB hcB ∘L Polynomial.aeval (sepIntOp3 G_A γA haA hcA) F) u : α → ℝ) =ᵐ[μ]
      fun t ↦
        pairingQ μ G_B
          (fun s ↦ F.coeff 0 *
            ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃, γB u₀ w₀ r₀ * aB u₀ r₀ t * cB w₀ r₀ s) u +
        pairingQ μ G_A
          (fun s ↦ ∑ j ∈ Finset.range F.natDegree,
            ∑ u₀ : ιB₁, ∑ w₀ : ιB₂, ∑ r₀ : ιB₃,
              ∑ idx : Fin (j + 1) → ιA₁ × ιA₂ × ιA₃,
                F.coeff (j + 1) * γB u₀ w₀ r₀ *
                  (∏ v : Fin (j + 1), γA (idx v).1 (idx v).2.1 (idx v).2.2) *
                  iterGamma3 μ G_A aA cA j idx *
                  pairingQ μ G_B (cB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) *
                  aB u₀ r₀ t * cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s) u := by
  rw [sepIntOp3_def, sepIntOp3_def]
  filter_upwards [coeFn_comp_aeval_sepIntOp
    (fun idx : ιA₁ × ιA₂ × ιA₃ ↦ (haA idx.1 idx.2.2).const_smul (γA idx.1 idx.2.1 idx.2.2))
    (fun idx : ιA₁ × ιA₂ × ιA₃ ↦ hcA idx.2.1 idx.2.2)
    (fun idx : ιB₁ × ιB₂ × ιB₃ ↦ (haB idx.1 idx.2.2).const_smul (γB idx.1 idx.2.1 idx.2.2))
    (fun idx : ιB₁ × ιB₂ × ιB₃ ↦ hcB idx.2.1 idx.2.2) F u] with t ht
  rw [ht]
  congr 1
  · congr 1; ext s; simp_rw [Fintype.sum_prod_type]; rfl
  · congr 1; ext s
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₀ _ ↦ Finset.sum_congr rfl fun w₀ _ ↦
      Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
    change F.coeff (j + 1) * (γB u₀ w₀ r₀ * aB u₀ r₀ t) *
        pairingQ μ G_B (cB w₀ r₀)
          (γA (idx 0).1 (idx 0).2.1 (idx 0).2.2 • aA (idx 0).1 (idx 0).2.2) *
        iterGamma μ G_A (fun p t ↦ γA p.1 p.2.1 p.2.2 * aA p.1 p.2.2 t)
          (fun p s ↦ cA p.2.1 p.2.2 s) j idx *
        cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s = _
    rw [pairingQ_smul_right]
    have hprod := iterGamma_prod3_coeff μ G_A γA aA cA j idx
    linear_combination (F.coeff (j + 1) * γB u₀ w₀ r₀ *
      pairingQ μ G_B (cB w₀ r₀) (aA (idx 0).1 (idx 0).2.2) * aB u₀ r₀ t *
      cA (idx (Fin.last j)).2.1 (idx (Fin.last j)).2.2 s) * hprod

/-- Two 1-index separable operators on `G` agree as bounded operators on `Lp ℝ p μ` whenever
their kernels agree almost everywhere on `G` for `μ`-almost every `t`. -/
theorem sepIntOp_eq_of_ae_kernel_eq {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    {G : Set α} {aA cA : ιA → α → ℝ}
    (haA : ∀ i, MemLp (aA i) p μ) (hcA : ∀ i, MemLp (cA i) q (μ.restrict G))
    {aB cB : ιB → α → ℝ}
    (haB : ∀ j, MemLp (aB j) p μ) (hcB : ∀ j, MemLp (cB j) q (μ.restrict G))
    (hk : ∀ᵐ t ∂μ,
      (fun s ↦ ∑ i : ιA, aA i t * cA i s) =ᵐ[μ.restrict G]
        (fun s ↦ ∑ j : ιB, aB j t * cB j s)) :
    sepIntOp G haA hcA = sepIntOp G haB hcB := by
  ext u
  filter_upwards [coeFn_sepIntOp G haA hcA u, coeFn_sepIntOp G haB hcB u, hk] with t hA hB ht
  rw [hA, hB]
  exact integral_congr_ae (ht.mono fun s hs ↦ by simp only [hs])

/-- A 1-index separable operator on `G` vanishes on `Lp ℝ p μ` whenever its kernel vanishes
almost everywhere on `G` for `μ`-almost every `t`. -/
theorem sepIntOp_eq_zero_of_ae_kernel_eq_zero {ι : Type*} [Fintype ι]
    {G : Set α} {a c : ι → α → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (hk : ∀ᵐ t ∂μ, (fun s ↦ ∑ i : ι, a i t * c i s) =ᵐ[μ.restrict G] 0) :
    sepIntOp G ha hc = 0 := by
  ext u
  filter_upwards [coeFn_sepIntOp G ha hc u, Lp.coeFn_zero ℝ p μ, hk] with t hA hz ht
  rw [hA, zero_apply, hz]
  exact integral_eq_zero_of_ae (ht.mono fun s hs ↦ by simp [hs])

end CompositionPowersAndAeval

end Papers.arxiv_2305_04144
