module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Papers.arxiv_2305_09851.Preliminaries

/-!
# Iterated Powers and Polynomials of Separable-Kernel Integral Operators

Path-weight coefficients, closed-form iterated powers, almost-everywhere kernel formulas, and
polynomial evaluation for finite-rank separable-kernel integral operators on `Lp ℝ p μ`
(`arXiv:2305.09851v1`, Section 3).

## Main declarations

- `Papers.«arxiv-2305.09851».kernelPathWeight`,
  `Papers.«arxiv-2305.09851».kernelPathWeight_def`,
  `Papers.«arxiv-2305.09851».kernelPathWeight_zero`,
  `Papers.«arxiv-2305.09851».kernelPathWeight_succ`,
  `Papers.«arxiv-2305.09851».kernelPathWeight_snoc`.
- `Papers.«arxiv-2305.09851».separableKernelCLM_pow_succ_apply`,
  `Papers.«arxiv-2305.09851».coeFn_separableKernelCLM_pow_succ`,
  `Papers.«arxiv-2305.09851».aeval_separableKernelCLM_apply`.
-/

public section

namespace Papers.arxiv_2305_09851

open MeasureTheory
open scoped ENNReal

section PathWeight

variable {X ι : Type*} [MeasurableSpace X]

/-- Path weight `γ_{i_1,...,i_{m+1}} = ∏ l : Fin m, Q_G(a_{i_{l+1}}, c_{i_l})` appearing in
iterated compositions of a finite-rank separable-kernel integral operator. -/
@[expose]
noncomputable def kernelPathWeight (μ : Measure X) (G : Set X) (a c : ι → X → ℝ) {m : ℕ}
    (i : Fin (m + 1) → ι) : ℝ :=
  ∏ l : Fin m, integralPairing μ G (a (i l.succ)) (c (i l.castSucc))

theorem kernelPathWeight_def (μ : Measure X) (G : Set X) (a c : ι → X → ℝ) {m : ℕ}
    (i : Fin (m + 1) → ι) :
    kernelPathWeight μ G a c i =
      ∏ l : Fin m, integralPairing μ G (a (i l.succ)) (c (i l.castSucc)) :=
  rfl

@[simp]
theorem kernelPathWeight_zero (μ : Measure X) (G : Set X) (a c : ι → X → ℝ)
    (i : Fin 1 → ι) :
    kernelPathWeight μ G a c i = 1 := by
  simp [kernelPathWeight]

theorem kernelPathWeight_succ (μ : Measure X) (G : Set X) (a c : ι → X → ℝ) {m : ℕ}
    (i : Fin (m + 2) → ι) :
    kernelPathWeight μ G a c i =
      kernelPathWeight μ G a c (Fin.init i) *
        integralPairing μ G (a (i (Fin.last (m + 1)))) (c (i (Fin.last m).castSucc)) := by
  rw [kernelPathWeight, Fin.prod_univ_castSucc, Fin.succ_last]
  rfl

@[simp]
theorem kernelPathWeight_snoc (μ : Measure X) (G : Set X) (a c : ι → X → ℝ) {m : ℕ}
    (i : Fin (m + 1) → ι) (j : ι) :
    kernelPathWeight μ G a c (Fin.snoc i j) =
      kernelPathWeight μ G a c i * integralPairing μ G (a j) (c (i (Fin.last m))) := by
  rw [kernelPathWeight_succ, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]

end PathWeight

section PowersAndPolynomials

variable {X : Type*} [MeasurableSpace X]

private def snocEquiv (ι : Type*) (m : ℕ) : (Fin (m + 1) → ι) × ι ≃ (Fin (m + 2) → ι) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last (m + 1)))
  left_inv p := by ext <;> simp
  right_inv f := Fin.snoc_init_self f

private theorem toLp_const_mul_eq_smul {μ : Measure X} {p : ℝ≥0∞} {f : X → ℝ} (r : ℝ)
    (hf : MemLp f p μ) :
    (hf.const_mul r).toLp (fun t ↦ r * f t) = r • hf.toLp f := by
  refine Lp.ext ?_
  filter_upwards [(hf.const_mul r).coeFn_toLp, Lp.coeFn_smul r (hf.toLp f), hf.coeFn_toLp] with
    t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]

private theorem coeFn_finsetSum_smul_lp {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (r : ι → ℝ) {f : ι → X → ℝ} (hf : ∀ i, MemLp (f i) p μ) :
    (∑ i : ι, r i • (hf i).toLp (f i) : Lp ℝ p μ) =ᵐ[μ] fun t ↦ ∑ i : ι, r i * f i t := by
  have hm : ∀ i, ∀ᵐ t ∂μ, (r i • (hf i).toLp (f i) : Lp ℝ p μ) t = r i * f i t := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (r i) ((hf i).toLp (f i)), (hf i).coeFn_toLp] with t h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : ι ↦ r i • (hf i).toLp (f i)),
    ae_all_iff.2 hm] with t h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ h2 i

private theorem integralPairing_finsetSum_smul {μ : Measure X} {p q : ℝ≥0∞} [p.HolderConjugate q]
    {G : Set X} (hG : MeasurableSet G) {u : X → ℝ} (hu : MemLp u q (μ.restrict G))
    {ι : Type*} [Fintype ι] (r : ι → ℝ) {v : ι → X → ℝ} (hv : ∀ j, MemLp (v j) p μ) :
    integralPairing μ G u (∑ j : ι, r j • (hv j).toLp (v j) : Lp ℝ p μ) =
      ∑ j : ι, r j * integralPairing μ G (v j) u := by
  rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae (coeFn_finsetSum_smul_lp r hv)),
    integralPairing_def, show (fun s ↦ u s * ∑ j : ι, r j * v j s) =
      fun s ↦ ∑ j : ι, r j * (v j s * u s) from funext fun s ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integralPairing_def]
  · exact fun j _ ↦ ((integrableOn_mul_of_memLp hu (hv j)).congr_fun
      (fun s _ ↦ mul_comm _ _) hG).const_mul _

/-- Closed-form power formula for `m + 1 ≥ 1` iterates of a finite-rank separable-kernel
integral operator. -/
theorem separableKernelCLM_pow_succ_apply {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (m : ℕ) (x : Lp ℝ p μ) :
    (separableKernelCLM hG ha hc ^ (m + 1)) x =
      ∑ i : Fin (m + 1) → ι,
        (kernelPathWeight μ G a c i * integralPairing μ G (c (i (Fin.last m))) x) •
          (ha (i 0)).toLp (a (i 0)) := by
  induction m generalizing x with
  | zero =>
    change (separableKernelCLM hG ha hc ^ 1) x = _
    rw [pow_one, separableKernelCLM_apply]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun i ↦ ?_).symm
    rw [kernelPathWeight_zero, one_mul, Fin.last_zero]; rfl
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, separableKernelCLM_apply]
    simp_rw [integralPairing_finsetSum_smul hG (hc _) _ ha, Finset.mul_sum, Finset.sum_smul]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (snocEquiv ι m) _ _ fun p ↦ ?_
    simp only [snocEquiv, Equiv.coe_fn_mk, Fin.snoc_apply_zero, Fin.snoc_last,
      kernelPathWeight_snoc, mul_assoc]
    rw [mul_comm (integralPairing μ G (c p.2) x)]

private theorem separableKernelCLM_pow_succ_eq {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (m : ℕ) :
    separableKernelCLM hG ha hc ^ (m + 1) =
      separableKernelCLM hG
        (fun i : Fin (m + 1) → ι ↦ (ha (i 0)).const_mul (kernelPathWeight μ G a c i))
        (fun i : Fin (m + 1) → ι ↦ hc (i (Fin.last m))) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [separableKernelCLM_pow_succ_apply, separableKernelCLM_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toLp_const_mul_eq_smul, smul_smul, mul_comm]

/-- Almost-everywhere integral representation of `(A ^ (m + 1)) x` for a finite-rank
separable-kernel operator `A`. -/
theorem coeFn_separableKernelCLM_pow_succ {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (m : ℕ) (x : Lp ℝ p μ) :
    (separableKernelCLM hG ha hc ^ (m + 1)) x =ᵐ[μ] fun t ↦
      ∫ s in G, (∑ i : Fin (m + 1) → ι,
        kernelPathWeight μ G a c i * a (i 0) t * c (i (Fin.last m)) s) * x s ∂μ := by
  rw [separableKernelCLM_pow_succ_eq hG ha hc m]
  filter_upwards [coeFn_separableKernelCLM hG
    (fun i : Fin (m + 1) → ι ↦ (ha (i 0)).const_mul (kernelPathWeight μ G a c i))
    (fun i : Fin (m + 1) → ι ↦ hc (i (Fin.last m))) x] with t ht
  simpa only [mul_assoc] using ht

private theorem aeval_eq_coeff_zero_add_sum {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (a : A) (F : Polynomial R) :
    Polynomial.aeval a F =
      F.coeff 0 • (1 : A) + ∑ j : Fin F.natDegree, F.coeff (j.1 + 1) • a ^ (j.1 + 1) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, add_comm,
    Fin.sum_univ_eq_sum_range (fun k ↦ F.coeff (k + 1) • a ^ (k + 1))]

/-- Evaluation formula for `Polynomial.aeval A F` on `Lp ℝ p μ` when `A` is a finite-rank
separable-kernel operator. -/
theorem aeval_separableKernelCLM_apply {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] {G : Set X} (hG : MeasurableSet G)
    {a c : ι → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (F : Polynomial ℝ) (x : Lp ℝ p μ) :
    Polynomial.aeval (separableKernelCLM hG ha hc) F x =
      F.coeff 0 • x + ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι,
        (F.coeff (j.1 + 1) * kernelPathWeight μ G a c i *
          integralPairing μ G (c (i (Fin.last j.1))) x) • (ha (i 0)).toLp (a (i 0)) := by
  rw [aeval_eq_coeff_zero_add_sum, add_apply, smul_apply, one_apply_eq_self, FunLike.coe_sum,
    Finset.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, separableKernelCLM_pow_succ_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_assoc]

end PowersAndPolynomials

end Papers.arxiv_2305_09851
