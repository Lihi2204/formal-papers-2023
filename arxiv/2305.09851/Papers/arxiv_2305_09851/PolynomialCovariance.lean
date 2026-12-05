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

public import Papers.arxiv_2305_09851.PolynomialPowers

/-!
# Polynomial Covariance Relations for Separable-Kernel Integral Operators

Formalization of Section 3 (Theorem 1, Remark 1, and Corollaries 1–3) of Djinja, Silvestrov, and
Tumwesigye (`arXiv:2305.09851v1`), characterizing two-sided and one-sided polynomial and monomial
covariance relations `H(A) B = B F(A)`, `A B = B F(A)`, `B A = H(A) B`, and `A B = δ B A^{d+1}`
for finite-rank separable-kernel integral operators on `Lp ℝ p μ`.

## Main declarations

- `Papers.«arxiv-2305.09851».aeval_mul_eq_mul_aeval_separableKernelCLM_iff` (Theorem 1).
- `Papers.«arxiv-2305.09851».aeval_mul_eq_mul_aeval_separableKernelCLM_iff_of_eq` (Remark 1).
- `Papers.«arxiv-2305.09851».mul_eq_mul_aeval_separableKernelCLM_iff` (Corollary 1).
- `Papers.«arxiv-2305.09851».mul_eq_aeval_mul_separableKernelCLM_iff` (Corollary 2).
- `Papers.«arxiv-2305.09851».mul_eq_smul_mul_pow_separableKernelCLM_iff` (Corollary 3).

## Source correspondence

- `\label{thmBothIntOPGenSeptedKernels}` (`main.tex:294-336`),
  `\eqref{AonCompositionIntegralOpGenSeparetedKernels}` (`main.tex:353-356`),
  `\label{RemOpDefInSameIntervalGenSepKernels}` (`main.tex:443-445`),
  `\label{corHAAthmBothIntOPGenSeptedKernels}` (`main.tex:448-481`),
  Corollary 2 (`main.tex:487-527`), and
  `\label{corDiedroRelBothIntOPGenSeptedKernels}` (`main.tex:581-612`).
-/

public section

namespace Papers.arxiv_2305_09851

open MeasureTheory
open scoped ENNReal

section PolynomialCovariance

variable {X : Type*} [MeasurableSpace X]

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

private theorem toLp_finsetSum_smul {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (r : ι → ℝ) {f : ι → X → ℝ} (hf : ∀ i, MemLp (f i) p μ)
    (hsum : MemLp (fun t ↦ ∑ i, r i * f i t) p μ) :
    hsum.toLp (fun t ↦ ∑ i, r i * f i t) = ∑ i, r i • (hf i).toLp (f i) :=
  Lp.ext (hsum.coeFn_toLp.trans (coeFn_finsetSum_smul_lp r hf).symm)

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

private theorem aeval_eq_coeff_zero_add_sum {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (a : A) (F : Polynomial R) :
    Polynomial.aeval a F =
      F.coeff 0 • (1 : A) + ∑ j : Fin F.natDegree, F.coeff (j.1 + 1) • a ^ (j.1 + 1) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', pow_zero, add_comm,
    Fin.sum_univ_eq_sum_range (fun k ↦ F.coeff (k + 1) • a ^ (k + 1))]

/-- Necessary and sufficient kernel conditions for two finite-rank separable-kernel integral
operators `A` (on `G_A`) and `B` (on `G_B`) on `Lp ℝ p μ` (`1 ≤ p ≤ ∞`, `μ` σ-finite) to
satisfy `H(A) B = B F(A)` for arbitrary polynomials `F, H : Polynomial ℝ`. -/
theorem aeval_mul_eq_mul_aeval_separableKernelCLM_iff {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G_A G_B : Set X} (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G_B))
    (F H : Polynomial ℝ) :
    Polynomial.aeval (separableKernelCLM hG_A ha hc) H * separableKernelCLM hG_B hb he =
      separableKernelCLM hG_B hb he * Polynomial.aeval (separableKernelCLM hG_A ha hc) F ↔
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        (H.coeff 0 - F.coeff 0) * ∑ k, b k z.1 * e k z.2 +
          ∑ l : Fin H.natDegree, ∑ k, ∑ m : Fin (l.1 + 1) → ι_A,
            H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m * a (m 0) z.1 *
              integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * e k z.2 =
          ∑ k, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
            F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
              kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        ∑ k, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
          F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
            kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2 = 0) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        (F.coeff 0 - H.coeff 0) * ∑ k, b k z.1 * e k z.2 =
          ∑ l : Fin H.natDegree, ∑ k, ∑ m : Fin (l.1 + 1) → ι_A,
            H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m *
              integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * a (m 0) z.1 * e k z.2) := by
  let A := separableKernelCLM hG_A ha hc
  let B := separableKernelCLM hG_B hb he
  let coeffL : ι_B → (l : Fin H.natDegree) × (Fin (l.1 + 1) → ι_A) → ℝ := fun k ⟨l, m⟩ ↦
    H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m *
      integralPairing μ G_A (b k) (c (m (Fin.last l.1)))
  let aL_tail : ι_B → X → ℝ := fun k t ↦
    ∑ p : (l : Fin H.natDegree) × (Fin (l.1 + 1) → ι_A), coeffL k p * a (p.2 0) t
  have haL_tail : ∀ k : ι_B, MemLp (aL_tail k) p μ := fun k ↦ by
    simpa only [aL_tail, Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun p _ ↦ (ha (p.2 0)).const_mul (coeffL k p)
  let aL : ι_B → X → ℝ := fun k t ↦ (H.coeff 0 - F.coeff 0) * b k t + aL_tail k t
  have haL : ∀ k : ι_B, MemLp (aL k) p μ := fun k ↦ ((hb k).const_mul _).add (haL_tail k)
  have haL_lp : ∀ k : ι_B, (haL k).toLp (aL k) =
      (H.coeff 0 - F.coeff 0) • (hb k).toLp (b k) +
        ∑ l : Fin H.natDegree, ∑ m : Fin (l.1 + 1) → ι_A,
          coeffL k ⟨l, m⟩ • (ha (m 0)).toLp (a (m 0)) := fun k ↦ by
    have heq : (haL k).toLp (aL k) =
        (((hb k).const_mul (H.coeff 0 - F.coeff 0)).add (haL_tail k)).toLp
          ((fun t ↦ (H.coeff 0 - F.coeff 0) * b k t) + aL_tail k) := rfl
    rw [heq, MemLp.toLp_add ((hb k).const_mul _) (haL_tail k), toLp_const_mul_eq_smul,
      toLp_finsetSum_smul (coeffL k) (fun p ↦ ha (p.2 0)) (haL_tail k), Fintype.sum_sigma]
  have hLHS : separableKernelCLM hG_B haL he = Polynomial.aeval A H * B - F.coeff 0 • B := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hop : Polynomial.aeval A H * B - F.coeff 0 • B = (H.coeff 0 - F.coeff 0) • B +
        ∑ l : Fin H.natDegree, H.coeff (l.1 + 1) • (A ^ (l.1 + 1) * B) := by
      rw [aeval_eq_coeff_zero_add_sum, add_mul, smul_mul_assoc, one_mul, Finset.sum_mul,
        add_sub_right_comm]
      congr 1
      exact ContinuousLinearMap.ext fun y ↦ by simp [sub_smul]
    rw [hop, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, separableKernelCLM_apply]
    simp_rw [smul_apply, mul_apply_eq_comp, haL_lp, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    congr 1
    · rw [separableKernelCLM_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [separableKernelCLM_pow_succ_apply, separableKernelCLM_apply]
      simp_rw [integralPairing_finsetSum_smul hG_A (hc _) _ hb, Finset.mul_sum, Finset.sum_smul,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        rw [smul_smul]; congr 1; simp only [coeffL]; ring
  let aR : ι_B × (j : Fin F.natDegree) × (Fin (j.1 + 1) → ι_A) → X → ℝ := fun ⟨k, j, i⟩ t ↦
    (F.coeff (j.1 + 1) * integralPairing μ G_B (e k) (a (i 0)) *
      kernelPathWeight μ G_A a c i) * b k t
  let cR : ι_B × (j : Fin F.natDegree) × (Fin (j.1 + 1) → ι_A) → X → ℝ := fun ⟨_, j, i⟩ s ↦
    c (i (Fin.last j.1)) s
  have haR : ∀ r, MemLp (aR r) p μ := fun ⟨k, _, _⟩ ↦ (hb k).const_mul _
  have hcR : ∀ r, MemLp (cR r) q (μ.restrict G_A) := fun ⟨_, j, i⟩ ↦ hc (i (Fin.last j.1))
  have hRHS : separableKernelCLM hG_A haR hcR = B * Polynomial.aeval A F - F.coeff 0 • B := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hop : B * Polynomial.aeval A F - F.coeff 0 • B =
        ∑ j : Fin F.natDegree, F.coeff (j.1 + 1) • (B * A ^ (j.1 + 1)) := by
      rw [aeval_eq_coeff_zero_add_sum, mul_add, mul_smul_comm, mul_one, Finset.mul_sum]
      simp_rw [mul_smul_comm]; exact add_sub_cancel_left ..
    rw [hop, FunLike.coe_sum, Finset.sum_apply, separableKernelCLM_apply]
    simp_rw [smul_apply, mul_apply_eq_comp, Fintype.sum_prod_type, Fintype.sum_sigma]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [separableKernelCLM_pow_succ_apply, map_sum, Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, separableKernelCLM_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toLp_const_mul_eq_smul _ (hb k),
      integralPairing_congr_ae .rfl (ae_restrict_of_ae (ha (i 0)).coeFn_toLp),
      smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hL_eval : ∀ z : X × X, ∑ k : ι_B, aL k z.1 * e k z.2 =
      (H.coeff 0 - F.coeff 0) * ∑ k : ι_B, b k z.1 * e k z.2 +
        ∑ l : Fin H.natDegree, ∑ k : ι_B, ∑ m : Fin (l.1 + 1) → ι_A,
          H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m * a (m 0) z.1 *
            integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * e k z.2 := fun z ↦ by
    simp only [aL, aL_tail, coeffL, Fintype.sum_sigma, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR_eval : ∀ z : X × X,
      ∑ r : ι_B × (j : Fin F.natDegree) × (Fin (j.1 + 1) → ι_A), aR r z.1 * cR r z.2 =
        ∑ k : ι_B, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
          F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
            kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2 := fun z ↦ by
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [aR, cR]; ring
  calc Polynomial.aeval A H * B = B * Polynomial.aeval A F
      ↔ Polynomial.aeval A H * B - F.coeff 0 • B = B * Polynomial.aeval A F - F.coeff 0 • B :=
        sub_left_inj.symm
    _ ↔ separableKernelCLM hG_B haL he = separableKernelCLM hG_A haR hcR := by rw [hLHS, hRHS]
    _ ↔ (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B ∩ G_A))),
          ∑ k, aL k z.1 * e k z.2 = ∑ r, aR r z.1 * cR r z.2) ∧
        (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B \ (G_B ∩ G_A)))),
          ∑ k, aL k z.1 * e k z.2 = 0) ∧
        (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A \ (G_B ∩ G_A)))),
          ∑ r, aR r z.1 * cR r z.2 = 0) :=
        separableKernelCLM_eq_separableKernelCLM_iff_ae_prod hG_B hG_A haL he haR hcR
    _ ↔ _ := by
        have hswap3 : ∀ z : X × X,
            (∑ l : Fin H.natDegree, ∑ k : ι_B, ∑ m : Fin (l.1 + 1) → ι_A,
              H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m * a (m 0) z.1 *
                integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * e k z.2) =
              ∑ l : Fin H.natDegree, ∑ k : ι_B, ∑ m : Fin (l.1 + 1) → ι_A,
                H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m *
                  integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * a (m 0) z.1 * e k z.2 :=
          fun z ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Set.inter_comm G_B G_A]
        constructor
        · rintro ⟨h1, h3, h2⟩
          exact ⟨h1.mono fun z hz ↦ by rw [← hL_eval z, ← hR_eval z]; exact hz,
            h2.mono fun z hz ↦ by rw [← hR_eval z]; exact hz,
            h3.mono fun z hz ↦ by rw [hL_eval z, hswap3 z] at hz; linarith⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1.mono fun z hz ↦ by rw [hL_eval z, hR_eval z]; exact hz,
            h3.mono fun z hz ↦ by rw [hL_eval z, hswap3 z]; linarith,
            h2.mono fun z hz ↦ by rw [hR_eval z]; exact hz⟩

/-- When `G_A = G_B = G`, the conditions on `G_A \ G` and `G_B \ G` are vacuous, leaving
only the condition on `X × G`. -/
theorem aeval_mul_eq_mul_aeval_separableKernelCLM_iff_of_eq {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G : Set X} (hG : MeasurableSet G)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G))
    (F H : Polynomial ℝ) :
    Polynomial.aeval (separableKernelCLM hG ha hc) H * separableKernelCLM hG hb he =
      separableKernelCLM hG hb he * Polynomial.aeval (separableKernelCLM hG ha hc) F ↔
      ∀ᵐ z : X × X ∂(μ.prod (μ.restrict G)),
        (H.coeff 0 - F.coeff 0) * ∑ k, b k z.1 * e k z.2 +
          ∑ l : Fin H.natDegree, ∑ k, ∑ m : Fin (l.1 + 1) → ι_A,
            H.coeff (l.1 + 1) * kernelPathWeight μ G a c m * a (m 0) z.1 *
              integralPairing μ G (b k) (c (m (Fin.last l.1))) * e k z.2 =
          ∑ k, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
            F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G (e k) (a (i 0)) *
              kernelPathWeight μ G a c i * c (i (Fin.last j.1)) z.2 := by
  rw [aeval_mul_eq_mul_aeval_separableKernelCLM_iff hG hG ha hc hb he F H]
  simp only [Set.inter_self, Set.sdiff_self, Measure.restrict_empty, Measure.prod_zero,
    ae_zero, Filter.eventually_bot, and_true]

private theorem sum_fin1_fun {ι : Type*} [Fintype ι] (f : (Fin 1 → ι) → ℝ) :
    ∑ m : Fin 1 → ι, f m = ∑ m : ι, f (fun _ ↦ m) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) f (fun m ↦ f (fun _ ↦ m)) fun m ↦
    congrArg f (funext fun i ↦ by fin_cases i; rfl)

private theorem sum_X_mul_kernel {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    (g : (l : ℕ) → ι_B → (Fin (l + 1) → ι_A) → ℝ) :
    (∑ l : Fin (Polynomial.X : Polynomial ℝ).natDegree, ∑ k : ι_B,
      ∑ m : Fin (l.1 + 1) → ι_A, g l.1 k m) = ∑ k : ι_B, ∑ m : ι_A, g 0 k (fun _ ↦ m) := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ ∑ k : ι_B, ∑ m : Fin (l + 1) → ι_A, g l k m),
    Polynomial.natDegree_X, Finset.sum_range_one]
  exact Finset.sum_congr rfl fun k _ ↦ sum_fin1_fun (g 0 k)

/-- Necessary and sufficient kernel conditions for `A * B = B * F(A)` (specialization
`H = Polynomial.X`). -/
theorem mul_eq_mul_aeval_separableKernelCLM_iff {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G_A G_B : Set X} (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G_B))
    (F : Polynomial ℝ) :
    separableKernelCLM hG_A ha hc * separableKernelCLM hG_B hb he =
      separableKernelCLM hG_B hb he * Polynomial.aeval (separableKernelCLM hG_A ha hc) F ↔
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        -F.coeff 0 * ∑ k, b k z.1 * e k z.2 +
          ∑ k, ∑ m : ι_A, a m z.1 * integralPairing μ G_A (b k) (c m) * e k z.2 =
          ∑ k, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
            F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
              kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        ∑ k, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
          F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
            kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2 = 0) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        F.coeff 0 * ∑ k, b k z.1 * e k z.2 =
          ∑ k, ∑ m : ι_A, integralPairing μ G_A (b k) (c m) * a m z.1 * e k z.2) := by
  have h := aeval_mul_eq_mul_aeval_separableKernelCLM_iff hG_A hG_B ha hc hb he F Polynomial.X
  rw [Polynomial.aeval_X] at h; refine h.trans ?_
  have hX1 : ∀ (z : X × X),
      (∑ l : Fin (Polynomial.X : Polynomial ℝ).natDegree, ∑ k : ι_B,
        ∑ m : Fin (l.1 + 1) → ι_A, (Polynomial.X : Polynomial ℝ).coeff (l.1 + 1) *
          kernelPathWeight μ G_A a c m * a (m 0) z.1 *
          integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * e k z.2) =
        ∑ k : ι_B, ∑ m : ι_A, a m z.1 * integralPairing μ G_A (b k) (c m) * e k z.2 := fun z ↦ by
    rw [sum_X_mul_kernel (fun l k m ↦ (Polynomial.X : Polynomial ℝ).coeff (l + 1) *
      kernelPathWeight μ G_A a c m * a (m 0) z.1 *
      integralPairing μ G_A (b k) (c (m (Fin.last l))) * e k z.2)]
    simp [Polynomial.coeff_X_one]
  have hX3 : ∀ (z : X × X),
      (∑ l : Fin (Polynomial.X : Polynomial ℝ).natDegree, ∑ k : ι_B,
        ∑ m : Fin (l.1 + 1) → ι_A, (Polynomial.X : Polynomial ℝ).coeff (l.1 + 1) *
          kernelPathWeight μ G_A a c m * integralPairing μ G_A (b k) (c (m (Fin.last l.1))) *
          a (m 0) z.1 * e k z.2) =
        ∑ k : ι_B, ∑ m : ι_A, integralPairing μ G_A (b k) (c m) * a m z.1 * e k z.2 := fun z ↦ by
    rw [sum_X_mul_kernel (fun l k m ↦ (Polynomial.X : Polynomial ℝ).coeff (l + 1) *
      kernelPathWeight μ G_A a c m * integralPairing μ G_A (b k) (c (m (Fin.last l))) *
      a (m 0) z.1 * e k z.2)]
    simp [Polynomial.coeff_X_one]
  simp only [Polynomial.coeff_X_zero, zero_sub, sub_zero, neg_mul]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hX1 z] using hz, h2,
      h3.mono fun z hz ↦ by simpa only [hX3 z] using hz⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hX1 z] using hz, h2,
      h3.mono fun z hz ↦ by simpa only [hX3 z] using hz⟩⟩

/-- Necessary and sufficient kernel conditions for the reciprocal covariance relation
`B * A = H(A) * B` (specialization `F = Polynomial.X`). -/
theorem mul_eq_aeval_mul_separableKernelCLM_iff {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G_A G_B : Set X} (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G_B))
    (H : Polynomial ℝ) :
    separableKernelCLM hG_B hb he * separableKernelCLM hG_A ha hc =
      Polynomial.aeval (separableKernelCLM hG_A ha hc) H * separableKernelCLM hG_B hb he ↔
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        H.coeff 0 * ∑ k, b k z.1 * e k z.2 +
          ∑ l : Fin H.natDegree, ∑ k, ∑ m : Fin (l.1 + 1) → ι_A,
            H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m * a (m 0) z.1 *
              integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * e k z.2 =
          ∑ k, ∑ i : ι_A, b k z.1 * integralPairing μ G_B (e k) (a i) * c i z.2) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        ∑ k, ∑ i : ι_A, b k z.1 * integralPairing μ G_B (e k) (a i) * c i z.2 = 0) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        -H.coeff 0 * ∑ k, b k z.1 * e k z.2 =
          ∑ l : Fin H.natDegree, ∑ k, ∑ m : Fin (l.1 + 1) → ι_A,
            H.coeff (l.1 + 1) * kernelPathWeight μ G_A a c m *
              integralPairing μ G_A (b k) (c (m (Fin.last l.1))) * a (m 0) z.1 * e k z.2) := by
  have h := aeval_mul_eq_mul_aeval_separableKernelCLM_iff hG_A hG_B ha hc hb he Polynomial.X H
  rw [Polynomial.aeval_X, eq_comm] at h; refine h.trans ?_
  have hX2 : ∀ (z : X × X),
      (∑ k : ι_B, ∑ j : Fin (Polynomial.X : Polynomial ℝ).natDegree,
        ∑ i : Fin (j.1 + 1) → ι_A, (Polynomial.X : Polynomial ℝ).coeff (j.1 + 1) * b k z.1 *
          integralPairing μ G_B (e k) (a (i 0)) * kernelPathWeight μ G_A a c i *
          c (i (Fin.last j.1)) z.2) =
        ∑ k : ι_B, ∑ i : ι_A, b k z.1 * integralPairing μ G_B (e k) (a i) * c i z.2 := fun z ↦ by
    rw [Finset.sum_comm, sum_X_mul_kernel (fun j k i ↦ (Polynomial.X : Polynomial ℝ).coeff (j + 1) *
      b k z.1 * integralPairing μ G_B (e k) (a (i 0)) * kernelPathWeight μ G_A a c i *
      c (i (Fin.last j)) z.2)]
    simp [Polynomial.coeff_X_one]
  simp only [Polynomial.coeff_X_zero, sub_zero, zero_sub, neg_mul]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hX2 z] using hz,
      h2.mono fun z hz ↦ by simpa only [hX2 z] using hz, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hX2 z] using hz,
      h2.mono fun z hz ↦ by simpa only [hX2 z] using hz, h3⟩⟩

/-- Necessary and sufficient kernel conditions for the monomial covariance relation
`A * B = δ • (B * A ^ (d + 1))`
(specialization `H = Polynomial.X`, `F = Polynomial.C δ * Polynomial.X ^ (d + 1)`). -/
theorem mul_eq_smul_mul_pow_separableKernelCLM_iff {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G_A G_B : Set X} (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G_B))
    (δ : ℝ) (d : ℕ) :
    separableKernelCLM hG_A ha hc * separableKernelCLM hG_B hb he =
      δ • (separableKernelCLM hG_B hb he * separableKernelCLM hG_A ha hc ^ (d + 1)) ↔
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A ∩ G_B))),
        ∑ k, ∑ m : ι_A, a m z.1 * integralPairing μ G_A (b k) (c m) * e k z.2 =
          ∑ k, ∑ i : Fin (d + 1) → ι_A,
            δ * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
              kernelPathWeight μ G_A a c i * c (i (Fin.last d)) z.2) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_A \ (G_A ∩ G_B)))),
        ∑ k, ∑ i : Fin (d + 1) → ι_A,
          δ * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
            kernelPathWeight μ G_A a c i * c (i (Fin.last d)) z.2 = 0) ∧
      (∀ᵐ z : X × X ∂(μ.prod (μ.restrict (G_B \ (G_A ∩ G_B)))),
        ∑ k, ∑ m : ι_A, integralPairing μ G_A (b k) (c m) * a m z.1 * e k z.2 = 0) := by
  let F : Polynomial ℝ := Polynomial.C δ * Polynomial.X ^ (d + 1)
  have hF_aeval : Polynomial.aeval (separableKernelCLM hG_A ha hc) F =
      δ • separableKernelCLM hG_A ha hc ^ (d + 1) := by
    dsimp only [F]; rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have h := mul_eq_mul_aeval_separableKernelCLM_iff hG_A hG_B ha hc hb he F
  have hcomm : separableKernelCLM hG_B hb he * (δ • separableKernelCLM hG_A ha hc ^ (d + 1)) =
      δ • (separableKernelCLM hG_B hb he * separableKernelCLM hG_A ha hc ^ (d + 1)) :=
    ContinuousLinearMap.ext fun y ↦ by simp only [mul_apply_eq_comp, smul_apply, map_smul]
  rw [hF_aeval, hcomm] at h; refine h.trans ?_
  have hF0 : F.coeff 0 = 0 := by simp [F, Polynomial.coeff_X_pow]
  have hF_sum : ∀ (z : X × X),
      (∑ k : ι_B, ∑ j : Fin F.natDegree, ∑ i : Fin (j.1 + 1) → ι_A,
        F.coeff (j.1 + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
          kernelPathWeight μ G_A a c i * c (i (Fin.last j.1)) z.2) =
        ∑ k : ι_B, ∑ i : Fin (d + 1) → ι_A,
          δ * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
            kernelPathWeight μ G_A a c i * c (i (Fin.last d)) z.2 := fun z ↦ by
    by_cases hδ : δ = 0
    · simp [F, hδ]
    · have hmon : F = Polynomial.monomial (d + 1) δ := by
        simp [F, Polynomial.C_mul_X_pow_eq_monomial]
      have hdeg : F.natDegree = d + 1 := by rw [hmon, Polynomial.natDegree_monomial_eq _ hδ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : Fin (j + 1) → ι_A,
        F.coeff (j + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
          kernelPathWeight μ G_A a c i * c (i (Fin.last j)) z.2), hdeg]
      have hsing : ∀ j ∈ Finset.range (d + 1), j ≠ d →
          (∑ i : Fin (j + 1) → ι_A,
            F.coeff (j + 1) * b k z.1 * integralPairing μ G_B (e k) (a (i 0)) *
              kernelPathWeight μ G_A a c i * c (i (Fin.last j)) z.2) = 0 := fun j _ hj ↦ by
        have hcoeff : F.coeff (j + 1) = 0 := by
          rw [hmon, Polynomial.coeff_monomial, Finsupp.single_apply]; split_ifs with heq
          · exact False.elim (hj (by omega))
          · rfl
        simp [hcoeff]
      rw [Finset.sum_eq_single d hsing (fun hmem ↦ by simp at hmem),
        show F.coeff (d + 1) = δ by simp [hmon]]
  simp only [hF0, neg_zero, zero_mul, zero_add]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hF_sum z] using hz,
      h2.mono fun z hz ↦ by simpa only [hF_sum z] using hz, h3.mono fun _ hz ↦ hz.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.mono fun z hz ↦ by simpa only [hF_sum z] using hz,
      h2.mono fun z hz ↦ by simpa only [hF_sum z] using hz, h3.mono fun _ hz ↦ hz.symm⟩⟩

end PolynomialCovariance

end Papers.arxiv_2305_09851
