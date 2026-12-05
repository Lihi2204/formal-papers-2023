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

public import Papers.arxiv_2305_09851.PolynomialCovariance

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Adjoint Duality, Commutator Formulas, and Concrete Witnesses for Separable-Kernel Operators

Formalization of Remark 2, Proposition 1 (including the `G_A ≠ G_B` counterexample and repaired
formulas), and a non-commuting `L²(ℝ)` witness satisfying polynomial covariance from Section 3 of
Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.09851v1`).

## Main declarations

- Remark 2 (adjoint & transposed-kernel duality):
  `Papers.«arxiv-2305.09851».mul_eq_mul_aeval_iff_dualMap`,
  `Papers.«arxiv-2305.09851».integralPairing_separableKernelCLM_left`,
  `Papers.«arxiv-2305.09851».mul_eq_mul_aeval_iff_transposedKernel`.
- Proposition 1 (composition and commutator formulas on `G` and literal counterexample):
  `Papers.«arxiv-2305.09851».coeFn_mul_separableKernelCLM`,
  `Papers.«arxiv-2305.09851».coeFn_commutator_separableKernelCLM`,
  `Papers.«arxiv-2305.09851».prop1_literal_counterexample`.
- Non-vacuity witness on `L²(ℝ, volume)`:
  `Papers.«arxiv-2305.09851».witnessOperatorA`,
  `Papers.«arxiv-2305.09851».witnessOperatorB`,
  `Papers.«arxiv-2305.09851».witnessOperatorA_ne_zero`,
  `Papers.«arxiv-2305.09851».witnessOperatorB_ne_zero`,
  `Papers.«arxiv-2305.09851».witnessOperators_not_commute`,
  `Papers.«arxiv-2305.09851».witnessOperators_polynomial_covariance`.
-/

public section

namespace Papers.arxiv_2305_09851

open MeasureTheory
open scoped ENNReal

section AdjointAndTransposedKernel

variable {X : Type*} [MeasurableSpace X]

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

private theorem coeFn_finsetSum_smul_lp_elem {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (v : ι → Lp ℝ p μ) :
    (∑ i : ι, r i • v i : Lp ℝ p μ) =ᵐ[μ] fun t ↦ ∑ i : ι, r i * v i t := by
  have hm : ∀ i, ∀ᵐ t ∂μ, (r i • v i : Lp ℝ p μ) t = r i * v i t := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (r i) (v i)] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : ι ↦ r i • v i),
    ae_all_iff.2 hm] with t h1 h2
  rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ h2 i

private theorem integralPairing_univ_finsetSum_smul_right {μ : Measure X} {p q : ℝ≥0∞}
    [p.HolderConjugate q] {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (x : Lp ℝ p μ) (v : ι → Lp ℝ q μ) :
    integralPairing μ Set.univ x ((∑ k : ι, r k • v k : Lp ℝ q μ) : X → ℝ) =
      ∑ k : ι, r k * integralPairing μ Set.univ x (v k) := by
  rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae (coeFn_finsetSum_smul_lp_elem r v)),
    integralPairing_def, show (fun s ↦ x s * ∑ k : ι, r k * v k s) =
      fun s ↦ ∑ k : ι, r k * (x s * v k s) from funext fun s ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, integralPairing_def]
  · exact fun k _ ↦
      ((integrableOn_mul_of_memLp ((Lp.memLp (v k)).restrict Set.univ) (Lp.memLp x)).congr_fun
        (fun s _ ↦ mul_comm _ _) MeasurableSet.univ).const_mul _

private theorem integralPairing_univ_finsetSum_smul_left {μ : Measure X} {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (u : ι → Lp ℝ p μ) (y : Lp ℝ q μ) :
    integralPairing μ Set.univ ((∑ k : ι, r k • u k : Lp ℝ p μ) : X → ℝ) y =
      ∑ k : ι, r k * integralPairing μ Set.univ (u k) y := by
  have : q.HolderConjugate p := hpq.symm
  rw [integralPairing_comm, integralPairing_univ_finsetSum_smul_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integralPairing_comm]

private theorem precomp_injective {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    Function.Injective (fun T : E →L[𝕜] E ↦
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E)) := fun S T hST ↦
  ContinuousLinearMap.ext fun x ↦ by
    by_contra hne
    have hnorm : ‖S x - T x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨g, -, hg⟩ := exists_dual_vector 𝕜 (S x - T x) hnorm
    have h0 : g (S x - T x) = 0 := by
      have hdiff := DFunLike.congr_fun (DFunLike.congr_fun hST g) x
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at hdiff
      rw [map_sub, hdiff, sub_self]
    rw [hg] at h0; exact hnorm (RCLike.ofReal_eq_zero.1 h0)

private theorem precomp_aeval {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] E) (F : Polynomial 𝕜) :
    (ContinuousLinearMap.precomp 𝕜 (Polynomial.aeval A F) :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
      Polynomial.aeval
        (ContinuousLinearMap.precomp 𝕜 A : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) F := by
  have hpow : ∀ n : ℕ,
      (ContinuousLinearMap.precomp 𝕜 (A ^ n) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
        (ContinuousLinearMap.precomp 𝕜 A : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ^ n := by
    intro n; induction n with
    | zero => ext g x; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ]; ext g x
      simpa only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        mul_apply_eq_comp] using DFunLike.congr_fun (DFunLike.congr_fun ih (g.comp A)) x
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]; ext g x
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := DFunLike.congr_fun (DFunLike.congr_fun (hpow k) g) x
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at hk
  rw [map_smul, smul_eq_mul, hk]

/-- Banach-dual adjoint equivalence (Remark 2): for bounded linear operators `A, B` on any normed
space `E`, `A * B = B * F(A)` holds if and only if the Banach-dual adjoints
`A^* = ContinuousLinearMap.precomp 𝕜 A` and `B^* = ContinuousLinearMap.precomp 𝕜 B` satisfy the
reciprocal relation `B^* * A^* = F(A^*) * B^*`. -/
theorem mul_eq_mul_aeval_iff_dualMap {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A B : E →L[𝕜] E) (F : Polynomial 𝕜) :
    A * B = B * Polynomial.aeval A F ↔
      (ContinuousLinearMap.precomp 𝕜 B : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) *
          ContinuousLinearMap.precomp 𝕜 A =
        Polynomial.aeval
            (ContinuousLinearMap.precomp 𝕜 A : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) F *
          ContinuousLinearMap.precomp 𝕜 B := by
  have hmul : ∀ S T : E →L[𝕜] E,
      (ContinuousLinearMap.precomp 𝕜 (S * T) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) *
          ContinuousLinearMap.precomp 𝕜 S := fun _ _ ↦ by ext g x; rfl
  rw [← precomp_injective (𝕜 := 𝕜) (E := E).eq_iff, hmul A B, hmul B (Polynomial.aeval A F),
    precomp_aeval]

/-- Transposed kernel pairing on `Lᵖ` / `L^q` (Remark 2): for a finite-rank separable-kernel
operator `A = separableKernelCLM hG ha hc` on `Lp ℝ p μ` (with kernel
`k(t, s) = ∑ i, a i t * G.indicator (c i) s`), the transposed operator
`A_trans = separableKernelCLM MeasurableSet.univ (fun i ↦ G.indicator (c i)) ...` with kernel
`k*(t, s) = k(s, t)` satisfies
`integralPairing μ univ (A x) y = integralPairing μ univ x (A_trans y)` for all `x, y`. -/
theorem integralPairing_separableKernelCLM_left {μ : Measure X} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {ι : Type*} [Fintype ι]
    {G : Set X} (hG : MeasurableSet G) {a c : ι → X → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (x : Lp ℝ p μ) (y : Lp ℝ q μ) :
    integralPairing μ Set.univ (separableKernelCLM hG ha hc x) y =
      integralPairing μ Set.univ x
        (separableKernelCLM MeasurableSet.univ
          (fun i ↦ (memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i))
          (fun i ↦ (ha i).restrict Set.univ) y) := by
  have hc_ind : ∀ i, MemLp (G.indicator (c i)) q μ := fun i ↦
    (memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i)
  rw [separableKernelCLM_apply, integralPairing_comm (μ := μ) (Λ := Set.univ) (v := y),
    integralPairing_finsetSum_smul MeasurableSet.univ ((Lp.memLp y).restrict Set.univ) _ ha,
    separableKernelCLM_apply,
    integralPairing_finsetSum_smul MeasurableSet.univ ((Lp.memLp x).restrict Set.univ) _ hc_ind]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integralPairing_eq_integral_indicator hG, integralPairing_def, Measure.restrict_univ,
    ← setIntegral_univ, mul_comm]; rfl

private theorem integralPairing_separableKernelCLM_pow_left {μ : Measure X} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {ι : Type*} [Fintype ι]
    {G : Set X} (hG : MeasurableSet G) {a c : ι → X → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (n : ℕ) (x : Lp ℝ p μ) (y : Lp ℝ q μ) :
    integralPairing μ Set.univ ((separableKernelCLM hG ha hc ^ n) x) y =
      integralPairing μ Set.univ x
        ((separableKernelCLM MeasurableSet.univ
          (fun i ↦ (memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i))
          (fun i ↦ (ha i).restrict Set.univ) ^ n) y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp,
      integralPairing_separableKernelCLM_left, ih]

private theorem integralPairing_aeval_separableKernelCLM_left {μ : Measure X} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] {ι : Type*} [Fintype ι]
    {G : Set X} (hG : MeasurableSet G) {a c : ι → X → ℝ}
    (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    (F : Polynomial ℝ) (x : Lp ℝ p μ) (y : Lp ℝ q μ) :
    integralPairing μ Set.univ (Polynomial.aeval (separableKernelCLM hG ha hc) F x) y =
      integralPairing μ Set.univ x
        (Polynomial.aeval
          (separableKernelCLM MeasurableSet.univ
            (fun i ↦ (memLp_indicator_iff_restrict hG.nullMeasurableSet).2 (hc i))
            (fun i ↦ (ha i).restrict Set.univ)) F y) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [smul_apply]
  rw [integralPairing_univ_finsetSum_smul_left, integralPairing_univ_finsetSum_smul_right]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integralPairing_separableKernelCLM_pow_left]

private theorem toDual_apply_eq_integralPairing {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (y : Lp ℝ q μ) (x : Lp ℝ p μ) :
    Lp.toDual ℝ μ q p y x = integralPairing μ Set.univ x y := by
  rw [Lp.toDual_apply, integralPairing_def, setIntegral_univ]
  exact integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)

/-- Transposed-kernel equivalence (Remark 2): for separable-kernel operators `A, B` on `Lp ℝ p μ`
and their transposed-kernel operators `A_trans, B_trans` on `Lp ℝ q μ`, `A * B = B * F(A)` holds
if and only if `B_trans * A_trans = F(A_trans) * B_trans`. -/
theorem mul_eq_mul_aeval_iff_transposedKernel {μ : Measure X} [SigmaFinite μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G_A G_B : Set X} (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G_A))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G_B))
    (F : Polynomial ℝ) :
    separableKernelCLM hG_A ha hc * separableKernelCLM hG_B hb he =
        separableKernelCLM hG_B hb he *
          Polynomial.aeval (separableKernelCLM hG_A ha hc) F ↔
      separableKernelCLM MeasurableSet.univ
          (fun j ↦ (memLp_indicator_iff_restrict hG_B.nullMeasurableSet).2 (he j))
          (fun j ↦ (hb j).restrict Set.univ) *
        separableKernelCLM MeasurableSet.univ
          (fun i ↦ (memLp_indicator_iff_restrict hG_A.nullMeasurableSet).2 (hc i))
          (fun i ↦ (ha i).restrict Set.univ) =
        Polynomial.aeval
          (separableKernelCLM MeasurableSet.univ
            (fun i ↦ (memLp_indicator_iff_restrict hG_A.nullMeasurableSet).2 (hc i))
            (fun i ↦ (ha i).restrict Set.univ)) F *
        separableKernelCLM MeasurableSet.univ
          (fun j ↦ (memLp_indicator_iff_restrict hG_B.nullMeasurableSet).2 (he j))
          (fun j ↦ (hb j).restrict Set.univ) := by
  let A := separableKernelCLM hG_A ha hc
  let B := separableKernelCLM hG_B hb he
  let A_trans := separableKernelCLM MeasurableSet.univ
    (fun i ↦ (memLp_indicator_iff_restrict hG_A.nullMeasurableSet).2 (hc i))
    (fun i ↦ (ha i).restrict Set.univ)
  let B_trans := separableKernelCLM MeasurableSet.univ
    (fun j ↦ (memLp_indicator_iff_restrict hG_B.nullMeasurableSet).2 (he j))
    (fun j ↦ (hb j).restrict Set.univ)
  have hpair_lhs : ∀ (x : Lp ℝ p μ) (y : Lp ℝ q μ),
      integralPairing μ Set.univ ((A * B) x) y =
        integralPairing μ Set.univ x ((B_trans * A_trans) y) := fun x y ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      integralPairing_separableKernelCLM_left, integralPairing_separableKernelCLM_left]
  have hpair_rhs : ∀ (x : Lp ℝ p μ) (y : Lp ℝ q μ),
      integralPairing μ Set.univ ((B * Polynomial.aeval A F) x) y =
        integralPairing μ Set.univ x ((Polynomial.aeval A_trans F * B_trans) y) := fun x y ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      integralPairing_separableKernelCLM_left, integralPairing_aeval_separableKernelCLM_left]
  have : q.HolderConjugate p := hpq.symm
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun y ↦ (Lp.toDual ℝ μ q p).injective ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [toDual_apply_eq_integralPairing, toDual_apply_eq_integralPairing,
      ← hpair_lhs, ← hpair_rhs, h]
  · intro h
    refine ContinuousLinearMap.ext fun x ↦ (Lp.toDual ℝ μ p q).injective ?_
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [toDual_apply_eq_integralPairing, toDual_apply_eq_integralPairing,
      integralPairing_comm, integralPairing_comm (u := y), hpair_lhs, hpair_rhs, h]

end AdjointAndTransposedKernel

section CompositionAndCommutator

variable {X : Type*} [MeasurableSpace X]

/-- Almost-everywhere integral formula for the composition `(A * B) x` when `A` and `B` are
finite-rank separable-kernel operators on `G` (Proposition 1). -/
theorem coeFn_mul_separableKernelCLM {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G : Set X} (hG : MeasurableSet G)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    (separableKernelCLM hG ha hc * separableKernelCLM hG hb he) x =ᵐ[μ] fun t ↦
      ∫ s in G, (∑ k : ι_B, ∑ m : ι_A,
        a m t * integralPairing μ G (b k) (c m) * e k s) * x s ∂μ := by
  let aAB : ι_B → X → ℝ := fun k t ↦ ∑ m : ι_A, integralPairing μ G (b k) (c m) * a m t
  have haAB : ∀ k, MemLp (aAB k) p μ := fun k ↦ by
    simpa only [aAB, Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun m _ ↦ (ha m).const_mul _
  have hAB : separableKernelCLM hG ha hc * separableKernelCLM hG hb he =
      separableKernelCLM hG haAB he := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [separableKernelCLM_mul_apply, separableKernelCLM_apply]
    have htoLp : ∀ k : ι_B, (haAB k).toLp (aAB k) =
        ∑ m : ι_A, integralPairing μ G (b k) (c m) • (ha m).toLp (a m) :=
      fun k ↦ toLp_finsetSum_smul (fun m ↦ integralPairing μ G (b k) (c m)) ha (haAB k)
    simp_rw [htoLp, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [integralPairing_comm (μ := μ) (Λ := G) (u := c m) (v := b k), mul_comm]
  rw [hAB]; filter_upwards [coeFn_separableKernelCLM hG haAB he x] with t ht
  rw [ht]; congr 1; ext s; congr 1; simp only [aAB, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

private theorem integrableOn_double_sum_mul {μ : Measure X}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {G : Set X} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w : ι₁ → ι₂ → ℝ) {f : ι₁ → X → ℝ} (hf : ∀ i, MemLp (f i) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    IntegrableOn (fun s ↦ (∑ i : ι₁, ∑ j : ι₂, w i j * f i s) * x s) G μ := by
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ by
    simpa only [mul_assoc] using (integrableOn_mul_of_memLp (hf i) (Lp.memLp x)).const_mul (w i j)

/-- Almost-everywhere integral formula for the commutator `(A * B - B * A) x` when `A` and `B`
are finite-rank separable-kernel operators on `G` (Proposition 1). -/
theorem coeFn_commutator_separableKernelCLM {μ : Measure X} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    {G : Set X} (hG : MeasurableSet G)
    {a c : ι_A → X → ℝ} (ha : ∀ i, MemLp (a i) p μ) (hc : ∀ i, MemLp (c i) q (μ.restrict G))
    {b e : ι_B → X → ℝ} (hb : ∀ j, MemLp (b j) p μ) (he : ∀ j, MemLp (e j) q (μ.restrict G))
    (x : Lp ℝ p μ) :
    (separableKernelCLM hG ha hc * separableKernelCLM hG hb he -
        separableKernelCLM hG hb he * separableKernelCLM hG ha hc) x =ᵐ[μ] fun t ↦
      ∫ s in G, (∑ k : ι_B, ∑ m : ι_A, a m t * integralPairing μ G (b k) (c m) * e k s -
        ∑ k : ι_B, ∑ i : ι_A, b k t * integralPairing μ G (e k) (a i) * c i s) * x s ∂μ := by
  filter_upwards [Lp.coeFn_sub
      ((separableKernelCLM hG ha hc * separableKernelCLM hG hb he) x)
      ((separableKernelCLM hG hb he * separableKernelCLM hG ha hc) x),
    coeFn_mul_separableKernelCLM hG ha hc hb he x,
    coeFn_mul_separableKernelCLM hG hb he ha hc x] with t hsub htAB htBA
  rw [sub_apply, hsub, Pi.sub_apply, htAB, htBA]
  have h1 : IntegrableOn
      (fun s ↦ (∑ k : ι_B, ∑ m : ι_A, a m t * integralPairing μ G (b k) (c m) * e k s) * x s)
      G μ := by
    have h := integrableOn_double_sum_mul (fun k m ↦ a m t * integralPairing μ G (b k) (c m)) he x
    simpa only [mul_assoc] using h
  have h2 : IntegrableOn
      (fun s ↦ (∑ m : ι_A, ∑ k : ι_B, b k t * integralPairing μ G (a m) (e k) * c m s) * x s)
      G μ := by
    have h := integrableOn_double_sum_mul (fun m k ↦ b k t * integralPairing μ G (a m) (e k)) hc x
    simpa only [mul_assoc] using h
  rw [← integral_sub h1 h2]; refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only; rw [← sub_mul]; congr 1; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [integralPairing_comm]

end CompositionAndCommutator

section NonVacuityWitness

private noncomputable def witnessU1 : ℝ → ℝ := (Set.Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ 1
private noncomputable def witnessU2 : ℝ → ℝ := (Set.Icc (1 / 2 : ℝ) 1).indicator fun _ ↦ 1
private theorem memLp_witnessU1 : MemLp witnessU1 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 measurableSet_Ico.nullMeasurableSet 1 (.inr (by simp [Real.volume_Ico]))
private theorem memLp_witnessU2 : MemLp witnessU2 2 (volume : Measure ℝ) :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (.inr (by simp [Real.volume_Icc]))

private noncomputable def witnessA : Fin 2 → ℝ → ℝ := ![witnessU1, witnessU2]
private noncomputable def witnessC : Fin 2 → ℝ → ℝ :=
  ![fun t ↦ 2 * witnessU1 t, fun t ↦ 4 * witnessU2 t]
private noncomputable def witnessB : Fin 1 → ℝ → ℝ := ![witnessU1]
private noncomputable def witnessE : Fin 1 → ℝ → ℝ := ![fun t ↦ 2 * witnessU2 t]

private theorem ha_witness : ∀ i : Fin 2, MemLp (witnessA i) 2 (volume : Measure ℝ)
  | 0 => memLp_witnessU1 | 1 => memLp_witnessU2
private theorem hc_witness :
    ∀ i : Fin 2, MemLp (witnessC i) 2 ((volume : Measure ℝ).restrict (Set.Icc 0 1))
  | 0 => (memLp_witnessU1.const_mul 2).restrict _ | 1 => (memLp_witnessU2.const_mul 4).restrict _
private theorem hb_witness : ∀ j : Fin 1, MemLp (witnessB j) 2 (volume : Measure ℝ)
  | 0 => memLp_witnessU1
private theorem he_witness :
    ∀ j : Fin 1, MemLp (witnessE j) 2 ((volume : Measure ℝ).restrict (Set.Icc 0 1))
  | 0 => (memLp_witnessU2.const_mul 2).restrict _

/-- Non-zero integral operator `A` on `L²(ℝ, volume)` supported on `[0, 1]`. -/
noncomputable def witnessOperatorA :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  separableKernelCLM measurableSet_Icc ha_witness hc_witness

/-- Non-zero integral operator `B` on `L²(ℝ, volume)` supported on `[0, 1]`. -/
noncomputable def witnessOperatorB :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  separableKernelCLM measurableSet_Icc hb_witness he_witness

private theorem pairing_ind_sub {G S : Set ℝ} (hG : MeasurableSet G) (hSG : S ⊆ G)
    (hS : MeasurableSet S) {c : ℝ} (hvol : volume.real S = c) :
    integralPairing (volume : Measure ℝ) G (S.indicator fun _ ↦ 1) (S.indicator fun _ ↦ 1) = c := by
  rw [integralPairing_def, ← integral_indicator hG]
  have heq : G.indicator (fun t ↦ S.indicator (fun _ ↦ (1 : ℝ)) t *
      S.indicator (fun _ ↦ (1 : ℝ)) t) = S.indicator fun _ ↦ 1 := by
    ext t; by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem (hSG ht), Set.indicator_of_mem ht, mul_one]
    · simp [ht]
  rw [heq, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, hvol]

private theorem pairing_u1_u1 :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) witnessU1 witnessU1 = 1 / 2 :=
  pairing_ind_sub measurableSet_Icc
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num)))
    measurableSet_Ico (by simp [Measure.real, Real.volume_Ico])
private theorem pairing_u2_u2 :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) witnessU2 witnessU2 = 1 / 2 :=
  pairing_ind_sub measurableSet_Icc (Set.Icc_subset_Icc_left (by norm_num)) measurableSet_Icc
    (by simp [Measure.real, Real.volume_Icc]; norm_num)
private theorem pairing_u1_u2 :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) witnessU1 witnessU2 = 0 := by
  rw [integralPairing_def]
  have hzero : (fun t ↦ witnessU1 t * witnessU2 t) = fun _ ↦ 0 := by
    ext t; dsimp [witnessU1, witnessU2]
    by_cases h1 : t ∈ Set.Ico (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_notMem (s := Set.Icc (1 / 2 : ℝ) 1) fun h2 ↦ by linarith [h1.2, h2.1],
        mul_zero]
    · rw [Set.indicator_of_notMem (s := Set.Ico (0 : ℝ) (1 / 2)) h1, zero_mul]
  rw [hzero, integral_zero]

private theorem pairing_witnessB_witnessC (j : Fin 2) :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) (witnessB 0) (witnessC j) =
      if j = 0 then 1 else 0 := by
  fin_cases j <;>
    simp [witnessB, witnessC, integralPairing_smul_right, pairing_u1_u1, pairing_u1_u2]

private theorem pairing_witnessE_witnessA (i : Fin 2) :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) (witnessE 0) (witnessA i) =
      if i = 0 then 0 else 1 := by
  fin_cases i
  · change integralPairing volume (Set.Icc 0 1) (fun t ↦ 2 * witnessU2 t) witnessU1 = 0
    rw [integralPairing_smul_left, integralPairing_comm, pairing_u1_u2, mul_zero]
  · change integralPairing volume (Set.Icc 0 1) (fun t ↦ 2 * witnessU2 t) witnessU2 = 1
    rw [integralPairing_smul_left, pairing_u2_u2]; norm_num

private theorem pairing_witnessA_witnessC (i j : Fin 2) :
    integralPairing (volume : Measure ℝ) (Set.Icc 0 1) (witnessA i) (witnessC j) =
      if i = j then (if i = 0 then 1 else 2) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessC, integralPairing_smul_right, pairing_u1_u1, pairing_u1_u2,
      pairing_u2_u2, integralPairing_comm]; norm_num

private theorem witnessOperatorA_apply_u1 :
    witnessOperatorA (memLp_witnessU1.toLp witnessU1) = memLp_witnessU1.toLp witnessU1 := by
  rw [witnessOperatorA, separableKernelCLM_apply, Fin.sum_univ_two,
    integralPairing_congr_ae .rfl (ae_restrict_of_ae memLp_witnessU1.coeFn_toLp),
    integralPairing_congr_ae .rfl (ae_restrict_of_ae memLp_witnessU1.coeFn_toLp),
    integralPairing_comm (μ := volume) (Λ := Set.Icc 0 1) (u := witnessC 0),
    integralPairing_comm (μ := volume) (Λ := Set.Icc 0 1) (u := witnessC 1)]
  change integralPairing volume (Set.Icc 0 1) (witnessB 0) (witnessC 0) •
      (ha_witness 0).toLp (witnessA 0) +
    integralPairing volume (Set.Icc 0 1) (witnessB 0) (witnessC 1) •
      (ha_witness 1).toLp (witnessA 1) = _
  simp [pairing_witnessB_witnessC]; rfl

private theorem witnessOperatorA_apply_u2 :
    witnessOperatorA (memLp_witnessU2.toLp witnessU2) =
      (2 : ℝ) • memLp_witnessU2.toLp witnessU2 := by
  rw [witnessOperatorA, separableKernelCLM_apply, Fin.sum_univ_two,
    integralPairing_congr_ae .rfl (ae_restrict_of_ae memLp_witnessU2.coeFn_toLp),
    integralPairing_congr_ae .rfl (ae_restrict_of_ae memLp_witnessU2.coeFn_toLp),
    integralPairing_comm (μ := volume) (Λ := Set.Icc 0 1) (u := witnessC 0),
    integralPairing_comm (μ := volume) (Λ := Set.Icc 0 1) (u := witnessC 1)]
  change integralPairing volume (Set.Icc 0 1) (witnessA 1) (witnessC 0) •
      (ha_witness 0).toLp (witnessA 0) +
    integralPairing volume (Set.Icc 0 1) (witnessA 1) (witnessC 1) •
      (ha_witness 1).toLp (witnessA 1) = _
  simp [pairing_witnessA_witnessC]; rfl

private theorem witnessOperatorB_apply_u2 :
    witnessOperatorB (memLp_witnessU2.toLp witnessU2) = memLp_witnessU1.toLp witnessU1 := by
  rw [witnessOperatorB, separableKernelCLM_apply, Fin.sum_univ_one,
    integralPairing_congr_ae .rfl (ae_restrict_of_ae memLp_witnessU2.coeFn_toLp)]
  change integralPairing volume (Set.Icc 0 1) (witnessE 0) (witnessA 1) •
      (hb_witness 0).toLp (witnessB 0) = _
  simp [pairing_witnessE_witnessA]; rfl

private theorem witnessU1_toLp_ne_zero : memLp_witnessU1.toLp witnessU1 ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun u : Lp ℝ 2 volume ↦ integralPairing volume (Set.Icc 0 1) u witnessU1) h0
  rw [integralPairing_congr_ae (ae_restrict_of_ae memLp_witnessU1.coeFn_toLp) .rfl,
    integralPairing_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume)) .rfl] at h
  change _ = integralPairing volume (Set.Icc 0 1) (fun _ ↦ 0) witnessU1 at h
  rw [integralPairing_zero_left, pairing_u1_u1] at h; norm_num at h

/-- `witnessOperatorA ≠ 0` on `L²(ℝ, volume)`. -/
theorem witnessOperatorA_ne_zero : witnessOperatorA ≠ 0 := fun h0 ↦ by
  have hx := DFunLike.congr_fun h0 (memLp_witnessU1.toLp witnessU1)
  rw [zero_apply, witnessOperatorA_apply_u1] at hx; exact witnessU1_toLp_ne_zero hx

/-- `witnessOperatorB ≠ 0` on `L²(ℝ, volume)`. -/
theorem witnessOperatorB_ne_zero : witnessOperatorB ≠ 0 := fun h0 ↦ by
  have hx := DFunLike.congr_fun h0 (memLp_witnessU2.toLp witnessU2)
  rw [zero_apply, witnessOperatorB_apply_u2] at hx; exact witnessU1_toLp_ne_zero hx

/-- `witnessOperatorA` and `witnessOperatorB` do not commute. -/
theorem witnessOperators_not_commute :
    witnessOperatorA * witnessOperatorB ≠ witnessOperatorB * witnessOperatorA := fun hcomm ↦ by
  have hx := DFunLike.congr_fun hcomm (memLp_witnessU2.toLp witnessU2)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, witnessOperatorB_apply_u2, witnessOperatorA_apply_u1,
    witnessOperatorA_apply_u2, map_smul, witnessOperatorB_apply_u2] at hx
  have hsub := sub_eq_zero.2 hx.symm
  rw [two_smul, add_sub_cancel_right] at hsub; exact witnessU1_toLp_ne_zero hsub

private theorem sum_fin2_fun {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ i : Fin 2 → α, f i = ∑ x : α, ∑ y : α, f ![x, y] := by
  let e : α × α ≃ (Fin 2 → α) :=
    ⟨fun p ↦ ![p.1, p.2], fun g ↦ (g 0, g 1), fun _ ↦ rfl, fun g ↦ by ext k; fin_cases k <;> rfl⟩
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl)).symm

/-- Non-vacuity witness for `aeval_mul_eq_mul_aeval_separableKernelCLM_iff`: on `(ℝ, volume)`
for `p = 2`, the non-zero non-commuting operators `witnessOperatorA` and `witnessOperatorB` on
`[0, 1]` satisfy `H(A) * B = B * F(A)` for `H(X) = X` and `F(X) = (1 / 4) * X ^ 2`. -/
theorem witnessOperators_polynomial_covariance :
    Polynomial.aeval witnessOperatorA (Polynomial.X : Polynomial ℝ) * witnessOperatorB =
      witnessOperatorB *
        Polynomial.aeval witnessOperatorA (Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2) := by
  rw [Polynomial.aeval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
  dsimp only [witnessOperatorA, witnessOperatorB]
  rw [mul_eq_smul_mul_pow_separableKernelCLM_iff measurableSet_Icc measurableSet_Icc
    ha_witness hc_witness hb_witness he_witness (1 / 4 : ℝ) 1]
  refine ⟨ae_of_all _ fun z ↦ ?_, by simp, by simp⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two, sum_fin2_fun]
  simp only [Fin.sum_univ_two, pairing_witnessB_witnessC, pairing_witnessE_witnessA,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero]
  have kw10 :
      kernelPathWeight (volume : Measure ℝ) (Set.Icc 0 1) witnessA witnessC ![1, 0] = 0 := by
    rw [kernelPathWeight_def, Fin.prod_univ_one]; simp [pairing_witnessA_witnessC]
  have kw11 :
      kernelPathWeight (volume : Measure ℝ) (Set.Icc 0 1) witnessA witnessC ![1, 1] = 2 := by
    rw [kernelPathWeight_def, Fin.prod_univ_one]; simp [pairing_witnessA_witnessC]
  rw [kw10, kw11]; simp [witnessA, witnessB, witnessC, witnessE]; ring

private theorem prop1_pairing_aux (s : Set ℝ) (hs : MeasurableSet s)
    (h1 : s ⊆ Set.Icc (0 : ℝ) 2) {c : ℝ} (hvol : volume.real s = c) :
    integralPairing (volume : Measure ℝ) s
      ((Set.Icc (0 : ℝ) 2).indicator fun _ ↦ 1) ((Set.Icc (0 : ℝ) 2).indicator fun _ ↦ 1) =
      c := by
  have hc : (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume.restrict s]
      (s.indicator fun _ ↦ 1) :=
    (ae_restrict_mem hs).mono fun t ht ↦ by
      rw [Set.indicator_of_mem (h1 ht), Set.indicator_of_mem ht]
  rw [integralPairing_congr_ae hc hc]; exact pairing_ind_sub hs Set.Subset.rfl hs hvol

/-- Counterexample showing that if two separable-kernel operators `A` and `B` integrate over
`G = G_A ∩ G_B` while the composition formula replaces the inner pairing `Q_G(b, c)` by
`Q_{G_A}(b, c)`, the resulting formula fails when `G_A ≠ G_B` (`G_A = [0, 2]`, `G_B = [0, 1]`,
`G = [0, 1]`). -/
theorem prop1_literal_counterexample :
    ∃ (G_A G_B : Set ℝ) (hG_A : MeasurableSet G_A) (hG_B : MeasurableSet G_B)
      (a c : Fin 1 → ℝ → ℝ) (ha : ∀ i, MemLp (a i) 2 (volume : Measure ℝ))
      (hc : ∀ i, MemLp (c i) 2 ((volume : Measure ℝ).restrict (G_A ∩ G_B)))
      (b e : Fin 1 → ℝ → ℝ) (hb : ∀ j, MemLp (b j) 2 (volume : Measure ℝ))
      (he : ∀ j, MemLp (e j) 2 ((volume : Measure ℝ).restrict (G_A ∩ G_B)))
      (x : Lp ℝ 2 (volume : Measure ℝ)),
      let G := G_A ∩ G_B; let hG := hG_A.inter hG_B
      let A := separableKernelCLM hG ha hc; let B := separableKernelCLM hG hb he
      A ≠ 0 ∧ B ≠ 0 ∧ integralPairing volume G (b 0) (c 0) = 1 ∧
      integralPairing volume G_A (b 0) (c 0) = 2 ∧
      ¬ ((A * B) x =ᵐ[volume] fun t ↦ ∫ s in G,
        (∑ k : Fin 1, ∑ m : Fin 1, a m t * integralPairing volume G_A (b k) (c m) * e k s) *
          x s ∂volume) := by
  let G_A : Set ℝ := Set.Icc 0 2; let G_B : Set ℝ := Set.Icc 0 1; let G : Set ℝ := G_A ∩ G_B
  have hG_A : MeasurableSet G_A := measurableSet_Icc
  have hG_B : MeasurableSet G_B := measurableSet_Icc
  have hG : MeasurableSet G := hG_A.inter hG_B
  let f : ℝ → ℝ := G_A.indicator fun _ ↦ 1
  have hf : MemLp f 2 (volume : Measure ℝ) :=
    memLp_indicator_const 2 hG_A.nullMeasurableSet 1 (.inr (by simp [G_A, Real.volume_Icc]))
  let a : Fin 1 → ℝ → ℝ := fun _ ↦ f
  have hc : ∀ i, MemLp (a i) 2 ((volume : Measure ℝ).restrict G) := fun _ ↦ hf.restrict G
  have hμG : volume G ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt (by simp [G_B, Real.volume_Icc])).ne
  let x : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hG hμG 1
  let A := separableKernelCLM hG (fun _ ↦ hf) hc
  refine ⟨G_A, G_B, hG_A, hG_B, a, a, (fun _ ↦ hf), hc, a, a, (fun _ ↦ hf), hc, x, ?_⟩
  have hpairGA : integralPairing (volume : Measure ℝ) G_A f f = 2 :=
    pairing_ind_sub hG_A Set.Subset.rfl hG_A (by simp [G_A, Measure.real, Real.volume_Icc])
  have hpairG : integralPairing (volume : Measure ℝ) G f f = 1 :=
    prop1_pairing_aux G hG Set.inter_subset_left (by
      rw [show G = G_B from Set.inter_eq_right.2 fun _ h ↦ ⟨h.1, by linarith [h.2]⟩]
      simp [G_B, Measure.real, Real.volume_Icc])
  have hpair_x : integralPairing (volume : Measure ℝ) G f x = 1 := by
    have hcoe : (x : ℝ → ℝ) =ᵐ[volume.restrict G] f :=
      (ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := hG) (hμs := hμG)
        (c := (1 : ℝ)))).mp <| (ae_restrict_mem hG).mono fun t htG ht ↦ by
        rw [ht, Set.indicator_of_mem htG]
        exact (Set.indicator_of_mem htG.1 (f := fun _ ↦ (1 : ℝ))).symm
    rw [integralPairing_congr_ae .rfl hcoe, hpairG]
  have hAx : A x = hf.toLp f := by
    rw [separableKernelCLM_apply, Fin.sum_univ_one]
    change integralPairing volume G f x • hf.toLp f = hf.toLp f; rw [hpair_x, one_smul]
  have hf_ne_zero : hf.toLp f ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : Lp ℝ 2 volume ↦ integralPairing volume G_A u f) h0
    rw [integralPairing_congr_ae (ae_restrict_of_ae hf.coeFn_toLp) .rfl,
      integralPairing_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume)) .rfl] at h
    change _ = integralPairing volume G_A (fun _ ↦ 0) f at h
    rw [integralPairing_zero_left, hpairGA] at h; norm_num at h
  have hAne : A ≠ 0 := fun h0 ↦ by
    have hx := DFunLike.congr_fun h0 x; rw [zero_apply, hAx] at hx; exact hf_ne_zero hx
  refine ⟨hAne, hAne, hpairG, hpairGA, fun hAE ↦ ?_⟩
  have hABx : (A * A) x = hf.toLp f := by
    rw [mul_apply_eq_comp, hAx, separableKernelCLM_apply, Fin.sum_univ_one]
    change integralPairing volume G f (hf.toLp f) • hf.toLp f = hf.toLp f
    rw [integralPairing_congr_ae .rfl (ae_restrict_of_ae hf.coeFn_toLp), hpairG, one_smul]
  have hrhs_ae : (fun t ↦ ∫ s in G, (∑ k : Fin 1, ∑ m : Fin 1,
      a m t * integralPairing volume G_A (a k) (a m) * a k s) * x s ∂volume) =
      fun t ↦ 2 * f t := funext fun t ↦ by
    simp only [Fin.sum_univ_one, a, hpairGA]
    rw [show (fun s ↦ (f t * 2 * f s) * x s) = fun s ↦ (2 * f t) * (f s * x s) from
      funext fun s ↦ by ring, integral_const_mul, ← integralPairing_def, hpair_x, mul_one]
  have hf_ae : (fun t ↦ f t) =ᵐ[volume] fun t ↦ 2 * f t :=
    hf.coeFn_toLp.symm.trans ((hABx ▸ hAE).trans (ae_of_all _ fun t ↦ congrFun hrhs_ae t))
  have hmem : ∃ t ∈ G_A, f t = 2 * f t := by
    by_contra hno; push Not at hno
    exact (by simp [G_A, Real.volume_Icc] : 0 < volume G_A).ne'
      (measure_mono_null (fun t ht ↦ hno t ht) (ae_iff.1 hf_ae))
  obtain ⟨t, ht, hft⟩ := hmem
  rw [show f t = 1 from Set.indicator_of_mem ht _] at hft; norm_num at hft

end NonVacuityWitness

end Papers.arxiv_2305_09851
