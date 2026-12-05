module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Counting subtrees of the
   branching process tree by the number of leaves", arXiv:2305.03690v1,
   https://arxiv.org/abs/2305.03690. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2305_03690.GeneratingIdentities

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Papers.arxiv_2305_03690.SecondMoment

/-!
# Bivariate Vertex–Leaf Generating Function and Equations `(5)`–`(8)`

Formalizes Section 4 (`main.tex`, lines 235–278) of Boris Pittel,
"Counting subtrees of the branching process tree by the number of leaves" (`arXiv:2305.03690v1`):
$g(y, \ell)$, $G(y, x)$, the repaired unary-chain formula for $g(y, 1)$, the leaf-count branching
recursion, `\eqref{5}`, analytic continuation in $y$ on `Metric.ball 0 y₀` (`1 < y₀`) for critical
offspring laws with $p_0 > 0$ and `‖x‖ < 1`, `\eqref{6}`, `\eqref{7}`, and the bridge to
`\eqref{8}`.

## Main declarations

- `Papers.arxiv_2305_03690.treeVertexLeafGenFun`, `bivariateVertexLeafGenFun`,
  `treeVertexLeafGenFun_one`, `treeVertexLeafGenFun_branch`, `bivariateVertexLeafGenFun_eq`.
- `Papers.arxiv_2305_03690.exists_analytic_disk_bivariateVertexLeafGenFun`,
  `analyticAt_bivariateVertexLeafGenFun_one`.
- `Papers.arxiv_2305_03690.deriv_bivariateVertexLeafGenFun_one_eq_tsum`,
  `iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_tsum`,
  `deriv_bivariateVertexLeafGenFun_one_eq`, `iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq`,
  `deriv_bivariateVertexLeafGenFun_one_eq_leafGenFun`,
  `iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_leafGenFun`,
  `eq_8_first_bivariate_series`, `eq_8_second_bivariate_series`.

## Formalization notes

- **Section 4 (`main.tex` line 235)**: the source writes $g(y, 1) = p_0 y$, omitting unary root
  chains when $p_1 > 0$; the exact formula is $g(y, 1) = p_0 y / (1 - p_1 y)$
  (`treeVertexLeafGenFun_one`).
-/

public section

namespace Papers.arxiv_2305_03690

open Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Shared Discrete-Measure, Fiber-Sum, and Product-Integral Helpers -/

private lemma summable_measureReal_mul_norm {α E : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] [NormedAddCommGroup E]
    {f : α → E} (hf : Integrable f P) :
    Summable fun x : α ↦ P.real {x} * ‖f x‖ := by
  have hfin : (∑' x : α, ENNReal.ofReal (P.real {x} * ‖f x‖)) < ⊤ := by
    have hc : (fun x ↦ ENNReal.ofReal (P.real {x} * ‖f x‖)) =
        fun x ↦ ENNReal.ofReal ‖f x‖ * P {x} := funext fun x ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    rw [hc]; simpa [hasFiniteIntegral_iff_norm, lintegral_countable'] using hf.2
  exact (ENNReal.summable_toReal hfin.ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (norm_nonneg (f x)))

private lemma summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] :
    Summable fun x : α ↦ P.real {x} := by
  simpa using summable_measureReal_mul_norm P (integrable_const (1 : ℝ))

private lemma integrable_of_summable_measureReal_norm {α E : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    [NormedAddCommGroup E] {f : α → E}
    (hf : Summable fun x : α ↦ P.real {x} * ‖f x‖) : Integrable f P := by
  refine ⟨.of_discrete, ?_⟩; rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hc : (fun x ↦ ENNReal.ofReal ‖f x‖ * P {x}) = fun x ↦ ENNReal.ofReal (P.real {x} * ‖f x‖) :=
    funext fun x ↦ by rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
  rw [hc, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hf]; exact ENNReal.ofReal_lt_top

private lemma setIntegral_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (S : Set α) [DecidablePred (· ∈ S)]
    (f : α → ℝ) (hf : Integrable (fun x ↦ if x ∈ S then f x else 0) P) :
    ∫ x in S, f x ∂P = ∑' x : α, if x ∈ S then P.real {x} * f x else 0 := by
  have hind : S.indicator f = fun x ↦ if x ∈ S then f x else 0 := funext fun x ↦ by
    simp [Set.indicator]
  have h1 := integral_countable (hind ▸ hf); rw [integral_indicator .of_discrete] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma fiber_tsum_aux {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (idx : α → ℕ) {w : α → E} (hw : Summable fun a ↦ ‖w a‖) :
    (Summable fun n : ℕ ↦ ∑' a : α, if idx a = n then w a else 0) ∧
      (∑' a : α, w a) = ∑' n : ℕ, ∑' a : α, if idx a = n then w a else 0 := by
  have hs : Summable fun p : (n : ℕ) × {a : α // idx a = n} ↦ w p.2.1 :=
    (Equiv.sigmaFiberEquiv idx).summable_iff.mpr hw.of_norm
  have hfib (n : ℕ) : (∑' a : {a : α // idx a = n}, w a.1) =
      ∑' a : α, if idx a = n then w a else 0 := by
    change (∑' a : {a : α | idx a = n}, w a.1) = _
    rw [tsum_subtype {a : α | idx a = n} w]; exact tsum_congr fun a ↦ by simp [Set.indicator]
  refine ⟨hs.sigma.congr hfib, ?_⟩
  rw [← (Equiv.sigmaFiberEquiv idx).tsum_eq w]
  change (∑' p : (n : ℕ) × {a : α // idx a = n}, w p.2.1) = _
  rw [hs.tsum_sigma' fun n ↦ hs.comp_injective (sigma_mk_injective (i := n))]
  exact tsum_congr hfib

private lemma tsum_prod_ite_eq_complex {α β : Type*} (f : α → ℕ) (g : β → ℕ)
    {w₁ : α → ℂ} {w₂ : β → ℂ} (hw₁ : Summable fun a ↦ ‖w₁ a‖)
    (hw₂ : Summable fun b ↦ ‖w₂ b‖) (ℓ : ℕ) :
    (∑' p : α × β, if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ ab ∈ Finset.antidiagonal ℓ,
        (∑' a : α, if f a = ab.1 then w₁ a else 0) *
          (∑' b : β, if g b = ab.2 then w₂ b else 0) := by
  have hterm (p : α × β) : (if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ ab ∈ Finset.antidiagonal ℓ,
        (if f p.1 = ab.1 then w₁ p.1 else 0) * (if g p.2 = ab.2 then w₂ p.2 else 0) := by
    by_cases htot : f p.1 + g p.2 = ℓ
    · rw [ite_eq_left htot, Finset.sum_eq_single (f p.1, g p.2)]
      · simp
      · rintro ⟨a, b⟩ _ hne; by_cases ha : f p.1 = a
        · simp [ha, show g p.2 ≠ b from fun hb ↦ hne (Prod.ext ha.symm hb.symm)]
        · simp [ha]
      · simp [htot]
    · rw [ite_eq_right htot]; refine (Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_).symm
      rw [Finset.mem_antidiagonal] at hab; by_cases ha : f p.1 = a
      · simp [ha, show g p.2 ≠ b from fun hb ↦ htot (by omega)]
      · simp [ha]
  have hs1 (m : ℕ) : Summable fun a : α ↦ ‖if f a = m then w₁ a else 0‖ :=
    hw₁.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun a ↦ by split_ifs <;> simp [norm_nonneg]
  have hs2 (m : ℕ) : Summable fun b : β ↦ ‖if g b = m then w₂ b else 0‖ :=
    hw₂.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun b ↦ by split_ifs <;> simp [norm_nonneg]
  have hprod (ab : ℕ × ℕ) : Summable fun p : α × β ↦
      (if f p.1 = ab.1 then w₁ p.1 else 0) * (if g p.2 = ab.2 then w₂ p.2 else 0) :=
    ((hs1 ab.1).mul_of_nonneg (hs2 ab.2) (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).of_norm_bounded fun p ↦ norm_mul_le _ _
  simp_rw [hterm]; rw [Summable.tsum_finsetSum fun ab _ ↦ hprod ab]
  exact Finset.sum_congr rfl fun ab _ ↦ (tsum_mul_tsum_of_summable_norm (hs1 ab.1) (hs2 ab.2)).symm

private lemma tsum_fin_prod_eq_pow {α E : Type*} [NormedCommRing E] [CompleteSpace E]
    {w : α → E} (hw : Summable fun a ↦ ‖w a‖) (k : ℕ) :
    (Summable fun F : Fin k → α ↦ ‖∏ i : Fin k, w (F i)‖) ∧
      (∑' F : Fin k → α, ∏ i : Fin k, w (F i)) = (∑' a : α, w a) ^ k := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩; rw [pow_zero, tsum_eq_single Fin.elim0]
    · simp
    · exact fun F hF ↦ absurd (Subsingleton.elim F Fin.elim0) hF
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)
    have hc (p : α × (Fin k → α)) : (∏ i, w (e p i)) = w p.1 * ∏ i, w (p.2 i) := by
      rw [Fin.prod_univ_succ]; rfl
    have hnorm : Summable fun p : α × (Fin k → α) ↦ ‖∏ i : Fin (k + 1), w (e p i)‖ :=
      (hw.mul_of_nonneg ih.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun p ↦ (hc p ▸ norm_mul_le _ _)
    refine ⟨e.summable_iff.mp hnorm, ?_⟩
    rw [← e.tsum_eq]; simp_rw [hc]; rw [← tsum_mul_tsum_of_summable_norm hw ih.1, ih.2, pow_succ']

private lemma integral_pi_fin_prod (μ : Measure ℕ) [IsProbabilityMeasure μ] {E : Type*}
    [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] (k : ℕ) {Φ : OrderedTree → E}
    (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    Integrable (fun F : Fin k → OrderedTree ↦ ∏ i : Fin k, Φ (F i))
        (Measure.pi fun _ ↦ terminalTreeLaw μ) ∧
      (∫ F : Fin k → OrderedTree, (∏ i : Fin k, Φ (F i))
          ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = (∫ T, Φ T ∂terminalTreeLaw μ) ^ k := by
  let P := terminalTreeLaw μ; let Pk := Measure.pi fun _ : Fin k ↦ P
  let w : OrderedTree → E := fun T ↦ P.real {T} • Φ T
  have hw_norm : Summable fun T : OrderedTree ↦ ‖w T‖ := (summable_measureReal_mul_norm P hΦ).congr
    fun T ↦ by rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  obtain ⟨hpk_norm, hpk_tsum⟩ := tsum_fin_prod_eq_pow hw_norm k
  have hprod_eq (F : Fin k → OrderedTree) :
      (∏ i : Fin k, w (F i)) = Pk.real {F} • ∏ i : Fin k, Φ (F i) := by
    simp only [w, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod, Pk, P]
    rw [← pi_terminalTreeLaw_real_singleton]
  have hF_int : Integrable (fun F : Fin k → OrderedTree ↦ ∏ i : Fin k, Φ (F i)) Pk :=
    integrable_of_summable_measureReal_norm Pk (hpk_norm.congr fun F ↦ by
      rw [hprod_eq F, norm_smul, Real.norm_of_nonneg measureReal_nonneg])
  refine ⟨hF_int, ?_⟩; rw [integral_countable hF_int, integral_countable hΦ]
  change (∑' F : Fin k → OrderedTree, Pk.real {F} • ∏ i : Fin k, Φ (F i)) = (∑' T, w T) ^ k
  simp_rw [← hprod_eq]; exact hpk_tsum

/-! ### 1. Bivariate Vertex–Leaf Generating Functions and Branching Equations -/

/-- Single-leaf-count vertex generating function
$g(y, \ell) = \mathbb{E}[y^V \mathbf{1}_{\{L = \ell\}}]$. -/
@[expose] noncomputable def treeVertexLeafGenFun (μ : Measure ℕ) (ℓ : ℕ) (y : ℂ) : ℂ :=
  ∑' T : OrderedTree,
    if T.leafCount = ℓ then ((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount else 0

/-- Definitional unfolding of `treeVertexLeafGenFun`. -/
theorem treeVertexLeafGenFun_def (μ : Measure ℕ) (ℓ : ℕ) (y : ℂ) :
    treeVertexLeafGenFun μ ℓ y = ∑' T : OrderedTree,
      if T.leafCount = ℓ then ((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount else 0 := rfl

/-- Every finite tree has at least one leaf, so `treeVertexLeafGenFun μ 0 y = 0`. -/
@[simp] theorem treeVertexLeafGenFun_zero (μ : Measure ℕ) (y : ℂ) :
    treeVertexLeafGenFun μ 0 y = 0 := by
  rw [treeVertexLeafGenFun_def]
  simp [show ∀ T : OrderedTree, T.leafCount ≠ 0 from fun T ↦ Nat.ne_of_gt T.leafCount_pos]

/-- Evaluating $g(y, \ell)$ at $y = 1$ yields the leaf-count probability $\mathbb{P}(L = \ell)$. -/
@[simp] theorem treeVertexLeafGenFun_eval_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ : ℕ) :
    treeVertexLeafGenFun μ ℓ 1 = ((leafProb μ ℓ : ℝ) : ℂ) := by
  have hint : Integrable (fun T : OrderedTree ↦
      if T.leafCount = ℓ then (1 : ℝ) else 0) (terminalTreeLaw μ) :=
    (integrable_const (1 : ℝ)).mono' .of_discrete (ae_of_all _ fun T ↦ by split_ifs <;> simp)
  have hmeas := setIntegral_eq_tsum_ite (terminalTreeLaw μ)
    {T : OrderedTree | T.leafCount = ℓ} (fun _ ↦ (1 : ℝ)) hint
  rw [setIntegral_const, smul_eq_mul, mul_one, ← leafProb_def] at hmeas
  rw [treeVertexLeafGenFun_def, hmeas, Complex.ofReal_tsum]
  exact tsum_congr fun T ↦ by by_cases hT : T.leafCount = ℓ <;> simp [hT]

/-- Bivariate vertex–leaf generating function
$G(y, x) = \sum_{\ell \ge 0} x^\ell g(y, \ell)$. -/
@[expose] noncomputable def bivariateVertexLeafGenFun (μ : Measure ℕ) (y x : ℂ) : ℂ :=
  ∑' ℓ : ℕ, x ^ ℓ * treeVertexLeafGenFun μ ℓ y

/-- Definitional unfolding of `bivariateVertexLeafGenFun`. -/
theorem bivariateVertexLeafGenFun_def (μ : Measure ℕ) (y x : ℂ) :
    bivariateVertexLeafGenFun μ y x = ∑' ℓ : ℕ, x ^ ℓ * treeVertexLeafGenFun μ ℓ y := rfl

/-- Evaluating $G(y, x)$ at $y = 1$ recovers the complex leaf generating function $f(x)$. -/
@[simp] theorem bivariateVertexLeafGenFun_eval_one_left (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x : ℂ) : bivariateVertexLeafGenFun μ 1 x = complexLeafGenFun μ x := by
  rw [bivariateVertexLeafGenFun_def, complexLeafGenFun_def]
  exact tsum_congr fun ℓ ↦ by rw [treeVertexLeafGenFun_eval_one, mul_comm]

private lemma integrable_pi_prod_vertexCount_of_norm_le_one (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (k ℓ : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    Integrable (fun F : Fin k → OrderedTree ↦
      if ∑ i : Fin k, (F i).leafCount = ℓ then ∏ i : Fin k, y ^ (F i).vertexCount else 0)
      (Measure.pi fun _ ↦ terminalTreeLaw μ) :=
  (integrable_const (1 : ℝ)).mono' .of_discrete (ae_of_all _ fun F ↦ by
    split_ifs
    · rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        simpa [norm_pow] using pow_le_one₀ (norm_nonneg y) hy
    · simp)

private lemma integral_pi_sum_leafCount_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k ℓ : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    (∫ F : Fin k → OrderedTree,
      (if ∑ i : Fin k, (F i).leafCount = ℓ then ∏ i : Fin k, y ^ (F i).vertexCount else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      PowerSeries.coeff ℓ (PowerSeries.mk (fun m ↦ treeVertexLeafGenFun μ m y) ^ k) := by
  induction k generalizing ℓ with
  | zero =>
    rw [integral_countable (integrable_pi_prod_vertexCount_of_norm_le_one μ 0 ℓ hy), pow_zero,
      PowerSeries.coeff_one, tsum_eq_single (Fin.elim0 : Fin 0 → OrderedTree)]
    · have huniv : ({Fin.elim0} : Set (Fin 0 → OrderedTree)) = Set.univ := by
        ext F; simp [Subsingleton.elim F Fin.elim0]
      have hp : (Measure.pi fun _ : Fin 0 ↦ terminalTreeLaw μ).real
          {(Fin.elim0 : Fin 0 → OrderedTree)} = 1 := by rw [huniv, probReal_univ]
      by_cases h0 : ℓ = 0 <;> simp [h0, hp, eq_comm]
    · exact fun F hF ↦ absurd (Subsingleton.elim F Fin.elim0) hF
  | succ k ih =>
    let Pk1 := Measure.pi fun _ : Fin (k + 1) ↦ terminalTreeLaw μ
    let Pk := Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ
    let e : (Fin k → OrderedTree) × OrderedTree ≃ (Fin (k + 1) → OrderedTree) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ OrderedTree)
    rw [integral_countable (integrable_pi_prod_vertexCount_of_norm_le_one μ (k + 1) ℓ hy),
      ← e.tsum_eq]
    have hcongr : (fun p : (Fin k → OrderedTree) × OrderedTree ↦ Pk1.real {e p} •
        (if ∑ i : Fin (k + 1), (e p i).leafCount = ℓ then
          ∏ i : Fin (k + 1), y ^ (e p i).vertexCount else 0)) =
        fun p ↦ if (∑ i : Fin k, (p.1 i).leafCount) + p.2.leafCount = ℓ then
          ((Pk.real {p.1} : ℂ) * ∏ i : Fin k, y ^ (p.1 i).vertexCount) *
            (((terminalTreeLaw μ).real {p.2} : ℂ) * y ^ p.2.vertexCount) else 0 :=
      funext fun ⟨F, T⟩ ↦ by
        have hs : e (F, T) = @Fin.snoc k (fun _ ↦ OrderedTree) F T := rfl
        have hL : (∑ i : Fin (k + 1), (e (F, T) i).leafCount) =
            (∑ i : Fin k, (F i).leafCount) + T.leafCount := by rw [hs, Fin.sum_univ_castSucc]; simp
        have hV : (∏ i : Fin (k + 1), y ^ (e (F, T) i).vertexCount) =
            (∏ i : Fin k, y ^ (F i).vertexCount) * y ^ T.vertexCount := by
          rw [hs, Fin.prod_univ_castSucc]; simp
        have hP : Pk1.real {e (F, T)} = Pk.real {F} * (terminalTreeLaw μ).real {T} := by
          dsimp [Pk1, Pk]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton,
            hs, Fin.prod_univ_castSucc]; simp
        rw [Complex.real_smul, hL, hV, hP, Complex.ofReal_mul]; split_ifs <;> ring
    have hw1 : Summable fun F : Fin k → OrderedTree ↦
        ‖(Pk.real {F} : ℂ) * ∏ i : Fin k, y ^ (F i).vertexCount‖ :=
      (summable_real_singleton Pk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun F ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_prod]
        exact mul_le_of_le_one_right measureReal_nonneg (Finset.prod_le_one₀
          (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
            simpa [norm_pow] using pow_le_one₀ (norm_nonneg y) hy)
    have hw2 : Summable fun T : OrderedTree ↦
        ‖((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount‖ :=
      (summable_real_singleton (terminalTreeLaw μ)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun T ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
          exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg y) hy)
    rw [hcongr, tsum_prod_ite_eq_complex (fun F : Fin k → OrderedTree ↦ ∑ i, (F i).leafCount)
      OrderedTree.leafCount hw1 hw2 ℓ, pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ ↦ congrArg₂ (· * ·) ?_ ?_
    · rw [← ih ab.1, integral_countable (integrable_pi_prod_vertexCount_of_norm_le_one μ k ab.1 hy)]
      exact tsum_congr fun F ↦ by rw [Complex.real_smul]; split_ifs <;> ring
    · rw [PowerSeries.coeff_mk, ← treeVertexLeafGenFun_def]

private lemma treeVertexLeafGenFun_branch_aux (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (ℓ : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    treeVertexLeafGenFun μ ℓ y = (if ℓ = 1 then ((offspringProb μ 0 : ℝ) : ℂ) * y else 0) +
      y * ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) *
        PowerSeries.coeff ℓ (PowerSeries.mk (fun m ↦ treeVertexLeafGenFun μ m y) ^ (j + 1)) := by
  let Φ : OrderedTree → ℂ := fun T ↦ if T.leafCount = ℓ then y ^ T.vertexCount else 0
  have hΦ : Integrable Φ (terminalTreeLaw μ) := (integrable_const (1 : ℝ)).mono' .of_discrete
    (ae_of_all _ fun T ↦ by
      dsimp [Φ]; split_ifs
      · simpa [norm_pow] using pow_le_one₀ (norm_nonneg y) hy
      · simp)
  have hbr := integral_terminalTreeLaw_branch μ hp0 Φ hΦ
  have hlhs : ∫ T, Φ T ∂terminalTreeLaw μ = treeVertexLeafGenFun μ ℓ y := by
    rw [integral_terminalTreeLaw_eq_tsum μ Φ hΦ, treeVertexLeafGenFun_def]
    exact tsum_congr fun T ↦ by dsimp [Φ]; split_ifs <;> simp
  have hleaf : offspringProb μ 0 • Φ OrderedTree.leaf =
      if ℓ = 1 then ((offspringProb μ 0 : ℝ) : ℂ) * y else 0 := by
    rw [Complex.real_smul]; dsimp [Φ]; simp only [OrderedTree.leafCount_leaf, pow_one, mul_ite,
      mul_zero]; by_cases h1 : ℓ = 1 <;> simp [h1, eq_comm]
  have hterm (j : ℕ) : offspringProb μ (j + 1) • (∫ F : Fin (j + 1) → OrderedTree,
      Φ (OrderedTree.node (j + 1) F) ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      y * (((offspringProb μ (j + 1) : ℝ) : ℂ) *
        PowerSeries.coeff ℓ (PowerSeries.mk (fun m ↦ treeVertexLeafGenFun μ m y) ^ (j + 1))) := by
    have hcongr : (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F)) =
        fun F ↦ y * (if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then
          ∏ i : Fin (j + 1), y ^ (F i).vertexCount else 0) := funext fun F ↦ by
      dsimp [Φ]; rw [OrderedTree.leafCount_node, OrderedTree.vertexCount_node,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), pow_add, pow_one,
        Finset.prod_pow_eq_pow_sum, mul_ite, mul_zero]
    rw [hcongr, integral_const_mul, integral_pi_sum_leafCount_eq μ (j + 1) ℓ hy,
      Complex.real_smul]; ring
  rw [hlhs, hleaf, tsum_congr hterm, tsum_mul_left] at hbr; exact hbr

/-- Exact unary-chain-corrected formula for single-leaf trees on `‖y‖ ≤ 1`:
$g(y, 1) = p_0 y / (1 - p_1 y)$. -/
theorem treeVertexLeafGenFun_one (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    treeVertexLeafGenFun μ 1 y =
      ((offspringProb μ 0 : ℝ) : ℂ) * y / (1 - ((offspringProb μ 1 : ℝ) : ℂ) * y) := by
  have hbr := treeVertexLeafGenFun_branch_aux μ hp0 1 hy
  let G : PowerSeries ℂ := PowerSeries.mk fun m ↦ treeVertexLeafGenFun μ m y
  have htail : ∀ j : ℕ, j ≠ 0 → ((offspringProb μ (j + 1) : ℝ) : ℂ) *
      PowerSeries.coeff 1 (G ^ (j + 1)) = 0 := fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hc0 : PowerSeries.constantCoeff G = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [G]
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [hc0, map_pow, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_eq_single 0 htail, pow_one,
    PowerSeries.coeff_mk] at hbr
  have hmul : (1 - ((offspringProb μ 1 : ℝ) : ℂ) * y) * treeVertexLeafGenFun μ 1 y =
      ((offspringProb μ 0 : ℝ) : ℂ) * y := by linear_combination hbr
  have hp1_lt : offspringProb μ 1 < 1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0
  have hden : 1 - ((offspringProb μ 1 : ℝ) : ℂ) * y ≠ 0 := fun h0 ↦ by
    have heq := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (offspringProb_nonneg μ 1),
      norm_one] at heq
    nlinarith [mul_le_of_le_one_right (offspringProb_nonneg μ 1) hy]
  exact eq_div_of_mul_eq hden (by linear_combination hmul)

/-- Leaf-count branching recursion for `1 < ℓ` on `‖y‖ ≤ 1`:
$g(y, \ell) = y \sum_{j \ge 1} p_j [x^\ell] G(y, x)^j$. -/
theorem treeVertexLeafGenFun_branch (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {ℓ : ℕ} (hℓ : 1 < ℓ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    treeVertexLeafGenFun μ ℓ y =
      y * ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) *
        PowerSeries.coeff ℓ (PowerSeries.mk (fun m ↦ treeVertexLeafGenFun μ m y) ^ (j + 1)) := by
  simpa [hℓ.ne'] using treeVertexLeafGenFun_branch_aux μ hp0 ℓ hy

private lemma bivariateVertexLeafGenFun_eq_tsum_tree (μ : Measure ℕ) {y x : ℂ}
    (hsum : Summable fun T : OrderedTree ↦
      (terminalTreeLaw μ).real {T} * (‖y‖ ^ T.vertexCount * ‖x‖ ^ T.leafCount)) :
    bivariateVertexLeafGenFun μ y x = ∑' T : OrderedTree,
      ((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount * x ^ T.leafCount := by
  have hw : Summable fun T : OrderedTree ↦
      ‖((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount * x ^ T.leafCount‖ :=
    hsum.congr fun T ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
        norm_pow, norm_pow, mul_assoc]
  rw [(fiber_tsum_aux OrderedTree.leafCount hw).2, bivariateVertexLeafGenFun_def]
  refine tsum_congr fun ℓ ↦ ?_; rw [treeVertexLeafGenFun_def, ← tsum_mul_left]
  exact tsum_congr fun T ↦ by by_cases hT : T.leafCount = ℓ <;> simp [hT, mul_comm]

private lemma bivariateVertexLeafGenFun_eq_of_summable_norm (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) {y x : ℂ}
    (hsum : Summable fun T : OrderedTree ↦
      (terminalTreeLaw μ).real {T} * (‖y‖ ^ T.vertexCount * ‖x‖ ^ T.leafCount)) :
    bivariateVertexLeafGenFun μ y x = ((offspringProb μ 0 : ℝ) : ℂ) * y * x + y * ∑' j : ℕ,
      ((offspringProb μ (j + 1) : ℝ) : ℂ) * bivariateVertexLeafGenFun μ y x ^ (j + 1) := by
  let Φ : OrderedTree → ℂ := fun T ↦ y ^ T.vertexCount * x ^ T.leafCount
  have hΦ : Integrable Φ (terminalTreeLaw μ) := integrable_of_summable_measureReal_norm
    (terminalTreeLaw μ) (hsum.congr fun T ↦ by dsimp [Φ]; rw [norm_mul, norm_pow, norm_pow])
  have hG_int : ∫ T, Φ T ∂terminalTreeLaw μ = bivariateVertexLeafGenFun μ y x := by
    rw [integral_terminalTreeLaw_eq_tsum μ Φ hΦ, bivariateVertexLeafGenFun_eq_tsum_tree μ hsum]
    exact tsum_congr fun T ↦ by dsimp [Φ]; ring
  have hbr := integral_terminalTreeLaw_branch μ hp0 Φ hΦ
  have hterm (j : ℕ) : offspringProb μ (j + 1) • (∫ F : Fin (j + 1) → OrderedTree,
      Φ (OrderedTree.node (j + 1) F) ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      y * (((offspringProb μ (j + 1) : ℝ) : ℂ) * bivariateVertexLeafGenFun μ y x ^ (j + 1)) := by
    have hcongr : (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F)) =
        fun F ↦ y * ∏ i : Fin (j + 1), Φ (F i) := funext fun F ↦ by
      dsimp [Φ]; rw [OrderedTree.vertexCount_node, OrderedTree.leafCount_node,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), pow_add, pow_one,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]; ring
    rw [hcongr, integral_const_mul, (integral_pi_fin_prod μ (j + 1) hΦ).2, hG_int,
      Complex.real_smul]; ring
  rw [show Φ OrderedTree.leaf = y * x by simp [Φ], Complex.real_smul] at hbr
  nth_rw 1 [← hG_int]; rw [hbr, mul_assoc, tsum_congr hterm, tsum_mul_left]

/-- Functional equation `\eqref{5}` on the closed unit polydisk `‖y‖ ≤ 1`, `‖x‖ ≤ 1`:
$G(y, x) = p_0 y x + y \sum_{j \ge 1} p_j G(y, x)^j$. -/
theorem bivariateVertexLeafGenFun_eq (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {y x : ℂ} (hy : ‖y‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    bivariateVertexLeafGenFun μ y x = ((offspringProb μ 0 : ℝ) : ℂ) * y * x + y * ∑' j : ℕ,
      ((offspringProb μ (j + 1) : ℝ) : ℂ) * bivariateVertexLeafGenFun μ y x ^ (j + 1) :=
  bivariateVertexLeafGenFun_eq_of_summable_norm μ hp0
    ((summable_real_singleton (terminalTreeLaw μ)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun T ↦ mul_le_of_le_one_right measureReal_nonneg ((mul_le_of_le_one_left
        (pow_nonneg (norm_nonneg x) _) (pow_le_one₀ (norm_nonneg y) hy)).trans
        (pow_le_one₀ (norm_nonneg x) hx)))

/-! ### 2. Analyticity of `y ↦ G(y, x)` Near `y = 1` for `‖x‖ < 1` -/

private lemma pow_succ_sub_pow_succ_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (k : ℕ) : b ^ (k + 2) - a ^ (k + 2) ≤ (b - a) * ((k + 2 : ℕ) : ℝ) * b := by
  induction k with
  | zero => have hsub : 0 ≤ b - a := sub_nonneg.mpr hab; push_cast; nlinarith
  | succ k ih =>
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have ha_le : a ^ (k + 2) ≤ b :=
      (pow_le_pow_left₀ ha0 hab _).trans (pow_le_of_le_one (ha0.trans hab) hb1 (by omega))
    have hd : 0 ≤ b ^ (k + 2) - a ^ (k + 2) := sub_nonneg.mpr (pow_le_pow_left₀ ha0 hab _)
    calc b ^ (k + 3) - a ^ (k + 3) = b * (b ^ (k + 2) - a ^ (k + 2)) + a ^ (k + 2) * (b - a) := by
          ring
      _ ≤ 1 * ((b - a) * ((k + 2 : ℕ) : ℝ) * b) + b * (b - a) :=
          add_le_add (mul_le_mul hb1 ih hd zero_le_one) (mul_le_mul_of_nonneg_right ha_le hba)
      _ = (b - a) * ((k + 3 : ℕ) : ℝ) * b := by push_cast; ring

private lemma tsum_succ_mul_offspringProb_eq_one (μ : Measure ℕ)
    [hμ : ProbabilityTheory.IsCriticalOffspring μ] :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) ∧
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) = 1 := by
  have hint := hμ.toHasFiniteOffspringMean.integrable_natCast
  have hsum_nat : Summable fun k : ℕ ↦ offspringProb μ k * (k : ℝ) :=
    (summable_measureReal_mul_norm μ hint).congr fun k ↦ by
      rw [offspringProb_def, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  have h1 : (1 : ℝ) = ∑' k : ℕ, offspringProb μ k * (k : ℝ) := by
    have hm := hμ.offspringMean_eq_one; rw [offspringMean_def, integral_countable hint] at hm
    simpa [offspringProb_def, smul_eq_mul] using hm.symm
  rw [hsum_nat.tsum_eq_zero_add] at h1; simp only [Nat.cast_zero, mul_zero, zero_add] at h1
  refine ⟨((summable_nat_add_iff 1).mpr hsum_nat).congr fun j ↦ mul_comm _ _, ?_⟩
  rw [tsum_congr (fun j ↦ mul_comm _ _), ← h1]

private lemma bivariateDisk_summable_majorant (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ r y₀ u₁ : ℝ, ‖x‖ < r ∧ 0 < r ∧ r < 1 ∧ 1 < y₀ ∧ 0 < u₁ ∧ u₁ < 1 ∧
      Summable (fun T : OrderedTree ↦
        (terminalTreeLaw μ).real {T} * (y₀ ^ T.vertexCount * r ^ T.leafCount)) ∧
      (∑' T : OrderedTree,
        (terminalTreeLaw μ).real {T} * (y₀ ^ T.vertexCount * r ^ T.leafCount)) ≤ u₁ := by
  let r : ℝ := (‖x‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg x]
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hu0_sum : Summable fun ℓ : ℕ ↦ leafProb μ ℓ * r ^ ℓ :=
    (hasSum_leafProb_eq_one μ).summable.of_nonneg_of_le
      (fun ℓ ↦ mul_nonneg (leafProb_nonneg μ ℓ) (pow_nonneg hr_pos.le ℓ))
      (fun ℓ ↦ mul_le_of_le_one_right (leafProb_nonneg μ ℓ) (pow_le_one₀ hr_pos.le hr_lt.le))
  let u₀ : ℝ := ∑' ℓ : ℕ, leafProb μ ℓ * r ^ ℓ
  have hu0_nn : 0 ≤ u₀ :=
    tsum_nonneg fun ℓ ↦ mul_nonneg (leafProb_nonneg μ ℓ) (pow_nonneg hr_pos.le ℓ)
  have hu0_lt : u₀ < 1 := by
    have hex : ∃ ℓ₀ : ℕ, 0 < leafProb μ ℓ₀ := by
      by_contra! h0; have hts := (hasSum_leafProb_eq_one μ).tsum_eq
      rw [tsum_congr fun ℓ ↦ le_antisymm (h0 ℓ) (leafProb_nonneg μ ℓ), tsum_zero] at hts; linarith
    obtain ⟨ℓ₀, hℓ₀⟩ := hex
    have hℓ₀_pos : 1 ≤ ℓ₀ := Nat.pos_of_ne_zero fun h ↦ by
      subst h; rw [leafProb_zero] at hℓ₀; exact lt_irrefl 0 hℓ₀
    exact (hu0_sum.tsum_lt_tsum (fun ℓ ↦ mul_le_of_le_one_right (leafProb_nonneg μ ℓ)
      (pow_le_one₀ hr_pos.le hr_lt.le)) (mul_lt_of_lt_one_right hℓ₀
      (pow_lt_one₀ hr_pos.le hr_lt (by omega))) (hasSum_leafProb_eq_one μ).summable).trans_eq
      (hasSum_leafProb_eq_one μ).tsum_eq
  let u₁ : ℝ := (u₀ + 1) / 2
  have hu01 : u₀ < u₁ := by dsimp [u₁]; linarith
  have hu1_pos : 0 < u₁ := hu0_nn.trans_lt hu01
  have hu1_lt : u₁ < 1 := by dsimp [u₁]; linarith
  let S : ℝ → ℝ := fun u ↦ offspringProb μ 0 * r + ∑' j : ℕ, offspringProb μ (j + 1) * u ^ (j + 1)
  have hS_sum (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
      Summable fun j : ℕ ↦ offspringProb μ (j + 1) * u ^ (j + 1) :=
    ((hasSum_offspringProb μ).summable.comp_injective (add_left_injective 1)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (offspringProb_nonneg μ _) (pow_nonneg hu0 _))
      (fun j ↦ mul_le_of_le_one_right (offspringProb_nonneg μ _) (pow_le_one₀ hu0 hu1))
  have hSu0 : S u₀ = u₀ := by
    have hcr : complexLeafGenFun μ (r : ℂ) = (u₀ : ℂ) := by
      rw [complexLeafGenFun_def, Complex.ofReal_tsum]; exact tsum_congr fun ℓ ↦ by norm_cast
    have heq := complexLeafGenFun_eq μ hp0 (z := (r : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)
    rw [hcr, add_comm] at heq
    have hSr : ((S u₀ : ℝ) : ℂ) = ((offspringProb μ 0 : ℝ) : ℂ) * (r : ℂ) +
        ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * (u₀ : ℂ) ^ (j + 1) := by
      dsimp [S]; rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_tsum]
      congr 1; exact tsum_congr fun j ↦ by push_cast; rfl
    exact Complex.ofReal_inj.mp (hSr.trans heq.symm)
  have hSu1_pos : 0 < S u₁ := lt_of_lt_of_le (mul_pos hp0 hr_pos)
    (le_add_of_nonneg_right (tsum_nonneg fun j ↦ mul_nonneg (offspringProb_nonneg μ _)
      (pow_nonneg hu1_pos.le _)))
  have hSu1_lt : S u₁ < u₁ := by
    obtain ⟨hcrit_sum, hcrit_tsum⟩ := tsum_succ_mul_offspringProb_eq_one μ
    have hdiff_sum : Summable fun j : ℕ ↦ offspringProb μ (j + 1) * (u₁ ^ (j + 1) - u₀ ^ (j + 1)) :=
      ((hS_sum u₁ hu1_pos.le hu1_lt.le).sub (hS_sum u₀ hu0_nn hu0_lt.le)).congr fun j ↦ by ring
    have hS_sub : S u₁ - u₀ = offspringProb μ 1 * (u₁ - u₀) +
        ∑' k : ℕ, offspringProb μ (k + 2) * (u₁ ^ (k + 2) - u₀ ^ (k + 2)) := by
      have h1 : S u₁ - S u₀ =
          ∑' j : ℕ, offspringProb μ (j + 1) * (u₁ ^ (j + 1) - u₀ ^ (j + 1)) := by
        dsimp [S]; rw [add_sub_add_left_eq_sub, ← (hS_sum u₁ hu1_pos.le hu1_lt.le).tsum_sub
          (hS_sum u₀ hu0_nn hu0_lt.le)]
        exact tsum_congr fun j ↦ by ring
      rw [hSu0, hdiff_sum.tsum_eq_zero_add, pow_one, pow_one] at h1; exact h1
    have hcrit_tail : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * offspringProb μ (k + 2)) =
        1 - offspringProb μ 1 := by
      rw [hcrit_sum.tsum_eq_zero_add] at hcrit_tsum
      simp only [zero_add, Nat.cast_one, one_mul] at hcrit_tsum; linarith
    have hle_k : ∑' k : ℕ, offspringProb μ (k + 2) * (u₁ ^ (k + 2) - u₀ ^ (k + 2)) ≤
        ((u₁ - u₀) * u₁) * (1 - offspringProb μ 1) := by
      rw [← hcrit_tail, ← tsum_mul_left]
      exact ((summable_nat_add_iff 1).mpr hdiff_sum).tsum_le_tsum (fun k ↦
        (mul_le_mul_of_nonneg_left (pow_succ_sub_pow_succ_le hu0_nn hu01.le hu1_lt.le k)
          (offspringProb_nonneg μ _)).trans_eq (by ring))
        (((summable_nat_add_iff 1).mpr hcrit_sum).mul_left ((u₁ - u₀) * u₁))
    have hp1_lt : offspringProb μ 1 < 1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0
    have hfactor : offspringProb μ 1 + u₁ * (1 - offspringProb μ 1) < 1 := by nlinarith
    have hprod_lt : offspringProb μ 1 * (u₁ - u₀) + (u₁ - u₀) * u₁ * (1 - offspringProb μ 1) <
        u₁ - u₀ := by
      rw [show offspringProb μ 1 * (u₁ - u₀) + (u₁ - u₀) * u₁ * (1 - offspringProb μ 1) =
        (u₁ - u₀) * (offspringProb μ 1 + u₁ * (1 - offspringProb μ 1)) by ring]
      exact (mul_lt_mul_of_pos_left hfactor (sub_pos.mpr hu01)).trans_eq (mul_one _)
    linarith
  let y₀ : ℝ := u₁ / S u₁
  have hy0_gt : 1 < y₀ := (one_lt_div hSu1_pos).mpr hSu1_lt
  let A : ℕ → OrderedTree → ℝ := fun N T ↦
    if T.vertexCount ≤ N then y₀ ^ T.vertexCount * r ^ T.leafCount else 0
  have hA_nn (N : ℕ) (T : OrderedTree) : 0 ≤ A N T := by dsimp [A]; split_ifs <;> positivity
  have hA_bd (N : ℕ) (T : OrderedTree) : ‖A N T‖ ≤ y₀ ^ N := by
    dsimp [A]; split_ifs with hN
    · rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr_pos.le hr_lt.le)).trans
        (pow_le_pow_right₀ hy0_gt.le hN)
    · simp [pow_nonneg (zero_le_one.trans hy0_gt.le)]
  have hA_int (N : ℕ) : Integrable (A N) (terminalTreeLaw μ) :=
    (integrable_const (y₀ ^ N)).mono' .of_discrete (ae_of_all _ (hA_bd N))
  have hN_le : ∀ N : ℕ, ∫ T, A N T ∂terminalTreeLaw μ ≤ u₁ := by
    intro N; induction N with
    | zero =>
      have h0 : A 0 = fun _ ↦ 0 := funext fun T ↦ by
        dsimp [A]; have hV := T.vertexCount_pos; split_ifs with hle <;> [omega; rfl]
      rw [h0, integral_zero]; exact hu1_pos.le
    | succ N ih =>
      have hbr := integral_terminalTreeLaw_branch μ hp0 (A (N + 1)) (hA_int (N + 1))
      have hA_node_int (j : ℕ) : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
          A (N + 1) (OrderedTree.node (j + 1) F)) (Measure.pi fun _ ↦ terminalTreeLaw μ) :=
        (integrable_const (y₀ ^ (N + 1))).mono' .of_discrete (ae_of_all _ fun F ↦ hA_bd _ _)
      have hterm_le (j : ℕ) : offspringProb μ (j + 1) • (∫ F : Fin (j + 1) → OrderedTree,
          A (N + 1) (OrderedTree.node (j + 1) F) ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
          offspringProb μ (j + 1) * (y₀ * u₁ ^ (j + 1)) := by
        rw [smul_eq_mul]; refine mul_le_mul_of_nonneg_left ?_ (offspringProb_nonneg μ _)
        have hpi := integral_pi_fin_prod μ (j + 1) (hA_int N)
        refine (integral_mono (hA_node_int j) (hpi.1.const_mul y₀) fun F ↦ ?_).trans ?_
        · dsimp [A]; split_ifs with hN
          · rw [OrderedTree.vertexCount_node] at hN
            have hi_le (i : Fin (j + 1)) : (F i).vertexCount ≤ N :=
              (Finset.single_le_sum (f := fun s : Fin (j + 1) ↦ (F s).vertexCount)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
            simp only [hi_le, ↓reduceIte, OrderedTree.vertexCount_node, OrderedTree.leafCount_node,
              Nat.succ_ne_zero, pow_add, pow_one, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum]
            ring_nf; exact le_rfl
          · exact mul_nonneg (zero_le_one.trans hy0_gt.le) (Finset.prod_nonneg fun i _ ↦ hA_nn N _)
        · rw [integral_const_mul, hpi.2]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (hA_nn N)) ih _)
            (zero_le_one.trans hy0_gt.le)
      have hsum_lhs : Summable fun j : ℕ ↦ offspringProb μ (j + 1) •
          (∫ F : Fin (j + 1) → OrderedTree, A (N + 1) (OrderedTree.node (j + 1) F)
            ∂Measure.pi fun _ ↦ terminalTreeLaw μ) :=
        (((hasSum_offspringProb μ).summable.comp_injective
          (add_left_injective 1)).mul_right (y₀ ^ (N + 1))).of_nonneg_of_le
          (fun j ↦ smul_nonneg (offspringProb_nonneg μ _) (integral_nonneg fun F ↦ hA_nn _ _))
          fun j ↦ by
            rw [Function.comp_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left ((integral_mono (hA_node_int j) (integrable_const _)
              fun F ↦ (le_abs_self _).trans (hA_bd _ _)).trans_eq (by
                rw [integral_const, probReal_univ, one_smul])) (offspringProb_nonneg μ _)
      have hsum_rhs : Summable fun j : ℕ ↦ offspringProb μ (j + 1) * (y₀ * u₁ ^ (j + 1)) :=
        ((hS_sum u₁ hu1_pos.le hu1_lt.le).mul_left y₀).congr fun j ↦ by ring
      have hleaf : A (N + 1) OrderedTree.leaf = y₀ * r := by dsimp [A]; simp
      rw [hbr, hleaf, smul_eq_mul]
      calc offspringProb μ 0 * (y₀ * r) + (∑' j : ℕ, offspringProb μ (j + 1) •
              ∫ F : Fin (j + 1) → OrderedTree, A (N + 1) (OrderedTree.node (j + 1) F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ)
          ≤ offspringProb μ 0 * (y₀ * r) +
              ∑' j : ℕ, offspringProb μ (j + 1) * (y₀ * u₁ ^ (j + 1)) :=
            add_le_add le_rfl (hsum_lhs.tsum_le_tsum hterm_le hsum_rhs)
        _ = y₀ * S u₁ := by
            rw [show (∑' j : ℕ, offspringProb μ (j + 1) * (y₀ * u₁ ^ (j + 1))) =
                y₀ * ∑' j : ℕ, offspringProb μ (j + 1) * u₁ ^ (j + 1) from by
              rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring]
            dsimp [S]; ring
        _ = u₁ := div_mul_cancel₀ u₁ hSu1_pos.ne'
  let W : OrderedTree → ℝ := fun T ↦ y₀ ^ T.vertexCount * r ^ T.leafCount
  have hW_nn (T : OrderedTree) : 0 ≤ W T := by positivity
  have hmono : Monotone fun N : ℕ ↦ fun T : OrderedTree ↦ ENNReal.ofReal (A N T) :=
    fun a b hab T ↦ ENNReal.ofReal_le_ofReal (by
      dsimp [A]; split_ifs with ha hb; exacts [le_rfl, absurd (ha.trans hab) hb, hW_nn T, le_rfl])
  have hsup (T : OrderedTree) : (⨆ N : ℕ, ENNReal.ofReal (A N T)) = ENNReal.ofReal (W T) :=
    le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by
      dsimp [A]; split_ifs; exacts [le_rfl, hW_nn T]))
      (le_iSup_of_le T.vertexCount (by dsimp [A, W]; simp))
  have hlin_le : (∫⁻ T : OrderedTree, ENNReal.ofReal (W T) ∂terminalTreeLaw μ) ≤
      ENNReal.ofReal u₁ := by
    simp_rw [← hsup]; rw [lintegral_iSup (fun _ ↦ .of_discrete) hmono]
    exact iSup_le fun N ↦ (ofReal_integral_eq_lintegral_ofReal (hA_int N)
      (ae_of_all _ (hA_nn N))) ▸ ENNReal.ofReal_le_ofReal (hN_le N)
  have hW_int : Integrable W (terminalTreeLaw μ) :=
    ⟨.of_discrete, by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn)]; exact
      hlin_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hW_tsum : (∑' T : OrderedTree, (terminalTreeLaw μ).real {T} * W T) ≤ u₁ := by
    have h2 : ∫ T, W T ∂terminalTreeLaw μ ≤ u₁ := (ENNReal.ofReal_le_ofReal_iff hu1_pos.le).mp
      ((ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ hW_nn)).symm ▸ hlin_le)
    rwa [integral_countable hW_int] at h2
  exact ⟨r, y₀, u₁, hxr, hr_pos, hr_lt, hy0_gt, hu1_pos, hu1_lt,
    (summable_measureReal_mul_norm (terminalTreeLaw μ) hW_int).congr fun T ↦ by
      rw [Real.norm_of_nonneg (hW_nn T)], hW_tsum⟩

private noncomputable def treeVertexCoeff (μ : Measure ℕ) (x : ℂ) (n : ℕ) : ℂ :=
  ∑' T : OrderedTree,
    if T.vertexCount = n then ((terminalTreeLaw μ).real {T} : ℂ) * x ^ T.leafCount else 0

private lemma bivariate_disk_coeffs (μ : Measure ℕ) {r y₀ : ℝ} (hy0 : 1 ≤ y₀) {x : ℂ}
    (hxr : ‖x‖ < r)
    (hW_sum : Summable fun T : OrderedTree ↦
      (terminalTreeLaw μ).real {T} * (y₀ ^ T.vertexCount * r ^ T.leafCount)) :
    (Summable fun n : ℕ ↦ ‖treeVertexCoeff μ x n‖ * y₀ ^ n) ∧
      (∀ {y : ℂ}, ‖y‖ ≤ y₀ → Summable fun T : OrderedTree ↦
        (terminalTreeLaw μ).real {T} * (‖y‖ ^ T.vertexCount * ‖x‖ ^ T.leafCount)) ∧
      (∀ {y : ℂ}, ‖y‖ ≤ y₀ →
        bivariateVertexLeafGenFun μ y x = ∑' n : ℕ, treeVertexCoeff μ x n * y ^ n) := by
  have hy0_pos : 0 < y₀ := zero_lt_one.trans_le hy0
  have hr_pos : 0 < r := (norm_nonneg x).trans_lt hxr
  have hsum_c : Summable fun n : ℕ ↦ ‖treeVertexCoeff μ x n‖ * y₀ ^ n := by
    have hfib := (fiber_tsum_aux OrderedTree.vertexCount (hW_sum.congr fun T ↦
      (Real.norm_of_nonneg (mul_nonneg measureReal_nonneg
        (mul_nonneg (pow_nonneg hy0_pos.le _) (pow_nonneg hr_pos.le _)))).symm)).1
    refine hfib.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hcn_sum : Summable fun T : OrderedTree ↦
        ‖if T.vertexCount = n then ((terminalTreeLaw μ).real {T} : ℂ) * x ^ T.leafCount else 0‖ :=
      hW_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun T ↦ by
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hxr.le _).trans
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hy0))) measureReal_nonneg
        · simp only [norm_zero]; positivity
    have h1 : ‖treeVertexCoeff μ x n‖ * y₀ ^ n ≤ (∑' T : OrderedTree, if T.vertexCount = n then
        (terminalTreeLaw μ).real {T} * ‖x‖ ^ T.leafCount else 0) * y₀ ^ n :=
      mul_le_mul_of_nonneg_right ((norm_tsum_le_tsum_norm hcn_sum).trans_eq (tsum_congr fun T ↦ by
        split_ifs <;> simp [Real.norm_of_nonneg measureReal_nonneg, norm_pow]))
        (pow_nonneg hy0_pos.le n)
    refine h1.trans ?_; rw [← tsum_mul_right]
    refine ((hcn_sum.congr fun T ↦ by
      split_ifs <;> simp [Real.norm_of_nonneg measureReal_nonneg, norm_pow]).mul_right
      (y₀ ^ n)).tsum_le_tsum (fun T ↦ ?_) (hW_sum.of_nonneg_of_le (fun _ ↦ by positivity)
        fun T ↦ by split_ifs <;> [exact le_rfl; positivity])
    split_ifs with hV
    · rw [← hV]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hxr.le _) measureReal_nonneg) (by positivity)).trans_eq
        (by ring)
    · simp only [zero_mul]; positivity
  have hsum_y_le {y : ℂ} (hy : ‖y‖ ≤ y₀) : Summable fun T : OrderedTree ↦
      (terminalTreeLaw μ).real {T} * (‖y‖ ^ T.vertexCount * ‖x‖ ^ T.leafCount) :=
    hW_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun T ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _)
        (pow_le_pow_left₀ (norm_nonneg _) hxr.le _) (by positivity) (by positivity))
      measureReal_nonneg
  refine ⟨hsum_c, hsum_y_le, fun {y} hy ↦ ?_⟩
  have hsum_y_norm : Summable fun T : OrderedTree ↦
      ‖((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount * x ^ T.leafCount‖ :=
    (hsum_y_le hy).congr fun T ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
        norm_pow, norm_pow, mul_assoc]
  rw [bivariateVertexLeafGenFun_eq_tsum_tree μ (hsum_y_le hy),
    (fiber_tsum_aux OrderedTree.vertexCount hsum_y_norm).2]
  refine tsum_congr fun n ↦ ?_; rw [treeVertexCoeff, ← tsum_mul_right]
  refine tsum_congr fun T ↦ ?_
  by_cases hT : T.vertexCount = n
  · simp only [hT, ↓reduceIte]; ring
  · simp [hT]

/-- For any critical offspring distribution with $p_0 > 0$ and any `x` with `‖x‖ < 1`, the map
`y ↦ bivariateVertexLeafGenFun μ y x` is a convergent power series on an open disk
`Metric.ball 0 y₀` with `1 < y₀`, satisfies `‖G(y, x)‖ ≤ u₁ < 1` there, and solves `\eqref{5}`
on `Metric.ball 0 y₀`. -/
theorem exists_analytic_disk_bivariateVertexLeafGenFun (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∃ u₁ : ℝ, u₁ < 1 ∧
      (∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
        HasFPowerSeriesOnBall (fun y ↦ bivariateVertexLeafGenFun μ y x) p 0
          (ENNReal.ofReal y₀)) ∧
      AnalyticOnNhd ℂ (fun y ↦ bivariateVertexLeafGenFun μ y x) (Metric.ball 0 y₀) ∧
      (∀ y ∈ Metric.ball (0 : ℂ) y₀, ‖bivariateVertexLeafGenFun μ y x‖ ≤ u₁) ∧
      (∀ y ∈ Metric.ball (0 : ℂ) y₀,
        bivariateVertexLeafGenFun μ y x =
          ((offspringProb μ 0 : ℝ) : ℂ) * y * x +
            y * ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) *
              bivariateVertexLeafGenFun μ y x ^ (j + 1)) := by
  obtain ⟨r, y₀, u₁, hxr, hr_pos, _, hy0_gt, _, hu1_lt, hW_sum, hW_tsum⟩ :=
    bivariateDisk_summable_majorant μ hp0 hx
  obtain ⟨hsum_c, hsum_y_le, hG_eq⟩ := bivariate_disk_coeffs μ hy0_gt.le hxr hW_sum
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (treeVertexCoeff μ x)
  let y₀_nn : ℝ≥0 := ⟨y₀, (zero_lt_one.trans hy0_gt).le⟩
  have hrad : ENNReal.ofReal y₀ ≤ p.radius := by
    change ENNReal.ofReal (y₀_nn : ℝ) ≤ p.radius; rw [ENNReal.ofReal_coe_nnreal]
    exact p.le_radius_of_summable_norm (hsum_c.congr fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]; rfl)
  have hfps : HasFPowerSeriesOnBall (fun y ↦ bivariateVertexLeafGenFun μ y x) p 0
      (ENNReal.ofReal y₀) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr (zero_lt_one.trans hy0_gt), fun {y} hy ↦ ?_⟩
    have hy_lt : ‖y‖ < y₀ := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hy0_gt)] at hy
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    rw [hG_eq hy_lt.le]
    exact (hsum_c.of_norm_bounded (f := fun n ↦ treeVertexCoeff μ x n * y ^ n) fun n ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le n) (norm_nonneg _)).hasSum
  have han : AnalyticOnNhd ℂ (fun y ↦ bivariateVertexLeafGenFun μ y x) (Metric.ball 0 y₀) :=
    hfps.analyticOnNhd.mono fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hy0_gt)]
  have hnorm_bd : ∀ y ∈ Metric.ball (0 : ℂ) y₀, ‖bivariateVertexLeafGenFun μ y x‖ ≤ u₁ := by
    intro y hy; rw [Metric.mem_ball, dist_zero_right] at hy
    have hyn : Summable fun T : OrderedTree ↦
        ‖((terminalTreeLaw μ).real {T} : ℂ) * y ^ T.vertexCount * x ^ T.leafCount‖ :=
      (hsum_y_le hy.le).congr fun T ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
          norm_pow, norm_pow, mul_assoc]
    rw [bivariateVertexLeafGenFun_eq_tsum_tree μ (hsum_y_le hy.le)]
    refine (norm_tsum_le_tsum_norm hyn).trans ((hyn.tsum_le_tsum (fun T ↦ ?_) hW_sum).trans hW_tsum)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow,
      norm_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy.le _)
      (pow_le_pow_left₀ (norm_nonneg _) hxr.le _) (by positivity) (by positivity))
      measureReal_nonneg
  refine ⟨y₀, hy0_gt, u₁, hu1_lt, ⟨p, hfps⟩, han, hnorm_bd, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact bivariateVertexLeafGenFun_eq_of_summable_norm μ hp0 (hsum_y_le hy.le)

/-- For any critical offspring distribution with $p_0 > 0$ and `‖x‖ < 1`, the map
$y \mapsto G(y, x)$ is complex analytic at $y = 1$. -/
theorem analyticAt_bivariateVertexLeafGenFun_one (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    AnalyticAt ℂ (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 := by
  obtain ⟨y₀, hy₀, _, _, _, han, _, _⟩ := exists_analytic_disk_bivariateVertexLeafGenFun μ hp0 hx
  exact han 1 (by simpa [Metric.mem_ball] using hy₀)

/-! ### 3. Moment Extraction `\eqref{6}`, Explicit Formulas `\eqref{7}`, and `\eqref{8}` -/

private lemma natCast_mul_pow_le_majorant {ρ y₀ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < y₀)
    (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * ρ ^ (n - 1) ≤ (ρ * (y₀ / ρ - 1))⁻¹ * y₀ ^ n := by
  let δ : ℝ := y₀ / ρ - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hρ_pos).mpr hρ_lt)
  have h1 := one_add_mul_le_pow (by linarith : -2 ≤ δ) n
  rw [show 1 + δ = y₀ / ρ by dsimp [δ]; ring, div_pow] at h1
  have h2 : (n : ℝ) * δ * ρ ^ n ≤ y₀ ^ n :=
    ((by nlinarith [pow_pos hρ_pos n] : (n : ℝ) * δ * ρ ^ n ≤ (1 + (n : ℝ) * δ) * ρ ^ n)).trans
      ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ_pos.le _)).trans_eq
        (div_mul_cancel₀ _ (pow_pos hρ_pos _).ne'))
  rw [show ρ ^ n = ρ * ρ ^ (n - 1) by
    conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]] at h2
  rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hρ_pos hδ)]; linarith

private lemma tsum_pow_analytic_and_deriv {a : ℕ → ℂ} {r : ℝ}
    (ha : Summable fun k : ℕ ↦ ‖a k‖ * r ^ k) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) (Metric.ball 0 r) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * a (j + 1) * w ^ j)
          (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w) := by
  have hbd (k : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : ‖a k * z ^ k‖ ≤ ‖a k‖ * r ^ k := by
    rw [Metric.mem_ball, dist_zero_right] at hz; rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le k) (norm_nonneg _)
  have hdiff_k (k : ℕ) : DifferentiableOn ℂ (fun z : ℂ ↦ a k * z ^ k) (Metric.ball 0 r) :=
    ((differentiable_id.pow k).const_mul (a k)).differentiableOn
  refine ⟨(Complex.differentiableOn_tsum_of_summable_norm ha hdiff_k Metric.isOpen_ball
    hbd).analyticOnNhd Metric.isOpen_ball, fun w hw ↦ ?_⟩
  have hd := Complex.hasSum_deriv_of_summable_norm ha hdiff_k Metric.isOpen_ball hbd hw
  have h0d : deriv (fun z : ℂ ↦ a 0 * z ^ 0) w = 0 := by simp only [pow_zero, mul_one, deriv_const']
  have hd' : HasSum (fun k : ℕ ↦ deriv (fun z : ℂ ↦ a k * z ^ k) w)
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w +
        ∑ i ∈ Finset.range 1, deriv (fun z : ℂ ↦ a i * z ^ i) w) := by
    simpa only [Finset.sum_range_one, h0d, add_zero] using hd
  refine ((hasSum_nat_add_iff 1).mpr hd').congr_fun fun j ↦ ?_
  rw [((hasDerivAt_pow (j + 1) w).const_mul (a (j + 1))).deriv, Nat.add_sub_cancel]; ring

private lemma tsum_pow_iteratedDeriv_two {a : ℕ → ℂ} {r ρ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < r)
    (ha : Summable fun k : ℕ ↦ ‖a k‖ * r ^ k) :
    ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      iteratedDeriv 2 (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w =
        ∑' j : ℕ, ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) * a (j + 2) * w ^ j := by
  let C : ℝ := (ρ * (r / ρ - 1))⁻¹
  have hδ : 0 < r / ρ - 1 := sub_pos.mpr ((one_lt_div hρ0).mpr hρr)
  have ha' : Summable fun j : ℕ ↦ ‖((j + 1 : ℕ) : ℂ) * a (j + 1)‖ * ρ ^ j := by
    refine ((ha.comp_injective (add_left_injective 1)).mul_left C).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_
    rw [norm_mul, Complex.norm_natCast, Function.comp_apply]
    calc ((j + 1 : ℕ) : ℝ) * ‖a (j + 1)‖ * ρ ^ j
        = (((j + 1 : ℕ) : ℝ) * ρ ^ (j + 1 - 1)) * ‖a (j + 1)‖ := by
          simp only [Nat.add_sub_cancel]; ring
      _ ≤ (C * r ^ (j + 1)) * ‖a (j + 1)‖ :=
          mul_le_mul_of_nonneg_right (natCast_mul_pow_le_majorant hρ0 hρr (j + 1) (by omega))
            (norm_nonneg _)
      _ = C * (‖a (j + 1)‖ * r ^ (j + 1)) := by ring
  have hps1 := tsum_pow_analytic_and_deriv ha
  have hps2 := tsum_pow_analytic_and_deriv ha'
  intro w hw
  have hev : deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) =ᶠ[𝓝 w]
      fun z : ℂ ↦ ∑' j : ℕ, (((j + 1 : ℕ) : ℂ) * a (j + 1)) * z ^ j :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ)).mem_nhds hw)
      fun z hz ↦ (hps1.2 z (Metric.ball_subset_ball hρr.le hz)).tsum_eq.symm
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, ← (hps2.2 w hw).tsum_eq]
  exact tsum_congr fun j ↦ by push_cast; ring

private lemma bivariate_moment_tsum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {r y₀ : ℝ} (hy0 : 0 ≤ y₀) {x : ℂ} (hxr : ‖x‖ < r)
    (hW_sum : Summable fun T : OrderedTree ↦
      (terminalTreeLaw μ).real {T} * (y₀ ^ T.vertexCount * r ^ T.leafCount))
    {φ : ℕ → ℝ} (hφ_nn : ∀ n, 1 ≤ n → 0 ≤ φ n) {C : ℝ} (hC : 0 ≤ C)
    (hφ_bd : ∀ n, 1 ≤ n → φ n ≤ C * y₀ ^ n) :
    Summable (fun n : ℕ ↦ (φ n : ℂ) * treeVertexCoeff μ x n) ∧
      (∑' n : ℕ, (φ n : ℂ) * treeVertexCoeff μ x n) =
        ∑' ℓ : ℕ, x ^ ℓ *
          ((∫ T in {T : OrderedTree | T.leafCount = ℓ},
            φ T.vertexCount ∂terminalTreeLaw μ : ℝ) : ℂ) := by
  have hr_pos : 0 < r := (norm_nonneg x).trans_lt hxr
  have hw_sum : Summable fun T : OrderedTree ↦
      ‖((terminalTreeLaw μ).real {T} : ℂ) * (φ T.vertexCount : ℂ) * x ^ T.leafCount‖ :=
    (hW_sum.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun T ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
        Complex.norm_real, Real.norm_of_nonneg (hφ_nn _ T.vertexCount_pos), norm_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_bd _ T.vertexCount_pos) measureReal_nonneg)
        (pow_le_pow_left₀ (norm_nonneg _) hxr.le _) (by positivity)
        (mul_nonneg measureReal_nonneg ((hφ_nn _ T.vertexCount_pos).trans
          (hφ_bd _ T.vertexCount_pos)))).trans_eq (by ring)
  have hfibV := fiber_tsum_aux OrderedTree.vertexCount hw_sum
  have hfn (n : ℕ) : (∑' T : OrderedTree, if T.vertexCount = n then
      ((terminalTreeLaw μ).real {T} : ℂ) * (φ T.vertexCount : ℂ) * x ^ T.leafCount else 0) =
      (φ n : ℂ) * treeVertexCoeff μ x n := by
    rw [treeVertexCoeff, ← tsum_mul_left]; exact tsum_congr fun T ↦ by
      by_cases hT : T.vertexCount = n <;> simp [hT, mul_left_comm, mul_assoc]
  refine ⟨hfibV.1.congr hfn, ?_⟩
  simp_rw [← hfn]; rw [← hfibV.2, (fiber_tsum_aux OrderedTree.leafCount hw_sum).2]
  refine tsum_congr fun ℓ ↦ ?_
  have hint_ℓ : Integrable (fun T : OrderedTree ↦ if T.leafCount = ℓ then φ T.vertexCount else 0)
      (terminalTreeLaw μ) :=
    integrable_of_summable_measureReal_norm (terminalTreeLaw μ)
      ((hW_sum.mul_left ((r ^ ℓ)⁻¹ * C)).of_nonneg_of_le
        (fun _ ↦ mul_nonneg measureReal_nonneg (norm_nonneg _)) fun T ↦ by
          split_ifs with hT
          · rw [Real.norm_of_nonneg (hφ_nn _ T.vertexCount_pos)]
            have h1 : (terminalTreeLaw μ).real {T} * φ T.vertexCount ≤
                (terminalTreeLaw μ).real {T} * (C * y₀ ^ T.vertexCount) *
                  ((r ^ ℓ)⁻¹ * r ^ T.leafCount) := by
              rw [hT, inv_mul_cancel₀ (pow_pos hr_pos ℓ).ne', mul_one]
              exact mul_le_mul_of_nonneg_left (hφ_bd _ T.vertexCount_pos) measureReal_nonneg
            exact h1.trans_eq (by ring)
          · simp only [norm_zero, mul_zero]; positivity)
  rw [setIntegral_eq_tsum_ite (terminalTreeLaw μ) {T : OrderedTree | T.leafCount = ℓ}
    (fun T ↦ φ T.vertexCount) hint_ℓ, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun T ↦ ?_; simp only [Set.mem_ofPred_eq]
  by_cases hT : T.leafCount = ℓ <;> [simp only [hT, ↓reduceIte, Complex.ofReal_mul]; simp [hT]]
  ring

/-- First moment-extraction identity `\eqref{6}`:
$G'_y(1, x) = \sum_{\ell \ge 0} x^\ell \mathbb{E}[V \mathbf{1}_{\{L = \ell\}}]$. -/
theorem deriv_bivariateVertexLeafGenFun_one_eq_tsum (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      ∑' ℓ : ℕ, x ^ ℓ *
        ((∫ T in {T : OrderedTree | T.leafCount = ℓ},
          (T.vertexCount : ℝ) ∂terminalTreeLaw μ : ℝ) : ℂ) := by
  obtain ⟨r, y₀, _, hxr, _, _, hy0_gt, _, _, hW_sum, _⟩ :=
    bivariateDisk_summable_majorant μ hp0 hx
  obtain ⟨hsum_c, _, hG_eq⟩ := bivariate_disk_coeffs μ hy0_gt.le hxr hW_sum
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) y₀ := by simpa [Metric.mem_ball] using hy0_gt
  have hev : (fun y ↦ bivariateVertexLeafGenFun μ y x) =ᶠ[𝓝 1]
      fun y ↦ ∑' n : ℕ, treeVertexCoeff μ x n * y ^ n :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := y₀)).mem_nhds h1_mem)
      fun y hy ↦ hG_eq (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
  let ρ : ℝ := (1 + y₀) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < y₀ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ1
  have hδ : 0 < y₀ / ρ - 1 := sub_pos.mpr ((one_lt_div hρ_pos).mpr hρ_lt)
  obtain ⟨hsum_n, hts_n⟩ := bivariate_moment_tsum μ (zero_lt_one.trans hy0_gt).le hxr hW_sum
    (φ := fun n ↦ (n : ℝ)) (fun n _ ↦ Nat.cast_nonneg n)
    (inv_nonneg.mpr (mul_nonneg hρ_pos.le hδ.le)) fun n hn ↦
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hρ1.le : 1 ≤ ρ ^ _)).trans
        (natCast_mul_pow_le_majorant hρ_pos hρ_lt n hn)
  rw [hev.deriv_eq,
    ← ((tsum_pow_analytic_and_deriv hsum_c).2 1 h1_mem).tsum_eq,
    ← hts_n, hsum_n.tsum_eq_zero_add]
  simp

/-- Second moment-extraction identity `\eqref{6}`:
$G''_y(1, x) = \sum_{\ell \ge 0} x^\ell \mathbb{E}[V(V - 1) \mathbf{1}_{\{L = \ell\}}]$. -/
theorem iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_tsum (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    iteratedDeriv 2 (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      ∑' ℓ : ℕ, x ^ ℓ *
        ((∫ T in {T : OrderedTree | T.leafCount = ℓ},
          ((T.vertexCount : ℝ) * ((T.vertexCount : ℝ) - 1)) ∂terminalTreeLaw μ : ℝ) : ℂ) := by
  obtain ⟨r, y₀, _, hxr, _, _, hy0_gt, _, _, hW_sum, _⟩ :=
    bivariateDisk_summable_majorant μ hp0 hx
  obtain ⟨hsum_c, _, hG_eq⟩ := bivariate_disk_coeffs μ hy0_gt.le hxr hW_sum
  let ρ : ℝ := (1 + y₀) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < y₀ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ1
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; exact hρ1
  have hev : (fun y ↦ bivariateVertexLeafGenFun μ y x) =ᶠ[𝓝 1]
      fun y ↦ ∑' n : ℕ, treeVertexCoeff μ x n * y ^ n :=
    Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ)).mem_nhds h1_mem)
      fun y hy ↦ hG_eq
        (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le.trans hρ_lt.le)
  let a : ℝ := Real.sqrt y₀; let δ' : ℝ := a - 1
  have hδ' : 0 < δ' := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by simpa using hy0_gt))
  obtain ⟨hsum_n, hts_n⟩ := bivariate_moment_tsum μ (zero_lt_one.trans hy0_gt).le hxr hW_sum
    (φ := fun n ↦ (n : ℝ) * ((n : ℝ) - 1))
    (fun n hn ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hn)))
    (inv_nonneg.mpr (sq_nonneg δ')) fun n _ ↦ by
      have h1 := one_add_mul_le_pow (by linarith : -2 ≤ δ') n
      rw [show 1 + δ' = a by dsimp [δ']; ring] at h1
      have hsq : ((n : ℝ) * δ') ^ 2 ≤ y₀ ^ n :=
        (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans_eq
          (by rw [show (a ^ n) ^ 2 = (a ^ 2) ^ n by ring,
            Real.sq_sqrt (zero_lt_one.trans hy0_gt).le])
      have hle_sq : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      refine hle_sq.trans ?_; rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hδ')]
      linarith [show ((n : ℝ) * δ') ^ 2 = (n : ℝ) ^ 2 * δ' ^ 2 by ring]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv.deriv_eq,
    show deriv (deriv fun y ↦ ∑' n : ℕ, treeVertexCoeff μ x n * y ^ n) 1 =
      iteratedDeriv 2 (fun y ↦ ∑' n : ℕ, treeVertexCoeff μ x n * y ^ n) 1 from by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
    tsum_pow_iteratedDeriv_two hρ_pos hρ_lt hsum_c 1 h1_mem, ← hts_n,
    hsum_n.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_n).tsum_eq_zero_add]
  have hzero0 : (((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) : ℝ) = 0 := by norm_num
  have hzero1 : ((((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) : ℝ) = 0 := by norm_num
  rw [hzero0, hzero1, Complex.ofReal_zero]
  simp only [zero_mul, zero_add]
  refine tsum_congr fun j ↦ ?_
  rw [show j + 1 + 1 = j + 2 from rfl]
  push_cast; ring

private lemma analytic_and_derivs_complexPgf (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    AnalyticOnNhd ℂ (Combinatorics.Analytic.complexPgf μ) (Metric.ball 0 1) ∧
      ∀ {w : ℂ}, ‖w‖ < 1 →
        deriv (Combinatorics.Analytic.complexPgf μ) w =
          ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) * w ^ j ∧
        iteratedDeriv 2 (Combinatorics.Analytic.complexPgf μ) w =
          ∑' j : ℕ, ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
            ((offspringProb μ (j + 2) : ℝ) : ℂ) * w ^ j := by
  have hfun : Combinatorics.Analytic.complexPgf μ =
      fun z : ℂ ↦ ∑' k : ℕ, ((μ.real {k} : ℝ) : ℂ) * z ^ k :=
    funext (Combinatorics.Analytic.complexPgf_def μ)
  have hsum_r {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
      Summable fun k : ℕ ↦ ‖((μ.real {k} : ℝ) : ℂ)‖ * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (pow_nonneg hr0 k)
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine ⟨fun w hw ↦ ?_, fun {w} hw ↦ ?_⟩
  · rw [Metric.mem_ball, dist_zero_right] at hw
    let r : ℝ := (‖w‖ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
    rw [hfun]; exact (tsum_pow_analytic_and_deriv (hsum_r hr0.le (by dsimp [r]; linarith))).1 w
      (by rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith)
  · let ρ : ℝ := (‖w‖ + 1) / 2; let r : ℝ := (ρ + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg w]
    have hρr : ρ < r := by dsimp [r, ρ]; linarith
    have hr1 : r < 1 := by dsimp [r, ρ]; linarith
    have hw_ρ : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
    have hs := hsum_r (hρ0.trans hρr).le hr1
    refine ⟨?_, ?_⟩
    · rw [hfun, ← ((tsum_pow_analytic_and_deriv hs).2 w
        (Metric.ball_subset_ball hρr.le hw_ρ)).tsum_eq]
      exact tsum_congr fun j ↦ by rw [offspringProb_def]
    · rw [hfun, tsum_pow_iteratedDeriv_two hρ0 hρr hs w hw_ρ]
      exact tsum_congr fun j ↦ by rw [offspringProb_def]

private lemma bivariate_implicit_deriv_relations (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ‖complexLeafGenFun μ x‖ < 1 ∧
      1 - deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) ≠ 0 ∧
      (1 - deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x)) *
        deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 = complexLeafGenFun μ x ∧
      (1 - deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x)) *
        iteratedDeriv 2 (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
          iteratedDeriv 2 (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) *
              deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 ^ 2 +
            2 * deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) *
              deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 := by
  obtain ⟨y₀, hy₀, u₁, hu1, _, han_g, hnorm_bd, heq_on⟩ :=
    exists_analytic_disk_bivariateVertexLeafGenFun μ hp0 hx
  obtain ⟨han_P, hP_d⟩ := analytic_and_derivs_complexPgf μ
  let g : ℂ → ℂ := fun y ↦ bivariateVertexLeafGenFun μ y x
  let P : ℂ → ℂ := Combinatorics.Analytic.complexPgf μ
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) y₀ := by simpa [Metric.mem_ball] using hy₀
  have hg1_val : g 1 = complexLeafGenFun μ x := bivariateVertexLeafGenFun_eval_one_left μ x
  have hfx_norm : ‖complexLeafGenFun μ x‖ < 1 := by
    have hb := (hnorm_bd 1 h1_mem).trans_lt hu1
    rwa [bivariateVertexLeafGenFun_eval_one_left] at hb
  have hg_ball (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) y₀) : g y ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball] using (hnorm_bd y hy).trans_lt hu1
  have hP_sub (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) y₀) :
      P (g y) - ((offspringProb μ 0 : ℝ) : ℂ) =
        ∑' j : ℕ, ((offspringProb μ (j + 1) : ℝ) : ℂ) * g y ^ (j + 1) := by
    have hs := (hasSum_complexPgf_of_summable_norm (summable_norm_pow_of_norm_le_one μ
      ((hnorm_bd y hy).trans hu1.le))).summable
    dsimp [P, g]; rw [Combinatorics.Analytic.complexPgf_def, hs.tsum_eq_zero_add]
    simp [offspringProb_def]
  have heq_ball (y : ℂ) (hy : y ∈ Metric.ball (0 : ℂ) y₀) : g y =
      ((offspringProb μ 0 : ℝ) : ℂ) * y * x + y * (P (g y) - ((offspringProb μ 0 : ℝ) : ℂ)) := by
    rw [hP_sub y hy]; exact heq_on y hy
  have hderiv_on : ∀ y ∈ Metric.ball (0 : ℂ) y₀, deriv g y = ((offspringProb μ 0 : ℝ) : ℂ) * x +
      (P (g y) - ((offspringProb μ 0 : ℝ) : ℂ)) + y * (deriv P (g y) * deriv g y) := by
    intro y hy
    have hg_d : HasDerivAt g (deriv g y) y := (han_g y hy).differentiableAt.hasDerivAt
    have hP_d' : HasDerivAt P (deriv P (g y)) (g y) :=
      (han_P (g y) (hg_ball y hy)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun w : ℂ ↦ ((offspringProb μ 0 : ℝ) : ℂ) * w * x)
        (((offspringProb μ 0 : ℝ) : ℂ) * x) y := by
      simpa [mul_one] using ((hasDerivAt_id y).const_mul ((offspringProb μ 0 : ℝ) : ℂ)).mul_const x
    have hrhs_d := h1.add ((hasDerivAt_id y).mul
      ((HasDerivAt.comp y hP_d' hg_d).sub_const ((offspringProb μ 0 : ℝ) : ℂ)))
    have hev : g =ᶠ[𝓝 y] fun w ↦ ((offspringProb μ 0 : ℝ) : ℂ) * w * x +
        w * (P (g w) - ((offspringProb μ 0 : ℝ) : ℂ)) :=
      Filter.eventually_of_mem ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := y₀)).mem_nhds hy) heq_ball
    simpa [add_assoc] using (hg_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
  have h1_val := hderiv_on 1 h1_mem
  have hfx_eq : ((offspringProb μ 0 : ℝ) : ℂ) * x +
      (P (complexLeafGenFun μ x) - ((offspringProb μ 0 : ℝ) : ℂ)) = complexLeafGenFun μ x := by
    have hP1 := hP_sub 1 h1_mem; rw [hg1_val] at hP1
    linear_combination hP1 - complexLeafGenFun_eq μ hp0 hx.le
  rw [hg1_val, one_mul, hfx_eq] at h1_val
  have heq_1_rel : (1 - deriv P (complexLeafGenFun μ x)) * deriv g 1 = complexLeafGenFun μ x := by
    linear_combination h1_val
  obtain ⟨hf'_ne, hf'_id⟩ := eq_1_1_first μ hp0 hx
  have hD_ne : 1 - deriv P (complexLeafGenFun μ x) ≠ 0 := by
    rw [(hP_d hfx_norm).1, hf'_id, sub_sub_cancel]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hp0.ne') hf'_ne
  have hg_d : HasDerivAt g (deriv g 1) 1 := (han_g 1 h1_mem).differentiableAt.hasDerivAt
  have hg'_d : HasDerivAt (deriv g) (iteratedDeriv 2 g 1) 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_g 1 h1_mem).deriv.differentiableAt.hasDerivAt
  have hP_d1 : HasDerivAt P (deriv P (g 1)) (g 1) :=
    (han_P (g 1) (hg_ball 1 h1_mem)).differentiableAt.hasDerivAt
  have hP'_d1 : HasDerivAt (deriv P) (iteratedDeriv 2 P (g 1)) (g 1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (han_P (g 1) (hg_ball 1 h1_mem)).deriv.differentiableAt.hasDerivAt
  have hrhs2_d := (((HasDerivAt.comp 1 hP_d1 hg_d).sub_const
    ((offspringProb μ 0 : ℝ) : ℂ)).const_add (((offspringProb μ 0 : ℝ) : ℂ) * x)).add
    ((hasDerivAt_id 1).mul ((HasDerivAt.comp 1 hP'_d1 hg_d).mul hg'_d))
  have hev_d : deriv g =ᶠ[𝓝 1] fun w ↦ ((offspringProb μ 0 : ℝ) : ℂ) * x +
      (P (g w) - ((offspringProb μ 0 : ℝ) : ℂ)) + w * (deriv P (g w) * deriv g w) :=
    Filter.eventually_of_mem
      ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := y₀)).mem_nhds h1_mem) hderiv_on
  have h2_val := (hg'_d.congr_of_eventuallyEq hev_d.symm).unique hrhs2_d
  simp only [Pi.mul_apply, Function.comp_apply, id_eq] at h2_val; rw [hg1_val] at h2_val
  refine ⟨hfx_norm, hD_ne, heq_1_rel, ?_⟩
  change (1 - deriv P (complexLeafGenFun μ x)) * iteratedDeriv 2 g 1 =
    iteratedDeriv 2 P (complexLeafGenFun μ x) * deriv g 1 ^ 2 +
      2 * deriv P (complexLeafGenFun μ x) * deriv g 1
  linear_combination h2_val

/-- First explicit derivative formula `\eqref{7}` at `y = 1` for `‖x‖ < 1`:
$G'_y(1, x) = f(x) / \bigl(1 - \sum_{j \ge 1} j p_j f(x)^{j - 1}\bigr)$. -/
theorem deriv_bivariateVertexLeafGenFun_one_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      complexLeafGenFun μ x /
        (1 - ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
          complexLeafGenFun μ x ^ j) := by
  obtain ⟨hfx_norm, hD_ne, h1, _⟩ := bivariate_implicit_deriv_relations μ hp0 hx
  rw [(analytic_and_derivs_complexPgf μ).2 hfx_norm |>.1] at hD_ne h1
  exact eq_div_of_mul_eq hD_ne (by linear_combination h1)

/-- Second explicit derivative formula `\eqref{7}` at `y = 1` for `‖x‖ < 1`:
$G''_y(1, x) = \frac{\sum_{j \ge 2} j(j-1) p_j f(x)^j}{D^3} +
\frac{2 \sum_{j \ge 1} j p_j f(x)^j}{D^2}$, where $D = 1 - \sum_{j \ge 1} j p_j f(x)^{j-1}$. -/
theorem iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    iteratedDeriv 2 (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      (∑' j : ℕ, ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
          ((offspringProb μ (j + 2) : ℝ) : ℂ) * complexLeafGenFun μ x ^ (j + 2)) /
          (1 - ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
            complexLeafGenFun μ x ^ j) ^ 3 +
        2 * (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
            complexLeafGenFun μ x ^ (j + 1)) /
          (1 - ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
            complexLeafGenFun μ x ^ j) ^ 2 := by
  obtain ⟨hfx_norm, hD_ne, h1, h2⟩ := bivariate_implicit_deriv_relations μ hp0 hx
  obtain ⟨hP1, hP2⟩ := (analytic_and_derivs_complexPgf μ).2 hfx_norm
  have hg1 : deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 = complexLeafGenFun μ x /
      (1 - deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x)) :=
    eq_div_of_mul_eq hD_ne (by linear_combination h1)
  have hG2 : iteratedDeriv 2 (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      (iteratedDeriv 2 (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) *
          deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 ^ 2 +
        2 * deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) *
          deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1) /
        (1 - deriv (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x)) :=
    eq_div_of_mul_eq hD_ne (by linear_combination h2)
  have hts1 : (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
      complexLeafGenFun μ x ^ (j + 1)) = deriv (Combinatorics.Analytic.complexPgf μ)
      (complexLeafGenFun μ x) * complexLeafGenFun μ x := by
    rw [hP1, ← tsum_mul_right]; exact tsum_congr fun j ↦ by rw [pow_succ]; ring
  have hts2 : (∑' j : ℕ, ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
      ((offspringProb μ (j + 2) : ℝ) : ℂ) * complexLeafGenFun μ x ^ (j + 2)) =
      iteratedDeriv 2 (Combinatorics.Analytic.complexPgf μ) (complexLeafGenFun μ x) *
        complexLeafGenFun μ x ^ 2 := by
    rw [hP2, ← tsum_mul_right]; exact tsum_congr fun j ↦ by rw [pow_add]; ring
  rw [hts1, hts2, ← hP1, hG2, hg1]; field_simp [hD_ne]

/-- Bridge from `\eqref{7}` and `\eqref{1.1}` to `\eqref{8}` (first derivative):
$G'_y(1, x) = f(x) f'(x) / p_0$ for `‖x‖ < 1`. -/
theorem deriv_bivariateVertexLeafGenFun_one_eq_leafGenFun (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    deriv (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      complexLeafGenFun μ x * deriv (complexLeafGenFun μ) x / ((offspringProb μ 0 : ℝ) : ℂ) := by
  obtain ⟨hf'_ne, hf'_id⟩ := eq_1_1_first μ hp0 hx
  have hp0C : ((offspringProb μ 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  rw [deriv_bivariateVertexLeafGenFun_one_eq μ hp0 hx, hf'_id, sub_sub_cancel]
  field_simp [hp0C, hf'_ne]

/-- Bridge from `\eqref{7}` and `\eqref{1.1}` to `\eqref{8}` (second derivative):
$G''_y(1, x) = \frac{f''(x) f(x)^2}{p_0^2} + 2\bigl(\frac{f'(x)^2 f(x)}{p_0^2} -
\frac{f'(x) f(x)}{p_0}\bigr)$ for `‖x‖ < 1`. -/
theorem iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_leafGenFun (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    iteratedDeriv 2 (fun y ↦ bivariateVertexLeafGenFun μ y x) 1 =
      iteratedDeriv 2 (complexLeafGenFun μ) x * complexLeafGenFun μ x ^ 2 /
          ((offspringProb μ 0 : ℝ) : ℂ) ^ 2 +
        2 * (deriv (complexLeafGenFun μ) x ^ 2 * complexLeafGenFun μ x /
            ((offspringProb μ 0 : ℝ) : ℂ) ^ 2 -
          deriv (complexLeafGenFun μ) x * complexLeafGenFun μ x /
            ((offspringProb μ 0 : ℝ) : ℂ)) := by
  obtain ⟨hf'_ne, hf'_id⟩ := eq_1_1_first μ hp0 hx
  have hf''_id := eq_1_1_second μ hp0 hx
  have hp0C : ((offspringProb μ 0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hts1 : (∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * ((offspringProb μ (j + 1) : ℝ) : ℂ) *
      complexLeafGenFun μ x ^ (j + 1)) =
      (1 - ((offspringProb μ 0 : ℝ) : ℂ) / deriv (complexLeafGenFun μ) x) *
        complexLeafGenFun μ x := by
    rw [← hf'_id, ← tsum_mul_right]; exact tsum_congr fun j ↦ by rw [pow_succ]; ring
  have hts2 : (∑' j : ℕ, ((j + 2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) *
      ((offspringProb μ (j + 2) : ℝ) : ℂ) * complexLeafGenFun μ x ^ (j + 2)) =
      (((offspringProb μ 0 : ℝ) : ℂ) * iteratedDeriv 2 (complexLeafGenFun μ) x /
        deriv (complexLeafGenFun μ) x ^ 3) * complexLeafGenFun μ x ^ 2 := by
    rw [← hf''_id, ← tsum_mul_right]; exact tsum_congr fun j ↦ by rw [pow_add]; ring
  rw [iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq μ hp0 hx, hf'_id, sub_sub_cancel,
    hts1, hts2]
  field_simp [hp0C, hf'_ne]

/-- Series identification combining `\eqref{6}`, `\eqref{7}`, and `eq_8_first` on `‖x‖ < 1`. -/
theorem eq_8_first_bivariate_series (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' ℓ : ℕ, x ^ ℓ *
        ((PowerSeries.coeff ℓ (leafSeries μ * PowerSeries.derivative (leafSeries μ)) /
          offspringProb μ 0 : ℝ) : ℂ) =
      complexLeafGenFun μ x * deriv (complexLeafGenFun μ) x /
        ((offspringProb μ 0 : ℝ) : ℂ) := by
  simp_rw [← eq_8_first μ hp0]
  rw [← deriv_bivariateVertexLeafGenFun_one_eq_tsum μ hp0 hx,
    deriv_bivariateVertexLeafGenFun_one_eq_leafGenFun μ hp0 hx]

/-- Series identification combining `\eqref{6}`, `\eqref{7}`, and `eq_8_second` on `‖x‖ < 1`. -/
theorem eq_8_second_bivariate_series (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' ℓ : ℕ, x ^ ℓ *
        (((1 / offspringProb μ 0 ^ 2) *
            PowerSeries.coeff ℓ
              (PowerSeries.derivative (PowerSeries.derivative (leafSeries μ)) *
                leafSeries μ ^ 2) +
          2 * PowerSeries.coeff ℓ
            (PowerSeries.C (1 / offspringProb μ 0 ^ 2) *
                (PowerSeries.derivative (leafSeries μ) ^ 2 * leafSeries μ) -
              PowerSeries.C (1 / offspringProb μ 0) *
                (PowerSeries.derivative (leafSeries μ) * leafSeries μ)) : ℝ) : ℂ) =
      iteratedDeriv 2 (complexLeafGenFun μ) x * complexLeafGenFun μ x ^ 2 /
          ((offspringProb μ 0 : ℝ) : ℂ) ^ 2 +
        2 * (deriv (complexLeafGenFun μ) x ^ 2 * complexLeafGenFun μ x /
            ((offspringProb μ 0 : ℝ) : ℂ) ^ 2 -
          deriv (complexLeafGenFun μ) x * complexLeafGenFun μ x /
            ((offspringProb μ 0 : ℝ) : ℂ)) := by
  simp_rw [← eq_8_second μ hp0]
  rw [← iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_tsum μ hp0 hx,
    iteratedDeriv_two_bivariateVertexLeafGenFun_one_eq_leafGenFun μ hp0 hx]

end Papers.arxiv_2305_03690
