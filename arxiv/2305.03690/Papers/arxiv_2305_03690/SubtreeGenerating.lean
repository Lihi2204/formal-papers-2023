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
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Subtree Leaf Expectations, Convolution Recursion, and Lemma 1

Formalizes Section 2 (`\eqref{3}`, `\eqref{4}`, and **Lemma 1** `\label{lem1}`) of Boris Pittel,
"Counting subtrees of the branching process tree by the number of leaves" (`arXiv:2305.03690v1`).

## Main declarations

- `Papers.arxiv_2305_03690.jointSubtreeLeafExp`
- `Papers.arxiv_2305_03690.jointSubtreeLeafExp_eq_sum`
- `Papers.arxiv_2305_03690.jointSubtreeLeafExp_self`
- `Papers.arxiv_2305_03690.hasSum_jointSubtreeLeafExp_pow`
- `Papers.arxiv_2305_03690.lemma1_condExp_subtreeLeafCount`
- `Papers.arxiv_2305_03690.lemma1_condExp_subtreeLeafCount_coeff`

## Source correspondence & formalization notes

- `main.tex` Section 2 (`\eqref{3}`, `\eqref{4}`, Lemma 1
  `\label{lem1}`).
- **Section 2 (`main.tex` lines 164, 192, 197)**: $f(t, t) = \mathbb{P}(L = t) / (1 - p_1)$ and
  prefactor $1 / p_0$ in `\eqref{4}` and Lemma 1 when $p_1 > 0$.
-/

public section

namespace Papers.arxiv_2305_03690

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat PowerSeries.WithPiTopology Topology

/-! ### Shared Discrete-Measure & Power-Series Helpers -/

private lemma integrable_discrete_of_tsum_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) {g : α → ℝ}
    (hg : Summable g) (hfg : ∀ x, P.real {x} * ‖f x‖ ≤ g x) : Integrable f P := by
  refine ⟨.of_discrete, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have h1 : ∀ x, ENNReal.ofReal ‖f x‖ * P {x} ≤ ENNReal.ofReal (g x) := fun x ↦ by
    rw [mul_comm, ← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hfg x)
  exact lt_of_le_of_lt ((tsum_le_tsum h1).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun x ↦ (mul_nonneg measureReal_nonneg (norm_nonneg _)).trans
      (hfg x)) hg).symm) ENNReal.ofReal_lt_top

private lemma integrable_of_bounded_discrete {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) (C : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' .of_discrete (Eventually.of_forall hf)

private lemma integrable_finset_sum_discrete {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_discrete {α : Type*} [MeasurableSpace α] (P : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∑ i ∈ s, ∫ x, f i x ∂P = ∫ x, (∑ i ∈ s, f i x) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_discrete P s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma measureReal_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (S : Set α)
    [DecidablePred (· ∈ S)] :
    P.real S = ∑' x : α, if x ∈ S then P.real {x} else 0 := by
  have hint : Integrable (fun _ : α ↦ (1 : ℝ)) P := integrable_const (1 : ℝ)
  have h1 := integral_countable (hint.indicator (hs := .of_discrete) (s := S))
  rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma setIntegral_eq_tsum_ite {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (S : Set α)
    [DecidablePred (· ∈ S)] (f : α → ℝ) (hf : Integrable (fun x ↦ if x ∈ S then f x else 0) P) :
    ∫ x in S, f x ∂P = ∑' x : α, if x ∈ S then P.real {x} * f x else 0 := by
  have hind : S.indicator f = fun x ↦ if x ∈ S then f x else 0 := by ext x; simp [Set.indicator]
  have h1 := integral_countable (hind ▸ hf)
  rw [integral_indicator .of_discrete] at h1
  exact h1.trans (tsum_congr fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])

private lemma summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] :
    Summable fun x : α ↦ P.real {x} := by
  have h1 : (∑' x : α, P {x}) ≠ ⊤ := by
    rw [← measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_of_singleton]
    exact measure_ne_top P Set.univ
  exact (ENNReal.summable_toReal h1).congr fun _ ↦ rfl

private lemma summable_real_singleton_mul_of_integrable {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    {f : α → ℝ} (hf : Integrable f P) :
    Summable fun x : α ↦ P.real {x} * |f x| := by
  have hfin : (∑' x : α, ENNReal.ofReal (P.real {x} * |f x|)) < ⊤ := by
    have hc : (fun x : α ↦ ENNReal.ofReal (P.real {x} * |f x|)) =
        fun x : α ↦ ENNReal.ofReal |f x| * P {x} := funext fun x ↦ by
      rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
    rw [hc]; simpa [hasFiniteIntegral_iff_norm, lintegral_countable'] using hf.2
  exact (ENNReal.summable_toReal hfin.ne).congr fun x ↦
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (abs_nonneg (f x)))

private lemma sum_antidiagonal_eq_Iic (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ ab ∈ Finset.antidiagonal n, f ab.1 ab.2 = ∑ m ∈ Finset.Iic n, f m (n - m) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : Finset.range (n + 1) = Finset.Iic n := by ext x; simp
  rw [hr]

private lemma tsum_prod_ite_eq {α β : Type*}
    (f : α → ℕ) (g : β → ℕ) {w₁ : α → ℝ} {w₂ : β → ℝ}
    (hw₁ : Summable w₁) (hw₂ : Summable w₂)
    (hw₁_nn : ∀ a, 0 ≤ w₁ a) (hw₂_nn : ∀ b, 0 ≤ w₂ b) (ℓ : ℕ) :
    (∑' p : α × β, if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ,
        (∑' a : α, if f a = m then w₁ a else 0) *
          (∑' b : β, if g b = ℓ - m then w₂ b else 0) := by
  have hterm : ∀ p : α × β, (if f p.1 + g p.2 = ℓ then w₁ p.1 * w₂ p.2 else 0) =
      ∑ m ∈ Finset.Iic ℓ, (if f p.1 = m then w₁ p.1 else 0) *
        (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun p ↦ by
    by_cases htot : f p.1 + g p.2 = ℓ
    · rw [ite_eq_left htot, Finset.sum_eq_single (f p.1)]
      · simp [show g p.2 = ℓ - f p.1 by omega]
      · intro m _ hne; simp [hne.symm]
      · intro hnot; rw [Finset.mem_Iic] at hnot; omega
    · rw [ite_eq_right htot]; symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_Iic] at hm
      by_cases hm' : f p.1 = m
      · simp [hm', show g p.2 ≠ ℓ - m by omega]
      · simp [hm']
  have hs1 : ∀ m : ℕ, Summable fun a : α ↦ if f a = m then w₁ a else 0 := fun m ↦
    hw₁.of_nonneg_of_le (fun a ↦ by split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun a ↦ by split_ifs <;> [exact le_rfl; exact hw₁_nn a])
  have hs2 : ∀ m : ℕ, Summable fun b : β ↦ if g b = ℓ - m then w₂ b else 0 := fun m ↦
    hw₂.of_nonneg_of_le (fun b ↦ by split_ifs <;> [exact hw₂_nn b; exact le_rfl])
      (fun b ↦ by split_ifs <;> [exact le_rfl; exact hw₂_nn b])
  have hprod : ∀ m : ℕ, Summable fun p : α × β ↦
      (if f p.1 = m then w₁ p.1 else 0) * (if g p.2 = ℓ - m then w₂ p.2 else 0) := fun m ↦
    (hs1 m).mul_of_nonneg (hs2 m) (fun a ↦ by dsimp; split_ifs <;> [exact hw₁_nn a; exact le_rfl])
      (fun b ↦ by dsimp; split_ifs <;> [exact hw₂_nn b; exact le_rfl])
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun m _ ↦ hprod m]
  exact Finset.sum_congr rfl fun m _ ↦ ((hs1 m).tsum_mul_tsum (hs2 m) (hprod m)).symm

private lemma pi_terminalTreeLaw_real_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : Fin k → OrderedTree) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real {F} =
      ∏ i : Fin k, (terminalTreeLaw μ).real {F i} := by
  have hset : ({F} : Set (Fin k → OrderedTree)) = Set.univ.pi fun i ↦ {F i} := by
    ext G; simp [funext_iff]
  rw [Measure.real, hset, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private lemma node_succ_injective :
    Function.Injective (fun p : (Σ j : ℕ, Fin (j + 1) → OrderedTree) ↦
      OrderedTree.node (p.1 + 1) p.2) := by
  rintro ⟨j₁, F₁⟩ ⟨j₂, F₂⟩ heq
  obtain rfl : j₁ = j₂ := Nat.succ.inj (by
    simpa [OrderedTree.outDegree_node_nil] using
      congrArg (fun T : OrderedTree ↦ T.outDegree []) heq)
  congr 1; funext i
  have hsub := congrArg (fun T : OrderedTree ↦ T.subtreeAt [(i : ℕ)]) heq
  rwa [OrderedTree.subtreeAt_node_singleton, OrderedTree.subtreeAt_node_singleton] at hsub

private lemma integrable_branch_node (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (j : ℕ) (hpj : 0 < offspringProb μ (j + 1))
    {Φ : OrderedTree → ℝ} (hΦ : Integrable Φ (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F))
      (Measure.pi fun _ ↦ terminalTreeLaw μ) := by
  have hs := ((summable_real_singleton_mul_of_integrable (terminalTreeLaw μ) hΦ).comp_injective
    (node_succ_injective.comp (sigma_mk_injective (i := j)))).mul_left (offspringProb μ (j + 1))⁻¹
  refine integrable_discrete_of_tsum_le _ _ hs fun F ↦ le_of_eq ?_
  dsimp [Function.comp_def]
  rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0, OrderedTree.vertices_node,
    ProbabilityTheory.gwTreeWeight_treeBranch μ fun i ↦ (F i).isTree, offspringProb_def,
    pi_terminalTreeLaw_real_singleton]
  simp_rw [terminalTreeLaw_real_singleton_of_isCriticalOffspring μ hp0]
  rw [← mul_assoc (μ.real {j + 1})⁻¹, ← mul_assoc (μ.real {j + 1})⁻¹,
    inv_mul_cancel₀ (by simpa [offspringProb_def] using hpj.ne'), one_mul]

private lemma pi_terminalTreeLaw_real_sum_leafCount_eq (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (k ℓ : ℕ) :
    (Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ).real
      {F : Fin k → OrderedTree | ∑ i : Fin k, (F i).leafCount = ℓ} =
      PowerSeries.coeff ℓ (leafSeries μ ^ k) := by
  classical
  induction k generalizing ℓ with
  | zero =>
    have hset : ({F : Fin 0 → OrderedTree | ∑ i : Fin 0, (F i).leafCount = ℓ} :
        Set (Fin 0 → OrderedTree)) = if ℓ = 0 then Set.univ else ∅ := by
      ext F; split_ifs with h0 <;> simp [h0, eq_comm]
    rw [hset, pow_zero]; split_ifs with h0
    · subst h0; simp [probReal_univ]
    · simp [h0]
  | succ k ih =>
    let Pk1 := Measure.pi fun _ : Fin (k + 1) ↦ terminalTreeLaw μ
    let Pk := Measure.pi fun _ : Fin k ↦ terminalTreeLaw μ
    let e : (Fin k → OrderedTree) × OrderedTree ≃ (Fin (k + 1) → OrderedTree) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (k + 1) ↦ OrderedTree)
    rw [measureReal_eq_tsum_ite Pk1, ← e.tsum_eq]
    have hcongr : (fun p : (Fin k → OrderedTree) × OrderedTree ↦
        if e p ∈ {F : Fin (k + 1) → OrderedTree | ∑ i : Fin (k + 1), (F i).leafCount = ℓ} then
          Pk1.real {e p} else 0) =
        fun p ↦ if (∑ i : Fin k, (p.1 i).leafCount) + p.2.leafCount = ℓ then
          Pk.real {p.1} * (terminalTreeLaw μ).real {p.2} else 0 := by
      ext ⟨F, T⟩
      have he_snoc : e (F, T) = @Fin.snoc k (fun _ ↦ OrderedTree) F T := rfl
      have hsum_eq : (∑ i : Fin (k + 1), (e (F, T) i).leafCount) =
          (∑ i : Fin k, (F i).leafCount) + T.leafCount := by
        rw [he_snoc, Fin.sum_univ_castSucc]; simp
      have hprob : Pk1.real {e (F, T)} = Pk.real {F} * (terminalTreeLaw μ).real {T} := by
        dsimp [Pk1, Pk]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton,
          he_snoc, Fin.prod_univ_castSucc]; simp
      simp only [Set.mem_ofPred, hsum_eq, hprob]
    rw [hcongr, tsum_prod_ite_eq (fun F : Fin k → OrderedTree ↦ ∑ i, (F i).leafCount)
      OrderedTree.leafCount (summable_real_singleton Pk)
      (summable_real_singleton (terminalTreeLaw μ)) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg) ℓ, pow_succ, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic (f := fun m r ↦
        PowerSeries.coeff m (leafSeries μ ^ k) * PowerSeries.coeff r (leafSeries μ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := measureReal_eq_tsum_ite Pk {a : Fin k → OrderedTree | ∑ i, (a i).leafCount = m}
    have h2 := measureReal_eq_tsum_ite (terminalTreeLaw μ) {b : OrderedTree | b.leafCount = ℓ - m}
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [← h1, ← h2, ih m, ← leafProb_def, coeff_leafSeries]

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℝ}
    (hf0 : PowerSeries.constantCoeff f = 0) {d n : ℕ} (hnd : n < d) :
    PowerSeries.coeff n (f ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 < d
    · rw [ih ha, zero_mul]
    · have hb : ab.2 = 0 := by omega
      rw [hb, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, mul_zero]

private lemma summable_C_mul_leafSeries_pow_nat (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * leafSeries μ ^ j := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; intro d
  refine summable_of_ne_finset_zero (s := Finset.range (d + 1)) fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [PowerSeries.coeff_C_mul, coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (by omega),
    mul_zero]

private lemma summable_C_mul_leafSeries_pow (μ : Measure ℕ) (c : ℕ → ℝ) :
    Summable fun j : ℕ ↦ PowerSeries.C (c j) * leafSeries μ ^ (j + 1) := by
  simpa [pow_succ, mul_assoc] using (summable_C_mul_leafSeries_pow_nat μ c).mul_right (leafSeries μ)

private lemma hasSum_mul_tsum_C_mul_leafSeries_pow (μ : Measure ℕ) (S : PowerSeries ℝ)
    (c : ℕ → ℝ) (n : ℕ) :
    HasSum (fun j : ℕ ↦ c j * PowerSeries.coeff n (S * leafSeries μ ^ j))
      (PowerSeries.coeff n (S * ∑' j : ℕ, PowerSeries.C (c j) * leafSeries μ ^ j)) := by
  have hs := ((summable_C_mul_leafSeries_pow_nat μ c).hasSum.mul_left S).map
    (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)
  exact hs.congr_fun fun j ↦ by
    dsimp only [Function.comp_def]; rw [mul_left_comm S, PowerSeries.coeff_C_mul]

private lemma hasSum_deriv_powerSeries_ball {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k + 1 : ℕ) : ℝ)) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : ℕ ↦ (((j + 1 : ℕ) : ℂ) * a (j + 1) * w ^ j))
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w) := by
  let r : ℝ := (‖w‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hsum_u : Summable fun k : ℕ ↦ C * ((k + 1 : ℕ) : ℝ) * r ^ k := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg hr_pos.le])).mul_left C).add
      ((summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C)).congr fun k ↦ ?_
    push_cast; simp [pow_one]; ring
  have hd := Complex.hasSum_deriv_of_summable_norm
    (F := fun (k : ℕ) (z : ℂ) ↦ a k * z ^ k) hsum_u
    (fun k ↦ ((differentiable_id.pow k).const_mul (a k)).differentiableOn) Metric.isOpen_ball
    (fun k z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz; rw [norm_mul, norm_pow]
      exact mul_le_mul (ha k) (pow_le_pow_left₀ (norm_nonneg z) hz.le k) (by positivity)
        (by positivity)) hw_mem
  have hd' : HasSum (fun k : ℕ ↦ deriv (fun z : ℂ ↦ a k * z ^ k) w)
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, a k * z ^ k) w +
        ∑ i ∈ Finset.range 1, deriv (fun z : ℂ ↦ a i * z ^ i) w) := by simp; simpa using hd
  refine ((hasSum_nat_add_iff 1).mpr hd').congr_fun fun j ↦ ?_
  have h1 : HasDerivAt (fun z : ℂ ↦ a (j + 1) * z ^ (j + 1))
      (a (j + 1) * (((j + 1 : ℕ) : ℂ) * w ^ j)) w := by
    simpa using (hasDerivAt_pow (j + 1) w).const_mul (a (j + 1))
  rw [h1.deriv]; ring

/-! ### Joint Subtree Leaf Expectations and Lemma 1 -/

/-- Joint expectation $f(\ell, t) = \mathbb{E}[X(t)\mathbf{1}_{\{L = \ell\}}]$ of the number of
$t$-leaf subtrees on the event $\{L = \ell\}$. -/
@[expose] noncomputable def jointSubtreeLeafExp (μ : Measure ℕ) (ℓ t : ℕ) : ℝ :=
  ∫ T in {T : OrderedTree | T.leafCount = ℓ}, (T.subtreeLeafCount t : ℝ) ∂terminalTreeLaw μ

/-- Definitional unfolding of `jointSubtreeLeafExp`. -/
theorem jointSubtreeLeafExp_def (μ : Measure ℕ) (ℓ t : ℕ) :
    jointSubtreeLeafExp μ ℓ t =
      ∫ T in {T : OrderedTree | T.leafCount = ℓ},
        (T.subtreeLeafCount t : ℝ) ∂terminalTreeLaw μ := rfl

/-- For $\ell < t$, $f(\ell, t) = 0$. -/
theorem jointSubtreeLeafExp_eq_zero_of_lt (μ : Measure ℕ) {ℓ t : ℕ} (hlt : ℓ < t) :
    jointSubtreeLeafExp μ ℓ t = 0 := by
  rw [jointSubtreeLeafExp_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun T (hT : T.leafCount = ℓ) ↦ ?_
  rw [T.subtreeLeafCount_eq_zero_of_gt (hT ▸ hlt), Nat.cast_zero]

/-- Relation $f(\ell, t) = \mathbb{P}(L = \ell) \cdot \mathbb{E}[X(t) \mid L = \ell]$. -/
theorem jointSubtreeLeafExp_eq_mul_condExp (μ : Measure ℕ) [IsProbabilityMeasure μ] (ℓ t : ℕ) :
    jointSubtreeLeafExp μ ℓ t =
      leafProb μ ℓ * condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ := by
  by_cases hℓ : leafProb μ ℓ = 0
  · have hnull : (terminalTreeLaw μ) {T : OrderedTree | T.leafCount = ℓ} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hℓ
    rw [jointSubtreeLeafExp_def, hℓ, zero_mul, setIntegral_measure_zero _ hnull]
  · rw [condExpGivenLeaves_def, jointSubtreeLeafExp_def, ← mul_assoc, mul_inv_cancel₀ hℓ, one_mul]

private noncomputable def offspringDerivSeries (μ : Measure ℕ) : PowerSeries ℝ :=
  ∑' j : ℕ, PowerSeries.C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) * leafSeries μ ^ j

private lemma coeff_derivative_tsum {ι : Type*} (f : ι → PowerSeries ℝ) (hf : Summable f)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative (∑' i : ι, f i)) =
      ∑' i : ι, PowerSeries.coeff n (PowerSeries.derivative (f i)) := by
  have h1 := (hf.hasSum.map (PowerSeries.coeff (n + 1))
    (PowerSeries.WithPiTopology.continuous_coeff ℝ (n + 1))).tsum_eq
  rw [PowerSeries.coeff_derivative, ← h1, ← tsum_mul_right]
  exact tsum_congr fun i ↦ by rw [Function.comp_apply, PowerSeries.coeff_derivative]

private lemma derivative_leafSeries_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    PowerSeries.derivative (leafSeries μ) =
      PowerSeries.C (offspringProb μ 0) +
        offspringDerivSeries μ * PowerSeries.derivative (leafSeries μ) := by
  ext n
  have h1 := congrArg (PowerSeries.coeff n ∘ PowerSeries.derivative) (leafSeries_eq μ hp0)
  dsimp only [Function.comp_apply] at h1
  rw [h1, map_add, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    PowerSeries.derivative_X, smul_eq_mul, mul_one, map_add]
  refine congrArg (PowerSeries.coeff n (PowerSeries.C (offspringProb μ 0)) + ·) ?_
  rw [coeff_derivative_tsum _ (summable_C_mul_leafSeries_pow μ _) n]
  have hsum_d := summable_C_mul_leafSeries_pow_nat μ
    fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)
  have h2 :
      (∑' j : ℕ, PowerSeries.coeff n
        (PowerSeries.C (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) *
          leafSeries μ ^ j * PowerSeries.derivative (leafSeries μ))) =
      PowerSeries.coeff n (offspringDerivSeries μ * PowerSeries.derivative (leafSeries μ)) :=
    ((hsum_d.hasSum.mul_right (PowerSeries.derivative (leafSeries μ))).map
      (PowerSeries.coeff n) (PowerSeries.WithPiTopology.continuous_coeff ℝ n)).tsum_eq
  refine (tsum_congr fun j ↦ ?_).trans h2
  congr 1
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    PowerSeries.derivative_pow, Nat.add_sub_cancel, map_mul, map_natCast]; ring

private lemma coeff_zero_offspringDerivSeries (μ : Measure ℕ) :
    PowerSeries.coeff 0 (offspringDerivSeries μ) = offspringProb μ 1 := by
  have hsum_d := summable_C_mul_leafSeries_pow_nat μ
    fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)
  have h1 := (hsum_d.hasSum.map (PowerSeries.coeff 0)
    (PowerSeries.WithPiTopology.continuous_coeff ℝ 0)).tsum_eq
  rw [offspringDerivSeries, ← h1, tsum_eq_single 0]
  · simp
  · intro j hj; dsimp only [Function.comp_def]
    rw [PowerSeries.coeff_C_mul,
      coeff_pow_eq_zero_of_lt (constantCoeff_leafSeries μ) (Nat.pos_of_ne_zero hj), mul_zero]

private lemma isUnit_constantCoeff_derivative_leafSeries (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    IsUnit (PowerSeries.constantCoeff (PowerSeries.derivative (leafSeries μ))) := by
  have h0 := congrArg PowerSeries.constantCoeff (derivative_leafSeries_eq μ hp0)
  rw [map_add, PowerSeries.constantCoeff_C, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply (offspringDerivSeries μ),
    coeff_zero_offspringDerivSeries] at h0
  have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
    have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
  exact isUnit_iff_ne_zero.mpr fun hz ↦ by rw [hz] at h0; linarith

private lemma offspringDerivSeries_eq_one_sub (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    offspringDerivSeries μ =
      1 - PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹ := by
  have h1 := derivative_leafSeries_eq μ hp0
  have hmul : (1 - offspringDerivSeries μ) * PowerSeries.derivative (leafSeries μ) =
      PowerSeries.C (offspringProb μ 0) := by linear_combination h1
  have hinv : 1 - offspringDerivSeries μ =
      PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹ := by
    calc 1 - offspringDerivSeries μ
        = ((1 - offspringDerivSeries μ) * PowerSeries.derivative (leafSeries μ)) *
            (PowerSeries.derivative (leafSeries μ))⁻¹ := by
          rw [mul_assoc, PowerSeries.mul_inv_cancel _
            (isUnit_constantCoeff_derivative_leafSeries μ hp0).ne_zero, mul_one]
      _ = PowerSeries.C (offspringProb μ 0) *
            (PowerSeries.derivative (leafSeries μ))⁻¹ := by rw [hmul]
  rw [← sub_sub_self 1 (offspringDerivSeries μ), hinv]

private lemma coeff_zero_one_sub_C_mul_inv_derivative (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) :
    PowerSeries.coeff 0
        (1 - PowerSeries.C (offspringProb μ 0) * (PowerSeries.derivative (leafSeries μ))⁻¹) =
      offspringProb μ 1 := by
  rw [← offspringDerivSeries_eq_one_sub μ hp0, coeff_zero_offspringDerivSeries]

private lemma nat_pow_add_le_mul_sum {k m : ℕ} (hk : 1 ≤ k) (a : Fin k → ℕ) :
    (1 + ∑ i : Fin k, a i) ^ m ≤ k ^ m * ∑ i : Fin k, (a i + 1) ^ m := by
  have h1 : 1 + ∑ i : Fin k, a i ≤ ∑ i : Fin k, (a i + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]; omega
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun i ↦ a i + 1) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hsum_le : ∑ i : Fin k, (a i + 1) ≤ k * (a i₀ + 1) :=
    (Finset.sum_le_sum fun i _ ↦ hmax i (Finset.mem_univ i)).trans_eq (by simp)
  calc (1 + ∑ i : Fin k, a i) ^ m ≤ (k * (a i₀ + 1)) ^ m := Nat.pow_le_pow_left (h1.trans hsum_le) m
    _ = k ^ m * (a i₀ + 1) ^ m := Nat.mul_pow k (a i₀ + 1) m
    _ ≤ k ^ m * ∑ i : Fin k, (a i + 1) ^ m :=
        Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun i : Fin k ↦ (a i + 1) ^ m)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

private noncomputable def treeMomentBound (μ : Measure ℕ) (m ℓ : ℕ) : ℝ :=
  (if ℓ = 1 then offspringProb μ 0 else 0) +
  offspringProb μ 1 * ∑ q ∈ Finset.range m, (m.choose q : ℝ) *
    ∫ T, (if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ q else 0) ∂terminalTreeLaw μ +
  ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ m *
    (((j + 2 : ℕ) : ℝ) * ∑ s ∈ Finset.range ℓ,
      ∫ T, (if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0)
        ∂terminalTreeLaw μ))

private lemma treeMomentBound_nonneg (μ : Measure ℕ) (m ℓ : ℕ) : 0 ≤ treeMomentBound μ m ℓ := by
  rw [treeMomentBound]
  refine add_nonneg (add_nonneg (by split_ifs <;> simp [offspringProb_nonneg])
    (mul_nonneg (offspringProb_nonneg μ 1) (Finset.sum_nonneg fun q _ ↦
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun T ↦ by split_ifs <;> positivity))))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (offspringProb_nonneg μ (j + 2))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun s _ ↦ integral_nonneg fun T ↦ by split_ifs <;> positivity))))

private lemma treeMomentTail_le (μ : Measure ℕ) [IsProbabilityMeasure μ] (m ℓ j N : ℕ)
    (hchild_int : ∀ s < ℓ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0)
      (terminalTreeLaw μ)) :
    offspringProb μ (j + 2) •
      (∫ F : Fin (j + 2) → OrderedTree,
        (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
          if (OrderedTree.node (j + 2) F).leafCount = ℓ then
            ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ m else 0
        else 0) ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
      offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ m *
        (((j + 2 : ℕ) : ℝ) * ∑ s ∈ Finset.range ℓ,
          ∫ T, (if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0)
            ∂terminalTreeLaw μ)) := by
  let Pj2 := Measure.pi fun _ : Fin (j + 2) ↦ terminalTreeLaw μ
  let H : OrderedTree → ℝ := fun T ↦
    ∑ s ∈ Finset.range ℓ, if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0
  have hH_int : Integrable H (terminalTreeLaw μ) :=
    integrable_finset_sum_discrete _ _ _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)
  have hchild_lt : ∀ F : Fin (j + 2) → OrderedTree,
      (∑ i : Fin (j + 2), (F i).leafCount = ℓ) → ∀ i : Fin (j + 2), (F i).leafCount < ℓ := by
    intro F hsum i
    let i' : Fin (j + 2) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : i ≠ i' := by
      by_cases hi0 : (i : ℕ) = 0 <;> (intro h; have hv := congrArg Fin.val h; simp [i', hi0] at hv)
    have h2 := Finset.add_le_sum (f := fun r : Fin (j + 2) ↦ (F r).leafCount)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ i') hne
    have hpos := (F i').leafCount_pos; linarith
  have hpt : ∀ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = ℓ then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ m else 0
      else 0) ≤ ((j + 2 : ℕ) : ℝ) ^ m * ∑ i : Fin (j + 2), H (F i) := fun F ↦ by
    split_ifs with hVN hL
    · have hsum_L : ∑ i : Fin (j + 2), (F i).leafCount = ℓ := by
        simpa [OrderedTree.leafCount_node] using hL
      have hreal : (((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ m) ≤
          ((j + 2 : ℕ) : ℝ) ^ m * ∑ i : Fin (j + 2), (((F i).vertexCount + 1 : ℕ) : ℝ) ^ m := by
        rw [OrderedTree.vertexCount_node]
        exact_mod_cast nat_pow_add_le_mul_sum (by omega : 1 ≤ j + 2)
          (fun i : Fin (j + 2) ↦ (F i).vertexCount)
      refine hreal.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
      exact (Finset.single_le_sum (fun s _ ↦ by split_ifs <;> positivity)
        (Finset.mem_range.mpr (hchild_lt F hsum_L i))).trans' (by simp)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have hcoord_int : ∀ i : Fin (j + 2),
      Integrable (fun F : Fin (j + 2) → OrderedTree ↦ H (F i)) Pj2 := fun i ↦
    ((measurePreserving_eval (fun _ ↦ terminalTreeLaw μ) i).integrable_comp
      hH_int.aestronglyMeasurable).mpr hH_int
  have hint_le : (∫ F : Fin (j + 2) → OrderedTree,
      (if (OrderedTree.node (j + 2) F).vertexCount ≤ N + 1 then
        if (OrderedTree.node (j + 2) F).leafCount = ℓ then
          ((OrderedTree.node (j + 2) F).vertexCount : ℝ) ^ m else 0
      else 0) ∂Pj2) ≤
      ((j + 2 : ℕ) : ℝ) ^ m * (((j + 2 : ℕ) : ℝ) * ∫ T, H T ∂terminalTreeLaw μ) := by
    refine (integral_mono (integrable_of_bounded_discrete Pj2 _ (((N + 1 : ℕ) : ℝ) ^ m)
      (fun F ↦ by
        split_ifs with hN hL
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hN) m
        · rw [norm_zero]; positivity
        · rw [norm_zero]; positivity))
      ((integrable_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i).const_mul _)
      hpt).trans_eq ?_
    rw [integral_const_mul, ← integral_finset_sum_discrete _ _ _ fun i _ ↦ hcoord_int i]
    have heach : ∀ i : Fin (j + 2),
        ∫ F : Fin (j + 2) → OrderedTree, H (F i) ∂Pj2 = ∫ T, H T ∂terminalTreeLaw μ := by
      intro i
      rw [← (measurePreserving_eval (fun _ : Fin (j + 2) ↦ terminalTreeLaw μ) i).map_eq,
        integral_map (measurable_pi_apply i).aemeasurable .of_discrete]
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [smul_eq_mul,
    integral_finset_sum_discrete _ _ _ fun s hs ↦ hchild_int s (Finset.mem_range.mp hs)]
  exact mul_le_mul_of_nonneg_left hint_le (offspringProb_nonneg μ (j + 2))

private lemma integrable_tree_indicator_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (m ℓ : ℕ) :
    Integrable (fun T : OrderedTree ↦
      if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ m else 0) (terminalTreeLaw μ) := by
  induction m using Nat.strong_induction_on generalizing ℓ with
  | ind m ihm =>
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ihℓ =>
      let g : OrderedTree → ℝ := fun T ↦ if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ m else 0
      have hg_nn : ∀ T, 0 ≤ g T := fun T ↦ by dsimp [g]; split_ifs <;> positivity
      let gN : ℕ → OrderedTree → ℝ := fun N T ↦ if T.vertexCount ≤ N then g T else 0
      have hgN_bound : ∀ (N : ℕ) (T : OrderedTree), ‖gN N T‖ ≤ (N : ℝ) ^ m := fun N T ↦ by
        dsimp [gN, g]; split_ifs with hN hL
        · rw [abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg T.vertexCount) (Nat.cast_le.mpr hN) m
        · simp [pow_nonneg]
        · simp [pow_nonneg]
      have hgN_int : ∀ N, Integrable (gN N) (terminalTreeLaw μ) :=
        fun N ↦ integrable_of_bounded_discrete _ _ _ (hgN_bound N)
      have hchild_int : ∀ s < ℓ,
          Integrable (fun T : OrderedTree ↦
            if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0)
            (terminalTreeLaw μ) := by
        intro s hs
        have hbin : (fun T : OrderedTree ↦
            if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0) =
            fun T : OrderedTree ↦ ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
              (if T.leafCount = s then (T.vertexCount : ℝ) ^ q else 0) := by
          ext T; split_ifs with hL
          · push_cast; rw [add_pow]; refine Finset.sum_congr rfl fun q _ ↦ ?_; simp; ring
          · simp
        rw [hbin]; refine integrable_finset_sum_discrete _ _ _ fun q hq ↦ ?_
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) with rfl | hqm
        · exact (ihℓ s hs).const_mul _
        · exact (ihm q hqm s).const_mul _
      have hp1 : offspringProb μ 1 < 1 := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0
      have h1p1 : 0 < 1 - offspringProb μ 1 := sub_pos.mpr hp1
      have hN_le : ∀ N : ℕ,
          ∫ T, gN N T ∂terminalTreeLaw μ ≤ treeMomentBound μ m ℓ / (1 - offspringProb μ 1) := by
        intro N; induction N with
        | zero =>
          have h0 : gN 0 = fun _ ↦ 0 := by
            ext T; dsimp [gN]; have hV := T.vertexCount_pos; split_ifs with hle <;> [linarith; rfl]
          rw [h0, integral_zero]; exact div_nonneg (treeMomentBound_nonneg μ m ℓ) h1p1.le
        | succ N ihN =>
          have hbr := integral_terminalTreeLaw_branch μ hp0 (gN (N + 1)) (hgN_int (N + 1))
          have hleaf_le : offspringProb μ 0 • gN (N + 1) OrderedTree.leaf ≤
              if ℓ = 1 then offspringProb μ 0 else 0 := by
            rw [smul_eq_mul]; dsimp [gN, g]; rw [OrderedTree.leafCount_leaf]
            by_cases h1 : ℓ = 1 <;> simp [h1, eq_comm]
          have h0_le : offspringProb μ 1 •
              (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
              offspringProb μ 1 * (∫ T, gN N T ∂terminalTreeLaw μ) +
                offspringProb μ 1 * ∑ q ∈ Finset.range m, (m.choose q : ℝ) *
                  ∫ T, (if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ q else 0)
                    ∂terminalTreeLaw μ := by
            let P1 := Measure.pi fun _ : Fin 1 ↦ terminalTreeLaw μ
            let e1 : OrderedTree ≃ (Fin 1 → OrderedTree) :=
              (Equiv.funUnique (Fin 1) OrderedTree).symm
            have hcomp1 : (∫ F : Fin 1 → OrderedTree, gN (N + 1) (OrderedTree.node 1 F) ∂P1) =
                ∫ T : OrderedTree, gN (N + 1) (OrderedTree.node 1 (e1 T)) ∂terminalTreeLaw μ := by
              rw [integral_countable (integrable_of_bounded_discrete P1 _ (((N + 1 : ℕ) : ℝ) ^ m)
                  (fun F ↦ hgN_bound (N + 1) _)),
                integral_countable (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ m)
                  (fun T ↦ hgN_bound (N + 1) _)), ← e1.tsum_eq]
              refine tsum_congr fun T ↦ ?_; congr 1
              dsimp [P1]; rw [pi_terminalTreeLaw_real_singleton, Fin.prod_univ_one]; simp [e1]
            rw [smul_eq_mul, hcomp1]
            have hpt : ∀ T : OrderedTree, gN (N + 1) (OrderedTree.node 1 (e1 T)) ≤
                gN N T + ∑ q ∈ Finset.range m, (m.choose q : ℝ) *
                  (if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ q else 0) := fun T ↦ by
              have hV : (OrderedTree.node 1 (e1 T)).vertexCount = 1 + T.vertexCount := by
                rw [OrderedTree.vertexCount_node]; simp [e1]
              have hL : (OrderedTree.node 1 (e1 T)).leafCount = T.leafCount := by
                rw [OrderedTree.leafCount_node]; simp [e1]
              dsimp [gN, g]; rw [hV, hL]
              by_cases hVN : T.vertexCount ≤ N
              · rw [ite_eq_left (by omega : 1 + T.vertexCount ≤ N + 1), ite_eq_left hVN]
                by_cases hTL : T.leafCount = ℓ
                · simp_rw [ite_eq_left hTL]; push_cast
                  rw [add_comm (1 : ℝ), add_pow, Finset.sum_range_succ, add_comm]; simp [mul_comm]
                · simp [hTL]
              · rw [ite_eq_right (by omega : ¬ (1 + T.vertexCount ≤ N + 1)), ite_eq_right hVN]
                exact add_nonneg le_rfl (Finset.sum_nonneg fun q _ ↦
                  mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity))
            have hrhs_int : Integrable (fun T : OrderedTree ↦
                gN N T + ∑ q ∈ Finset.range m, (m.choose q : ℝ) *
                  (if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ q else 0)) (terminalTreeLaw μ) :=
              (hgN_int N).add (integrable_finset_sum_discrete _ _ _ fun q hq ↦
                (ihm q (Finset.mem_range.mp hq) ℓ).const_mul _)
            have hmono_int := integral_mono (integrable_of_bounded_discrete (terminalTreeLaw μ)
              (fun T ↦ gN (N + 1) (OrderedTree.node 1 (e1 T))) (((N + 1 : ℕ) : ℝ) ^ m)
              (fun T ↦ hgN_bound (N + 1) _)) hrhs_int hpt
            rw [integral_add (hgN_int N) (integrable_finset_sum_discrete _ _ _ fun q hq ↦
              (ihm q (Finset.mem_range.mp hq) ℓ).const_mul _),
              ← integral_finset_sum_discrete _ _ _ fun q hq ↦
                (ihm q (Finset.mem_range.mp hq) ℓ).const_mul _] at hmono_int
            simp_rw [integral_const_mul] at hmono_int
            have hmul := mul_le_mul_of_nonneg_left hmono_int (offspringProb_nonneg μ 1); linarith
          have htail_zero : ∀ j : ℕ, ℓ ≤ j →
              offspringProb μ (j + 2) •
                (∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
                  ∂Measure.pi fun _ ↦ terminalTreeLaw μ) = 0 := by
            intro j hj
            have h0 : ∀ F : Fin (j + 2) → OrderedTree,
                gN (N + 1) (OrderedTree.node (j + 2) F) = 0 := fun F ↦ by
              have hL : (OrderedTree.node (j + 2) F).leafCount ≠ ℓ := by
                rw [OrderedTree.leafCount_node, ite_eq_right (Nat.succ_ne_zero _)]
                have hge : j + 2 ≤ ∑ i : Fin (j + 2), (F i).leafCount :=
                  (calc j + 2 = ∑ _i : Fin (j + 2), 1 := by simp).trans_le
                    (Finset.sum_le_sum fun i _ ↦ (F i).leafCount_pos)
                omega
              dsimp [gN, g]; simp [hL]
            simp_rw [h0]; simp
          have hsumm : Summable fun j : ℕ ↦ offspringProb μ (j + 1) •
              ∫ F : Fin (j + 1) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 1) F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ := by
            refine (((hasSum_offspringProb μ).summable.comp_injective
              (add_left_injective 1)).mul_right ((N + 1 : ℝ) ^ m)).of_nonneg_of_le
              (fun j ↦ smul_nonneg (offspringProb_nonneg μ (j + 1))
                (integral_nonneg fun F ↦ by dsimp [gN, g]; split_ifs <;> positivity)) fun j ↦ ?_
            rw [Function.comp_apply, smul_eq_mul]
            refine mul_le_mul_of_nonneg_left ?_ (offspringProb_nonneg μ (j + 1))
            refine (integral_mono (integrable_of_bounded_discrete _ _ (((N + 1 : ℕ) : ℝ) ^ m)
              (fun F ↦ hgN_bound (N + 1) _)) (integrable_const _) fun F ↦ ?_).trans_eq
              (by rw [integral_const, probReal_univ, one_smul])
            dsimp [gN, g]; split_ifs with hN hL
            · exact pow_le_pow_left₀
                (Nat.cast_nonneg (α := ℝ) (OrderedTree.node (j + 1) F).vertexCount)
                (by exact_mod_cast hN) m
            · positivity
            · positivity
          rw [hbr, hsumm.tsum_eq_zero_add,
            tsum_eq_sum (s := Finset.range ℓ) fun j hj ↦ htail_zero j (by
              rw [Finset.mem_range, not_lt] at hj; exact hj)]
          have hsum_le : ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) •
              (∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
              ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) * (((j + 2 : ℕ) : ℝ) ^ m *
                (((j + 2 : ℕ) : ℝ) * ∑ s ∈ Finset.range ℓ,
                  ∫ T, (if T.leafCount = s then ((T.vertexCount + 1 : ℕ) : ℝ) ^ m else 0)
                    ∂terminalTreeLaw μ)) :=
            Finset.sum_le_sum fun j _ ↦ treeMomentTail_le μ m ℓ j N hchild_int
          have hmul_ih := mul_le_mul_of_nonneg_left ihN (offspringProb_nonneg μ 1)
          have h0_le' : offspringProb μ (0 + 1) •
              (∫ F : Fin (0 + 1) → OrderedTree, gN (N + 1) (OrderedTree.node (0 + 1) F)
                ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
              offspringProb μ 1 * (∫ T, gN N T ∂terminalTreeLaw μ) +
                offspringProb μ 1 * ∑ q ∈ Finset.range m, (m.choose q : ℝ) *
                  ∫ T, (if T.leafCount = ℓ then (T.vertexCount : ℝ) ^ q else 0)
                    ∂terminalTreeLaw μ := h0_le
          have hbd_eq : offspringProb μ 1 * (treeMomentBound μ m ℓ / (1 - offspringProb μ 1)) +
              treeMomentBound μ m ℓ = treeMomentBound μ m ℓ / (1 - offspringProb μ 1) := by
            field_simp [h1p1.ne']; ring
          have hstep :
              offspringProb μ 0 • gN (N + 1) OrderedTree.leaf +
                ((offspringProb μ (0 + 1) •
                    ∫ F : Fin (0 + 1) → OrderedTree, gN (N + 1) (OrderedTree.node (0 + 1) F)
                      ∂Measure.pi fun _ ↦ terminalTreeLaw μ) +
                  ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) •
                    ∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
                      ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
              offspringProb μ 1 * (treeMomentBound μ m ℓ / (1 - offspringProb μ 1)) +
                treeMomentBound μ m ℓ := by
            have h1 :
                offspringProb μ 0 • gN (N + 1) OrderedTree.leaf +
                  ((offspringProb μ (0 + 1) •
                      ∫ F : Fin (0 + 1) → OrderedTree, gN (N + 1) (OrderedTree.node (0 + 1) F)
                        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) +
                    ∑ j ∈ Finset.range ℓ, offspringProb μ (j + 2) •
                      ∫ F : Fin (j + 2) → OrderedTree, gN (N + 1) (OrderedTree.node (j + 2) F)
                        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) ≤
                offspringProb μ 1 * ∫ T, gN N T ∂terminalTreeLaw μ + treeMomentBound μ m ℓ := by
              rw [treeMomentBound]; linarith [hleaf_le, h0_le', hsum_le]
            linarith [h1, hmul_ih]
          exact hstep.trans_eq hbd_eq
      have hmono : Monotone fun N : ℕ ↦ fun T : OrderedTree ↦ ENNReal.ofReal (gN N T) := by
        intro a b hab T; refine ENNReal.ofReal_le_ofReal ?_; dsimp [gN]
        split_ifs with ha hb
        · exact le_rfl
        · exact absurd (ha.trans hab) hb
        · exact hg_nn T
        · exact le_rfl
      have hsup_eq : ∀ T : OrderedTree,
          (⨆ N : ℕ, ENNReal.ofReal (gN N T)) = ENNReal.ofReal (g T) := fun T ↦
        le_antisymm
          (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by dsimp [gN]; split_ifs <;> simp [hg_nn T]))
          (le_iSup_of_le T.vertexCount (by dsimp [gN]; simp))
      refine ⟨.of_discrete, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nn)]
      simp_rw [← hsup_eq]; rw [lintegral_iSup (fun _ ↦ .of_discrete) hmono]
      refine lt_of_le_of_lt (iSup_le fun N ↦ ?_)
        (ENNReal.ofReal_lt_top (r := treeMomentBound μ m ℓ / (1 - offspringProb μ 1)))
      rw [← ofReal_integral_eq_lintegral_ofReal (hgN_int N) (ae_of_all _ fun T ↦ by
        dsimp [gN]; split_ifs <;> simp [hg_nn T])]
      exact ENNReal.ofReal_le_ofReal (hN_le N)

private lemma integrable_and_integral_pi_child_zero (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then g (F 0) else 0)
      (Measure.pi fun _ ↦ terminalTreeLaw μ) ∧
    (∫ F : Fin (j + 1) → OrderedTree,
      (if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then g (F 0) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ m ∈ Finset.Iic ℓ,
        (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
  let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
  let Pj := Measure.pi fun _ : Fin j ↦ terminalTreeLaw μ
  let e : OrderedTree × (Fin j → OrderedTree) ≃ (Fin (j + 1) → OrderedTree) :=
    Fin.consEquiv fun _ : Fin (j + 1) ↦ OrderedTree
  let w₁ : OrderedTree → ℝ := fun T ↦
    if T.leafCount ≤ ℓ then (terminalTreeLaw μ).real {T} * g T else 0
  have hw₁_nn : ∀ T, 0 ≤ w₁ T := fun T ↦ by
    dsimp [w₁]; split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn T); exact le_rfl]
  have hw₁_sum : Summable w₁ := by
    have hs : Summable fun T : OrderedTree ↦
        ∑ m ∈ Finset.Iic ℓ, if T.leafCount = m then (terminalTreeLaw μ).real {T} * g T else 0 :=
      summable_sum fun m hm ↦ (summable_real_singleton_mul_of_integrable (terminalTreeLaw μ)
        (hg m (Finset.mem_Iic.mp hm))).congr fun T ↦ by
          by_cases hT : T.leafCount = m <;> simp [hT, abs_of_nonneg (hg_nn T)]
    refine hs.of_nonneg_of_le hw₁_nn fun T ↦ ?_; dsimp [w₁]; split_ifs with hL
    · exact (Finset.single_le_sum
        (fun _ _ ↦ by split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn _); exact le_rfl])
        (Finset.mem_Iic.mpr hL)).trans' (by simp)
    · exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn _); exact le_rfl]
  have hprob_e : ∀ p : OrderedTree × (Fin j → OrderedTree),
      Pj1.real {e p} = (terminalTreeLaw μ).real {p.1} * Pj.real {p.2} := fun p ↦ by
    have hep : e p = Fin.cons p.1 p.2 := rfl
    dsimp [Pj1, Pj]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton,
      Fin.prod_univ_succ]; simp [hep]
  have hsum_e : ∀ p : OrderedTree × (Fin j → OrderedTree),
      ∑ i : Fin (j + 1), (e p i).leafCount = p.1.leafCount + ∑ i : Fin j, (p.2 i).leafCount :=
    fun p ↦ by have hep : e p = Fin.cons p.1 p.2 := rfl; rw [hep, Fin.sum_univ_succ]; simp
  have hint_all : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then g (F 0) else 0) Pj1 := by
    refine integrable_discrete_of_tsum_le Pj1 _
      ((hw₁_sum.mul_of_nonneg (summable_real_singleton Pj) hw₁_nn
        (fun _ ↦ measureReal_nonneg)).comp_injective e.symm.injective) fun F ↦ ?_
    have hF : e (e.symm F) = F := e.apply_symm_apply F
    have hep0 : e (e.symm F) 0 = (e.symm F).1 := rfl
    conv_lhs => rw [← hF, hprob_e, hsum_e, hep0]
    dsimp [w₁, Function.comp_apply]
    by_cases htot : (e.symm F).1.leafCount + ∑ i : Fin j, ((e.symm F).2 i).leafCount = ℓ
    · have hm_le : (e.symm F).1.leafCount ≤ ℓ := by omega
      simp only [htot, hm_le, ↓reduceIte]
      rw [abs_of_nonneg (hg_nn _)]
      ring_nf; exact le_rfl
    · simp only [htot, ↓reduceIte, abs_zero, mul_zero]
      exact mul_nonneg
        (by split_ifs <;> [exact mul_nonneg measureReal_nonneg (hg_nn _); exact le_rfl])
        measureReal_nonneg
  refine ⟨hint_all, ?_⟩
  rw [integral_countable hint_all, ← e.tsum_eq]
  have hcongr : (fun p : OrderedTree × (Fin j → OrderedTree) ↦
      Pj1.real {e p} • (if ∑ i : Fin (j + 1), (e p i).leafCount = ℓ then g (e p 0) else 0)) =
      fun p ↦ if p.1.leafCount + ∑ i : Fin j, (p.2 i).leafCount = ℓ then
        w₁ p.1 * Pj.real {p.2} else 0 := by
    ext p; have hep0 : e p 0 = p.1 := rfl
    rw [smul_eq_mul, hprob_e, hsum_e, hep0]; dsimp [w₁]
    by_cases htot : p.1.leafCount + ∑ i : Fin j, (p.2 i).leafCount = ℓ
    · have hm_le : p.1.leafCount ≤ ℓ := by omega
      simp only [htot, hm_le, ↓reduceIte]; ring
    · simp [htot]
  rw [hcongr, tsum_prod_ite_eq OrderedTree.leafCount
    (fun G : Fin j → OrderedTree ↦ ∑ i, (G i).leafCount)
    hw₁_sum (summable_real_singleton Pj) hw₁_nn (fun _ ↦ measureReal_nonneg) ℓ]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hm_le := Finset.mem_Iic.mp hm
  have h1_eq : (∑' T : OrderedTree, if T.leafCount = m then w₁ T else 0) =
      ∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ := by
    rw [setIntegral_eq_tsum_ite (terminalTreeLaw μ) {T : OrderedTree | T.leafCount = m} g
      (hg m hm_le)]
    refine tsum_congr fun T ↦ ?_; dsimp [w₁]; by_cases hT : T.leafCount = m <;> simp [hT, hm_le]
  have h2_eq :
      (∑' F : Fin j → OrderedTree,
        if ∑ i : Fin j, (F i).leafCount = ℓ - m then Pj.real {F} else 0) =
      PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
    rw [← pi_terminalTreeLaw_real_sum_leafCount_eq μ j (ℓ - m), measureReal_eq_tsum_ite Pj]
    simp only [Set.mem_ofPred_eq]
  rw [h1_eq, h2_eq]

private lemma integrable_and_integral_pi_child_i (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (j ℓ : ℕ) (g : OrderedTree → ℝ) (hg_nn : ∀ T, 0 ≤ g T)
    (i : Fin (j + 1))
    (hg : ∀ m ≤ ℓ, Integrable (fun T : OrderedTree ↦ if T.leafCount = m then g T else 0)
      (terminalTreeLaw μ)) :
    Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0)
      (Measure.pi fun _ ↦ terminalTreeLaw μ) ∧
    (∫ F : Fin (j + 1) → OrderedTree,
      (if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      ∑ m ∈ Finset.Iic ℓ,
        (∫ T in {T : OrderedTree | T.leafCount = m}, g T ∂terminalTreeLaw μ) *
          PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
  let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
  let σ : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 i
  let e : (Fin (j + 1) → OrderedTree) ≃ (Fin (j + 1) → OrderedTree) :=
    Equiv.piCongrLeft' (fun _ : Fin (j + 1) ↦ OrderedTree) σ
  obtain ⟨hint0, hval0⟩ := integrable_and_integral_pi_child_zero μ j ℓ g hg_nn hg
  have he_prop : ∀ F : Fin (j + 1) → OrderedTree,
      Pj1.real {e F} = Pj1.real {F} ∧
      ∑ r : Fin (j + 1), (e F r).leafCount = ∑ r : Fin (j + 1), (F r).leafCount ∧
      e F i = F 0 := fun F ↦ by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Pj1]; rw [pi_terminalTreeLaw_real_singleton, pi_terminalTreeLaw_real_singleton]
      exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl
    · exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
    · change F (σ.symm i) = F 0; dsimp [σ]; rw [Equiv.swap_apply_right]
  have hint_i : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
      if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then g (F i) else 0) Pj1 := by
    refine integrable_discrete_of_tsum_le Pj1 _
      ((summable_real_singleton_mul_of_integrable Pj1 hint0).comp_injective
        e.symm.injective) fun F ↦ ?_
    have hF := e.apply_symm_apply F
    obtain ⟨hp, hs, hi0⟩ := he_prop (e.symm F)
    conv_lhs => rw [← hF, hp, hs, hi0]
    rfl
  refine ⟨hint_i, ?_⟩
  rw [← hval0, integral_countable hint_i, integral_countable hint0, ← e.tsum_eq]
  refine tsum_congr fun F ↦ ?_
  obtain ⟨hp, hs, hi0⟩ := he_prop F
  rw [hp, hs, hi0]

private lemma jointSubtreeLeafExp_branch_eq (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0) (ℓ t : ℕ) :
    jointSubtreeLeafExp μ ℓ t =
      (if ℓ = t then leafProb μ t else 0) +
        ∑ m ∈ Finset.Iic ℓ, jointSubtreeLeafExp μ m t *
          PowerSeries.coeff (ℓ - m) (1 - PowerSeries.C (offspringProb μ 0) *
            (PowerSeries.derivative (leafSeries μ))⁻¹) := by
  let Φ : OrderedTree → ℝ := fun T ↦ if T.leafCount = ℓ then (T.subtreeLeafCount t : ℝ) else 0
  have hg_int : ∀ m : ℕ, Integrable
      (fun T : OrderedTree ↦ if T.leafCount = m then (T.subtreeLeafCount t : ℝ) else 0)
      (terminalTreeLaw μ) := fun m ↦
    (integrable_tree_indicator_pow μ hp0 1 m).mono' .of_discrete (Eventually.of_forall fun T ↦ by
      split_ifs with hT
      · rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), pow_one]
        exact_mod_cast Finset.card_filter_le _ _
      · simp)
  have hbr := integral_terminalTreeLaw_branch μ hp0 Φ (hg_int ℓ)
  have hint : ∫ T, Φ T ∂terminalTreeLaw μ = jointSubtreeLeafExp μ ℓ t := by
    have hind : ({T : OrderedTree | T.leafCount = ℓ}).indicator
        (fun T : OrderedTree ↦ (T.subtreeLeafCount t : ℝ)) = Φ := by ext T; simp [Φ, Set.indicator]
    rw [jointSubtreeLeafExp_def, ← integral_indicator .of_discrete, hind]
  rw [hint] at hbr
  have hfib : ∀ j : ℕ, 0 < offspringProb μ (j + 1) →
      (∫ F : Fin (j + 1) → OrderedTree, Φ (OrderedTree.node (j + 1) F)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      (if ℓ = t then 1 else 0) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1)) +
        ((j + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Iic ℓ,
          jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) := by
    intro j hpj
    let Pj1 := Measure.pi fun _ : Fin (j + 1) ↦ terminalTreeLaw μ
    have hΦ_node_int := integrable_branch_node μ hp0 j hpj (hg_int ℓ)
    have hsplit : (fun F : Fin (j + 1) → OrderedTree ↦ Φ (OrderedTree.node (j + 1) F)) =
        fun F ↦
          (if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then (if ℓ = t then (1 : ℝ) else 0) else 0) +
          ∑ i : Fin (j + 1), (if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then
            ((F i).subtreeLeafCount t : ℝ) else 0) := by
      ext F
      simp only [Φ, OrderedTree.subtreeLeafCount_node, OrderedTree.leafCount_node,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hL : ∑ i : Fin (j + 1), (F i).leafCount = ℓ
      · simp only [hL, ↓reduceIte, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Nat.cast_sum]
      · simp [hL]
    have hint0 : Integrable (fun F : Fin (j + 1) → OrderedTree ↦
        if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then
          (if ℓ = t then (1 : ℝ) else 0) else 0) Pj1 := by
      have hind :
          ({F : Fin (j + 1) → OrderedTree | ∑ i : Fin (j + 1), (F i).leafCount = ℓ}).indicator
            (fun _ : Fin (j + 1) → OrderedTree ↦ if ℓ = t then (1 : ℝ) else 0) =
          fun F ↦ if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then
            (if ℓ = t then (1 : ℝ) else 0) else 0 := by
        ext F; simp [Set.indicator]
      rw [← hind]; exact (integrable_const _).indicator (hs := .of_discrete)
    have hinti : ∀ i : Fin (j + 1), Integrable (fun F : Fin (j + 1) → OrderedTree ↦
        if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then ((F i).subtreeLeafCount t : ℝ) else 0) Pj1 :=
      fun i ↦ (integrable_and_integral_pi_child_i μ j ℓ
        (fun T ↦ (T.subtreeLeafCount t : ℝ)) (fun _ ↦ Nat.cast_nonneg _) i (fun m _ ↦ hg_int m)).1
    rw [hsplit, integral_add hint0 (integrable_finset_sum_discrete _ _ _ fun i _ ↦ hinti i),
      ← integral_finset_sum_discrete _ _ _ fun i _ ↦ hinti i]
    congr 1
    · have hind :
          ({F : Fin (j + 1) → OrderedTree | ∑ i : Fin (j + 1), (F i).leafCount = ℓ}).indicator
            (fun _ : Fin (j + 1) → OrderedTree ↦ if ℓ = t then (1 : ℝ) else 0) =
          fun F ↦ if ∑ i : Fin (j + 1), (F i).leafCount = ℓ then
            (if ℓ = t then (1 : ℝ) else 0) else 0 := by
        ext F; simp [Set.indicator]
      rw [← hind, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_comm,
        pi_terminalTreeLaw_real_sum_leafCount_eq μ (j + 1) ℓ]
    · have hsum_i : (∑ i : Fin (j + 1), ∫ F : Fin (j + 1) → OrderedTree,
          (if ∑ r : Fin (j + 1), (F r).leafCount = ℓ then
            ((F i).subtreeLeafCount t : ℝ) else 0) ∂Pj1) =
          ∑ _i : Fin (j + 1), ∑ m ∈ Finset.Iic ℓ,
            jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j) :=
        Finset.sum_congr rfl fun i _ ↦ (integrable_and_integral_pi_child_i μ j ℓ
          (fun T ↦ (T.subtreeLeafCount t : ℝ)) (fun _ ↦ Nat.cast_nonneg _) i
          (fun m _ ↦ hg_int m)).2
      rw [hsum_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hleaf_term : offspringProb μ 0 • Φ OrderedTree.leaf =
      (if ℓ = t then 1 else 0) * (if ℓ = 1 then offspringProb μ 0 else 0) := by
    rw [smul_eq_mul]; dsimp [Φ]; rw [OrderedTree.leafCount_leaf]
    by_cases h1 : 1 = ℓ
    · subst h1; by_cases ht1 : t = 1
      · subst ht1; have hlc : OrderedTree.leaf.subtreeLeafCount 1 = 1 := rfl; simp [hlc]
      · have hlc : OrderedTree.leaf.subtreeLeafCount t = 0 := by
          rcases eq_or_ne t 0 with rfl | ht0
          · exact OrderedTree.leaf.subtreeLeafCount_eq_zero_of_lt rfl
          · exact OrderedTree.leaf.subtreeLeafCount_eq_zero_of_gt (by simp; omega)
        simp [hlc, Ne.symm ht1]
    · simp [h1, Ne.symm h1]
  have hsum1 : Summable fun j : ℕ ↦
      offspringProb μ (j + 1) *
        ((if ℓ = t then 1 else 0) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1))) := by
    have hs := ((summable_C_mul_leafSeries_pow μ fun j ↦ offspringProb μ (j + 1)).hasSum.map
      (PowerSeries.coeff ℓ) (PowerSeries.WithPiTopology.continuous_coeff ℝ ℓ)).summable.mul_left
      (if ℓ = t then (1 : ℝ) else 0)
    refine hs.congr fun j ↦ ?_; dsimp only [Function.comp_def]; rw [PowerSeries.coeff_C_mul]; ring
  have hsum_m : ∀ m ∈ Finset.Iic ℓ, Summable fun j : ℕ ↦
      offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) *
        (jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j))) := fun m _ ↦ by
    have hs := (hasSum_mul_tsum_C_mul_leafSeries_pow μ 1
      (fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) (ℓ - m)).summable.mul_left
      (jointSubtreeLeafExp μ m t)
    refine hs.congr fun j ↦ ?_; rw [one_mul]; ring
  have hsum2 : Summable fun j : ℕ ↦
      offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Iic ℓ,
        jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j)) := by
    simpa [Finset.mul_sum] using summable_sum hsum_m
  have htsum_eq : (∑' j : ℕ, offspringProb μ (j + 1) •
      ∫ F : Fin (j + 1) → OrderedTree, Φ (OrderedTree.node (j + 1) F)
        ∂Measure.pi fun _ ↦ terminalTreeLaw μ) =
      (∑' j : ℕ, offspringProb μ (j + 1) *
        ((if ℓ = t then 1 else 0) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1)))) +
      ∑' j : ℕ, offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.Iic ℓ,
        jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j)) := by
    rw [← (hsum1.hasSum.add hsum2.hasSum).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    by_cases hpj : offspringProb μ (j + 1) = 0
    · simp [hpj]
    · rw [smul_eq_mul, hfib j (lt_of_le_of_ne (offspringProb_nonneg μ _) (Ne.symm hpj)), mul_add]
  rw [hbr, hleaf_term, htsum_eq, ← add_assoc]
  congr 1
  · have h1 : (∑' j : ℕ, offspringProb μ (j + 1) *
        ((if ℓ = t then 1 else 0) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1)))) =
        (if ℓ = t then 1 else 0) *
          (∑' j : ℕ, offspringProb μ (j + 1) * PowerSeries.coeff ℓ (leafSeries μ ^ (j + 1))) := by
      rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by ring
    rw [h1, ← mul_add, ← leafProb_branch_eq μ hp0 ℓ]
    by_cases hlt : ℓ = t <;> simp [hlt]
  · simp_rw [Finset.mul_sum]; rw [Summable.tsum_finsetSum hsum_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : (∑' j : ℕ, offspringProb μ (j + 1) * (((j + 1 : ℕ) : ℝ) *
        (jointSubtreeLeafExp μ m t * PowerSeries.coeff (ℓ - m) (leafSeries μ ^ j)))) =
        jointSubtreeLeafExp μ m t *
          ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) *
            PowerSeries.coeff (ℓ - m) (1 * leafSeries μ ^ j) := by
      rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; rw [one_mul]; ring
    rw [h1, (hasSum_mul_tsum_C_mul_leafSeries_pow μ 1
      (fun j ↦ ((j + 1 : ℕ) : ℝ) * offspringProb μ (j + 1)) (ℓ - m)).tsum_eq, one_mul,
      ← offspringDerivSeries, offspringDerivSeries_eq_one_sub μ hp0]

/-- Convolution recursion `\eqref{3}` for $f(\ell, t)$ when $\ell > t$. -/
theorem jointSubtreeLeafExp_eq_sum (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) {ℓ t : ℕ} (hlt : t < ℓ) :
    jointSubtreeLeafExp μ ℓ t =
      ∑ m ∈ Finset.Icc t ℓ, jointSubtreeLeafExp μ m t *
        PowerSeries.coeff (ℓ - m) (1 - PowerSeries.C (offspringProb μ 0) *
          (PowerSeries.derivative (leafSeries μ))⁻¹) := by
  rw [jointSubtreeLeafExp_branch_eq μ hp0 ℓ t, ite_eq_right hlt.ne', zero_add]
  symm; refine Finset.sum_subset Finset.Icc_subset_Iic_self fun m hm hnot ↦ ?_
  rw [Finset.mem_Iic] at hm; rw [Finset.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt_m | hgt_m
  · rw [jointSubtreeLeafExp_eq_zero_of_lt μ hlt_m, zero_mul]
  · exact (not_lt_of_ge hm (not_le.mp hgt_m)).elim

/-- Diagonal value $f(t, t) = \mathbb{P}(L = t) / (1 - p_1)$ for critical offspring
distributions. -/
theorem jointSubtreeLeafExp_self (μ : Measure ℕ) [ProbabilityTheory.IsCriticalOffspring μ]
    (hp0 : 0 < offspringProb μ 0) (t : ℕ) :
    jointSubtreeLeafExp μ t t = leafProb μ t / (1 - offspringProb μ 1) := by
  have hbr := jointSubtreeLeafExp_branch_eq μ hp0 t t
  rw [ite_eq_left rfl, Finset.Iic_eq_Icc, Finset.sum_eq_single t] at hbr
  · rw [Nat.sub_self, coeff_zero_one_sub_C_mul_inv_derivative μ hp0] at hbr
    have hp1 : 1 - offspringProb μ 1 ≠ 0 := by
      have hlt := (offspringProb_zero_pos_iff_one_lt_one μ).mp hp0; linarith
    refine eq_div_of_mul_eq hp1 ?_; linear_combination hbr
  · intro m hm hne; rw [Finset.mem_Icc] at hm
    rw [jointSubtreeLeafExp_eq_zero_of_lt μ (lt_of_le_of_ne hm.2 hne), zero_mul]
  · intro hnot; simp at hnot

private lemma jointSubtreeLeafExp_eq_inv_mul (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {t ℓ : ℕ} (htl : t ≤ ℓ) :
    jointSubtreeLeafExp μ ℓ t =
      (offspringProb μ 0)⁻¹ *
        (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) := by
  let J : PowerSeries ℝ := PowerSeries.mk fun n ↦ jointSubtreeLeafExp μ n t
  let D : PowerSeries ℝ := PowerSeries.derivative (leafSeries μ)
  have hJ_eq : J = PowerSeries.C (leafProb μ t) * PowerSeries.X ^ t +
      J * (1 - PowerSeries.C (offspringProb μ 0) * D⁻¹) := by
    ext n; rw [PowerSeries.coeff_mk, jointSubtreeLeafExp_branch_eq μ hp0 n t, map_add,
      PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mul,
      sum_antidiagonal_eq_Iic n (fun a b ↦
        PowerSeries.coeff a J * PowerSeries.coeff b (1 - PowerSeries.C (offspringProb μ 0) * D⁻¹))]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    dsimp [J, D]; rw [PowerSeries.coeff_mk]
  have hD_unit := isUnit_constantCoeff_derivative_leafSeries μ hp0
  have hJ_prod : J * (PowerSeries.C (offspringProb μ 0) * D⁻¹) =
      PowerSeries.C (leafProb μ t) * PowerSeries.X ^ t := by
    rw [mul_sub, mul_one] at hJ_eq; linear_combination hJ_eq
  have hJ_sol : J = PowerSeries.C ((offspringProb μ 0)⁻¹ * leafProb μ t) *
      (PowerSeries.X ^ t * D) := by
    calc J = (J * (PowerSeries.C (offspringProb μ 0) * D⁻¹)) *
            (D * PowerSeries.C (offspringProb μ 0)⁻¹) := by
          rw [mul_assoc J, mul_assoc (PowerSeries.C (offspringProb μ 0)), ← mul_assoc D⁻¹,
            PowerSeries.inv_mul_cancel _ hD_unit.ne_zero, one_mul, ← map_mul,
            mul_inv_cancel₀ hp0.ne', map_one, mul_one]
      _ = PowerSeries.C ((offspringProb μ 0)⁻¹ * leafProb μ t) * (PowerSeries.X ^ t * D) := by
          rw [hJ_prod, map_mul]; ring
  have hcoeff := congrArg (PowerSeries.coeff ℓ) hJ_sol
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left htl] at hcoeff
  dsimp [D] at hcoeff; rw [PowerSeries.coeff_derivative, coeff_leafSeries] at hcoeff
  rw [hcoeff]; push_cast; ring

/-- Generating function identity `\eqref{4}` for $f(\ell, t)$ on `‖y‖ < 1`:
$\sum_{\ell \ge 0} y^\ell f(\ell, t) = p_0^{-1} y^t f'(y) \mathbb{P}(L = t)$. -/
theorem hasSum_jointSubtreeLeafExp_pow (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    (t : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun ℓ : ℕ ↦ ((jointSubtreeLeafExp μ ℓ t : ℝ) : ℂ) * y ^ ℓ)
      (((offspringProb μ 0 : ℝ) : ℂ)⁻¹ * y ^ t * deriv (complexLeafGenFun μ) y *
        ((leafProb μ t : ℝ) : ℂ)) := by
  have h0 : ∑ i ∈ Finset.range t, ((jointSubtreeLeafExp μ i t : ℝ) : ℂ) * y ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [jointSubtreeLeafExp_eq_zero_of_lt μ (Finset.mem_range.mp hi),
        Complex.ofReal_zero, zero_mul]
  have hsum_d := hasSum_deriv_powerSeries_ball (a := fun k ↦ ((leafProb μ k : ℝ) : ℂ))
    zero_le_one (fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (leafProb_nonneg μ k)]
      have hk_le : leafProb μ k ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith) hy
  let c : ℂ := ((offspringProb μ 0 : ℝ) : ℂ)⁻¹ * y ^ t * ((leafProb μ t : ℝ) : ℂ)
  have htail : HasSum (fun k : ℕ ↦ ((jointSubtreeLeafExp μ (k + t) t : ℝ) : ℂ) * y ^ (k + t))
      (c * deriv (complexLeafGenFun μ) y) := by
    refine (hsum_d.mul_left c).congr_fun fun k ↦ ?_
    rw [jointSubtreeLeafExp_eq_inv_mul μ hp0 (Nat.le_add_left t k), Nat.add_sub_cancel,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, pow_add]; dsimp [c]; ring
  have htot := (hasSum_nat_add_iff
    (f := fun ℓ : ℕ ↦ ((jointSubtreeLeafExp μ ℓ t : ℝ) : ℂ) * y ^ ℓ) t).mp htail
  have hval : c * deriv (complexLeafGenFun μ) y =
      ((offspringProb μ 0 : ℝ) : ℂ)⁻¹ * y ^ t * deriv (complexLeafGenFun μ) y *
        ((leafProb μ t : ℝ) : ℂ) := by dsimp [c]; ring
  rw [hval, h0, add_zero] at htot; exact htot

/-- **Lemma 1**: conditional expectation $\mathbb{E}[X(t) \mid L = \ell]$ for
$1 \le t \le \ell$ with $\mathbb{P}(L = \ell) > 0$. -/
theorem lemma1_condExp_subtreeLeafCount (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {t ℓ : ℕ} (htl : t ≤ ℓ) (hℓ : 0 < leafProb μ ℓ) :
    condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ =
      (offspringProb μ 0)⁻¹ *
        ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) / leafProb μ ℓ) := by
  rw [condExpGivenLeaves_def, ← jointSubtreeLeafExp_def,
    jointSubtreeLeafExp_eq_inv_mul μ hp0 htl]
  calc (leafProb μ ℓ)⁻¹ * ((offspringProb μ 0)⁻¹ *
        (((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t))
      = (offspringProb μ 0)⁻¹ *
          ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) *
            (leafProb μ ℓ)⁻¹) := by ring
    _ = (offspringProb μ 0)⁻¹ *
          ((((ℓ - t + 1 : ℕ) : ℝ) * leafProb μ (ℓ - t + 1) * leafProb μ t) /
            leafProb μ ℓ * (leafProb μ ℓ / leafProb μ ℓ)) := by
        rw [div_self hℓ.ne', mul_one, div_eq_mul_inv]
    _ = _ := by rw [div_self hℓ.ne', mul_one]

/-- **Lemma 1 (`\label{lem1}`, derivative-coefficient form)**: expresses
$\mathbb{E}[X(t) \mid L = \ell]$ via $[y^{\ell - t}] f'(y)$. -/
theorem lemma1_condExp_subtreeLeafCount_coeff (μ : Measure ℕ)
    [ProbabilityTheory.IsCriticalOffspring μ] (hp0 : 0 < offspringProb μ 0)
    {t ℓ : ℕ} (htl : t ≤ ℓ) (hℓ : 0 < leafProb μ ℓ) :
    condExpGivenLeaves μ (fun T ↦ (T.subtreeLeafCount t : ℝ)) ℓ =
      (offspringProb μ 0)⁻¹ *
        (PowerSeries.coeff (ℓ - t) (PowerSeries.derivative (leafSeries μ)) *
          leafProb μ t / leafProb μ ℓ) := by
  rw [lemma1_condExp_subtreeLeafCount μ hp0 htl hℓ, PowerSeries.coeff_derivative,
    coeff_leafSeries]; push_cast; ring


end Papers.arxiv_2305_03690
