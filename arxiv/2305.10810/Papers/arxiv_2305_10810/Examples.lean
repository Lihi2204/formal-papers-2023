module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "On the Geometric Convergence of Byzantine-Resilient Distributed Optimization
   Algorithms", arXiv:2305.10810, https://arxiv.org/abs/2305.10810, DOI:
   https://doi.org/10.1137/23m1573410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10810.Consensus
public import Papers.arxiv_2305_10810.Filtering

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Sharpness Counterexamples for Resilient Distributed Optimization

Concrete Euclidean and directed-graph counterexamples witnessing the sharpness of order-statistic
indexing, step-size upper bounds, Type-II reduction parameters, and RVO graph-robustness
hypotheses in Kananart Kuwaranancharoen and Shreyas Sundaram, *On the Geometric Convergence of
Byzantine-Resilient Distributed Optimization Algorithms* (`arXiv:2305.10810`):

1. **Literal `F`-indexed filter identity at `F = 1` and adversarial divergence**:
   `distFiltLiteral_one_eq_self`, `cwMmFiltLiteral_one_eq_self`, `fullMmFiltLiteral_one_eq_self`,
   and `exists_counterexample_literal_filters_F_one`.
2. **Step-size upper bound and Type-II parameter conditions for mixing dynamics**:
   `exists_counterexample_thm_contraction_large_stepsize` and
   `exists_counterexample_thm_contraction_cwtm_without_typeII`.
3. **Strict inequality `F < p(d, F)` for RVO mixing-graph rootedness**:
   `exists_counterexample_rvo_pVal_eq_F`.

## Main declarations

* `Papers.arxiv_2305_10810.distFiltLiteral_one_eq_self`,
  `Papers.arxiv_2305_10810.cwMmFiltLiteral_one_eq_self`,
  `Papers.arxiv_2305_10810.fullMmFiltLiteral_one_eq_self`
* `Papers.arxiv_2305_10810.exists_counterexample_literal_filters_F_one`
* `Papers.arxiv_2305_10810.exists_counterexample_thm_contraction_large_stepsize`
* `Papers.arxiv_2305_10810.exists_counterexample_thm_contraction_cwtm_without_typeII`
* `Papers.arxiv_2305_10810.exists_counterexample_rvo_pVal_eq_F`

## Source correspondence

* `contents/sec-background.tex` (line 8) and
  `sec-algorithmic.tex` (lines 50–81): `distFiltLiteral_one_eq_self`,
  `cwMmFiltLiteral_one_eq_self`, `fullMmFiltLiteral_one_eq_self`.
* `contents/appx-proof_algs.tex` and `sec-main_results.tex`:
  `exists_counterexample_literal_filters_F_one`.
* `contents/sec-main_results.tex` (`\label{thm: contraction}`,
  lines 266–277) and `appx-proof_cons.tex`:
  `exists_counterexample_thm_contraction_large_stepsize`,
  `exists_counterexample_thm_contraction_cwtm_without_typeII`.
* `contents/sec-main_results.tex` (`\label{thm: contraction}`,
  lines 264, 275) and `appx-proof_algs.tex` (line 141):
  `exists_counterexample_rvo_pVal_eq_F`.

## Formalization Notes

* **Order-statistic index in `dist_filt`, `full_mm_filt`, and `cw_mm_filt`**
  (`sec-algorithmic.tex`, lines 50–81; `\label{lem: aux convergence}`; `\label{thm: contraction}`):
  with $M_1$ denoting the maximum and $m_1$ the minimum (`sec-background.tex`, line 8), the
  displayed $M_F$/$m_F$ thresholds retain every element when $F = 1$, allowing a single Byzantine
  agent on a $4$-robust $7$-node complete network to drive auxiliary iterates out of the regular
  initial interval and force regular states to diverge without any states-contraction bound.
  Indexing at $F + 1$ (`distFilt`, `fullMmFilt`, `cwMmFilt` in `Filtering.lean`) restores removal
  of up to $F$ extreme values.
* **Step-size and Type-II conditions in `\label{thm: contraction}`** (`sec-main_results.tex`,
  lines 266–277): deriving the asymptotic gradient bound $G$ via `\label{lem: grad bound}` uses
  $\alpha \leq 1 / \widetilde{L}$ for SDMMFD and RVO, and the Type-II conditions
  $d (1 - \widetilde{\mu} / \widetilde{L}) < 1$ and
  $(1 / \widetilde{\mu}) (1 - 1 / d) < \alpha \leq 1 / \widetilde{L}$ for CWTM. Without
  $\alpha \leq 1 / \widetilde{L}$, gradients grow exponentially at $\alpha = 3 > 1 / \widetilde{L}$;
  without the Type-II bound, $1 - \beta \sqrt{d} < 0$ makes the stated formula for $G$ negative.
* **Robustness threshold $p(d, F) > F$ for RVO in `\label{thm: contraction}`**
  (`sec-main_results.tex`, lines 264, 275; `appx-proof_algs.tex`, line 141): nonemptiness of
  `safe_point` on $p(d, F)$-robust graphs holds already for $p(1, 1) = 1 = F$ (because each regular
  node belongs to $(\mathcal{N}_i^{\mathrm{in}} \cup \{v_i\}) \cap \mathcal{V}_{\mathrm{reg}}$),
  whereas rootedness of the regular communication graph after removing up to $F$ Byzantine
  in-neighbors requires $F + 1 \leq p(d, F)$.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_10810

/-! ### 1. Literal `F`-indexed filters at `F = 1` -/

section LiteralFiltersAtOne

variable {V : Type*} {d : ℕ}

/-- At `F = 1`, the literal `M_F`-threshold distance filter `distFiltLiteral` retains every element
of `S` because `kthLargest S _ 1` equals the maximum over `S`. -/
@[simp, grind =]
theorem distFiltLiteral_one_eq_self (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d))
    (yi : EuclideanSpace ℝ (Fin d)) (i : V) :
    distFiltLiteral S x yi i 1 = S := by
  ext j
  rw [mem_distFiltLiteral]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_⟩⟩
  have hne : S.Nonempty := ⟨j, hj⟩
  have hle : ‖x j - yi‖ ≤ kthLargest S (fun s ↦ ‖x s - yi‖) 1 := by
    rw [kthLargest_one_eq_sup' (fun s ↦ ‖x s - yi‖) hne]
    exact Finset.le_sup' (fun s ↦ ‖x s - yi‖) hj
  exact hle.trans (le_max_left _ _)

/-- At `F = 1`, the literal `m_F`/`M_F`-threshold coordinatewise min-max filter `cwMmFiltLiteral`
retains every element of `S` along coordinate `ℓ`. -/
@[simp, grind =]
theorem cwMmFiltLiteral_one_eq_self (S : Finset V) (z : V → EuclideanSpace ℝ (Fin d))
    (i : V) (ℓ : Fin d) :
    cwMmFiltLiteral S z i 1 ℓ = S := by
  ext j
  rw [mem_cwMmFiltLiteral]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_, ?_⟩⟩
  · have hne : S.Nonempty := ⟨j, hj⟩
    have hge : kthSmallest S (fun s ↦ z s ℓ) 1 ≤ z j ℓ := by
      rw [kthSmallest_one_eq_inf' (fun s ↦ z s ℓ) hne]
      exact Finset.inf'_le (fun s ↦ z s ℓ) hj
    exact (min_le_left _ _).trans hge
  · have hne : S.Nonempty := ⟨j, hj⟩
    have hle : z j ℓ ≤ kthLargest S (fun s ↦ z s ℓ) 1 := by
      rw [kthLargest_one_eq_sup' (fun s ↦ z s ℓ) hne]
      exact Finset.le_sup' (fun s ↦ z s ℓ) hj
    exact hle.trans (le_max_left _ _)

/-- At `F = 1`, the literal `m_F`/`M_F`-threshold full-vector min-max filter `fullMmFiltLiteral`
retains every element of `S`. -/
@[simp, grind =]
theorem fullMmFiltLiteral_one_eq_self (S : Finset V) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    fullMmFiltLiteral S x i 1 = S := by
  ext j
  rw [mem_fullMmFiltLiteral]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, fun ℓ ↦ ?_⟩⟩
  have hcw : j ∈ cwMmFiltLiteral S x i 1 ℓ := by rwa [cwMmFiltLiteral_one_eq_self]
  exact (mem_cwMmFiltLiteral.1 hcw).2

end LiteralFiltersAtOne

/-! ### Shared Euclidean, quadratic-objective, and complete-network helpers -/

section SharedHelpers

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma unitVec1_apply (ℓ : Fin 1) : unitVec1 ℓ = 1 := rfl

private lemma linfNorm_smul_unitVec1 (r : ℝ) : linfNorm (r • unitVec1) = |r| := by
  refine le_antisymm ((linfNorm_le_iff (abs_nonneg r)).2 fun ℓ ↦ ?_) ?_
  · fin_cases ℓ; simp [unitVec1_apply]
  · have h := abs_apply_le_linfNorm (r • unitVec1) 0
    simpa [unitVec1_apply] using h

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have h := linfNorm_smul_unitVec1 1
    rw [one_smul, abs_one] at h
    simpa [h] using norm_le_sqrt_card_mul_linfNorm unitVec1
  · simpa [unitVec1_apply, Real.norm_eq_abs] using PiLp.norm_apply_le unitVec1 0

private lemma norm_smul_unitVec1 (r : ℝ) : ‖r • unitVec1‖ = |r| := by
  rw [norm_smul, norm_unitVec1, mul_one, Real.norm_eq_abs]

private lemma isStrongConvexLipschitz_quad {d : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (a : EuclideanSpace ℝ (Fin d)) :
    IsStrongConvexLipschitz μ L (fun z : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖z - a‖ ^ 2) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        gradient (fun u : EuclideanSpace ℝ (Fin d) ↦ (μ / 2) * ‖u - a‖ ^ 2) z = μ • (z - a) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (μ / 2) * ‖z - a‖ ^ 2
  have hfd : ∀ z, HasFDerivAt φ (innerSL ℝ (μ • (z - a))) z := fun z ↦ by
    have h0 := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - a)).comp z
      ((hasFDerivAt_id z).sub_const a)
    refine ((h0.const_smul μ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
    · dsimp only [φ, Function.comp_def, id_eq, Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp
  have hgrad : ∀ z, gradient φ z = μ • (z - a) := fun z ↦
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hfd z)).gradient
  have hsc : StrongConvexOn Set.univ μ φ :=
    (strongConvexOn_iff_inner_grad_sub_ge hfd).2 fun x₁ x₂ ↦ by
      rw [← smul_sub, sub_sub_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hsm_μ : TauCeti.HasLipschitzGrad μ φ (gradient φ) :=
    TauCeti.hasLipschitzGrad_iff.2 ⟨hμ.le, fun z ↦ by rw [hgrad z]; exact hfd z, fun x₁ x₂ ↦ by
      rw [hgrad x₁, hgrad x₂, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg hμ.le]⟩
  exact ⟨(isStrongConvexLipschitz_iff.2 ⟨hμ, hμ, hsc, hsm_μ⟩).mono hμ le_rfl hμL, hgrad⟩

private def completeIrreflDigraph (N : ℕ) : Digraph (Fin N) where
  Adj u v := u ≠ v

private lemma inNeighborFinset_union_singleton_completeIrrefl {N : ℕ} (i : Fin N) :
    inNeighborFinset (completeIrreflDigraph N) i ∪ {i} = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_inNeighborFinset, completeIrreflDigraph,
    Finset.mem_singleton, Finset.mem_univ, iff_true]
  exact ne_or_eq j i

private lemma isFLocal_singleton_zero {N : ℕ} [NeZero N] (G : Digraph (Fin N)) :
    IsFLocal G 1 ({0} : Finset (Fin N)) :=
  isFLocal_iff.2 fun _ _ ↦
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton 0)

private lemma isRRobust_completeIrrefl {N r : ℕ} (hr : 2 * r ≤ N + 1) :
    IsRRobust (completeIrreflDigraph N) r := by
  refine isRRobust_iff.2 fun S₁ S₂ hS₁ hS₂ hdisj ↦ ?_
  have hsum : S₁.card + S₂.card ≤ N := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hreach : ∀ {S : Finset (Fin N)}, S.Nonempty → S.card + r ≤ N →
      IsReachableSet (completeIrreflDigraph N) r S := fun {S} ⟨i, hi⟩ hcard ↦ by
    refine isReachableSet_iff.2 ⟨i, hi, ?_⟩
    have hsdiff : inNeighborFinset (completeIrreflDigraph N) i \ S = Finset.univ \ S := by
      ext j
      simp only [Finset.mem_sdiff, mem_inNeighborFinset, completeIrreflDigraph, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ h.2, fun hjS ↦ ⟨fun hji ↦ hjS (hji ▸ hi), hjS⟩⟩
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin N]
    omega
  by_cases h1 : S₁.card + r ≤ N
  · exact Or.inl (hreach hS₁ h1)
  · exact Or.inr (hreach hS₂ (by omega))

private lemma ne_zero_of_mem_sdiff_zero {N : ℕ} [NeZero N] {i : Fin N}
    (hi : i ∈ (Finset.univ \ {0} : Finset (Fin N))) : i ≠ 0 :=
  Finset.mem_singleton.not.1 (Finset.mem_sdiff.1 hi).2

private lemma hasStatesContraction_self {V : Type*} {d : ℕ} {reg : Finset V}
    (hreg : reg.Nonempty) (x : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    HasStatesContraction reg hreg x x 0 1 (fun _ ↦ 0) :=
  hasStatesContraction_iff.2 ⟨zero_le_one, tendsto_const_nhds, fun k _ hi ↦ by
    rw [Real.sqrt_one, one_mul, add_zero]; exact Finset.le_sup' (fun j ↦ ‖x k j - 0‖) hi⟩

private lemma sum_fin7_smul_eq (a b : ℝ) {z : Fin 7 → EuclideanSpace ℝ (Fin 1)}
    (h0 : z 0 = a • unitVec1)
    (hreg : ∀ i ∈ (Finset.univ \ {0} : Finset (Fin 7)), z i = b • unitVec1) :
    ∑ j : Fin 7, (1 / 7 : ℝ) • z j = ((1 / 7) * a + (6 / 7) * b) • unitVec1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j : Fin 7 ↦ (1 / 7 : ℝ) • z j) (Finset.mem_univ 0)]
  have herase_eq : ∑ j ∈ Finset.univ.erase (0 : Fin 7), (1 / 7 : ℝ) • z j =
      ∑ _j ∈ Finset.univ.erase (0 : Fin 7), ((1 / 7 : ℝ) * b) • unitVec1 :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj_reg : j ∈ (Finset.univ \ {0} : Finset (Fin 7)) := Finset.mem_sdiff.2
        ⟨Finset.mem_univ j, Finset.mem_singleton.not.2 (Finset.ne_of_mem_erase hj)⟩
      rw [hreg j hj_reg, smul_smul]
  have hcard6 : (Finset.univ.erase (0 : Fin 7)).card = 6 := by decide
  rw [h0, smul_smul, herase_eq, Finset.sum_const, hcard6, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← add_smul]
  congr 1; norm_num; ring

private lemma sum_smul_apply_fin1 {N : ℕ} (s : Finset (Fin N)) (w : Fin N → ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin 1)) (ℓ : Fin 1) :
    (∑ j ∈ s, w j • z j) ℓ = ∑ j ∈ s, w j * z j ℓ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma isFullAverage_univ_fin7 (z : Fin 7 → EuclideanSpace ℝ (Fin 1)) :
    IsFullAverage Finset.univ z (∑ j : Fin 7, (1 / 7 : ℝ) • z j) (fun _ ↦ 1 / 7) :=
  isFullAverage_iff.2 ⟨fun _ _ ↦ by norm_num, by simp [Finset.sum_const], rfl⟩

private lemma isCwAverage_univ_fin7 (z : Fin 7 → EuclideanSpace ℝ (Fin 1)) :
    IsCwAverage (fun _ : Fin 1 ↦ Finset.univ) z (∑ j : Fin 7, (1 / 7 : ℝ) • z j)
      (fun _ _ ↦ 1 / 7) :=
  isCwAverage_iff.2 fun ℓ ↦ ⟨fun _ _ ↦ by norm_num, by simp [Finset.sum_const],
    sum_smul_apply_fin1 Finset.univ (fun _ ↦ 1 / 7) z ℓ⟩

private lemma satisfiesAsmWeightMatrices_const_fin7 {reg : Finset (Fin 7)}
    (S : ℕ → Fin 7 → Finset (Fin 7)) :
    SatisfiesAsmWeightMatrices (1 / 7) reg S (fun _ _ _ ↦ 1 / 7) :=
  satisfiesAsmWeightMatrices_iff.2 ⟨by norm_num, fun _ _ _ _ _ ↦ le_rfl⟩

private lemma satisfiesAsmCwWeightMatrices_const_fin7 {d : ℕ} {reg : Finset (Fin 7)}
    (S : ℕ → Fin 7 → Fin d → Finset (Fin 7)) :
    SatisfiesAsmCwWeightMatrices (1 / 7) reg S (fun _ _ _ _ ↦ 1 / 7) :=
  satisfiesAsmCwWeightMatrices_iff.2 ⟨by norm_num, fun _ _ _ _ _ _ ↦ le_rfl⟩

end SharedHelpers

/-! ### 2. Counterexample for literal `F`-indexed filters at `F = 1` -/

section LiteralFilterCounterexample

/-- On the $4$-robust complete irreflexive network on `Fin 7` (`d = 1`, `F = 1`) with $1$-local
Byzantine set `{0}`, regular set `Finset.univ \ {0}`, quadratic local costs `f i z = (1/2) * ‖z‖^2`
(`μ = L = 1`), valid step-size `α = 1 / 2 ∈ (0, 1 / maxLip)`, and uniform weights `ω = 1 / 7`:
(a) under `cwMmFiltLiteral` at `F = 1`, regular auxiliary iterates initialized at `0` leave the
initial regular interval `[0, 0]` in one step and converge to `7 • e₀` when node `0` broadcasts
`7 • e₀`; and
(b) under all three literal `F = 1` filter pipelines (`SDMMFD-literal`, `SDFD-literal`, and
`CWTM-literal`), an adversarial trajectory from node `0` drives `‖x k i‖ → ∞` super-exponentially
for every regular agent `i`, precluding `HasStatesContraction` for every center `xc`, factor `γ`,
and vanishing perturbation sequence `c`. -/
theorem exists_counterexample_literal_filters_F_one :
    ∃ (G : Digraph (Fin 7)) (byz reg : Finset (Fin 7)) (hreg : reg.Nonempty)
      (f : Fin 7 → EuclideanSpace ℝ (Fin 1) → ℝ) (wFull : ℕ → Fin 7 → Fin 7 → ℝ)
      (wCw : ℕ → Fin 7 → Fin 1 → Fin 7 → ℝ)
      (yA yATilde x xTilde yB yBTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1)),
      byz = {0} ∧ reg = Finset.univ \ byz ∧ SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f ∧
      IsRRobust G ((2 * 1 + 1) * 1 + 1) ∧ IsRRobust G (2 * 1 + 1) ∧ IsFLocal G 1 byz ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / maxLip reg hreg (fun _ ↦ 1) ∧
      IsAuxUpdate reg yA yATilde ∧
      (∀ k : ℕ, ∀ i ∈ reg,
        IsCwAverage (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yA k) i 1 ℓ)
          (yA k) (yATilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 7) reg
        (fun k i ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yA k) i 1 ℓ) wCw ∧
      (∀ i ∈ reg, yA 0 i = 0) ∧
      (∀ i ∈ reg, yA 1 i ≠ 0 ∧ yA 1 i 0 ∉ Set.Icc (reg.inf' hreg (fun r ↦ yA 0 r 0))
        (reg.sup' hreg (fun r ↦ yA 0 r 0))) ∧
      (∃ vLim : EuclideanSpace ℝ (Fin 1), vLim 0 = 7 ∧
        ∀ i ∈ reg, Filter.Tendsto (fun k ↦ yA k i) Filter.atTop (𝓝 vLim)) ∧
      (¬ ∃ yInf : EuclideanSpace ℝ (Fin 1),
        (∀ ℓ : Fin 1, yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun r ↦ yA 0 r ℓ))
          (reg.sup' hreg (fun r ↦ yA 0 r ℓ))) ∧
        (∀ i ∈ reg, Filter.Tendsto (fun k ↦ yA k i) Filter.atTop (𝓝 yInf))) ∧
      IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde ∧ IsAuxUpdate reg yB yBTilde ∧
      (∀ i ∈ reg, yB 0 i = localMin f i) ∧
      (∀ k : ℕ, ∀ i ∈ reg,
        IsCwAverage (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yB k) i 1 ℓ)
          (yB k) (yBTilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 7) reg
        (fun k i ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yB k) i 1 ℓ) wCw ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
        (fullMmFiltLiteral (distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1)
          (x k) i 1) (x k) (xTilde k i) (wFull k i)) ∧
      SatisfiesAsmWeightMatrices (1 / 7) reg
        (fun k i ↦ fullMmFiltLiteral
          (distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1) (x k) i 1) wFull ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
        (distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1)
        (x k) (xTilde k i) (wFull k i)) ∧
      SatisfiesAsmWeightMatrices (1 / 7) reg
        (fun k i ↦ distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1) wFull ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
        (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
        (x k) (xTilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 7) reg
        (fun k i ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) wCw ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ ‖x k i‖) Filter.atTop Filter.atTop) ∧
      (∀ (xc : EuclideanSpace ℝ (Fin 1)) (γ : ℝ) (c : ℕ → ℝ),
        ¬ HasStatesContraction reg hreg x xTilde xc γ c) := by
  let G : Digraph (Fin 7) := completeIrreflDigraph 7
  let byz : Finset (Fin 7) := {0}
  let reg : Finset (Fin 7) := Finset.univ \ byz
  have h1_reg : (1 : Fin 7) ∈ reg := by decide
  let hreg : reg.Nonempty := ⟨1, h1_reg⟩
  let f : Fin 7 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2
  have hf_quad := isStrongConvexLipschitz_quad (d := 1) zero_lt_one le_rfl 0
  have hconv_all : SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f :=
    satisfiesAsmConvexAll_iff.2 fun _ ↦ by simpa [f] using hf_quad.1
  have hgrad_f : ∀ i z, gradient (f i) z = z := fun _ z ↦ by simpa [f] using hf_quad.2 z
  have hmaxLip : maxLip reg hreg (fun _ ↦ 1) = 1 := by simp [maxLip_def]
  let wFull : ℕ → Fin 7 → Fin 7 → ℝ := fun _ _ _ ↦ 1 / 7
  let wCw : ℕ → Fin 7 → Fin 1 → Fin 7 → ℝ := fun _ _ _ _ ↦ 1 / 7
  let aSeq : ℕ → ℝ := fun k ↦ 7 * (1 - (6 / 7 : ℝ) ^ k)
  let yA : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) :=
    fun k i ↦ if i = 0 then (7 : ℝ) • unitVec1 else aSeq k • unitVec1
  let yATilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun k _ ↦ aSeq (k + 1) • unitVec1
  have hyA_sum : ∀ k : ℕ, ∑ j : Fin 7, (1 / 7 : ℝ) • yA k j = aSeq (k + 1) • unitVec1 := fun k ↦ by
    rw [sum_fin7_smul_eq 7 (aSeq k) rfl (fun i hi ↦ by simp [yA, ne_zero_of_mem_sdiff_zero hi])]
    congr 1; dsimp only [aSeq]; rw [pow_succ]; ring
  have hyA_aux : IsAuxUpdate reg yA yATilde := isAuxUpdate_iff.2 fun k i hi ↦ by
    simp [yA, yATilde, ne_zero_of_mem_sdiff_zero hi]
  have hyA_avg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yA k) i 1 ℓ)
        (yA k) (yATilde k i) (wCw k i) := fun k i _ ↦ by
    have hfilt : (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yA k) i 1 ℓ) =
        fun _ : Fin 1 ↦ Finset.univ := by
      ext ℓ j; rw [cwMmFiltLiteral_one_eq_self, inNeighborFinset_union_singleton_completeIrrefl]
    rw [hfilt]; dsimp only [yATilde, wCw]; rw [← hyA_sum k]; exact isCwAverage_univ_fin7 (yA k)
  have hyA0 : ∀ i ∈ reg, yA 0 i = 0 := fun i hi ↦ by simp [yA, ne_zero_of_mem_sdiff_zero hi, aSeq]
  have hIcc0 : Set.Icc (reg.inf' hreg (fun r ↦ yA 0 r 0))
      (reg.sup' hreg (fun r ↦ yA 0 r 0)) = {0} := by
    have hinf : reg.inf' hreg (fun r ↦ yA 0 r 0) = 0 := le_antisymm
      ((Finset.inf'_le (fun r ↦ yA 0 r 0) h1_reg).trans_eq (by simp [hyA0 1 h1_reg]))
      (Finset.le_inf' hreg _ fun r hr ↦ by simp [hyA0 r hr])
    have hsup : reg.sup' hreg (fun r ↦ yA 0 r 0) = 0 := le_antisymm
      (Finset.sup'_le hreg _ fun r hr ↦ by simp [hyA0 r hr])
      ((by simp [hyA0 1 h1_reg] : (0 : ℝ) ≤ yA 0 1 0).trans
        (Finset.le_sup' (fun r ↦ yA 0 r 0) h1_reg))
    rw [hinf, hsup, Set.Icc_self]
  have hyA1 : ∀ i ∈ reg, yA 1 i ≠ 0 ∧ yA 1 i 0 ∉ Set.Icc (reg.inf' hreg (fun r ↦ yA 0 r 0))
      (reg.sup' hreg (fun r ↦ yA 0 r 0)) := fun i hi ↦ by
    have hval : yA 1 i 0 = 1 := by
      simp only [yA, ne_zero_of_mem_sdiff_zero hi, ↓reduceIte, aSeq, pow_one, PiLp.smul_apply,
        unitVec1_apply, smul_eq_mul]; norm_num
    refine ⟨fun h0 ↦ by have hc := congrArg (fun v ↦ v 0) h0; simp [hval] at hc, ?_⟩
    rw [hIcc0, hval, Set.mem_singleton_iff]; norm_num
  have hyA_tendsto : ∀ i ∈ reg,
      Filter.Tendsto (fun k ↦ yA k i) Filter.atTop (𝓝 ((7 : ℝ) • unitVec1)) := fun i hi ↦ by
    have hp : Filter.Tendsto (fun k : ℕ ↦ (6 / 7 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - (6 / 7 : ℝ) ^ k) Filter.atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    have ha_lim : Filter.Tendsto aSeq Filter.atTop (𝓝 7) := by
      simpa only [aSeq, sub_zero, mul_one] using hsub.const_mul (7 : ℝ)
    have heq : (fun k ↦ yA k i) = fun k ↦ aSeq k • unitVec1 := by
      ext k; simp [yA, ne_zero_of_mem_sdiff_zero hi]
    rw [heq]; exact ha_lim.smul_const unitVec1
  have hyA_no_limit_in_Icc : ¬ ∃ yInf : EuclideanSpace ℝ (Fin 1),
      (∀ ℓ : Fin 1, yInf ℓ ∈ Set.Icc (reg.inf' hreg (fun r ↦ yA 0 r ℓ))
        (reg.sup' hreg (fun r ↦ yA 0 r ℓ))) ∧
      (∀ i ∈ reg, Filter.Tendsto (fun k ↦ yA k i) Filter.atTop (𝓝 yInf)) := by
    rintro ⟨yInf, hmem, htend⟩
    have heq : yInf = (7 : ℝ) • unitVec1 :=
      tendsto_nhds_unique (htend 1 h1_reg) (hyA_tendsto 1 h1_reg)
    have h0 := hmem 0; rw [hIcc0, heq, Set.mem_singleton_iff] at h0; simp [unitVec1_apply] at h0
  let bSeq : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ)
  let x : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun k i ↦
    if i = 0 then (14 * bSeq (k + 1) - 6 * bSeq k) • unitVec1 else bSeq k • unitVec1
  let xTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun k _ ↦ (2 * bSeq (k + 1)) • unitVec1
  let yB : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let yBTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hx_sum : ∀ k : ℕ,
      ∑ j : Fin 7, (1 / 7 : ℝ) • x k j = (2 * bSeq (k + 1)) • unitVec1 := fun k ↦ by
    rw [sum_fin7_smul_eq (14 * bSeq (k + 1) - 6 * bSeq k) (bSeq k) rfl
      (fun i hi ↦ by simp [x, ne_zero_of_mem_sdiff_zero hi])]
    congr 1; ring
  have hgrad_step : IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i hi ↦ by
      rw [hgrad_f i (xTilde k i)]
      simp only [x, ne_zero_of_mem_sdiff_zero hi, ↓reduceIte, xTilde, smul_smul, ← sub_smul]
      congr 1; ring
  have hyB0_min : ∀ i ∈ reg, yB 0 i = localMin f i := fun i hi ↦
    eq_localMin_of_isMinOn (hconv_all.to_reg reg) hi
      (((hconv_all.to_reg reg i hi).isMinOn_iff_gradient_eq_zero 0).2 (by rw [hgrad_f i 0]))
  have hyB_avg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yB k) i 1 ℓ)
        (yB k) (yBTilde k i) (wCw k i) := fun k i _ ↦ by
    have hfilt : (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (yB k) i 1 ℓ) =
        fun _ : Fin 1 ↦ Finset.univ := by
      ext ℓ j; rw [cwMmFiltLiteral_one_eq_self, inNeighborFinset_union_singleton_completeIrrefl]
    rw [hfilt]; have hsum0 : ∑ j : Fin 7, (1 / 7 : ℝ) • yB k j = 0 := by simp [yB]
    dsimp only [yBTilde, wCw]; rw [← hsum0]; exact isCwAverage_univ_fin7 (yB k)
  have hx_sdmmfd : ∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (fullMmFiltLiteral (distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1)
        (x k) i 1) (x k) (xTilde k i) (wFull k i) := fun k i _ ↦ by
    rw [fullMmFiltLiteral_one_eq_self, distFiltLiteral_one_eq_self,
      inNeighborFinset_union_singleton_completeIrrefl]
    dsimp only [xTilde, wFull]; rw [← hx_sum k]; exact isFullAverage_univ_fin7 (x k)
  have hx_sdfd : ∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (distFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) (yB k i) i 1)
      (x k) (xTilde k i) (wFull k i) := fun k i _ ↦ by
    rw [distFiltLiteral_one_eq_self, inNeighborFinset_union_singleton_completeIrrefl]
    dsimp only [xTilde, wFull]; rw [← hx_sum k]; exact isFullAverage_univ_fin7 (x k)
  have hx_cwtm : ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
      (x k) (xTilde k i) (wCw k i) := fun k i _ ↦ by
    have hfilt : (fun ℓ ↦ cwMmFiltLiteral (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) =
        fun _ : Fin 1 ↦ Finset.univ := by
      ext ℓ j; rw [cwMmFiltLiteral_one_eq_self, inNeighborFinset_union_singleton_completeIrrefl]
    rw [hfilt]; dsimp only [xTilde, wCw]; rw [← hx_sum k]; exact isCwAverage_univ_fin7 (x k)
  have hx_div : ∀ i ∈ reg, Filter.Tendsto (fun k ↦ ‖x k i‖) Filter.atTop Filter.atTop :=
    fun i hi ↦ by
      refine Filter.tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
      have hge : (k : ℝ) ≤ bSeq k := by dsimp only [bSeq]; exact_mod_cast Nat.self_le_factorial k
      have hb_nn : 0 ≤ bSeq k := by dsimp only [bSeq]; positivity
      simp only [x, ne_zero_of_mem_sdiff_zero hi, ↓reduceIte, norm_smul_unitVec1,
        abs_of_nonneg hb_nn]
      exact hge
  have hx_no_cont : ∀ (xc : EuclideanSpace ℝ (Fin 1)) (γ : ℝ) (c : ℕ → ℝ),
      ¬ HasStatesContraction reg hreg x xTilde xc γ c := fun xc γ c hcont ↦ by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
      (hcont.tendsto_zero.eventually (Iic_mem_nhds zero_lt_one))
    let B : ℝ := √γ + (√γ + 1) * ‖xc‖ + 1
    let k : ℕ := max K (Nat.ceil B)
    have hBk : B ≤ (k : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast le_max_right K (Nat.ceil B))
    have hck : c k ≤ 1 := hK k (le_max_left _ _)
    have hb_ge1 : (1 : ℝ) ≤ bSeq k := by
      dsimp only [bSeq]; exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    have hb_succ : bSeq (k + 1) = ((k : ℝ) + 1) * bSeq k := by
      dsimp only [bSeq]; rw [Nat.factorial_succ]; push_cast; ring
    have htilde_lb : 2 * ((k : ℝ) + 1) * bSeq k - ‖xc‖ ≤ ‖xTilde k 1 - xc‖ := by
      have htri : ‖xTilde k 1‖ ≤ ‖xTilde k 1 - xc‖ + ‖xc‖ := by
        simpa only [sub_add_cancel] using norm_add_le (xTilde k 1 - xc) xc
      have hnorm : ‖xTilde k 1‖ = 2 * ((k : ℝ) + 1) * bSeq k := by
        dsimp only [xTilde]
        rw [norm_smul_unitVec1, hb_succ,
          abs_of_nonneg (by positivity : 0 ≤ 2 * (((k : ℝ) + 1) * bSeq k))]
        ring
      linarith
    have hsup_ub : reg.sup' hreg (fun j ↦ ‖x k j - xc‖) ≤ bSeq k + ‖xc‖ :=
      Finset.sup'_le hreg _ fun j hj ↦ by
        have htri : ‖x k j - xc‖ ≤ ‖x k j‖ + ‖xc‖ := norm_sub_le (x k j) xc
        have hnorm : ‖x k j‖ = bSeq k := by
          simp only [x, ne_zero_of_mem_sdiff_zero hj, ↓reduceIte, norm_smul_unitVec1,
            abs_of_nonneg (by linarith : 0 ≤ bSeq k)]
        linarith
    have hstep := hcont.bound k h1_reg
    have hmul_sup := mul_le_mul_of_nonneg_left hsup_ub (Real.sqrt_nonneg γ)
    have hprod_le : 2 * ((k : ℝ) + 1) * bSeq k ≤ B * bSeq k := by
      have hextra : 0 ≤ ((√γ + 1) * ‖xc‖ + 1) * (bSeq k - 1) :=
        mul_nonneg (by positivity) (by linarith)
      dsimp only [B]; nlinarith
    have hk_le : 2 * ((k : ℝ) + 1) ≤ B :=
      le_of_mul_le_mul_right hprod_le (by linarith : 0 < bSeq k)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    linarith
  exact ⟨G, byz, reg, hreg, f, wFull, wCw, yA, yATilde, x, xTilde, yB, yBTilde,
    rfl, rfl, hconv_all, isRRobust_completeIrrefl (by omega), isRRobust_completeIrrefl (by omega),
    isFLocal_singleton_zero G, by norm_num, by rw [hmaxLip]; norm_num,
    hyA_aux, hyA_avg, satisfiesAsmCwWeightMatrices_const_fin7 _, hyA0, hyA1,
    ⟨(7 : ℝ) • unitVec1, by simp [unitVec1_apply], hyA_tendsto⟩, hyA_no_limit_in_Icc,
    hgrad_step, isAuxUpdate_iff.2 fun _ _ _ ↦ rfl, hyB0_min, hyB_avg,
    satisfiesAsmCwWeightMatrices_const_fin7 _, hx_sdmmfd,
    satisfiesAsmWeightMatrices_const_fin7 _, hx_sdfd, satisfiesAsmWeightMatrices_const_fin7 _,
    hx_cwtm, satisfiesAsmCwWeightMatrices_const_fin7 _, hx_div, hx_no_cont⟩

end LiteralFilterCounterexample

/-! ### 3. Necessity of step-size and Type-II conditions for `HasMixingDynamics` -/

section StepSizeAndTypeIICounterexamples

private lemma distFilt_eq_self_of_const {V : Type*} {d : ℕ} (S : Finset V)
    {z : V → EuclideanSpace ℝ (Fin d)} {v yi : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j ∈ S, z j = v) {i : V} (hi : i ∈ S) (F : ℕ) :
    distFilt S z yi i F = S := by
  ext j
  rw [mem_distFilt]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_⟩⟩
  rw [hz j hj, hz i hi]
  exact le_max_right _ _

private lemma fullMmFilt_eq_self_of_const {V : Type*} {d : ℕ} (S : Finset V)
    {z : V → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j ∈ S, z j = v) {i : V} (hi : i ∈ S) (F : ℕ) :
    fullMmFilt S z i F = S := by
  ext j
  rw [mem_fullMmFilt]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, fun ℓ ↦ ?_⟩⟩
  rw [hz j hj, hz i hi]
  exact ⟨min_le_right _ _, le_max_right _ _⟩

private lemma cwMmFilt_eq_self_of_const {V : Type*} {d : ℕ} (S : Finset V)
    {z : V → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ j ∈ S, z j = v) {i : V} (hi : i ∈ S) (F : ℕ) (ℓ : Fin d) :
    cwMmFilt S z i F ℓ = S := by
  ext j
  rw [mem_cwMmFilt]
  refine ⟨fun h ↦ h.1, fun hj ↦ ⟨hj, ?_⟩⟩
  rw [hz j hj, hz i hi]
  exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- On the $4$-robust complete irreflexive network on `Fin 7` (`d = 1`, `F = 1`) with $1$-local
Byzantine set `{0}`, regular set `Finset.univ \ {0}`, quadratic local costs `f i z = (1/2) * ‖z‖^2`
(`μ = L = 1`), uniform positive weights (`ω = 1 / 7`), and constant step-size `α = 3 > 0`
(exceeding `1 / maxLip = 1`), there exists a joint execution simultaneously valid for the
`(F + 1)`-indexed SDMMFD, CWTM, and RVO pipelines that satisfies `(0, 1, 0)`-states contraction,
yet has `linfNorm (gradient (f i) (xTilde k i)) = 2 ^ k` unbounded above for every `i ∈ reg`, so
`HasMixingDynamics` fails for every matrix family `W` and every bound `G_bound : ℝ`. -/
theorem exists_counterexample_thm_contraction_large_stepsize :
    ∃ (G : Digraph (Fin 7)) (byz reg : Finset (Fin 7)) (hreg : reg.Nonempty)
      (f : Fin 7 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x xTilde y yTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1))
      (wFull wSafe : ℕ → Fin 7 → Fin 7 → ℝ) (wCw : ℕ → Fin 7 → Fin 1 → Fin 7 → ℝ),
      byz = {0} ∧ reg = Finset.univ \ byz ∧ SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f ∧
      IsRRobust G ((2 * 1 + 1) * 1 + 1) ∧ IsRRobust G (2 * 1 + 1) ∧
      IsFLocal G 1 byz ∧ (0 : ℝ) < 3 ∧
      IsRedGrafGradStep reg f (fun _ ↦ 3) x xTilde ∧ IsAuxUpdate reg y yTilde ∧
      (∀ i ∈ reg, y 0 i = localMin f i) ∧
      (∀ k : ℕ, ∀ i ∈ reg,
        IsCwAverage (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (y k) i 1 ℓ)
          (y k) (yTilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 7) reg
        (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (y k) i 1 ℓ) wCw ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
        (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (x k) (y k i) i 1) (x k) i 1)
        (x k) (xTilde k i) (wFull k i)) ∧
      SatisfiesAsmWeightMatrices (1 / 7) reg
        (fun k i ↦ fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (x k) (y k i) i 1)
          (x k) i 1) wFull ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
        (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
        (x k) (xTilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 7) reg
        (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) wCw ∧
      (∀ k : ℕ, ∀ i ∈ reg,
        IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wSafe k i)) ∧
      SatisfiesAsmWeightMatrices (1 / 7) reg
        (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wSafe ∧
      HasStatesContraction reg hreg x xTilde 0 1 (fun _ ↦ 0) ∧
      (∀ k : ℕ, ∀ i ∈ reg, linfNorm (gradient (f i) (xTilde k i)) = (2 : ℝ) ^ k) ∧
      (∀ i ∈ reg, ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ linfNorm (gradient (f i) (xTilde k i)))) ∧
      (∀ (W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ) (G_bound : ℝ),
        ¬ HasMixingDynamics reg f (fun _ ↦ 3) x xTilde W G_bound) := by
  let G : Digraph (Fin 7) := completeIrreflDigraph 7
  let byz : Finset (Fin 7) := {0}
  let reg : Finset (Fin 7) := Finset.univ \ byz
  have h1_reg : (1 : Fin 7) ∈ reg := by decide
  let hreg : reg.Nonempty := ⟨1, h1_reg⟩
  let f : Fin 7 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2
  have hf_quad := isStrongConvexLipschitz_quad (d := 1) zero_lt_one le_rfl 0
  have hconv_all : SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f :=
    satisfiesAsmConvexAll_iff.2 fun _ ↦ by simpa [f] using hf_quad.1
  have hgrad_f : ∀ i z, gradient (f i) z = z := fun _ z ↦ by simpa [f] using hf_quad.2 z
  let x : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun k _ ↦ ((-2 : ℝ) ^ k) • unitVec1
  let xTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := x
  let y : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let yTilde : ℕ → Fin 7 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let wFull : ℕ → Fin 7 → Fin 7 → ℝ := fun _ _ _ ↦ 1 / 7
  let wSafe : ℕ → Fin 7 → Fin 7 → ℝ := fun _ _ _ ↦ 1 / 6
  let wCw : ℕ → Fin 7 → Fin 1 → Fin 7 → ℝ := fun _ _ _ _ ↦ 1 / 7
  have hgrad_step : IsRedGrafGradStep reg f (fun _ ↦ 3) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i _ ↦ by
      rw [hgrad_f i (xTilde k i)]; dsimp only [x, xTilde]
      rw [smul_smul, ← sub_smul, pow_succ]; congr 1; ring
  have hy0_min : ∀ i ∈ reg, y 0 i = localMin f i := fun i hi ↦
    eq_localMin_of_isMinOn (hconv_all.to_reg reg) hi
      (((hconv_all.to_reg reg i hi).isMinOn_iff_gradient_eq_zero 0).2 (by rw [hgrad_f i 0]))
  have hx_sum : ∀ k (i : Fin 7), ∑ j : Fin 7, (1 / 7 : ℝ) • x k j = xTilde k i := fun k _ ↦ by
    dsimp only [x, xTilde]
    rw [sum_fin7_smul_eq ((-2 : ℝ) ^ k) ((-2 : ℝ) ^ k) rfl (fun _ _ ↦ rfl)]
    congr 1; ring
  have hy_avg : ∀ k : ℕ, ∀ i ∈ reg,
      IsCwAverage (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (y k) i 1 ℓ)
        (y k) (yTilde k i) (wCw k i) := fun k i _ ↦ by
    have hfilt : (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (y k) i 1 ℓ) =
        fun _ : Fin 1 ↦ Finset.univ := by
      ext ℓ j; rw [inNeighborFinset_union_singleton_completeIrrefl,
        cwMmFilt_eq_self_of_const Finset.univ (fun _ _ ↦ rfl) (Finset.mem_univ i)]
    rw [hfilt]; have hsum0 : ∑ j : Fin 7, (1 / 7 : ℝ) • y k j = 0 := by simp [y]
    dsimp only [yTilde, wCw]; rw [← hsum0]; exact isCwAverage_univ_fin7 (y k)
  have hx_sdmmfd : ∀ k : ℕ, ∀ i ∈ reg, IsFullAverage
      (fullMmFilt (distFilt (inNeighborFinset G i ∪ {i}) (x k) (y k i) i 1) (x k) i 1)
      (x k) (xTilde k i) (wFull k i) := fun k i _ ↦ by
    rw [inNeighborFinset_union_singleton_completeIrrefl,
      distFilt_eq_self_of_const Finset.univ (fun _ _ ↦ rfl) (Finset.mem_univ i),
      fullMmFilt_eq_self_of_const Finset.univ (fun _ _ ↦ rfl) (Finset.mem_univ i),
      ← hx_sum k i]
    exact isFullAverage_univ_fin7 (x k)
  have hx_cwtm : ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
      (x k) (xTilde k i) (wCw k i) := fun k i _ ↦ by
    have hfilt : (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) =
        fun _ : Fin 1 ↦ Finset.univ := by
      ext ℓ j; rw [inNeighborFinset_union_singleton_completeIrrefl,
        cwMmFilt_eq_self_of_const Finset.univ (fun _ _ ↦ rfl) (Finset.mem_univ i)]
    rw [hfilt, ← hx_sum k i]; exact isCwAverage_univ_fin7 (x k)
  have hreg_card : reg.card = 6 := by decide
  have hx_safe : ∀ k : ℕ, ∀ i ∈ reg,
      IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wSafe k i) :=
    fun k i _ ↦ by
      rw [isSafePoint_iff, inNeighborFinset_union_singleton_completeIrrefl, Finset.univ_inter,
        isFullAverage_iff]
      refine ⟨fun _ _ ↦ by norm_num, by simp [wSafe, Finset.sum_const, hreg_card], ?_⟩
      dsimp only [x, xTilde, wSafe]
      rw [Finset.sum_const, hreg_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1; norm_num
  have hw_safe : SatisfiesAsmWeightMatrices (1 / 7) reg
      (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wSafe :=
    satisfiesAsmWeightMatrices_iff.2 ⟨by norm_num, fun _ _ _ _ _ ↦ by dsimp only [wSafe]; norm_num⟩
  have hlinf : ∀ k : ℕ, ∀ i ∈ reg, linfNorm (gradient (f i) (xTilde k i)) = (2 : ℝ) ^ k :=
    fun k i _ ↦ by
      rw [hgrad_f i (xTilde k i)]; dsimp only [xTilde, x]
      rw [linfNorm_smul_unitVec1, abs_pow, abs_neg, abs_of_pos two_pos]
  have hunbdd : ∀ i ∈ reg, ¬ Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ linfNorm (gradient (f i) (xTilde k i))) := fun i hi ⟨M, hM⟩ ↦ by
    rw [Filter.eventually_map] at hM
    have hgt : ∀ᶠ k : ℕ in Filter.atTop, M + 1 ≤ (2 : ℝ) ^ k :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (Filter.eventually_ge_atTop (M + 1))
    obtain ⟨k, hk_le, hk_ge⟩ := (hM.and hgt).exists
    rw [hlinf k i hi] at hk_le; linarith
  have hno_mix : ∀ (W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ) (G_bound : ℝ),
      ¬ HasMixingDynamics reg f (fun _ ↦ 3) x xTilde W G_bound :=
    fun _ _ hmix ↦ hunbdd 1 h1_reg (hmix.isBoundedUnder_grad h1_reg)
  exact ⟨G, byz, reg, hreg, f, x, xTilde, y, yTilde, wFull, wSafe, wCw,
    rfl, rfl, hconv_all, isRRobust_completeIrrefl (by omega), isRRobust_completeIrrefl (by omega),
    isFLocal_singleton_zero G, by norm_num, hgrad_step, isAuxUpdate_iff.2 fun _ _ _ ↦ rfl,
    hy0_min, hy_avg, satisfiesAsmCwWeightMatrices_const_fin7 _, hx_sdmmfd,
    satisfiesAsmWeightMatrices_const_fin7 _, hx_cwtm,
    satisfiesAsmCwWeightMatrices_const_fin7 _, hx_safe, hw_safe,
    hasStatesContraction_self hreg x, hlinf, hunbdd, hno_mix⟩

/-- On the $3$-robust complete irreflexive network on `Fin 5` (`d = 2`, `F = 1`) with $1$-local
Byzantine set `{0}`, regular set `Finset.univ \ {0}`, heterogeneous strongly convex quadratic
objectives satisfying `minStrongConvex = 1 / 2` and `maxLip = 1` (so
`2 * (1 - minStrongConvex / maxLip) = 1`, violating `d * (1 - minStrongConvex / maxLip) < 1`),
distinct regular local minimizers, and valid step-size `α = 1 / 2 ∈ (0, 1 / maxLip]`, there exists
a valid CWTM execution with weight lower bound `ω = 1 / 5` such that
`1 - convBeta (1 / 2) minStrongConvex * √2 < 0` and for every center `cStar` the CWTM gradient-bound
expression `rc * maxLip * (1 + √(α * 2 * maxLip) / (1 - convBeta α minStrongConvex * √2))` is
strictly negative, precluding `HasMixingDynamics` with that bound for every matrix family `W`. -/
theorem exists_counterexample_thm_contraction_cwtm_without_typeII :
    ∃ (G : Digraph (Fin 5)) (byz reg : Finset (Fin 5)) (hreg : reg.Nonempty)
      (μ L : Fin 5 → ℝ) (f : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x xTilde : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2)) (wCw : ℕ → Fin 5 → Fin 2 → Fin 5 → ℝ),
      byz = {0} ∧ reg = Finset.univ \ byz ∧ SatisfiesAsmConvexAll μ L f ∧
      minStrongConvex reg hreg μ = 1 / 2 ∧ maxLip reg hreg L = 1 ∧
      (2 : ℝ) * (1 - minStrongConvex reg hreg μ / maxLip reg hreg L) = 1 ∧
      IsRRobust G (2 * 1 + 1) ∧ IsFLocal G 1 byz ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / maxLip reg hreg L ∧
      IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde ∧
      (∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
        (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
        (x k) (xTilde k i) (wCw k i)) ∧
      SatisfiesAsmCwWeightMatrices (1 / 5) reg
        (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) wCw ∧
      1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ) < 0 ∧
      (∀ cStar : EuclideanSpace ℝ (Fin 2),
        0 < centerRadius reg hreg cStar (localMin f) ∧
        centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
          (1 + √((1 / 2 : ℝ) * (2 : ℝ) * maxLip reg hreg L) /
            (1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ))) < 0 ∧
        ∀ W : Fin 2 → ℕ → Matrix ↥reg ↥reg ℝ,
          ¬ HasMixingDynamics reg f (fun _ ↦ 1 / 2) x xTilde W
            (centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
              (1 + √((1 / 2 : ℝ) * (2 : ℝ) * maxLip reg hreg L) /
                (1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ))))) := by
  let G : Digraph (Fin 5) := completeIrreflDigraph 5
  let byz : Finset (Fin 5) := {0}
  let reg : Finset (Fin 5) := Finset.univ \ byz
  have h1_reg : (1 : Fin 5) ∈ reg := by decide
  have h2_reg : (2 : Fin 5) ∈ reg := by decide
  let hreg : reg.Nonempty := ⟨1, h1_reg⟩
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
  let a : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 1 then e₂ else 0
  let μ : Fin 5 → ℝ := fun i ↦ if i = 1 then 1 / 2 else 1
  let L : Fin 5 → ℝ := fun _ ↦ 1
  let f : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i z ↦ (μ i / 2) * ‖z - a i‖ ^ 2
  have hμ_pos : ∀ i : Fin 5, 0 < μ i := fun i ↦ by dsimp only [μ]; split_ifs <;> norm_num
  have hμ_le_L : ∀ i : Fin 5, μ i ≤ L i := fun i ↦ by dsimp only [μ, L]; split_ifs <;> norm_num
  have hf_quad := fun i : Fin 5 ↦ isStrongConvexLipschitz_quad (hμ_pos i) (hμ_le_L i) (a i)
  have hconv_all : SatisfiesAsmConvexAll μ L f := satisfiesAsmConvexAll_iff.2 fun i ↦ (hf_quad i).1
  have hmin_μ : minStrongConvex reg hreg μ = 1 / 2 := le_antisymm
    ((minStrongConvex_le hreg μ h1_reg).trans_eq (by simp [μ]))
    ((le_minStrongConvex_iff hreg μ).2 fun i _ ↦ by dsimp only [μ]; split_ifs <;> norm_num)
  have hmax_L : maxLip reg hreg L = 1 := by simp [maxLip_def, L]
  have hlocalMin : ∀ i ∈ reg, localMin f i = a i := fun i hi ↦
    (eq_localMin_of_isMinOn (hconv_all.to_reg reg) hi
      (((hconv_all.to_reg reg i hi).isMinOn_iff_gradient_eq_zero (a i)).2
        (by rw [(hf_quad i).2 (a i), sub_self, smul_zero]))).symm
  let wStep : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 2 → Fin 5 → ℝ :=
    fun z i ℓ _ ↦ 1 / ((cwMmFilt (inNeighborFinset G i ∪ {i}) z i 1 ℓ).card : ℝ)
  let xTildeStep : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    fun z i ↦ WithLp.toLp 2 fun ℓ ↦
      ∑ j ∈ cwMmFilt (inNeighborFinset G i ∪ {i}) z i 1 ℓ, wStep z i ℓ j * z j ℓ
  let x : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2) := fun k ↦ Nat.rec (fun _ ↦ 0) (fun _ zk i ↦
    if i ∈ reg then xTildeStep zk i - (1 / 2 : ℝ) • gradient (f i) (xTildeStep zk i) else 0) k
  let xTilde : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 2) := fun k i ↦ xTildeStep (x k) i
  let wCw : ℕ → Fin 5 → Fin 2 → Fin 5 → ℝ := fun k i ℓ j ↦ wStep (x k) i ℓ j
  have hgrad_step : IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i hi ↦ by simp [x, xTilde, hi]
  have hcw_avg : ∀ k : ℕ, ∀ i ∈ reg, IsCwAverage
      (fun ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ)
      (x k) (xTilde k i) (wCw k i) := fun k i _ ↦ by
    refine isCwAverage_iff.2 fun ℓ ↦ ?_
    set S := cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ
    have hS_ne : S.Nonempty :=
      cwMmFilt_nonempty (x k) (Finset.mem_union_right _ (Finset.mem_singleton_self i)) 1 ℓ
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS_ne.card_pos
    refine ⟨fun _ _ ↦ one_div_pos.2 hcard_pos, ?_, rfl⟩
    dsimp only [wCw, wStep]; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
  have hcw_wt : SatisfiesAsmCwWeightMatrices (1 / 5) reg
      (fun k i ℓ ↦ cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ) wCw := by
    refine satisfiesAsmCwWeightMatrices_iff.2 ⟨by norm_num, fun k i _ ℓ _ _ ↦ ?_⟩
    set S := cwMmFilt (inNeighborFinset G i ∪ {i}) (x k) i 1 ℓ
    have hS_ne : S.Nonempty :=
      cwMmFilt_nonempty (x k) (Finset.mem_union_right _ (Finset.mem_singleton_self i)) 1 ℓ
    have hcard_le : (S.card : ℝ) ≤ 5 := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin 5)
    exact one_div_le_one_div_of_le (Nat.cast_pos.2 hS_ne.card_pos) hcard_le
  have hprod_sqrt : convBeta (1 / 2) (1 / 2) * √(2 : ℝ) = √(3 / 2 : ℝ) := by
    rw [convBeta_def, show (1 : ℝ) - (1 / 2) * (1 / 2) = 3 / 4 by norm_num,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4), show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]
  have hgt1 : (1 : ℝ) < √(3 / 2 : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2 : √(3 / 2 : ℝ) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hden_neg : 1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ) < 0 := by
    rw [hmin_μ, hprod_sqrt]; linarith
  have hfactor_neg : 1 + √((1 / 2 : ℝ) * (2 : ℝ) * maxLip reg hreg L) /
      (1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ)) < 0 := by
    rw [hmax_L, hmin_μ, hprod_sqrt, show (1 / 2 : ℝ) * 2 * 1 = 1 by norm_num, Real.sqrt_one]
    set u : ℝ := √(3 / 2 : ℝ) - 1
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have heq : 1 + 1 / (1 - √(3 / 2 : ℝ)) = (u - 1) / u := by
      have hne : 1 - √(3 / 2 : ℝ) ≠ 0 := by linarith
      dsimp only [u]; field_simp [hne, hu_pos.ne']; ring
    rw [heq]; exact div_neg_of_neg_of_pos (by dsimp only [u]; linarith) hu_pos
  have hcStar_all : ∀ cStar : EuclideanSpace ℝ (Fin 2),
      0 < centerRadius reg hreg cStar (localMin f) ∧
      centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
        (1 + √((1 / 2 : ℝ) * (2 : ℝ) * maxLip reg hreg L) /
          (1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ))) < 0 ∧
      ∀ W : Fin 2 → ℕ → Matrix ↥reg ↥reg ℝ,
        ¬ HasMixingDynamics reg f (fun _ ↦ 1 / 2) x xTilde W
          (centerRadius reg hreg cStar (localMin f) * maxLip reg hreg L *
            (1 + √((1 / 2 : ℝ) * (2 : ℝ) * maxLip reg hreg L) /
              (1 - convBeta (1 / 2) (minStrongConvex reg hreg μ) * √(2 : ℝ)))) := fun cStar ↦ by
    have hrc_pos : 0 < centerRadius reg hreg cStar (localMin f) := by
      by_contra hle; push Not at hle
      have h1_0 := (norm_sub_le_centerRadius hreg cStar (localMin f) h1_reg).trans hle
      have h2_0 := (norm_sub_le_centerRadius hreg cStar (localMin f) h2_reg).trans hle
      have hc1 : cStar = e₂ := by
        simpa [hlocalMin 1 h1_reg, a] using sub_eq_zero.1 (norm_le_zero_iff.1 h1_0)
      have hc2 : cStar = 0 := by
        simpa [hlocalMin 2 h2_reg, a] using sub_eq_zero.1 (norm_le_zero_iff.1 h2_0)
      have he0 : e₂ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
        congrArg (fun v ↦ v 0) (hc1.symm.trans hc2)
      simp [e₂] at he0
    have hL_pos : 0 < maxLip reg hreg L := by rw [hmax_L]; exact zero_lt_one
    have hG_neg := mul_neg_of_pos_of_neg (mul_pos hrc_pos hL_pos) hfactor_neg
    exact ⟨hrc_pos, hG_neg, fun _ hmix ↦ not_le.2 hG_neg hmix.gradBound_nonneg⟩
  exact ⟨G, byz, reg, hreg, μ, L, f, x, xTilde, wCw, rfl, rfl, hconv_all, hmin_μ, hmax_L,
    by rw [hmin_μ, hmax_L]; norm_num, isRRobust_completeIrrefl (by omega),
    isFLocal_singleton_zero G, by norm_num, by rw [hmax_L]; norm_num, hgrad_step, hcw_avg, hcw_wt,
    hden_neg, hcStar_all⟩

end StepSizeAndTypeIICounterexamples

/-! ### 4. Necessity of `p(d, F) > F` for RVO mixing-graph rootedness -/

section RvoRobustnessCounterexample

private def starDigraphFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)

private lemma isRRobust_starDigraphFin3 : IsRRobust starDigraphFin3 1 := by
  refine isRRobust_iff.2 fun S₁ S₂ hS₁ hS₂ hdisj ↦ ?_
  have h12 : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 := fun i hi ↦ by fin_cases i <;> simp_all
  have hreach : ∀ {S : Finset (Fin 3)}, S.Nonempty → (0 : Fin 3) ∉ S →
      IsReachableSet starDigraphFin3 1 S := fun {S} ⟨i, hi⟩ h0S ↦ by
    have hi0 : i ≠ 0 := fun h ↦ h0S (h ▸ hi)
    have hmem : (0 : Fin 3) ∈ inNeighborFinset starDigraphFin3 i \ S :=
      Finset.mem_sdiff.2 ⟨mem_inNeighborFinset.2 (Or.inl ⟨rfl, h12 i hi0⟩), h0S⟩
    exact isReachableSet_iff.2 ⟨i, hi, Finset.card_pos.2 ⟨0, hmem⟩⟩
  by_cases h0 : (0 : Fin 3) ∈ S₁
  · exact Or.inr (hreach hS₂ (Finset.disjoint_left.1 hdisj h0))
  · exact Or.inl (hreach hS₁ h0)

private lemma eq_of_digraphCompRange_adj_of_diagonal {U : Type*} {H : ℕ → Digraph U}
    (hdiag : ∀ k u v, (H k).Adj u v → u = v) (s : ℕ) :
    ∀ m u v, (digraphCompRange H s m).Adj u v → u = v
  | 0, u, v, hadj => hdiag s u v (by simpa only [digraphCompRange_zero] using hadj)
  | m + 1, u, v, hadj => by
    rw [digraphCompRange_succ, digraphComp_adj] at hadj; obtain ⟨w, huw, hwv⟩ := hadj
    exact (eq_of_digraphCompRange_adj_of_diagonal hdiag s m u w huw).trans
      (hdiag (s + m + 1) w v hwv)

private lemma eq_of_reflTransGen_of_diagonal {U : Type*} {D : Digraph U}
    (hdiag : ∀ u v, D.Adj u v → u = v) {u v : U} (h : Relation.ReflTransGen D.Adj u v) :
    u = v := by
  induction h with
  | refl => rfl
  | @tail x y _ hxy ih => exact ih.trans (hdiag x y hxy)

/-- On `Fin 3` (`d = 1`, `F = 1`, `pVal = 1`), the bidirectional star digraph `0 ↔ 1`, `0 ↔ 2` is
`1`-robust, `{0}` is `1`-local (`reg = {1, 2}`), and `(inNeighborFinset G i ∪ {i}) ∩ reg = {i}` is
nonempty for every regular agent `i ∈ reg` so `IsSafePoint` is always inhabited with weight lower
bound `ω = 1`. Yet for quadratic objectives `f 1 z = (1 / 2) * ‖z + e₀‖^2`,
`f 2 z = (1 / 2) * ‖z - e₀‖^2`, `f 0 z = (1 / 2) * ‖z‖^2` and valid step-size `α = 1 / 2`, the
stationary RVO execution `x k 1 = -e₀`, `x k 2 = e₀` forces every row-stochastic matrix family `W`
satisfying the perturbed mixing update to equal the identity matrix at every step, whose
communication digraphs are never jointly rooted; consequently `HasMixingDynamics` fails for every
`W` and every `G_bound : ℝ`. -/
theorem exists_counterexample_rvo_pVal_eq_F :
    ∃ (G : Digraph (Fin 3)) (byz reg : Finset (Fin 3)) (hreg : reg.Nonempty)
      (f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (x xTilde : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1)) (wX : ℕ → Fin 3 → Fin 3 → ℝ),
      byz = {0} ∧ reg = Finset.univ \ byz ∧ IsRRobust G 1 ∧ IsFLocal G 1 byz ∧
      (∀ i ∈ reg, ((inNeighborFinset G i ∪ {i}) ∩ reg).Nonempty) ∧
      SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / maxLip reg hreg (fun _ ↦ 1) ∧
      IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde ∧
      (∀ k : ℕ, ∀ i ∈ reg,
        IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i)) ∧
      SatisfiesAsmWeightMatrices 1 reg (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wX ∧
      (∀ k : ℕ, ∀ i ∈ reg, ∀ j : Fin 3, wX k i j = 0 ∨ 1 ≤ wX k i j) ∧
      HasStatesContraction reg hreg x xTilde 0 1 (fun _ ↦ 0) ∧
      (∀ k : ℕ, ∀ i ∈ reg, gradient (f i) (xTilde k i) = 0) ∧ (∀ k : ℕ, ‖x k 1 - x k 2‖ = 2) ∧
      (∀ W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ,
        (∀ k : ℕ, W 0 k ∈ Matrix.rowStochastic ℝ ↥reg) →
        (∀ k : ℕ, ∀ i : ↥reg,
          x (k + 1) i.1 0 = (W 0 k *ᵥ (fun j : ↥reg ↦ x k j.1 0)) i -
            (1 / 2) * gradient (f i.1) (xTilde k i.1) 0) →
        (∀ k : ℕ, ∀ i j : ↥reg, W 0 k i j = if i = j then 1 else 0) ∧
          ¬ IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W 0 k))) ∧
      (∀ (W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ) (G_bound : ℝ),
        ¬ HasMixingDynamics reg f (fun _ ↦ 1 / 2) x xTilde W G_bound) := by
  let G : Digraph (Fin 3) := starDigraphFin3
  let byz : Finset (Fin 3) := {0}
  let reg : Finset (Fin 3) := Finset.univ \ byz
  have h1_reg : (1 : Fin 3) ∈ reg := by decide
  have h2_reg : (2 : Fin 3) ∈ reg := by decide
  let hreg : reg.Nonempty := ⟨1, h1_reg⟩
  let r₁ : ↥reg := ⟨1, h1_reg⟩
  let r₂ : ↥reg := ⟨2, h2_reg⟩
  have hr_cases : ∀ u : ↥reg, u = r₁ ∨ u = r₂ := fun ⟨u, hu⟩ ↦ by
    fin_cases u
    · exact absurd rfl (ne_zero_of_mem_sdiff_zero hu)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hr_ne : r₁ ≠ r₂ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [r₁, r₂] at hv
  have huniv_reg : (Finset.univ : Finset ↥reg) = {r₁, r₂} := by ext u; simp [hr_cases u]
  have hsum_reg : ∀ g : ↥reg → ℝ, ∑ j : ↥reg, g j = g r₁ + g r₂ := fun g ↦ by
    rw [huniv_reg, Finset.sum_pair hr_ne]
  have hin_inter : ∀ i ∈ reg, (inNeighborFinset G i ∪ {i}) ∩ reg = {i} := fun i hi ↦ by
    ext j
    simp only [Finset.mem_inter, Finset.mem_union, mem_inNeighborFinset, Finset.mem_singleton,
      G, starDigraphFin3, reg, byz, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hi0 := ne_zero_of_mem_sdiff_zero hi
    refine ⟨fun ⟨hor, hj0⟩ ↦ ?_, fun hji ↦ ⟨Or.inr hji, hji ▸ hi0⟩⟩
    rcases hor with (⟨hj_eq0, _⟩ | ⟨_, hi_eq0⟩) | hji
    · exact absurd hj_eq0 hj0
    · exact absurd hi_eq0 hi0
    · exact hji
  let a : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i = 1 then -unitVec1 else if i = 2 then unitVec1 else 0
  let f : Fin 3 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ (1 / 2 : ℝ) * ‖z - a i‖ ^ 2
  have hf_quad := fun i : Fin 3 ↦ isStrongConvexLipschitz_quad (d := 1) zero_lt_one le_rfl (a i)
  have hconv_all : SatisfiesAsmConvexAll (fun _ ↦ 1) (fun _ ↦ 1) f :=
    satisfiesAsmConvexAll_iff.2 fun i ↦ by simpa [f] using (hf_quad i).1
  have hgrad_f : ∀ i z, gradient (f i) z = z - a i := fun i z ↦ by simpa [f] using (hf_quad i).2 z
  let x : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦ a i
  let xTilde : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := x
  let wX : ℕ → Fin 3 → Fin 3 → ℝ := fun _ i j ↦ if j = i then 1 else 0
  have hgrad_zero : ∀ k : ℕ, ∀ i ∈ reg, gradient (f i) (xTilde k i) = 0 := fun k i _ ↦ by
    rw [hgrad_f i (xTilde k i)]; simp [xTilde, x]
  have hgrad_step : IsRedGrafGradStep reg f (fun _ ↦ 1 / 2) x xTilde :=
    isRedGrafGradStep_iff.2 fun k i hi ↦ by rw [hgrad_zero k i hi]; simp [x, xTilde]
  have hsafe : ∀ k : ℕ, ∀ i ∈ reg,
      IsSafePoint (inNeighborFinset G i ∪ {i}) reg (x k) (xTilde k i) (wX k i) := fun k i hi ↦ by
    rw [isSafePoint_iff, hin_inter i hi, isFullAverage_iff]
    refine ⟨fun j hj ↦ ?_, by simp [wX], by simp [wX, xTilde]⟩
    rw [Finset.mem_singleton.1 hj]; simp [wX]
  have hw_asm : SatisfiesAsmWeightMatrices 1 reg
      (fun _ i ↦ (inNeighborFinset G i ∪ {i}) ∩ reg) wX :=
    satisfiesAsmWeightMatrices_iff.2 ⟨zero_lt_one, fun k i hi j hj ↦ by
      rw [hin_inter i hi, Finset.mem_singleton] at hj; subst hj; simp [wX]⟩
  have hw_dichot : ∀ k : ℕ, ∀ i ∈ reg, ∀ j : Fin 3, wX k i j = 0 ∨ 1 ≤ wX k i j :=
    fun _ i _ j ↦ by dsimp only [wX]; split_ifs <;> [exact Or.inr le_rfl; exact Or.inl rfl]
  have hsep : ∀ k : ℕ, ‖x k 1 - x k 2‖ = 2 := fun _ ↦ by
    have hdiff : x 0 1 - x 0 2 = (-2 : ℝ) • unitVec1 := by
      change -unitVec1 - unitVec1 = (-2 : ℝ) • unitVec1
      rw [show -unitVec1 - unitVec1 = (-1 : ℝ) • unitVec1 + (-1 : ℝ) • unitVec1 by
        simp [sub_eq_add_neg], ← add_smul]; norm_num
    change ‖x 0 1 - x 0 2‖ = 2; rw [hdiff, norm_smul_unitVec1]; norm_num
  have hW_id_and_not_rjr : ∀ W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ,
      (∀ k : ℕ, W 0 k ∈ Matrix.rowStochastic ℝ ↥reg) →
      (∀ k : ℕ, ∀ i : ↥reg,
        x (k + 1) i.1 0 = (W 0 k *ᵥ (fun j : ↥reg ↦ x k j.1 0)) i -
          (1 / 2) * gradient (f i.1) (xTilde k i.1) 0) →
      (∀ k : ℕ, ∀ i j : ↥reg, W 0 k i j = if i = j then 1 else 0) ∧
        ¬ IsRepeatedlyJointlyRooted (fun k ↦ stochasticGraph (W 0 k)) := by
    intro W hW_stoch hstep
    have hx_r₁ : ∀ k : ℕ, x k r₁.1 0 = -1 := fun _ ↦ by simp [x, a, r₁, unitVec1_apply]
    have hx_r₂ : ∀ k : ℕ, x k r₂.1 0 = 1 := fun _ ↦ by simp [x, a, r₂, unitVec1_apply]
    have hW_id : ∀ k : ℕ, ∀ i j : ↥reg, W 0 k i j = if i = j then 1 else 0 := fun k i j ↦ by
      have hrow1 : W 0 k r₁ r₁ + W 0 k r₁ r₂ = 1 := by
        simpa only [hsum_reg] using Matrix.sum_row_of_mem_rowStochastic (hW_stoch k) r₁
      have hrow2 : W 0 k r₂ r₁ + W 0 k r₂ r₂ = 1 := by
        simpa only [hsum_reg] using Matrix.sum_row_of_mem_rowStochastic (hW_stoch k) r₂
      have hmix1 : -1 = W 0 k r₁ r₁ * (-1) + W 0 k r₁ r₂ * 1 := by
        have hs := hstep k r₁; rw [hgrad_zero k r₁.1 r₁.2, hx_r₁ (k + 1)] at hs
        simpa only [Matrix.mulVec, dotProduct, hsum_reg, hx_r₁ k, hx_r₂ k,
          PiLp.zero_apply, mul_zero, sub_zero] using hs
      have hmix2 : 1 = W 0 k r₂ r₁ * (-1) + W 0 k r₂ r₂ * 1 := by
        have hs := hstep k r₂; rw [hgrad_zero k r₂.1 r₂.2, hx_r₂ (k + 1)] at hs
        simpa only [Matrix.mulVec, dotProduct, hsum_reg, hx_r₁ k, hx_r₂ k,
          PiLp.zero_apply, mul_zero, sub_zero] using hs
      rcases hr_cases i with rfl | rfl <;> rcases hr_cases j with rfl | rfl
      · simp only [↓reduceIte]; linarith
      · simp only [hr_ne, ↓reduceIte]; linarith
      · simp only [hr_ne.symm, ↓reduceIte]; linarith
      · simp only [↓reduceIte]; linarith
    refine ⟨hW_id, fun hrjr ↦ ?_⟩
    rcases isRepeatedlyJointlyRooted_iff.1 hrjr with ⟨q, _, hroot⟩
    rcases isRooted_iff.1 (isJointlyRooted_iff.1 (hroot 0)) with ⟨r, hr⟩
    have hdiag_adj : ∀ k (u v : ↥reg), (stochasticGraph (W 0 k)).Adj u v → u = v :=
      fun k u v hadj ↦ by
        rw [stochasticGraph_adj, hW_id k v u] at hadj; by_contra huv; simp [Ne.symm huv] at hadj
    have hcomp_diag := eq_of_digraphCompRange_adj_of_diagonal hdiag_adj 0 (q - 1)
    have hr1 := eq_of_reflTransGen_of_diagonal hcomp_diag (isRootedAt_iff.1 hr r₁)
    have hr2 := eq_of_reflTransGen_of_diagonal hcomp_diag (isRootedAt_iff.1 hr r₂)
    exact hr_ne (hr1.symm.trans hr2)
  have hno_mix : ∀ (W : Fin 1 → ℕ → Matrix ↥reg ↥reg ℝ) (G_bound : ℝ),
      ¬ HasMixingDynamics reg f (fun _ ↦ 1 / 2) x xTilde W G_bound := fun W _ hmix ↦
    (hW_id_and_not_rjr W (hmix.rowStochastic 0) (fun k i ↦ hmix.step_eq k 0 i)).2
      (hmix.repeatedlyJointlyRooted 0)
  have hmaxLip : maxLip reg hreg (fun _ ↦ 1) = 1 := by simp [maxLip_def]
  exact ⟨G, byz, reg, hreg, f, x, xTilde, wX, rfl, rfl, isRRobust_starDigraphFin3,
    isFLocal_singleton_zero G, fun i hi ↦ ⟨i, by rw [hin_inter i hi]; simp⟩,
    hconv_all, by norm_num, by rw [hmaxLip]; norm_num, hgrad_step, hsafe, hw_asm, hw_dichot,
    hasStatesContraction_self hreg x, hgrad_zero, hsep, hW_id_and_not_rjr, hno_mix⟩

end RvoRobustnessCounterexample

end Papers.arxiv_2305_10810
