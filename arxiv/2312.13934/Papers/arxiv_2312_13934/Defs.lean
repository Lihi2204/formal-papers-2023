module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.C0DirectSum.Defs
public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Combinatorics.Digraph.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Sequence Spaces and Directed-Graph Backward Shifts

This module defines the weighted $\ell^p(V, \mu)$ space as a specialization of the canonical
`SequenceSpace.WeightedLp` space, the weighted vanishing-at-infinity space $c_0(V, \mu)$ bridged
isometrically to `C0DirectSum` and `C₀(V, ℂ)`, directed-graph child/parent neighborhoods, and
continuous linear backward shift constructors (`arXiv:2312.13934v2`, Section 1).

## Main declarations

- **Weighted $\ell^p$ specialization**: `Papers.arxiv_2312_13934.WeightedLp`, `mkWeightedLp`,
  `toUnweightedLp`, `toUnweightedLpEquiv`, `separableSpace_weightedLp`, `weightedLpBasisVec`,
  `hasSum_weightedLpBasisVec`, `dense_span_weightedLpBasisVec`,
  `norm_sum_weightedLpBasisVec_rpow`, `norm_rpow_eq_tsum_weightedLp`,
  `weightedLp_norm_mul_apply_le_norm`, `weightedLp_norm_apply_le_div_norm`,
  `norm_le_of_forall_sum_le_weightedLp`, `mem_of_norm_bounded_weightedLp`,
  `mem_of_forall_sum_le_weightedLp`, `weightedLpEvalCLM`.
- **Weighted $c_0$ space**: `Papers.arxiv_2312_13934.WeightedC0`, `WeightedC0.toC0DirectSum`,
  `WeightedC0.toC0DirectSumEquiv`, `WeightedC0.toC0Equiv`, `WeightedC0.separableSpace_weightedC0`,
  `WeightedC0.basisVec`, `WeightedC0.hasSum_basisVec`, `WeightedC0.dense_span_basisVec`,
  `WeightedC0.norm_mul_apply_le_norm`, `WeightedC0.norm_apply_le_div_norm`,
  `WeightedC0.norm_eq_iSup`, `WeightedC0.norm_le_of_forall_le`, `WeightedC0.evalCLM`.
- **Directed graph neighborhoods and backward shift**: `chi`, `par`, `chiSet`, `parSet`, `chiPow`,
  `parPow`, `backwardShiftFun`, `mkBackwardShiftCLMLp`, `mkBackwardShiftCLMLpOfSum`,
  `mkBackwardShiftCLMC0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 1):

- `Chi`, `Par`, `Chi^n`, `Par^n`, and unweighted backward shift $B$: `chi`, `par`, `chiSet`,
  `parSet`, `chiPow`, `parPow`, `backwardShiftFun`, `mkBackwardShiftCLMLp`,
  `mkBackwardShiftCLMC0`.
- Weighted sequence spaces $\ell^p(V, \mu)$ and $c_0(V, \mu)$: `WeightedLp`, `WeightedC0`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Papers.arxiv_2312_13934

/-! ### 1. Weighted $\ell^p(V, \mu)$ specialization and API -/

section WeightedLpAPI

/-- The weighted sequence space $\ell^p(V, \mu)$ of functions $f : V \to \mathbb{C}$ with
$\sum_{v \in V} |\mu(v) f(v)|^p < \infty$, defined as `SequenceSpace.WeightedLp` with weight
$v \mapsto \|\mu(v)\|$ for nowhere-zero $\mu : V \to \mathbb{C}$. -/
abbrev WeightedLp {V : Type*} (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) : Type _ :=
  SequenceSpace.WeightedLp p (fun v ↦ ‖μ v‖) (fun v ↦ norm_pos_iff.mpr (hμ v)) ℂ

private lemma memℓp_norm_mul_iff {V : Type*} {μ : V → ℂ} {p : ℝ≥0∞} {f : V → ℂ} :
    Memℓp (fun v ↦ ‖μ v‖ * ‖f v‖) p ↔ Memℓp (fun v ↦ μ v * f v) p := by
  have hnorm : ∀ v, ‖‖μ v‖ * ‖f v‖‖ = ‖μ v * f v‖ := fun v ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul]
  rcases p.trichotomy with rfl | rfl | hp
  · have hzero : ∀ v, ‖μ v‖ * ‖f v‖ ≠ 0 ↔ μ v * f v ≠ 0 := fun v ↦ by
      simp [mul_eq_zero, norm_eq_zero]
    simp only [memℓp_zero_iff, hzero]
  · simp only [memℓp_infty_iff, hnorm]
  · simp only [memℓp_gen_iff hp, hnorm]

/-- Construct an element of `WeightedLp μ hμ p` from `f : V → ℂ` and `Memℓp (fun v ↦ μ v * f v) p`.
-/
noncomputable def mkWeightedLp {V : Type*} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {p : ℝ≥0∞}
    (f : V → ℂ) (hf : Memℓp (fun v ↦ μ v * f v) p) : WeightedLp μ hμ p :=
  SequenceSpace.WeightedLp.ofMemℓp f (memℓp_norm_mul_iff.mpr hf)

@[simp, grind =] lemma mkWeightedLp_apply {V : Type*} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {p : ℝ≥0∞} (f : V → ℂ) (hf : Memℓp (fun v ↦ μ v * f v) p) (v : V) :
    mkWeightedLp (hμ := hμ) f hf v = f v := by
  rfl

section NormedWeightedLp
variable {V : Type*} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0} {p : ℝ≥0∞}

/-- Coordinate weight bound: `‖μ v * f v‖ ≤ ‖f‖` for `f ∈ WeightedLp μ hμ p` (`1 ≤ p`). -/
theorem weightedLp_norm_mul_apply_le_norm [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) (v : V) :
    ‖μ v * f v‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  simpa only [norm_mul] using SequenceSpace.WeightedLp.norm_mul_apply_le_norm hp0 f v

/-- Pointwise coordinate bound: `‖f v‖ ≤ ‖f‖ / ‖μ v‖` for `f ∈ WeightedLp μ hμ p` (`1 ≤ p`). -/
theorem weightedLp_norm_apply_le_div_norm [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) (v : V) :
    ‖f v‖ ≤ ‖f‖ / ‖μ v‖ :=
  SequenceSpace.WeightedLp.norm_apply_le_div (zero_lt_one.trans_le Fact.out).ne' f v

/-- Membership in `Memℓp (fun v ↦ μ v * f v) p` for `f : WeightedLp μ hμ p`. -/
theorem weightedLp_memℓp_mul (f : WeightedLp μ hμ p) : Memℓp (fun v ↦ μ v * f v) p := by
  refine memℓp_norm_mul_iff.mp ?_
  rcases p.trichotomy with rfl | rfl | hp
  · have hzero : ∀ v, ‖μ v‖ * ‖f v‖ ≠ 0 ↔ f.toLp v ≠ 0 := fun v ↦ by
      simp [SequenceSpace.ScaledNorm.ext_iff, mul_eq_zero, norm_eq_zero, hμ v]
      rfl
    simpa only [memℓp_zero_iff, hzero] using lp.memℓp f.toLp
  · have hm := lp.memℓp f.toLp
    rw [memℓp_infty_iff] at hm ⊢
    convert hm using 3 with v
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rfl
  · have hm := lp.memℓp f.toLp
    rw [memℓp_gen_iff hp] at hm ⊢
    convert hm using 2 with v
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rfl

/-- Multiplication-by-weight embedding of `WeightedLp μ hμ p` into unweighted `lp (fun _ ↦ ℂ) p`. -/
noncomputable def toUnweightedLp (f : WeightedLp μ hμ p) : lp (fun _ : V ↦ ℂ) p :=
  ⟨fun v ↦ μ v * f v, weightedLp_memℓp_mul f⟩

lemma toUnweightedLp_def (f : WeightedLp μ hμ p) :
    toUnweightedLp f = ⟨fun v ↦ μ v * f v, weightedLp_memℓp_mul f⟩ := by
  rfl

@[simp, grind =] lemma toUnweightedLp_apply (f : WeightedLp μ hμ p) (v : V) :
    toUnweightedLp f v = μ v * f v := by
  rfl

private lemma norm_toUnweightedLp_aux [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) :
    ‖toUnweightedLp f‖ = ‖f‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (norm_nonneg f) fun v ↦ ?_
      simpa only [toUnweightedLp_apply] using weightedLp_norm_mul_apply_le_norm f v
    · refine SequenceSpace.WeightedLp.norm_le_of_forall_mul_le f (norm_nonneg _) fun v ↦ ?_
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (toUnweightedLp f) v
      simpa only [toUnweightedLp_apply, norm_mul] using hle
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
    have h1 : ‖toUnweightedLp f‖ ^ p.toReal = ∑' v, ‖μ v * f v‖ ^ p.toReal := by
      have hl := lp.norm_rpow_eq_tsum hp_pos (toUnweightedLp f)
      rw [hl]
      exact tsum_congr fun v ↦ by simp [toUnweightedLp_apply]
    have h2 : ‖f‖ ^ p.toReal = ∑' v, ‖μ v * f v‖ ^ p.toReal := by
      rw [← (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_pos f).tsum_eq]
      exact tsum_congr fun v ↦ by simp
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp_pos.ne').mp (h1.trans h2.symm)

/-- Isometric linear equivalence `WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun _ ↦ ℂ) p` given by
multiplication by `μ`. -/
noncomputable def toUnweightedLpEquiv [Fact (1 ≤ p)] :
    WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) p where
  toFun := toUnweightedLp
  invFun g := mkWeightedLp (fun v ↦ (μ v)⁻¹ * g v) <| by
    have h : (fun v ↦ μ v * ((μ v)⁻¹ * g v)) = g :=
      funext fun v ↦ mul_inv_cancel_left₀ (hμ v) (g v)
    rw [h]; exact lp.memℓp g
  left_inv f := SequenceSpace.WeightedLp.ext fun v ↦ inv_mul_cancel_left₀ (hμ v) (f v)
  right_inv g := lp.ext (funext fun v ↦ mul_inv_cancel_left₀ (hμ v) (g v))
  map_add' f g := by ext v; simp [toUnweightedLp_apply, mul_add]
  map_smul' c f := by ext v; simp [toUnweightedLp_apply, mul_left_comm]
  norm_map' f := norm_toUnweightedLp_aux f

lemma toUnweightedLpEquiv_eq (f : WeightedLp μ hμ p) [Fact (1 ≤ p)] :
    toUnweightedLpEquiv f = toUnweightedLp f := by
  rfl

@[simp, grind =] lemma toUnweightedLpEquiv_apply [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) (v : V) :
    toUnweightedLpEquiv f v = μ v * f v := by
  rfl

@[simp, grind =] lemma toUnweightedLpEquiv_symm_apply [Fact (1 ≤ p)] (g : lp (fun _ : V ↦ ℂ) p)
    (v : V) :
    (toUnweightedLpEquiv (μ := μ) (hμ := hμ) (p := p)).symm g v = (μ v)⁻¹ * g v := by
  rfl

@[simp] lemma norm_toUnweightedLp [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) :
    ‖toUnweightedLp f‖ = ‖f‖ := norm_toUnweightedLp_aux f

lemma norm_toUnweightedLpEquiv [Fact (1 ≤ p)] (f : WeightedLp μ hμ p) :
    ‖toUnweightedLpEquiv f‖ = ‖f‖ := norm_toUnweightedLp_aux f

/-- Separability of `WeightedLp μ hμ p` when `V` is countable and `1 ≤ p < ∞`. -/
theorem separableSpace_weightedLp [Countable V] [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) :=
  let e := toUnweightedLpEquiv (μ := μ) (hμ := hμ) (p := p)
  have : TopologicalSpace.SeparableSpace (lp (fun _ : V ↦ ℂ) p) := lp.separableSpace hp
  e.symm.surjective.denseRange.separableSpace e.symm.continuous

end NormedWeightedLp

section WeightedLpBasis
variable {V : Type*} (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞)

/-- The canonical vertex indicator vector `e_v` in `WeightedLp μ hμ p`. -/
noncomputable def weightedLpBasisVec [DecidableEq V] (v : V) : WeightedLp μ hμ p :=
  SequenceSpace.WeightedLp.single p v (1 : ℂ)

variable {μ hμ p}

lemma weightedLpBasisVec_apply [DecidableEq V] (v u : V) :
    weightedLpBasisVec μ hμ p v u = if u = v then 1 else 0 := by
  dsimp only [weightedLpBasisVec]
  rw [SequenceSpace.WeightedLp.single_apply, Pi.single_apply]

@[simp] lemma weightedLpBasisVec_self [DecidableEq V] (v : V) :
    weightedLpBasisVec μ hμ p v v = 1 :=
  SequenceSpace.WeightedLp.single_apply_self v (1 : ℂ)

@[simp] lemma weightedLpBasisVec_ne [DecidableEq V] {v u : V} (h : u ≠ v) :
    weightedLpBasisVec μ hμ p v u = 0 :=
  SequenceSpace.WeightedLp.single_apply_ne v (1 : ℂ) h

@[simp] lemma toUnweightedLpEquiv_weightedLpBasisVec [DecidableEq V] [Fact (1 ≤ p)] (v : V) :
    toUnweightedLpEquiv (weightedLpBasisVec μ hμ p v) =
      lp.single (E := fun _ : V ↦ ℂ) p v (μ v) := by
  refine lp.ext (funext fun u ↦ ?_)
  by_cases huv : u = v <;> simp [huv]

@[simp] lemma norm_weightedLpBasisVec [DecidableEq V] [Fact (1 ≤ p)] (v : V) :
    ‖weightedLpBasisVec μ hμ p v‖ = ‖μ v‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  dsimp only [weightedLpBasisVec]
  rw [SequenceSpace.WeightedLp.norm_single hp0, norm_one, mul_one]

/-- Unconditional coordinate expansion in `WeightedLp μ hμ p` for `1 ≤ p < ∞`. -/
theorem hasSum_weightedLpBasisVec [DecidableEq V] [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (f : WeightedLp μ hμ p) : HasSum (fun v ↦ f v • weightedLpBasisVec μ hμ p v) f := by
  let e := toUnweightedLpEquiv (μ := μ) (hμ := hμ) (p := p)
  have hsum : HasSum (fun v ↦ e (f v • weightedLpBasisVec μ hμ p v)) (e f) := by
    have hterm : (fun v ↦ e (f v • weightedLpBasisVec μ hμ p v)) =
        (fun v ↦ lp.single (E := fun _ : V ↦ ℂ) p v (e f v)) := by
      ext v : 1; refine lp.ext (funext fun u ↦ ?_)
      simp only [e, map_smul, toUnweightedLpEquiv_weightedLpBasisVec, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply, smul_eq_mul, toUnweightedLpEquiv_apply]
      by_cases huv : u = v <;> simp [huv, mul_comm]
    rw [hterm]; exact lp.hasSum_single hp (e f)
  have hmap := hsum.mapL e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hval : e.symm.toContinuousLinearEquiv.toContinuousLinearMap (e f) = f :=
    e.symm_apply_apply f
  rw [hval] at hmap
  exact hmap.congr_fun fun v ↦ (e.symm_apply_apply (f v • weightedLpBasisVec μ hμ p v)).symm

/-- The canonical basis vectors span a dense subspace of `WeightedLp μ hμ p` (`1 ≤ p < ∞`). -/
theorem dense_span_weightedLpBasisVec [DecidableEq V] [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense (Submodule.span ℂ (Set.range (weightedLpBasisVec μ hμ p)) : Set (WeightedLp μ hμ p)) :=
  fun f ↦ mem_closure_of_tendsto (hasSum_weightedLpBasisVec hp f) (Filter.Eventually.of_forall
    fun _ ↦ Submodule.sum_mem _ fun v _ ↦
      Submodule.smul_mem _ (f v) (Submodule.subset_span ⟨v, rfl⟩))

/-- Norm formula for a finite linear combination of basis vectors in `WeightedLp μ hμ p`. -/
theorem norm_sum_weightedLpBasisVec_rpow [DecidableEq V] [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (c : V → ℂ) (s : Finset V) :
    ‖∑ v ∈ s, c v • weightedLpBasisVec μ hμ p v‖ ^ p.toReal =
      ∑ v ∈ s, ‖μ v * c v‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum : toUnweightedLpEquiv (∑ v ∈ s, c v • weightedLpBasisVec μ hμ p v) =
      ∑ v ∈ s, lp.single (E := fun _ : V ↦ ℂ) p v (μ v * c v) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, toUnweightedLpEquiv_weightedLpBasisVec, ← lp.single_smul, smul_eq_mul, mul_comm]
  rw [← norm_toUnweightedLpEquiv, hsum]; exact lp.norm_sum_single hp_pos (fun v ↦ μ v * c v) s

/-- Series representation of `‖f‖ ^ p.toReal` for `f ∈ WeightedLp μ hμ p` (`0 < p.toReal`). -/
theorem norm_rpow_eq_tsum_weightedLp [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (f : WeightedLp μ hμ p) :
    ‖f‖ ^ p.toReal = ∑' v, ‖μ v * f v‖ ^ p.toReal := by
  rw [← norm_toUnweightedLp, lp.norm_rpow_eq_tsum hp (toUnweightedLp f)]
  exact tsum_congr fun v ↦ by simp [toUnweightedLp_apply]

/-- Evaluation at a vertex `v : V` as a continuous linear functional `WeightedLp μ hμ p →L[ℂ] ℂ`. -/
noncomputable def weightedLpEvalCLM (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : V) : WeightedLp μ hμ p →L[ℂ] ℂ :=
  SequenceSpace.WeightedLp.evalCLM ℂ v

@[simp, grind =] lemma weightedLpEvalCLM_apply [Fact (1 ≤ p)] (v : V) (f : WeightedLp μ hμ p) :
    weightedLpEvalCLM μ hμ p v f = f v := by
  rfl

/-- Norm bound from uniform bounds on finite partial weighted $p$-power sums. -/
theorem norm_le_of_forall_sum_le_weightedLp [Fact (1 ≤ p)] (hp : 0 < p.toReal) {C : ℝ}
    (hC : 0 ≤ C) {f : WeightedLp μ hμ p}
    (hf : ∀ s : Finset V, ∑ v ∈ s, ‖μ v * f v‖ ^ p.toReal ≤ C ^ p.toReal) : ‖f‖ ≤ C := by
  rw [← norm_toUnweightedLp]
  exact lp.norm_le_of_forall_sum_le hp hC fun s ↦ by
    simpa only [toUnweightedLp_apply] using hf s

/-- Domination criterion for membership in `WeightedLp μ hμ p`. -/
theorem mem_of_norm_bounded_weightedLp {f : V → ℂ} {g : V → ℝ} (hg : Memℓp g p)
    (hfg : ∀ v, ‖μ v * f v‖ ≤ g v) : Memℓp (fun v ↦ μ v * f v) p := hg.mono hfg

/-- Membership in `WeightedLp μ hμ p` from uniform bounds on finite partial $p$-power sums. -/
theorem mem_of_forall_sum_le_weightedLp {f : V → ℂ} {C : ℝ}
    (hf : ∀ s : Finset V, ∑ v ∈ s, ‖μ v * f v‖ ^ p.toReal ≤ C) :
    Memℓp (fun v ↦ μ v * f v) p :=
  memℓp_gen' hf

end WeightedLpBasis

end WeightedLpAPI

/-! ### 2. Weighted $c_0(V, \mu)$ space -/

/-- The weighted sequence space $c_0(V, \mu)$ of functions $f : V \to \mathbb{C}$ such that
$v \mapsto \mu(v) f(v)$ tends to $0$ along the cofinite filter, for nowhere-zero weights $\mu$. -/
structure WeightedC0 {V : Type*} (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) where
  /-- Underlying complex-valued function on vertices. -/
  toFun : V → ℂ
  /-- Vanishing at infinity of `v ↦ μ v * toFun v` along `cofinite`. -/
  tendsto_mul : Filter.Tendsto (fun v ↦ μ v * toFun v) Filter.cofinite (nhds 0)

namespace WeightedC0

section Algebra
variable {V : Type*} {μ : V → ℂ} {hμ : ∀ v, μ v ≠ 0}

/-- Coercion of `WeightedC0 μ hμ` to its underlying function `V → ℂ`. -/
instance instCoeFun : CoeFun (WeightedC0 μ hμ) (fun _ ↦ V → ℂ) where coe f := f.toFun

@[simp]
lemma coe_mk (f : V → ℂ) (hf : Filter.Tendsto (fun v ↦ μ v * f v) Filter.cofinite (nhds 0)) :
    ⇑(⟨f, hf⟩ : WeightedC0 μ hμ) = f := by
  rfl

/-- Extensionality for `WeightedC0 μ hμ`. -/
@[ext] theorem ext {f g : WeightedC0 μ hμ} (h : ∀ v, f v = g v) : f = g := by
  cases f; cases g; congr 1; exact funext h

/-- Zero element in `WeightedC0 μ hμ`. -/
instance instZero : Zero (WeightedC0 μ hμ) where
  zero := ⟨0, by
    have h : (fun v ↦ μ v * (0 : V → ℂ) v) = (fun _ : V ↦ (0 : ℂ)) := by ext v; simp
    rw [h]; exact tendsto_const_nhds⟩

/-- Pointwise addition in `WeightedC0 μ hμ`. -/
instance instAdd : Add (WeightedC0 μ hμ) where
  add f g := ⟨f.toFun + g.toFun, by
    have h : (fun v ↦ μ v * (f.toFun + g.toFun) v) =
        (fun v ↦ μ v * f.toFun v + μ v * g.toFun v) := by ext v; simp [mul_add]
    rw [h]; simpa only [add_zero] using f.tendsto_mul.add g.tendsto_mul⟩

/-- Pointwise negation in `WeightedC0 μ hμ`. -/
instance instNeg : Neg (WeightedC0 μ hμ) where
  neg f := ⟨-f.toFun, by
    have h : (fun v ↦ μ v * (-f.toFun) v) = (fun v ↦ -(μ v * f.toFun v)) := by ext v; simp
    rw [h]; simpa only [neg_zero] using f.tendsto_mul.neg⟩

/-- Pointwise subtraction in `WeightedC0 μ hμ`. -/
instance instSub : Sub (WeightedC0 μ hμ) where
  sub f g := ⟨f.toFun - g.toFun, by
    have h : (fun v ↦ μ v * (f.toFun - g.toFun) v) =
        (fun v ↦ μ v * f.toFun v - μ v * g.toFun v) := by ext v; simp [mul_sub]
    rw [h]; simpa only [sub_zero] using f.tendsto_mul.sub g.tendsto_mul⟩

private lemma tendsto_smul_aux {c : ℂ} {f : V → ℂ}
    (hf : Filter.Tendsto (fun v ↦ μ v * f v) Filter.cofinite (nhds 0)) :
    Filter.Tendsto (fun v ↦ μ v * (c * f v)) Filter.cofinite (nhds 0) := by
  have h : (fun v ↦ μ v * (c * f v)) = (fun v ↦ c * (μ v * f v)) := by ext v; ring
  rw [h]; simpa only [mul_zero] using hf.const_mul c

/-- Natural-number scalar multiplication in `WeightedC0 μ hμ`. -/
instance instSMulNat : SMul ℕ (WeightedC0 μ hμ) where
  smul n f := ⟨n • f.toFun, by
    have h : (fun v ↦ μ v * (n • f.toFun) v) = (fun v ↦ μ v * ((n : ℂ) * f.toFun v)) := by
      ext v; simp [nsmul_eq_mul]
    rw [h]; exact tendsto_smul_aux (c := n) f.tendsto_mul⟩

/-- Integer scalar multiplication in `WeightedC0 μ hμ`. -/
instance instSMulInt : SMul ℤ (WeightedC0 μ hμ) where
  smul z f := ⟨z • f.toFun, by
    have h : (fun v ↦ μ v * (z • f.toFun) v) = (fun v ↦ μ v * ((z : ℂ) * f.toFun v)) := by
      ext v; simp [zsmul_eq_mul]
    rw [h]; exact tendsto_smul_aux (c := z) f.tendsto_mul⟩

/-- Complex scalar multiplication in `WeightedC0 μ hμ`. -/
instance instSMulComplex : SMul ℂ (WeightedC0 μ hμ) where
  smul c f := ⟨c • f.toFun, by
    have h : (fun v ↦ μ v * (c • f.toFun) v) = (fun v ↦ μ v * (c * f.toFun v)) := by
      ext v; simp [smul_eq_mul]
    rw [h]; exact tendsto_smul_aux (c := c) f.tendsto_mul⟩

@[simp, grind =] lemma coe_zero : ⇑(0 : WeightedC0 μ hμ) = 0 := by rfl
@[simp, grind =] lemma coe_add (f g : WeightedC0 μ hμ) : ⇑(f + g) = ⇑f + ⇑g := by rfl
@[simp, grind =] lemma coe_neg (f : WeightedC0 μ hμ) : ⇑(-f) = -⇑f := by rfl
@[simp, grind =] lemma coe_sub (f g : WeightedC0 μ hμ) : ⇑(f - g) = ⇑f - ⇑g := by rfl
@[simp, grind =] lemma coe_nsmul (n : ℕ) (f : WeightedC0 μ hμ) : ⇑(n • f) = n • ⇑f := by rfl
@[simp, grind =] lemma coe_zsmul (z : ℤ) (f : WeightedC0 μ hμ) : ⇑(z • f) = z • ⇑f := by rfl
@[simp, grind =] lemma coe_smul (c : ℂ) (f : WeightedC0 μ hμ) : ⇑(c • f) = c • ⇑f := by rfl

/-- Additive commutative group structure on `WeightedC0 μ hμ`. -/
instance instAddCommGroup : AddCommGroup (WeightedC0 μ hμ) :=
  fast_instance% Function.Injective.addCommGroup
    (fun f : WeightedC0 μ hμ ↦ (f : V → ℂ)) (fun _ _ h ↦ ext (congrFun h))
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Complex vector space structure on `WeightedC0 μ hμ`. -/
instance instModuleComplex : Module ℂ (WeightedC0 μ hμ) :=
  fast_instance% Function.Injective.module ℂ
    ({ toFun := fun f : WeightedC0 μ hμ ↦ (f : V → ℂ), map_zero' := coe_zero,
       map_add' := coe_add } : WeightedC0 μ hμ →+ (V → ℂ))
    (fun _ _ h ↦ ext (congrFun h)) coe_smul

@[simp] lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → WeightedC0 μ hμ) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum ({ toFun := fun g : WeightedC0 μ hμ ↦ (g : V → ℂ), map_zero' := coe_zero,
             map_add' := coe_add } : WeightedC0 μ hμ →+ (V → ℂ)) f s

/-- Multiplication-by-weight embedding of `WeightedC0 μ hμ` into `C0DirectSum ℂ (fun _ ↦ ℂ)`. -/
noncomputable def toC0DirectSum (f : WeightedC0 μ hμ) : C0DirectSum ℂ (fun _ : V ↦ ℂ) :=
  C0DirectSum.mk (fun v ↦ μ v * f v) (by simpa only [norm_zero] using f.tendsto_mul.norm)

lemma toC0DirectSum_def (f : WeightedC0 μ hμ) :
    toC0DirectSum f =
      C0DirectSum.mk (fun v ↦ μ v * f v) (by simpa only [norm_zero] using f.tendsto_mul.norm) := by
  rfl

@[simp, grind =] lemma toC0DirectSum_apply (f : WeightedC0 μ hμ) (v : V) :
    toC0DirectSum f v = μ v * f v := by
  rfl

/-- `WeightedC0.toC0DirectSum` is injective because `μ` is nowhere zero. -/
theorem toC0DirectSum_injective :
    Function.Injective (toC0DirectSum (μ := μ) (hμ := hμ)) := fun _ _ hfg ↦
  ext fun v ↦ mul_left_cancel₀ (hμ v) <| by
    simpa only [toC0DirectSum_apply] using
      congrArg (fun x : C0DirectSum ℂ (fun _ : V ↦ ℂ) ↦ x v) hfg

/-- `WeightedC0.toC0DirectSum` bundled as an `AddMonoidHom`. -/
noncomputable def toC0DirectSumAddMonoidHom :
    WeightedC0 μ hμ →+ C0DirectSum ℂ (fun _ : V ↦ ℂ) where
  toFun := toC0DirectSum
  map_zero' := by ext v; simp
  map_add' f g := by ext v; simp [mul_add]

@[simp] lemma toC0DirectSumAddMonoidHom_apply (f : WeightedC0 μ hμ) :
    toC0DirectSumAddMonoidHom f = toC0DirectSum f := by
  rfl

private lemma toC0DirectSum_smul (c : ℂ) (f : WeightedC0 μ hμ) :
    toC0DirectSum (c • f) = c • toC0DirectSum f := by
  ext v; simp [mul_left_comm]

/-- Norm on `WeightedC0 μ hμ` induced by `toC0DirectSum`. -/
noncomputable instance instNorm : Norm (WeightedC0 μ hμ) where norm f := ‖toC0DirectSum f‖
@[simp] lemma norm_toC0DirectSum (f : WeightedC0 μ hμ) : ‖toC0DirectSum f‖ = ‖f‖ := by rfl

/-- Normed additive commutative group structure on `WeightedC0 μ hμ` induced by
`toC0DirectSum`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedC0 μ hμ) :=
  fast_instance%
    { MetricSpace.induced (toC0DirectSum (μ := μ) (hμ := hμ)) toC0DirectSum_injective
        inferInstance with
      toAddCommGroup := instAddCommGroup, norm := norm
      dist_eq := fun f g ↦ by
        change dist (toC0DirectSum f) (toC0DirectSum g) = ‖toC0DirectSum (-f + g)‖
        rw [← toC0DirectSumAddMonoidHom_apply, ← toC0DirectSumAddMonoidHom_apply,
          ← toC0DirectSumAddMonoidHom_apply, map_add, map_neg, dist_eq_norm_neg_add] }

/-- Complex normed space structure on `WeightedC0 μ hμ`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (WeightedC0 μ hμ) where
  norm_smul_le c f := by
    change ‖toC0DirectSum (c • f)‖ ≤ ‖c‖ * ‖toC0DirectSum f‖
    rw [toC0DirectSum_smul]; exact norm_smul_le c (toC0DirectSum f)

/-- Isometric linear equivalence `WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun _ ↦ ℂ)` given by
multiplication by `μ`. -/
noncomputable def toC0DirectSumEquiv :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun _ : V ↦ ℂ) where
  toFun := toC0DirectSum
  invFun g := ⟨fun v ↦ (μ v)⁻¹ * g v, by
    have h : (fun v ↦ μ v * ((μ v)⁻¹ * g v)) = g :=
      funext fun v ↦ mul_inv_cancel_left₀ (hμ v) (g v)
    rw [h]; exact tendsto_zero_iff_norm_tendsto_zero.mpr g.tendsto_norm_cofinite⟩
  left_inv f := by
    ext v; change (μ v)⁻¹ * toC0DirectSum f v = f v; rw [toC0DirectSum_apply]
    exact inv_mul_cancel_left₀ (hμ v) (f v)
  right_inv g := by
    ext v; rw [toC0DirectSum_apply]; exact mul_inv_cancel_left₀ (hμ v) (g v)
  map_add' f g := by ext v; simp [mul_add]
  map_smul' c f := by ext v; simp [mul_left_comm]
  norm_map' _ := rfl

lemma toC0DirectSumEquiv_eq (f : WeightedC0 μ hμ) :
    toC0DirectSumEquiv f = toC0DirectSum f := by
  rfl

@[simp, grind =] lemma toC0DirectSumEquiv_apply (f : WeightedC0 μ hμ) (v : V) :
    toC0DirectSumEquiv f v = μ v * f v := by
  rfl

@[simp, grind =] lemma toC0DirectSumEquiv_symm_apply
    (g : C0DirectSum ℂ (fun _ : V ↦ ℂ)) (v : V) :
    (toC0DirectSumEquiv (μ := μ) (hμ := hμ)).symm g v = (μ v)⁻¹ * g v := by
  rfl

lemma norm_toC0DirectSumEquiv (f : WeightedC0 μ hμ) : ‖toC0DirectSumEquiv f‖ = ‖f‖ := by
  rw [toC0DirectSumEquiv_eq, norm_toC0DirectSum]

/-- Canonical isometric linear equivalence `WeightedC0 μ hμ ≃ₗᵢ[ℂ] C₀(V, ℂ)` when `V` carries
the discrete topology. -/
noncomputable def toC0Equiv [TopologicalSpace V] [DiscreteTopology V] :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ] C₀(V, ℂ) :=
  toC0DirectSumEquiv.trans (C0DirectSum.equivZeroAtInfty V ℂ)

@[simp, grind =] lemma toC0Equiv_apply [TopologicalSpace V] [DiscreteTopology V]
    (f : WeightedC0 μ hμ) (v : V) : toC0Equiv f v = μ v * f v := by
  simp [toC0Equiv]

@[simp, grind =] lemma toC0Equiv_symm_apply [TopologicalSpace V] [DiscreteTopology V]
    (g : C₀(V, ℂ)) (v : V) : (toC0Equiv (μ := μ) (hμ := hμ)).symm g v = (μ v)⁻¹ * g v := by
  simp [toC0Equiv]

/-- Completeness of `WeightedC0 μ hμ`. -/
instance instCompleteSpace : CompleteSpace (WeightedC0 μ hμ) :=
  (toC0DirectSumEquiv (μ := μ) (hμ := hμ)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

private lemma separableSpace_c0DirectSum [Countable V] :
    TopologicalSpace.SeparableSpace (C0DirectSum ℂ (fun _ : V ↦ ℂ)) := by
  classical
  let _ : TopologicalSpace V := ⊥
  have _ : DiscreteTopology V := ⟨rfl⟩
  let e := C0DirectSum.equivZeroAtInfty (𝕜 := ℂ) V ℂ
  set S : Set C₀(V, ℂ) := ⋃ v, Set.range (ZeroAtInftyContinuousMap.single v)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun v ↦
    TopologicalSpace.isSeparable_range <| (ZeroAtInftyContinuousMap.singleCLM ℂ v).continuous.congr
      fun b ↦ ZeroAtInftyContinuousMap.singleCLM_apply (R := ℂ) v b
  have hC0 : TopologicalSpace.SeparableSpace C₀(V, ℂ) := by
    rw [← TopologicalSpace.isSeparable_univ_iff]
    refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
      mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
        (Filter.Eventually.of_forall fun _ ↦
          Submodule.sum_mem _ fun v _ ↦ Submodule.subset_span (Set.mem_iUnion.2 ⟨v, f v, rfl⟩))
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Separability of `WeightedC0 μ hμ` when `V` is countable. -/
theorem separableSpace_weightedC0 [Countable V] :
    TopologicalSpace.SeparableSpace (WeightedC0 μ hμ) :=
  let e := toC0DirectSumEquiv (μ := μ) (hμ := hμ)
  have : TopologicalSpace.SeparableSpace (C0DirectSum ℂ (fun _ : V ↦ ℂ)) :=
    separableSpace_c0DirectSum
  e.symm.surjective.denseRange.separableSpace e.symm.continuous

/-- Separability instance for `WeightedC0 μ hμ` when `V` is countable. -/
instance instSeparableSpace [Countable V] : TopologicalSpace.SeparableSpace (WeightedC0 μ hμ) :=
  separableSpace_weightedC0

end Algebra

section BasisAndEstimates
variable {V : Type*} (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)

/-- The canonical vertex indicator vector `e_v` in `WeightedC0 μ hμ`. -/
def basisVec [DecidableEq V] (v : V) : WeightedC0 μ hμ where
  toFun u := if u = v then 1 else 0
  tendsto_mul := tendsto_const_nhds.congr' <|
    (Filter.eventually_cofinite_ne v).mono fun u hu ↦ by simp [hu]

variable {μ hμ}

lemma basisVec_apply [DecidableEq V] (v u : V) :
    basisVec μ hμ v u = if u = v then 1 else 0 := by
  rfl
@[simp] lemma basisVec_self [DecidableEq V] (v : V) : basisVec μ hμ v v = 1 := by
  simp [basisVec_apply]
@[simp] lemma basisVec_ne [DecidableEq V] {v u : V} (h : u ≠ v) : basisVec μ hμ v u = 0 := by
  simp [basisVec_apply, h]

@[simp] lemma toC0DirectSumEquiv_basisVec [DecidableEq V] (v : V) :
    toC0DirectSumEquiv (basisVec μ hμ v) = C0DirectSum.single (𝕜 := ℂ) v (μ v) := by
  ext u
  rw [toC0DirectSumEquiv_apply, C0DirectSum.single_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

@[simp] lemma norm_basisVec [DecidableEq V] (v : V) : ‖basisVec μ hμ v‖ = ‖μ v‖ := by
  rw [← norm_toC0DirectSumEquiv, toC0DirectSumEquiv_basisVec, C0DirectSum.norm_single]

/-- Coordinate weight bound: `‖μ v * f v‖ ≤ ‖f‖` for `f ∈ WeightedC0 μ hμ`. -/
theorem norm_mul_apply_le_norm (f : WeightedC0 μ hμ) (v : V) : ‖μ v * f v‖ ≤ ‖f‖ := by
  simpa only [toC0DirectSum_apply, norm_toC0DirectSum] using
    C0DirectSum.norm_apply_le_norm (toC0DirectSum f) v

/-- Pointwise coordinate bound: `‖f v‖ ≤ ‖f‖ / ‖μ v‖` for `f ∈ WeightedC0 μ hμ`. -/
theorem norm_apply_le_div_norm (f : WeightedC0 μ hμ) (v : V) : ‖f v‖ ≤ ‖f‖ / ‖μ v‖ := by
  rw [le_div_iff₀' (norm_pos_iff.mpr (hμ v)), ← norm_mul]; exact norm_mul_apply_le_norm f v

/-- Unconditional coordinate expansion in `WeightedC0 μ hμ`. -/
theorem hasSum_basisVec [DecidableEq V] (f : WeightedC0 μ hμ) :
    HasSum (fun v ↦ f v • basisVec μ hμ v) f := by
  let e := toC0DirectSumEquiv (μ := μ) (hμ := hμ)
  have hsum : HasSum (fun v ↦ e (f v • basisVec μ hμ v)) (e f) := by
    have hterm : (fun v ↦ e (f v • basisVec μ hμ v)) =
        (fun v ↦ C0DirectSum.single (𝕜 := ℂ) v (e f v)) := by
      ext v u
      simp only [e, map_smul, toC0DirectSumEquiv_basisVec, C0DirectSum.smul_apply,
        C0DirectSum.single_apply, smul_eq_mul, toC0DirectSumEquiv_apply]
      by_cases huv : u = v
      · subst huv; simp [mul_comm]
      · simp [huv]
    rw [hterm]; exact C0DirectSum.hasSum_single (e f)
  have hmap := hsum.mapL e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hval : e.symm.toContinuousLinearEquiv.toContinuousLinearMap (e f) = f :=
    e.symm_apply_apply f
  rw [hval] at hmap
  exact hmap.congr_fun fun v ↦ (e.symm_apply_apply (f v • basisVec μ hμ v)).symm

/-- The canonical basis vectors span a dense subspace of `WeightedC0 μ hμ`. -/
theorem dense_span_basisVec [DecidableEq V] :
    Dense (Submodule.span ℂ (Set.range (basisVec μ hμ)) : Set (WeightedC0 μ hμ)) := fun f ↦
  mem_closure_of_tendsto (hasSum_basisVec f) (Filter.Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ (f v) (Submodule.subset_span ⟨v, rfl⟩))

/-- Supremum formula for the norm on `WeightedC0 μ hμ`. -/
theorem norm_eq_iSup (f : WeightedC0 μ hμ) : ‖f‖ = ⨆ v, ‖μ v * f v‖ := by
  simpa only [norm_toC0DirectSum, toC0DirectSum_apply] using C0DirectSum.norm_def (toC0DirectSum f)

/-- Norm bound on `WeightedC0 μ hμ` from pointwise weighted norm bounds. -/
theorem norm_le_of_forall_le {f : WeightedC0 μ hμ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ v, ‖μ v * f v‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← norm_toC0DirectSum, C0DirectSum.norm_le_iff hC]
  intro v; simpa only [toC0DirectSum_apply] using hf v

/-- Evaluation at a vertex `v : V` as a continuous linear functional `WeightedC0 μ hμ →L[ℂ] ℂ`. -/
noncomputable def evalCLM (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (v : V) : WeightedC0 μ hμ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ‖μ v‖⁻¹ fun f ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, inv_mul_eq_div] using norm_apply_le_div_norm f v

@[simp, grind =] lemma evalCLM_apply (v : V) (f : WeightedC0 μ hμ) :
    evalCLM μ hμ v f = f v := by
  rfl

end BasisAndEstimates
end WeightedC0

/-! ### 3. Directed graph neighborhoods and backward shift -/

section DigraphShiftSection
variable {V : Type*}

/-- The set `Chi(v) = {u | G.Adj v u}` of children of a vertex `v` in `G`. -/
def chi (G : Digraph V) (v : V) : Set V := {u | G.Adj v u}
lemma chi_def (G : Digraph V) (v : V) : chi G v = {u | G.Adj v u} := by rfl
@[simp, grind =] lemma mem_chi_iff {G : Digraph V} {v u : V} : u ∈ chi G v ↔ G.Adj v u := by rfl

/-- The set `Par(v) = {u | G.Adj u v}` of parents of a vertex `v` in `G`. -/
def par (G : Digraph V) (v : V) : Set V := {u | G.Adj u v}
lemma par_def (G : Digraph V) (v : V) : par G v = {u | G.Adj u v} := by rfl
@[simp, grind =] lemma mem_par_iff {G : Digraph V} {v u : V} : u ∈ par G v ↔ G.Adj u v := by rfl

/-- The set of children of vertices in `S`, `⋃ v ∈ S, chi G v`. -/
def chiSet (G : Digraph V) (S : Set V) : Set V := ⋃ v ∈ S, chi G v
lemma chiSet_def (G : Digraph V) (S : Set V) : chiSet G S = ⋃ v ∈ S, chi G v := by rfl
@[simp, grind =] lemma mem_chiSet_iff {G : Digraph V} {S : Set V} {u : V} :
    u ∈ chiSet G S ↔ ∃ v ∈ S, G.Adj v u := by simp [chiSet]

/-- The set of parents of vertices in `S`, `⋃ v ∈ S, par G v`. -/
def parSet (G : Digraph V) (S : Set V) : Set V := ⋃ v ∈ S, par G v
lemma parSet_def (G : Digraph V) (S : Set V) : parSet G S = ⋃ v ∈ S, par G v := by rfl
@[simp, grind =] lemma mem_parSet_iff {G : Digraph V} {S : Set V} {u : V} :
    u ∈ parSet G S ↔ ∃ v ∈ S, G.Adj u v := by simp [parSet]

/-- The $n$-th generation of children `Chi^n(v)` of a vertex `v` in `G`. -/
def chiPow (G : Digraph V) : ℕ → V → Set V
  | 0, v => {v}
  | n + 1, v => chiSet G (chiPow G n v)
@[simp] lemma chiPow_zero (G : Digraph V) (v : V) : chiPow G 0 v = {v} := by rfl
@[simp] lemma chiPow_succ (G : Digraph V) (n : ℕ) (v : V) :
    chiPow G (n + 1) v = chiSet G (chiPow G n v) := by rfl
lemma mem_chiPow_succ_iff {G : Digraph V} {n : ℕ} {v u : V} :
    u ∈ chiPow G (n + 1) v ↔ ∃ w ∈ chiPow G n v, G.Adj w u := by simp [chiPow_succ]

/-- The $n$-th generation of parents `Par^n(v)` of a vertex `v` in `G`. -/
def parPow (G : Digraph V) : ℕ → V → Set V
  | 0, v => {v}
  | n + 1, v => parSet G (parPow G n v)
@[simp] lemma parPow_zero (G : Digraph V) (v : V) : parPow G 0 v = {v} := by rfl
@[simp] lemma parPow_succ (G : Digraph V) (n : ℕ) (v : V) :
    parPow G (n + 1) v = parSet G (parPow G n v) := by rfl
lemma mem_parPow_succ_iff {G : Digraph V} {n : ℕ} {v u : V} :
    u ∈ parPow G (n + 1) v ↔ ∃ w ∈ parPow G n v, G.Adj u w := by simp [parPow_succ]

/-- Pointwise unweighted backward shift `(B f)(v) = ∑ u ∈ Chi(v), f(u)` on a directed graph `G`
with finite out-neighborhoods `hfin`. -/
noncomputable def backwardShiftFun (G : Digraph V) (hfin : ∀ v, (chi G v).Finite)
    (f : V → ℂ) (v : V) : ℂ := ∑ u ∈ (hfin v).toFinset, f u
lemma backwardShiftFun_def (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (f : V → ℂ) (v : V) :
    backwardShiftFun G hfin f v = ∑ u ∈ (hfin v).toFinset, f u := by rfl
@[simp] lemma backwardShiftFun_zero (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (v : V) :
    backwardShiftFun G hfin 0 v = 0 := by simp [backwardShiftFun]
@[simp] lemma backwardShiftFun_add (G : Digraph V) (hfin : ∀ v, (chi G v).Finite)
    (f g : V → ℂ) (v : V) :
    backwardShiftFun G hfin (f + g) v =
      backwardShiftFun G hfin f v + backwardShiftFun G hfin g v := by
  simp [backwardShiftFun, Finset.sum_add_distrib]
@[simp] lemma backwardShiftFun_smul (G : Digraph V) (hfin : ∀ v, (chi G v).Finite)
    (c : ℂ) (f : V → ℂ) (v : V) :
    backwardShiftFun G hfin (c • f) v = c * backwardShiftFun G hfin f v := by
  simp [backwardShiftFun, Finset.mul_sum]

/-- Expressing `backwardShiftFun` at `v` using an explicit `Finset` enumerating `chi G v`. -/
theorem backwardShiftFun_eq_sum_finset (G : Digraph V) (hfin : ∀ v, (chi G v).Finite)
    (f : V → ℂ) {v : V} {s : Finset V} (hs : ∀ u, u ∈ s ↔ G.Adj v u) :
    backwardShiftFun G hfin f v = ∑ u ∈ s, f u := by
  have heq : (hfin v).toFinset = s := by ext u; simp [Set.Finite.mem_toFinset, hs u]
  rw [backwardShiftFun, heq]

/-- `backwardShiftFun` depends only on `G`, not on the finiteness proof `hfin`. -/
theorem backwardShiftFun_congr_finite (G : Digraph V)
    (hfin₁ hfin₂ : ∀ v, (chi G v).Finite) (f : V → ℂ) (v : V) :
    backwardShiftFun G hfin₁ f v = backwardShiftFun G hfin₂ f v :=
  backwardShiftFun_eq_sum_finset G hfin₁ f (fun _ ↦ (hfin₂ v).mem_toFinset)

/-- Action of `backwardShiftFun` on a vertex indicator function: `(B e_u)(v) = 1` if `v → u` and
`0` otherwise. -/
theorem backwardShiftFun_basisVec [DecidableEq V] (G : Digraph V)
    (hfin : ∀ v, (chi G v).Finite) (u v : V) :
    backwardShiftFun G hfin (fun w ↦ if w = u then (1 : ℂ) else 0) v =
      by classical exact if G.Adj v u then 1 else 0 := by
  classical rw [backwardShiftFun, Finset.sum_ite_eq']; simp [Set.Finite.mem_toFinset]

/-- Constructs the backward shift as a continuous linear operator on `WeightedLp μ hμ p`. -/
noncomputable def mkBackwardShiftCLMLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (hmem : ∀ f : WeightedLp μ hμ p, Memℓp (fun v ↦ μ v * backwardShiftFun G hfin f v) p)
    (C : ℝ) (hbound : ∀ f : WeightedLp μ hμ p,
      ‖mkWeightedLp (hμ := hμ) (backwardShiftFun G hfin f) (hmem f)‖ ≤ C * ‖f‖) :
    WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (hμ := hμ) (backwardShiftFun G hfin f) (hmem f)
      map_add' := fun f g ↦ SequenceSpace.WeightedLp.ext fun v ↦ by
        simp only [mkWeightedLp_apply, SequenceSpace.WeightedLp.coe_add, Pi.add_apply]
        exact backwardShiftFun_add G hfin f g v
      map_smul' := fun c f ↦ SequenceSpace.WeightedLp.ext fun v ↦ by
        simp only [mkWeightedLp_apply, RingHom.id_apply, SequenceSpace.WeightedLp.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        exact backwardShiftFun_smul G hfin c f v }
    C hbound

@[simp, grind =] lemma mkBackwardShiftCLMLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (hmem : ∀ f : WeightedLp μ hμ p, Memℓp (fun v ↦ μ v * backwardShiftFun G hfin f v) p)
    (C : ℝ) (hbound : ∀ f : WeightedLp μ hμ p,
      ‖mkWeightedLp (hμ := hμ) (backwardShiftFun G hfin f) (hmem f)‖ ≤ C * ‖f‖)
    (f : WeightedLp μ hμ p) (v : V) :
    mkBackwardShiftCLMLp G hfin μ hμ hmem C hbound f v = backwardShiftFun G hfin f v := by
  rfl

/-- Constructs the backward shift as a continuous linear operator on `WeightedLp μ hμ p`
(`1 ≤ p < ∞`) directly from uniform bounds on finite partial sums. -/
noncomputable def mkBackwardShiftCLMLpOfSum {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (C : ℝ) (hC : 0 ≤ C) (hsum : ∀ (f : WeightedLp μ hμ p) (s : Finset V),
      ∑ v ∈ s, ‖μ v * backwardShiftFun G hfin f v‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal) :
    WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p :=
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  mkBackwardShiftCLMLp G hfin μ hμ (fun f ↦ mem_of_forall_sum_le_weightedLp (hsum f))
    C (fun f ↦ norm_le_of_forall_sum_le_weightedLp hp_pos (mul_nonneg hC (norm_nonneg f)) (hsum f))

@[simp, grind =] lemma mkBackwardShiftCLMLpOfSum_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (C : ℝ) (hC : 0 ≤ C) (hsum : ∀ (f : WeightedLp μ hμ p) (s : Finset V),
      ∑ v ∈ s, ‖μ v * backwardShiftFun G hfin f v‖ ^ p.toReal ≤ (C * ‖f‖) ^ p.toReal)
    (f : WeightedLp μ hμ p) (v : V) :
    mkBackwardShiftCLMLpOfSum hp G hfin μ hμ C hC hsum f v = backwardShiftFun G hfin f v := by
  rfl

/-- Constructs the backward shift as a continuous linear operator on `WeightedC0 μ hμ` from
cofinite vanishing and a uniform pointwise weighted bound. -/
noncomputable def mkBackwardShiftCLMC0
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (htend : ∀ f : WeightedC0 μ hμ,
      Filter.Tendsto (fun v ↦ μ v * backwardShiftFun G hfin f v) Filter.cofinite (nhds 0))
    (C : ℝ) (hbound : ∀ (f : WeightedC0 μ hμ) (v : V),
      ‖μ v * backwardShiftFun G hfin f v‖ ≤ C * ‖f‖) :
    WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨backwardShiftFun G hfin f, htend f⟩
      map_add' := fun f g ↦ WeightedC0.ext fun v ↦ by
        simp only [WeightedC0.coe_add, Pi.add_apply]
        exact backwardShiftFun_add G hfin f g v
      map_smul' := fun c f ↦ WeightedC0.ext fun v ↦ by
        simp only [RingHom.id_apply, WeightedC0.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact backwardShiftFun_smul G hfin c f v }
    (max C 0) fun f ↦
      WeightedC0.norm_le_of_forall_le (mul_nonneg (le_max_right C 0) (norm_nonneg f))
        fun v ↦ (hbound f v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg f))

@[simp, grind =] lemma mkBackwardShiftCLMC0_apply
    (G : Digraph V) (hfin : ∀ v, (chi G v).Finite) (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (htend : ∀ f : WeightedC0 μ hμ,
      Filter.Tendsto (fun v ↦ μ v * backwardShiftFun G hfin f v) Filter.cofinite (nhds 0))
    (C : ℝ) (hbound : ∀ (f : WeightedC0 μ hμ) (v : V),
      ‖μ v * backwardShiftFun G hfin f v‖ ≤ C * ‖f‖)
    (f : WeightedC0 μ hμ) (v : V) :
    mkBackwardShiftCLMC0 G hfin μ hμ htend C hbound f v = backwardShiftFun G hfin f v := by
  rfl

end DigraphShiftSection

end Papers.arxiv_2312_13934
