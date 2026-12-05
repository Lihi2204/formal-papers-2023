module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Liu, David Walmsley, James Xue,
   "Ultra hypercyclicity and its connections to mixing properties", arXiv:2312.02899,
   https://arxiv.org/abs/2312.02899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.UnilateralShift.UltraHypercyclicity
public import Papers.arxiv_2312_02899.Definitions
public import Papers.arxiv_2312_02899.WeightConstructions

/-!
# Ultra Hypercyclicity, Hypermixing, and Weighted Backward Shifts

Formalization of the Section 2 unilateral weighted backward shift results and Section 1(viii)
separation of Martin Liu, David Walmsley, and James Xue, *Ultra hypercyclicity and its connections
to mixing properties* (`arXiv:2312.02899`, 2025-11-19):

1. Setup, continuity/surjectivity characterizations, forward-shift iterate formula, consecutive
   weight-product identity, and the topological mixing necessary condition on `C₀(ℕ, 𝕜)` and
   `ℓ^p(ℕ, 𝕜)`.
2. Three-way characterizations of hypermixing weighted backward shifts and of ultra hypercyclic
   weighted backward shifts (both along a prescribed strictly increasing positive sequence and
   existentially), together with the basis-vector convergence equivalence.
3. Concrete separation of ultra hypercyclicity from topological mixing (and hence from hypermixing
   and supermixing) via the block-constructed weight sequence `blockWeight` on `C₀(ℕ, 𝕜)` and
   `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), the operator-level complex Fréchet separation witness, and the
   exact infimum erratum witness
   `⨅ q, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1)) = 2⁻¹`.

## Main declarations

* `Papers.arxiv_2312_02899.shift_forward_formula_c0`,
  `Papers.arxiv_2312_02899.shift_forward_formula_lp`,
  `Papers.arxiv_2312_02899.weight_product_formula`,
  `Papers.arxiv_2312_02899.weightedBackwardShift_continuous_iff_c0`,
  `Papers.arxiv_2312_02899.weightedBackwardShift_continuous_iff_lp`,
  `Papers.arxiv_2312_02899.weightedBackwardShift_surjective_iff_c0`,
  `Papers.arxiv_2312_02899.weightedBackwardShift_surjective_iff_lp`,
  `Papers.arxiv_2312_02899.topologicallyMixing_necessary_c0`,
  `Papers.arxiv_2312_02899.topologicallyMixing_necessary_lp`: weighted shift setup,
  continuity/surjectivity characterizations, iterate and weight-product identities, and mixing
  necessary condition.
* `Papers.arxiv_2312_02899.hypermixing_tfae_c0`,
  `Papers.arxiv_2312_02899.hypermixing_tfae_lp`: three-way hypermixing equivalences.
* `Papers.arxiv_2312_02899.weightProduct_tendsto_iff_forall`,
  `Papers.arxiv_2312_02899.basisVector_tendsto_iff_forall_c0`,
  `Papers.arxiv_2312_02899.basisVector_tendsto_iff_forall_lp`: basis-vector and
  weight-product convergence equivalences.
* `Papers.arxiv_2312_02899.ultraHypercyclicFor_tfae_c0`,
  `Papers.arxiv_2312_02899.ultraHypercyclicFor_tfae_lp`,
  `Papers.arxiv_2312_02899.ultraHypercyclic_iff_c0`,
  `Papers.arxiv_2312_02899.ultraHypercyclic_iff_lp`: ultra hypercyclicity
  characterizations.
* `Papers.arxiv_2312_02899.blockWeight_ultraHypercyclic_not_mixing`,
  `Papers.arxiv_2312_02899.ultraHypercyclic_not_mixing_example`,
  `Papers.arxiv_2312_02899.exists_ultraHypercyclic_not_mixing_complex`,
  `Papers.arxiv_2312_02899.blockWeight_iInf_eq_half_erratum`: separation of ultra
  hypercyclicity from topological mixing and the exact infimum erratum witness.

## Source correspondence

* `main.tex` (`arXiv:2312.02899`, 2025-11-19):
  - Section 2 weighted backward shift setup and Equations (2)–(3) (`\label{forward shift}`,
    `\label{product formula}`, `main.tex:226-241`): `shift_forward_formula_c0`,
    `shift_forward_formula_lp`, `weight_product_formula`, `weightedBackwardShift_continuous_iff_c0`,
    `weightedBackwardShift_continuous_iff_lp`, `weightedBackwardShift_surjective_iff_c0`,
    `weightedBackwardShift_surjective_iff_lp`, `topologicallyMixing_necessary_c0`,
    `topologicallyMixing_necessary_lp`.
  - Theorem 2.4 (`\label{hypermixing theorem}`, `main.tex:246-253`):
    `hypermixing_tfae_c0`, `hypermixing_tfae_lp`.
  - Lemma 2.5 (`\label{basis vector lemma}`, `main.tex:256-258`):
    `weightProduct_tendsto_iff_forall`, `basisVector_tendsto_iff_forall_c0`,
    `basisVector_tendsto_iff_forall_lp`.
  - Theorem 2.6 (`\label{UH theorem}`, `main.tex:266-274`):
    `ultraHypercyclicFor_tfae_c0`, `ultraHypercyclicFor_tfae_lp`,
    `ultraHypercyclic_iff_c0`, `ultraHypercyclic_iff_lp`.
  - Theorem 2.7 (`\label{ultra hyp example}`, `main.tex:314-316`) and Section 1 item (viii)
    (`main.tex:162`): `blockWeight_ultraHypercyclic_not_mixing`,
    `ultraHypercyclic_not_mixing_example`, `exists_ultraHypercyclic_not_mixing_complex`,
    `blockWeight_iInf_eq_half_erratum` (`main.tex:334`).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2312_02899

open SequenceSpace

private theorem pos_of_pos_iInf {ι : Type*} {f : ι → ℝ} (hf : 0 < ⨅ i : ι, f i) (i : ι) :
    0 < f i := by
  have hbdd : BddBelow (Set.range f) := by
    by_contra hnb
    rw [Real.iInf_of_not_bddBelow hnb] at hf
    exact lt_irrefl 0 hf
  exact hf.trans_le (ciInf_le hbdd i)

/-! ### Section 1: Weighted Backward Shift Setup, Continuity, Surjectivity, and Formulas -/

section SetupAndFormulas

/-- Coordinate formula for the `n`-th iterate of the weighted forward shift `c0UniForwardShiftCLM`
on `C₀(ℕ, 𝕜)`: the first `n` coordinates vanish and the `(n + j)`-th coordinate equals
`x j / (blockProd w (j + 1) n : 𝕜)`. -/
theorem shift_forward_formula_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n : ℕ) (x : C₀(ℕ, 𝕜)) :
    (∀ k < n, ((c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n) x) k = 0) ∧
      ∀ j : ℕ, ((c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n) x) (n + j) =
        x j / (blockProd w (j + 1) n : 𝕜) := by
  refine ⟨fun k hk ↦ ?_, fun j ↦ ?_⟩
  · rw [c0UniForwardShiftCLM_pow_apply, ite_eq_left hk]
  · rw [c0UniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_right n j)),
      Nat.add_sub_cancel_left, div_eq_inv_mul]

/-- Coordinate formula for the `n`-th iterate of the weighted forward shift `lpUniForwardShiftCLM`
on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`): the first `n` coordinates vanish and the `(n + j)`-th coordinate
equals `x j / (blockProd w (j + 1) n : 𝕜)`. -/
theorem shift_forward_formula_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    (∀ k < n, ((lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n) x) k = 0) ∧
      ∀ j : ℕ, ((lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n) x) (n + j) =
        x j / (blockProd w (j + 1) n : 𝕜) := by
  refine ⟨fun k hk ↦ ?_, fun j ↦ ?_⟩
  · rw [lpUniForwardShiftCLM_pow_apply, ite_eq_left hk]
  · rw [lpUniForwardShiftCLM_pow_apply, ite_eq_right (not_lt.mpr (Nat.le_add_right n j)),
      Nat.add_sub_cancel_left, div_eq_inv_mul]

/-- Consecutive weight-product splitting identity for `i < j`:
`M_i^n * M_{i+n}^{j-i} = M_i^{n+j-i} = M_i^{j-i} * M_j^n`. -/
theorem weight_product_formula (w : ℕ → ℝ) {i j : ℕ} (hij : i < j) (n : ℕ) :
    blockProd w i n * blockProd w (i + n) (j - i) = blockProd w i (n + j - i) ∧
      blockProd w i (n + j - i) = blockProd w i (j - i) * blockProd w j n := by
  rw [Nat.add_sub_assoc hij.le n]
  exact ⟨(blockProd_add w i n (j - i)).symm,
    (blockProd_add w i n (j - i)).trans (blockProd_eq_mul_of_lt w hij n)⟩

/-- Continuity characterization on `C₀(ℕ, 𝕜)`: for positive weights `w`, there exists a
continuous linear operator `T` with `(T x)_n = w (n + 1) • x (n + 1)` iff `w` is bounded above. -/
theorem weightedBackwardShift_continuous_iff_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) :
    (∃ T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      ∀ (x : C₀(ℕ, 𝕜)) (n : ℕ), T x n = w (n + 1) • x (n + 1)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
  exists_c0UniBackwardShiftCLM_iff fun n ↦ (hw_pos n).le

/-- Continuity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`): for positive weights `w`, there
exists a continuous linear operator `T` with `(T x)_n = w (n + 1) • x (n + 1)` iff `w` is
bounded above. -/
theorem weightedBackwardShift_continuous_iff_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) :
    (∃ T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ), T x n = w (n + 1) • x (n + 1)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
  exists_lpUniBackwardShiftCLM_iff p fun n ↦ (hw_pos n).le

/-- Surjectivity characterization on `C₀(ℕ, 𝕜)`: the weighted backward shift `B_w` is surjective
if and only if `0 < ⨅ n, w (n + 1)`. -/
theorem weightedBackwardShift_surjective_iff_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      0 < ⨅ n : ℕ, w (n + 1) :=
  surjective_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd

/-- Surjectivity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`): the weighted backward shift `B_w`
is surjective if and only if `0 < ⨅ n, w (n + 1)`. -/
theorem weightedBackwardShift_surjective_iff_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      0 < ⨅ n : ℕ, w (n + 1) :=
  surjective_lpUniBackwardShiftCLM_iff p w hw_pos hw_bdd

/-- Necessary weight-product condition for topological mixing on `C₀(ℕ, 𝕜)`: if `B_w` is
topologically mixing, then `blockProd w 1 n → ∞` as `n → ∞`. -/
theorem topologicallyMixing_necessary_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hmix : Dynamics.IsTopologicallyMixing ⇑(c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd)) :
    Tendsto (fun n : ℕ ↦ blockProd w 1 n) atTop atTop :=
  tendsto_blockProd_of_isTopologicallyMixing_c0 w hw_pos hw_bdd hmix

/-- Necessary weight-product condition for topological mixing on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`): if
`B_w` is topologically mixing, then `blockProd w 1 n → ∞` as `n → ∞`. -/
theorem topologicallyMixing_necessary_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hmix : Dynamics.IsTopologicallyMixing ⇑(lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd)) :
    Tendsto (fun n : ℕ ↦ blockProd w 1 n) atTop atTop :=
  tendsto_blockProd_of_isTopologicallyMixing_lp p w hw_pos hw_bdd hmix

end SetupAndFormulas

/-! ### Section 2: Hypermixing Characterization -/

section Hypermixing

/-- Three-way characterization of hypermixing weighted backward shifts on `C₀(ℕ, 𝕜)`: equivalence
between hypermixing of `B_w`, surjectivity together with `(S_w ^ k) x → 0` for every nonzero `x`,
and unboundedness of `n ↦ blockProd w 1 (n + 1)` with `0 < ⨅ q, blockProd w (q.1 + 1) (q.2 + 1)`.
-/
theorem hypermixing_tfae_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    List.TFAE [
      Dynamics.IsHypermixing (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd),
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ k) x) atTop (𝓝 0),
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)
    ] :=
  c0UniBackwardShiftCLM_isHypermixing_tfae w hw_pos hw_bdd

/-- Three-way characterization of hypermixing weighted backward shifts on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`):
equivalence between hypermixing of `B_w`, surjectivity together with `(S_w ^ k) x → 0` for every
nonzero `x`, and unboundedness of `n ↦ blockProd w 1 (n + 1)` with
`0 < ⨅ q, blockProd w (q.1 + 1) (q.2 + 1)`. -/
theorem hypermixing_tfae_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    List.TFAE [
      Dynamics.IsHypermixing (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd),
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ k) x) atTop (𝓝 0),
      (¬ BddAbove (Set.range fun n : ℕ ↦ blockProd w 1 (n + 1))) ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (q.2 + 1)
    ] :=
  lpUniBackwardShiftCLM_isHypermixing_tfae p hp w hw_pos hw_bdd

end Hypermixing

/-! ### Section 3: Basis-Vector Convergence and Ultra Hypercyclicity Characterization -/

section UltraHypercyclicityCharacterization

/-- Weight-product divergence equivalence: when `w` is bounded above and `0 < ⨅ m, w (m + 1)`,
`blockProd w j (n k) → ∞` for every `1 ≤ j` iff it holds for some `1 ≤ j`. -/
theorem weightProduct_tendsto_iff_forall (w : ℕ → ℝ)
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    (n : ℕ → ℕ) :
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun k ↦ blockProd w j (n k)) atTop atTop) ↔
      (∃ j : ℕ, 1 ≤ j ∧ Tendsto (fun k ↦ blockProd w j (n k)) atTop atTop) :=
  tendsto_blockProd_iff_forall w (pos_of_pos_iInf hw_lb) hw_bdd hw_lb n

/-- Basis-vector convergence equivalence on `C₀(ℕ, 𝕜)`: for bounded `w` with `0 < ⨅ m, w (m + 1)`
and any index sequence `n : ℕ → ℕ`, `(S_w ^ n k) e_j → 0` for all `j : ℕ` iff it holds for some
`j : ℕ`. -/
theorem basisVector_tendsto_iff_forall_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1))
    (n : ℕ → ℕ) :
    (∀ j : ℕ, Tendsto (fun k ↦ (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
      (ZeroAtInftyContinuousMap.single j (1 : 𝕜))) atTop (𝓝 0)) ↔
      (∃ j : ℕ, Tendsto (fun k ↦ (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb ^ n k)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))) atTop (𝓝 0)) :=
  tendsto_c0UniForwardShiftCLM_pow_single_iff_forall w hw_bdd hw_lb n

/-- Basis-vector convergence equivalence on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p ≤ ∞`): for bounded `w` with
`0 < ⨅ m, w (m + 1)` and any index sequence `n : ℕ → ℕ`, `(S_w ^ n k) e_j → 0` for all `j : ℕ`
iff it holds for some `j : ℕ`. -/
theorem basisVector_tendsto_iff_forall_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) (n : ℕ → ℕ) :
    (∀ j : ℕ, Tendsto (fun k ↦ (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k)
      (lp.single p j (1 : 𝕜))) atTop (𝓝 0)) ↔
      (∃ j : ℕ, Tendsto (fun k ↦ (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb ^ n k)
        (lp.single p j (1 : 𝕜))) atTop (𝓝 0)) :=
  tendsto_lpUniForwardShiftCLM_pow_single_iff_forall p w hw_bdd hw_lb n

/-- Three-way characterization of ultra hypercyclicity along a strictly increasing positive sequence
`n : ℕ → ℕ` on `C₀(ℕ, 𝕜)`: equivalence between surjective ultra hypercyclicity for `n`,
`(S_w ^ n k) x → 0` for all nonzero `x`, and `0 < ⨅ m, w (m + 1)` together with
`blockProd w 1 (n k) → ∞` and `0 < ⨅ q, blockProd w (q.1 + 1) (n q.2)`. -/
theorem ultraHypercyclicFor_tfae_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (n : ℕ → ℕ) (hn : StrictMono n) (hn_pos : ∀ k : ℕ, 0 < n k) :
    List.TFAE [
      Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) n,
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0),
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2)
    ] :=
  c0UniBackwardShiftCLM_isUltraHypercyclicFor_tfae w hw_pos hw_bdd n hn hn_pos

/-- Three-way characterization of ultra hypercyclicity along a strictly increasing positive sequence
`n : ℕ → ℕ` on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem ultraHypercyclicFor_tfae_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (n : ℕ → ℕ) (hn : StrictMono n)
    (hn_pos : ∀ k : ℕ, 0 < n k) :
    List.TFAE [
      Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ∧
        Dynamics.IsUltraHypercyclicFor (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) n,
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1),
        ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0),
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
        0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2)
    ] :=
  lpUniBackwardShiftCLM_isUltraHypercyclicFor_tfae p hp w hw_pos hw_bdd n hn hn_pos

/-- Weight characterization of ultra hypercyclicity on `C₀(ℕ, 𝕜)`: `B_w` is ultra hypercyclic
if and only if `0 < ⨅ m, w (m + 1)` and there exists a strictly increasing positive sequence
`n : ℕ → ℕ` with `blockProd w 1 (n k) → ∞` and `0 < ⨅ q, blockProd w (q.1 + 1) (n q.2)`. -/
theorem ultraHypercyclic_iff_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsUltraHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
          0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) :=
  isUltraHypercyclic_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd

/-- Weight characterization of ultra hypercyclicity on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem ultraHypercyclic_iff_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsUltraHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      (0 < ⨅ m : ℕ, w (m + 1)) ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ blockProd w 1 (n k)) atTop atTop ∧
          0 < ⨅ q : ℕ × ℕ, blockProd w (q.1 + 1) (n q.2) :=
  isUltraHypercyclic_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd

end UltraHypercyclicityCharacterization

/-! ### Section 4: Separating Ultra Hypercyclicity from Mixing and Erratum Witness -/

section SeparationExample

private theorem strictMono_blockCumLen_odd : StrictMono fun k : ℕ ↦ blockCumLen (2 * k + 1) :=
  blockCumLen_strictMono.comp fun _ _ h ↦ by omega

private theorem pos_blockCumLen_odd (k : ℕ) : 0 < blockCumLen (2 * k + 1) := by
  simpa only [blockCumLen_zero] using blockCumLen_strictMono (Nat.succ_pos (2 * k))

/-- Concrete separation via `blockWeight`: for every `[RCLike 𝕜]`, the unilateral weighted
backward shift `B_{blockWeight}` on `C₀(ℕ, 𝕜)` and on `ℓ^p(ℕ, 𝕜)` for every `1 ≤ p < ∞` is
surjective, ultra hypercyclic (hence strongly hypercyclic, topologically weakly mixing, and
hypercyclic), not topologically mixing (hence neither hypermixing nor supermixing), and not
injective. -/
theorem blockWeight_ultraHypercyclic_not_mixing (𝕜 : Type*) [RCLike 𝕜] :
    let B₀ := c0UniBackwardShiftCLM (𝕜 := 𝕜) blockWeight blockWeight_pos bddAbove_blockWeight
    (Function.Surjective B₀ ∧
      Dynamics.IsUltraHypercyclic B₀ ∧
      Dynamics.IsStronglyHypercyclic B₀ ∧
      Dynamics.IsTopologicallyWeaklyMixing ⇑B₀ ∧
      Dynamics.IsHypercyclic B₀ ∧
      ¬ Dynamics.IsTopologicallyMixing ⇑B₀ ∧
      ¬ Dynamics.IsHypermixing B₀ ∧
      ¬ Dynamics.IsSupermixing B₀ ∧
      ¬ Function.Injective B₀) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
      let B₁ := lpUniBackwardShiftCLM (𝕜 := 𝕜) p blockWeight blockWeight_pos bddAbove_blockWeight
      Function.Surjective B₁ ∧
        Dynamics.IsUltraHypercyclic B₁ ∧
        Dynamics.IsStronglyHypercyclic B₁ ∧
        Dynamics.IsTopologicallyWeaklyMixing ⇑B₁ ∧
        Dynamics.IsHypercyclic B₁ ∧
        ¬ Dynamics.IsTopologicallyMixing ⇑B₁ ∧
        ¬ Dynamics.IsHypermixing B₁ ∧
        ¬ Dynamics.IsSupermixing B₁ ∧
        ¬ Function.Injective B₁) := by
  refine ⟨?_, fun p _ hp ↦ ?_⟩
  · have hUH : Dynamics.IsUltraHypercyclic
        (c0UniBackwardShiftCLM (𝕜 := 𝕜) blockWeight blockWeight_pos bddAbove_blockWeight) :=
      (ultraHypercyclic_iff_c0 blockWeight blockWeight_pos bddAbove_blockWeight).mpr
        ⟨pos_iInf_blockWeight, fun k ↦ blockCumLen (2 * k + 1), strictMono_blockCumLen_odd,
          pos_blockCumLen_odd, tendsto_blockProd_blockWeight_cumLen_odd,
          pos_iInf_blockProd_blockWeight_cumLen_odd⟩
    have hSH : Dynamics.IsStronglyHypercyclic
        (c0UniBackwardShiftCLM (𝕜 := 𝕜) blockWeight blockWeight_pos bddAbove_blockWeight) :=
      hUH.isStronglyHypercyclic
    have hWM := (ultraHypercyclic_implies_weaklyMixing hUH).1
    have hHC : Dynamics.IsHypercyclic
        (c0UniBackwardShiftCLM (𝕜 := 𝕜) blockWeight blockWeight_pos bddAbove_blockWeight) :=
      isStronglyHypercyclic_implies_hypercyclic_frechet hSH
    have hnmix : ¬ Dynamics.IsTopologicallyMixing
        ⇑(c0UniBackwardShiftCLM (𝕜 := 𝕜) blockWeight blockWeight_pos bddAbove_blockWeight) :=
      fun hmix ↦ not_tendsto_blockProd_blockWeight
        (topologicallyMixing_necessary_c0 blockWeight blockWeight_pos bddAbove_blockWeight hmix)
    have : Nontrivial C₀(ℕ, 𝕜) := c0_nat_nontrivial 𝕜
    exact ⟨hUH.surjective, hUH, hSH, hWM, hHC, hnmix,
      fun hhm ↦ hnmix hhm.isSupermixing.isTopologicallyMixing,
      fun hsm ↦ hnmix hsm.isTopologicallyMixing,
      ultraHypercyclic_not_injective hUH⟩
  · have hUH : Dynamics.IsUltraHypercyclic
        (lpUniBackwardShiftCLM (𝕜 := 𝕜) p blockWeight blockWeight_pos bddAbove_blockWeight) :=
      (ultraHypercyclic_iff_lp p hp blockWeight blockWeight_pos bddAbove_blockWeight).mpr
        ⟨pos_iInf_blockWeight, fun k ↦ blockCumLen (2 * k + 1), strictMono_blockCumLen_odd,
          pos_blockCumLen_odd, tendsto_blockProd_blockWeight_cumLen_odd,
          pos_iInf_blockProd_blockWeight_cumLen_odd⟩
    have hSH : Dynamics.IsStronglyHypercyclic
        (lpUniBackwardShiftCLM (𝕜 := 𝕜) p blockWeight blockWeight_pos bddAbove_blockWeight) :=
      hUH.isStronglyHypercyclic
    have hWM := (ultraHypercyclic_implies_weaklyMixing hUH).1
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) p) :=
      separableSpace_lp_nat 𝕜 p hp
    have hHC : Dynamics.IsHypercyclic
        (lpUniBackwardShiftCLM (𝕜 := 𝕜) p blockWeight blockWeight_pos bddAbove_blockWeight) :=
      isStronglyHypercyclic_implies_hypercyclic_frechet hSH
    have hnmix : ¬ Dynamics.IsTopologicallyMixing
        ⇑(lpUniBackwardShiftCLM (𝕜 := 𝕜) p blockWeight blockWeight_pos bddAbove_blockWeight) :=
      fun hmix ↦ not_tendsto_blockProd_blockWeight
        (topologicallyMixing_necessary_lp p blockWeight blockWeight_pos bddAbove_blockWeight hmix)
    have : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) := lp_nat_nontrivial 𝕜 p
    exact ⟨hUH.surjective, hUH, hSH, hWM, hHC, hnmix,
      fun hhm ↦ hnmix hhm.isSupermixing.isTopologicallyMixing,
      fun hsm ↦ hnmix hsm.isTopologicallyMixing,
      ultraHypercyclic_not_injective hUH⟩

/-- Existential separation theorem on complex sequence spaces: there exists a single positive
bounded weight sequence `w` whose unilateral weighted backward shift is ultra hypercyclic but not
topologically mixing simultaneously on `C₀(ℕ, ℂ)` and on `ℓ^p(ℕ, ℂ)` for every `1 ≤ p < ∞`. -/
theorem ultraHypercyclic_not_mixing_example :
    ∃ (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
      (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))),
      (Dynamics.IsUltraHypercyclic (c0UniBackwardShiftCLM (𝕜 := ℂ) w hw_pos hw_bdd) ∧
        ¬ Dynamics.IsTopologicallyMixing ⇑(c0UniBackwardShiftCLM (𝕜 := ℂ) w hw_pos hw_bdd)) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        Dynamics.IsUltraHypercyclic (lpUniBackwardShiftCLM (𝕜 := ℂ) p w hw_pos hw_bdd) ∧
          ¬ Dynamics.IsTopologicallyMixing ⇑(lpUniBackwardShiftCLM (𝕜 := ℂ) p w hw_pos hw_bdd)) :=
  let h := blockWeight_ultraHypercyclic_not_mixing ℂ
  ⟨blockWeight, blockWeight_pos, bddAbove_blockWeight, ⟨h.1.2.1, h.1.2.2.2.2.2.1⟩,
    fun p _ hp ↦ ⟨(h.2 p hp).2.1, (h.2 p hp).2.2.2.2.2.1⟩⟩

/-- Operator-level separation over `ℂ`: there exists a continuous linear operator on a nontrivial
separable complex Fréchet space that is ultra hypercyclic but not topologically mixing. -/
theorem exists_ultraHypercyclic_not_mixing_complex :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℂ X)
      (_ : UniformSpace X) (_ : IsFrechetSpace ℂ X) (_ : TopologicalSpace.SeparableSpace X)
      (T : X →L[ℂ] X),
      Dynamics.IsUltraHypercyclic T ∧ ¬ Dynamics.IsTopologicallyMixing ⇑T :=
  let h := blockWeight_ultraHypercyclic_not_mixing ℂ
  ⟨C₀(ℕ, ℂ), c0_nat_nontrivial ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, c0UniBackwardShiftCLM (𝕜 := ℂ) blockWeight blockWeight_pos bddAbove_blockWeight,
    h.1.2.1, h.1.2.2.2.2.2.1⟩

/-- Exact infimum erratum witness for `blockWeight`: along `n_k = blockCumLen (2 * k + 1)`, every
`k` attains `blockProd blockWeight (blockCumLen (2 * k + 1) + 2) (n k) = 2⁻¹`, so the joint
infimum equals `2⁻¹` rather than being strictly greater than `2⁻¹`, while still remaining strictly
positive. -/
theorem blockWeight_iInf_eq_half_erratum :
    (∀ k : ℕ, blockProd blockWeight (blockCumLen (2 * k + 1) + 2)
        (blockCumLen (2 * k + 1)) = 2⁻¹) ∧
      (⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))) = 2⁻¹ ∧
      ¬ (2⁻¹ < ⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))) ∧
      0 < ⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1)) :=
  ⟨blockProd_blockWeight_attains_half, iInf_blockProd_blockWeight_eq_half,
    not_half_lt_iInf_blockProd_blockWeight, pos_iInf_blockProd_blockWeight_cumLen_odd⟩

end SeparationExample

end Papers.arxiv_2312_02899
