module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, María
   Antonia Navascués, "On the range of fractal interpolation functions", arXiv:2311.09515,
   https://arxiv.org/abs/2311.09515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09515.RangeInclusion

/-!
# Recursive Compositions and Iterated Rhombus Coverings

Formalizes Remarks 3.3 and 3.4 and the iterated-system range bounds of Section 3 of Bogdan
Anghelina, Radu Miculescu, and María Antonia Navascués, *On the range of fractal interpolation
functions* (`arXiv:2311.09515`):
1. **Remark 3.4**: `compCoeff_cons`, `compCoeff_singleton`, and
   `listFoldr_affineMap_eq_generalAffineMap` establishing the recursive formulas for the affine
   coefficients $a_{k_1\dots k_p}, b_{k_1\dots k_p}, c_{k_1\dots k_p}, d_{k_1\dots k_p},
   e_{k_1\dots k_p}$ of compositions $f_{k_1} \circ \dots \circ f_{k_p}$.
2. **Remark 3.3**: `iteratedGraphCovering`, `graphAffineFIF_subset_iteratedGraphCovering`, and
   `tendsto_hausdorffDist_iteratedGraphCovering` proving that the coverings $\mathcal{C}_{p+1}$ of
   the $(p + 1)$-fold iterated systems $\mathcal{S}_{p+1}$ contain $G_f$ and satisfy
   $\lim_{p\to\infty} h(\mathcal{C}_{p+1}, G_f) = 0$.
3. **Iterated Theorem 3.2 bounds**: `iteratedRangeLowerBound`, `iteratedRangeUpperBound`, and
   `image_affineFIF_subset_iterated_Icc` proving $\mathrm{Im}(f) \subseteq [A_{p+1}, B_{p+1}]$
   for all $p \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2311_09515.compA`, `Papers.arxiv_2311_09515.compB`,
  `Papers.arxiv_2311_09515.compC`, `Papers.arxiv_2311_09515.compD`,
  `Papers.arxiv_2311_09515.compE`, `Papers.arxiv_2311_09515.compCoeff_cons`,
  `Papers.arxiv_2311_09515.listFoldr_affineMap_eq_generalAffineMap`.
- `Papers.arxiv_2311_09515.iteratedWeightedMap`,
  `Papers.arxiv_2311_09515.iteratedGraphCovering`,
  `Papers.arxiv_2311_09515.graphAffineFIF_subset_iteratedGraphCovering`,
  `Papers.arxiv_2311_09515.tendsto_hausdorffDist_iteratedGraphCovering`.
- `Papers.arxiv_2311_09515.iteratedRangeLowerBound`,
  `Papers.arxiv_2311_09515.iteratedRangeUpperBound`,
  `Papers.arxiv_2311_09515.image_affineFIF_subset_iterated_Icc`.

## Source correspondence

- `On_the_range_of_fractal_interpolation_functions.tex`:
  - Remark 3.3: `iteratedGraphCovering`, `graphAffineFIF_subset_iteratedGraphCovering`,
    `tendsto_hausdorffDist_iteratedGraphCovering`
  - Remark 3.4: `compA`, `compB`, `compC`, `compD`, `compE`, `compCoeff_cons`,
    `compCoeff_singleton`, `listFoldr_affineMap_eq_generalAffineMap`
  - Theorem 3.2 applied to $\mathcal{S}_{p+1}$: `iteratedRangeLowerBound`,
    `iteratedRangeUpperBound`, `image_affineFIF_subset_iterated_Icc`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09515

section RecursiveComposition

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- Recursive 5-tuple $(a_w, b_w, c_w, d_w, e_w)$ of affine coefficients for the composition
$f_{k_1} \circ \dots \circ f_{k_p}$ along a word $w = [k_1, \dots, k_p]$ (Remark 3.4). -/
@[expose] noncomputable def compCoeff (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) :
    List (Fin (m + 2)) → ℝ × ℝ × ℝ × ℝ × ℝ
  | [] => (1, 0, 0, 1, 0)
  | k :: ks =>
    let r := compCoeff x y d ks
    (coeffA x k * r.1,
     coeffA x k * r.2.1 + coeffB x k,
     coeffC x y d k * r.1 + d k * r.2.2.1,
     d k * r.2.2.2.1,
     coeffC x y d k * r.2.1 + d k * r.2.2.2.2 + coeffE x y d k)

/-- Composed coefficient $a_{k_1 \dots k_p}$. -/
@[expose] noncomputable def compA (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) : ℝ :=
  (compCoeff x y d w).1

/-- Composed coefficient $b_{k_1 \dots k_p}$. -/
@[expose] noncomputable def compB (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) : ℝ :=
  (compCoeff x y d w).2.1

/-- Composed coefficient $c_{k_1 \dots k_p}$. -/
@[expose] noncomputable def compC (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) : ℝ :=
  (compCoeff x y d w).2.2.1

/-- Composed coefficient $d_{k_1 \dots k_p}$. -/
@[expose] noncomputable def compD (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) : ℝ :=
  (compCoeff x y d w).2.2.2.1

/-- Composed coefficient $e_{k_1 \dots k_p}$. -/
@[expose] noncomputable def compE (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) : ℝ :=
  (compCoeff x y d w).2.2.2.2

/-- Recursive system of equations for $(a_{k_1\dots k_p}, b_{k_1\dots k_p}, c_{k_1\dots k_p},
d_{k_1\dots k_p}, e_{k_1\dots k_p})$ in Remark 3.4. -/
theorem compCoeff_cons (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) (ks : List (Fin (m + 2))) :
    compA x y d (k :: ks) = coeffA x k * compA x y d ks ∧
      compB x y d (k :: ks) = coeffA x k * compB x y d ks + coeffB x k ∧
      compC x y d (k :: ks) = coeffC x y d k * compA x y d ks + d k * compC x y d ks ∧
      compD x y d (k :: ks) = d k * compD x y d ks ∧
      compE x y d (k :: ks) =
        coeffC x y d k * compB x y d ks + d k * compE x y d ks + coeffE x y d k :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Base case $p = 1$ of `compCoeff`: on a singleton word $[k]$, the composed coefficients equal
$(a_k, b_k, c_k, d_k, e_k)$. -/
theorem compCoeff_singleton (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (k : Fin (m + 2)) :
    compA x y d [k] = coeffA x k ∧
      compB x y d [k] = coeffB x k ∧
      compC x y d [k] = coeffC x y d k ∧
      compD x y d [k] = d k ∧
      compE x y d [k] = coeffE x y d k := by
  simp [compA, compB, compC, compD, compE, compCoeff]

/-- Exact formula $(f_{k_1} \circ \dots \circ f_{k_p})(u, v) = (a_{k_1\dots k_p} u +
b_{k_1\dots k_p}, c_{k_1\dots k_p} u + d_{k_1\dots k_p} v + e_{k_1\dots k_p})$ (Remark 3.4). -/
theorem listFoldr_affineMap_eq_generalAffineMap (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (w : List (Fin (m + 2))) (p : ℝ × ℝ) :
    (w.map (affineMap x y d)).foldr (· ∘ ·) id p =
      generalAffineMap (compA x y d w) (compB x y d w) (compC x y d w)
        (compD x y d w) (compE x y d w) p := by
  induction w generalizing p with
  | nil =>
    simp [compA, compB, compC, compD, compE, compCoeff, generalAffineMap_apply]
  | cons k ks ih =>
    simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih]
    simp only [affineMap_apply, generalAffineMap_apply, compA, compB, compC, compD, compE,
      compCoeff, Prod.mk.injEq]
    constructor <;> ring

/-- Positivity $0 < a_{k_1 \dots k_p}$. -/
lemma compA_pos {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) (w : List (Fin (m + 2))) :
    0 < compA x y d w := by
  induction w with
  | nil => simp [compA, compCoeff]
  | cons k ks ih => exact mul_pos (coeffA_pos hx k) ih

/-- Upper bound $a_{k_1 \dots k_p} \le 1$. -/
lemma compA_le_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) (w : List (Fin (m + 2))) :
    compA x y d w ≤ 1 := by
  induction w with
  | nil => simp [compA, compCoeff]
  | cons k ks ih =>
    calc coeffA x k * compA x y d ks
        ≤ 1 * 1 := mul_le_mul (coeffA_lt_one hx k).le ih (compA_pos hx y d ks).le zero_le_one
      _ = 1 := one_mul 1

/-- Strict bound $a_{k_1 \dots k_p} < 1$ for every nonempty word $w \ne []$. -/
lemma compA_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) {w : List (Fin (m + 2))} (hw : w ≠ []) :
    compA x y d w < 1 := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons k ks =>
    calc coeffA x k * compA x y d ks
        ≤ coeffA x k * 1 := mul_le_mul_of_nonneg_left (compA_le_one hx y d ks) (coeffA_pos hx k).le
      _ = coeffA x k := mul_one _
      _ < 1 := coeffA_lt_one hx k

/-- Nonnegativity $0 \le d_{k_1 \dots k_p}$. -/
lemma compD_nonneg (x y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (w : List (Fin (m + 2))) :
    0 ≤ compD x y d w := by
  induction w with
  | nil => simp [compD, compCoeff]
  | cons k ks ih => exact mul_nonneg (hd_nonneg k) ih

/-- Upper bound $d_{k_1 \dots k_p} \le 1$. -/
lemma compD_le_one (x y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (w : List (Fin (m + 2))) :
    compD x y d w ≤ 1 := by
  induction w with
  | nil => simp [compD, compCoeff]
  | cons k ks ih =>
    calc d k * compD x y d ks
        ≤ 1 * 1 := mul_le_mul (hd_lt k).le ih (compD_nonneg x y hd_nonneg ks) zero_le_one
      _ = 1 := one_mul 1

/-- Strict bound $d_{k_1 \dots k_p} < 1$ for every nonempty word $w \ne []$. -/
lemma compD_lt_one (x y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) {w : List (Fin (m + 2))} (hw : w ≠ []) :
    compD x y d w < 1 := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons k ks =>
    calc d k * compD x y d ks
        ≤ d k * 1 := mul_le_mul_of_nonneg_left (compD_le_one x y hd_nonneg hd_lt ks) (hd_nonneg k)
      _ = d k := mul_one _
      _ < 1 := hd_lt k

end RecursiveComposition

section IteratedSystemsAndConvergence

open Set Filter Metric
open scoped NNReal Topology

variable {m : ℕ}

/-- Cardinality index $N_p$ such that $N_p + 2 = (m + 2)^{p + 1}$, the number of compositions in
$\mathcal{S}_{p+1}$. -/
@[expose] def iteratedIndexTail (m p : ℕ) : ℕ :=
  (m + 2) ^ (p + 1) - 2

lemma iteratedIndexTail_add_two (m p : ℕ) :
    iteratedIndexTail m p + 2 = (m + 2) ^ (p + 1) := by
  have h2 : 2 ≤ (m + 2) ^ (p + 1) := by
    calc 2 ≤ m + 2 := Nat.le_add_left 2 m
      _ = (m + 2) ^ 1 := (pow_one _).symm
      _ ≤ (m + 2) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 p)
  exact Nat.sub_add_cancel h2

/-- Canonical enumeration `Fin (iteratedIndexTail m p + 2) ≃ (Fin (p + 1) → Fin (m + 2))` of
multi-indices $(k_1, \dots, k_{p+1}) \in \{0, \dots, m + 1\}^{p + 1}$. -/
@[expose] noncomputable def iteratedWordEquiv (m p : ℕ) :
    Fin (iteratedIndexTail m p + 2) ≃ (Fin (p + 1) → Fin (m + 2)) :=
  (Fintype.equivFinOfCardEq (by
    simp [Fintype.card_pi, iteratedIndexTail_add_two])).symm

/-- Composed planar map $f_{k_1} \circ \dots \circ f_{k_{p+1}}$ indexed by
`i : Fin (iteratedIndexTail m p + 2)`. -/
@[expose] noncomputable def iteratedAffineMap (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) (q : ℝ × ℝ) : ℝ × ℝ :=
  let w := List.ofFn (iteratedWordEquiv m p i)
  generalAffineMap (compA x y d w) (compB x y d w) (compC x y d w)
    (compD x y d w) (compE x y d w) q

/-- Agreement of `iteratedAffineMap` with the $(p + 1)$-fold composition
$f_{\alpha_0} \circ \dots \circ f_{\alpha_p}$. -/
lemma iteratedAffineMap_eq_foldr (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) (q : ℝ × ℝ) :
    iteratedAffineMap x y d p i q =
      ((List.ofFn (iteratedWordEquiv m p i)).map (affineMap x y d)).foldr (· ∘ ·) id q :=
  (listFoldr_affineMap_eq_generalAffineMap x y d (List.ofFn (iteratedWordEquiv m p i)) q).symm

/-- Lift of `iteratedAffineMap` to `WeightedPlane (weightTheta x y d)`. -/
@[expose] noncomputable def iteratedWeightedMap (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) (u : WeightedPlane (weightTheta x y d)) :
    WeightedPlane (weightTheta x y d) :=
  Dynamics.WeightedSkewProd.ofProd (iteratedAffineMap x y d p i u.toProd)

/-- Exact fixed point $\gamma_{(k_1, \dots, k_{p+1})}$ of the composed map in
$\mathcal{S}_{p+1}$. -/
@[expose] noncomputable def iteratedFixedPoint (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) : ℝ × ℝ :=
  let w := List.ofFn (iteratedWordEquiv m p i)
  generalFixedPoint (compA x y d w) (compB x y d w) (compC x y d w)
    (compD x y d w) (compE x y d w)

/-- Fixed-point property for `iteratedAffineMap`. -/
theorem iteratedAffineMap_iteratedFixedPoint {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) :
    iteratedAffineMap x y d p i (iteratedFixedPoint x y d p i) =
      iteratedFixedPoint x y d p i := by
  have hw : List.ofFn (iteratedWordEquiv m p i) ≠ [] := by simp
  exact generalAffineMap_generalFixedPoint (compA_lt_one hx y d hw).ne
    (compD_lt_one x y hd_nonneg hd_lt hw).ne

/-- Exact Lipschitz constant $s_{(k_1, \dots, k_{p+1})} = \max\{d_{k_1\dots k_{p+1}},
a_{k_1\dots k_{p+1}} + \theta |c_{k_1\dots k_{p+1}}|\}$ of the composed map in
$\mathcal{S}_{p+1}$. -/
@[expose] noncomputable def iteratedBranchLip (x y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) : ℝ :=
  let w := List.ofFn (iteratedWordEquiv m p i)
  max (compD x y d w) (compA x y d w + weightTheta x y d * |compC x y d w|)

/-- Lipschitz bound for `iteratedWeightedMap`. -/
lemma dist_iteratedWeightedMap_le {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2))
    (u v : WeightedPlane (weightTheta x y d)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    dist (iteratedWeightedMap x y d p i u) (iteratedWeightedMap x y d p i v) ≤
      iteratedBranchLip x y d p i * dist u v := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  set w := List.ofFn (iteratedWordEquiv m p i)
  have hlip := lipschitzWith_weightedGeneralAffineMap
    (b := compB x y d w) (c := compC x y d w) (e := compE x y d w)
    (weightTheta_pos hx y d) (compA_pos hx y d w).le (compD_nonneg x y hd_nonneg w)
  dsimp only at hlip
  exact hlip.dist_le_mul u v

private lemma maxBranchLip_nonneg (x y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty (branchLip x y d) :=
  (branchLip_nonneg hd_nonneg x y 0).trans (Finset.le_sup' (branchLip x y d) (Finset.mem_univ 0))

private lemma maxBranchLip_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x) (y : Fin (m + 3) → ℝ)
    {d : Fin (m + 2) → ℝ} (hd_lt : ∀ k, d k < 1) :
    Finset.univ.sup' Finset.univ_nonempty (branchLip x y d) < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ branchLip_lt_one hx y hd_lt k

/-- Upper bound `iteratedBranchLip x y d p i ≤ rMax ^ (p + 1)` where
`rMax = max_k branchLip x y d k`. -/
lemma iteratedBranchLip_le_pow {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) :
    iteratedBranchLip x y d p i ≤
      (Finset.univ.sup' Finset.univ_nonempty (branchLip x y d)) ^ (p + 1) := by
  set rMax := Finset.univ.sup' Finset.univ_nonempty (branchLip x y d)
  have hrMax_nonneg : 0 ≤ rMax := maxBranchLip_nonneg x y hd_nonneg
  set w := List.ofFn (iteratedWordEquiv m p i)
  have hlen : w.length = p + 1 := List.length_ofFn
  have hgen : ∀ l : List (Fin (m + 2)),
      max (compD x y d l) (compA x y d l + weightTheta x y d * |compC x y d l|) ≤
        rMax ^ l.length := by
    intro l
    induction l with
    | nil =>
      simp [compA, compC, compD, compCoeff]
    | cons k ks ih =>
      simp only [List.length_cons, pow_succ', compA, compC, compD, compCoeff]
      set a₂ := (compCoeff x y d ks).1
      set c₂ := (compCoeff x y d ks).2.2.1
      set d₂ := (compCoeff x y d ks).2.2.2.1
      have ha₂ : 0 ≤ a₂ := (compA_pos hx y d ks).le
      have hd₂ : 0 ≤ d₂ := compD_nonneg x y hd_nonneg ks
      have hθ : 0 < weightTheta x y d := weightTheta_pos hx y d
      have hih_d : d₂ ≤ rMax ^ ks.length := (le_max_left _ _).trans ih
      have hih_ac : a₂ + weightTheta x y d * |c₂| ≤ rMax ^ ks.length := (le_max_right _ _).trans ih
      have hsk : branchLip x y d k ≤ rMax := Finset.le_sup' (branchLip x y d) (Finset.mem_univ k)
      have hdk_le : d k ≤ rMax := (le_max_left _ _).trans hsk
      have hack_le : coeffA x k + weightTheta x y d * |coeffC x y d k| ≤ rMax :=
        (le_max_right _ _).trans hsk
      refine max_le ?_ ?_
      · exact mul_le_mul hdk_le hih_d hd₂ hrMax_nonneg
      · have habs : |coeffC x y d k * a₂ + d k * c₂| ≤
            |coeffC x y d k| * a₂ + d k * |c₂| :=
          (abs_add_le _ _).trans
            (by rw [abs_mul, abs_mul, abs_of_nonneg ha₂, abs_of_nonneg (hd_nonneg k)])
        calc coeffA x k * a₂ + weightTheta x y d * |coeffC x y d k * a₂ + d k * c₂|
            ≤ coeffA x k * a₂ + weightTheta x y d * (|coeffC x y d k| * a₂ + d k * |c₂|) :=
              add_le_add_right (mul_le_mul_of_nonneg_left habs hθ.le) _
          _ = (coeffA x k + weightTheta x y d * |coeffC x y d k|) * a₂ +
                d k * (weightTheta x y d * |c₂|) := by ring
          _ ≤ rMax * a₂ + rMax * (weightTheta x y d * |c₂|) :=
              add_le_add (mul_le_mul_of_nonneg_right hack_le ha₂)
                (mul_le_mul_of_nonneg_right hdk_le (mul_nonneg hθ.le (abs_nonneg _)))
          _ = rMax * (a₂ + weightTheta x y d * |c₂|) := by ring
          _ ≤ rMax * rMax ^ ks.length := mul_le_mul_of_nonneg_left hih_ac hrMax_nonneg
  exact (hgen w).trans_eq (by rw [hlen])

/-- Nonnegativity of `iteratedBranchLip`. -/
lemma iteratedBranchLip_nonneg (x y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ}
    (hd_nonneg : ∀ k, 0 ≤ d k) (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) :
    0 ≤ iteratedBranchLip x y d p i :=
  (compD_nonneg x y hd_nonneg _).trans (le_max_left _ _)

/-- Strict contractivity `iteratedBranchLip x y d p i < 1`. -/
lemma iteratedBranchLip_lt_one {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) :
    iteratedBranchLip x y d p i < 1 :=
  (iteratedBranchLip_le_pow hx y hd_nonneg p i).trans_lt
    (pow_lt_one₀ (maxBranchLip_nonneg x y hd_nonneg) (maxBranchLip_lt_one hx y hd_lt)
      (Nat.succ_ne_zero p))

/-- The $(p + 1)$-fold iterated IFS $\mathcal{S}_{p+1}$ is hyperbolic on
`WeightedPlane (weightTheta x y d)`. -/
theorem isHyperbolicIFS_iteratedWeightedMap {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    Dynamics.IsHyperbolicIFS (iteratedWeightedMap x y d p) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  set rMax := Finset.univ.sup' Finset.univ_nonempty (branchLip x y d)
  refine ⟨⟨rMax ^ (p + 1), pow_nonneg (maxBranchLip_nonneg x y hd_nonneg) _⟩,
    Subtype.mk_lt_mk.mpr
      (pow_lt_one₀ (maxBranchLip_nonneg x y hd_nonneg) (maxBranchLip_lt_one hx y hd_lt)
        (Nat.succ_ne_zero p)), fun i ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have h1 := dist_iteratedWeightedMap_le hx y hd_nonneg p i u v
  dsimp only at h1
  exact h1.trans
    (mul_le_mul_of_nonneg_right (iteratedBranchLip_le_pow hx y hd_nonneg p i) dist_nonneg)

private lemma iUnion_listFoldr_image_eq_attractor {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : Fin (m + 2) → X → X} (hw : Dynamics.IsHyperbolicIFS w) :
    ∀ n : ℕ,
      (⋃ α : Fin n → Fin (m + 2),
        ((List.ofFn α).map w).foldr (· ∘ ·) id '' (hw.attractor : Set X)) =
        (hw.attractor : Set X)
  | 0 => by
    ext x
    simp
  | n + 1 => by
    have ih := iUnion_listFoldr_image_eq_attractor hw n
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨α, y, hy, rfl⟩
      rw [List.ofFn_succ, List.map_cons, List.foldr_cons, Function.comp_apply]
      have htail : ((List.ofFn (fun j : Fin n ↦ α j.succ)).map w).foldr (· ∘ ·) id y ∈
          (hw.attractor : Set X) := by
        rw [← ih]
        exact mem_iUnion.mpr ⟨fun j ↦ α j.succ, y, hy, rfl⟩
      exact Dynamics.image_attractor_subset hw (α 0) (mem_image_of_mem _ htail)
    · intro hx
      have hx1 : x ∈ ⋃ k : Fin (m + 2), w k '' (hw.attractor : Set X) := by
        rwa [Dynamics.iUnion_image_attractor hw]
      rw [mem_iUnion] at hx1
      obtain ⟨k, z, hz, rfl⟩ := hx1
      rw [← ih, mem_iUnion] at hz
      obtain ⟨β, y, hy, rfl⟩ := hz
      refine ⟨Fin.cons k β, y, hy, ?_⟩
      simp [List.ofFn_succ]

/-- The $(p + 1)$-fold iterated IFS $\mathcal{S}_{p+1}$ has the exact same attractor
$\mathcal{A}_\mathcal{S}$ as $\mathcal{S}$. -/
theorem attractor_iteratedWeightedMap_eq {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    ((isHyperbolicIFS_iteratedWeightedMap hx y hd_nonneg hd_lt p).attractor :
        Set (WeightedPlane (weightTheta x y d))) =
      ((isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt).attractor :
        Set (WeightedPlane (weightTheta x y d))) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  refine (congr_arg SetLike.coe (Dynamics.eq_attractor_of_iUnion_image_eq
    (isHyperbolicIFS_iteratedWeightedMap hx y hd_nonneg hd_lt p) ?_)).symm
  have hw := isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt
  have hlist : ∀ (l : List (Fin (m + 2))) (u : WeightedPlane (weightTheta x y d)),
      (l.map (weightedAffineMap x y d)).foldr (· ∘ ·) id u =
        Dynamics.WeightedSkewProd.ofProd ((l.map (affineMap x y d)).foldr (· ∘ ·) id u.toProd) := by
    intro l u
    induction l generalizing u with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih]
      rfl
  ext u
  conv_rhs => rw [← iUnion_listFoldr_image_eq_attractor hw (p + 1)]
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, v, hv, rfl⟩
    refine ⟨iteratedWordEquiv m p i, v, hv, ?_⟩
    rw [hlist, ← iteratedAffineMap_eq_foldr]
    rfl
  · rintro ⟨α, v, hv, rfl⟩
    refine ⟨(iteratedWordEquiv m p).symm α, v, hv, ?_⟩
    simp only [iteratedWeightedMap, iteratedAffineMap_eq_foldr, Equiv.apply_symm_apply, hlist]

/-- Every branch fixed point $\gamma_{(k_1, \dots, k_{p+1})}$ of $\mathcal{S}_{p+1}$ lies in the
attractor $\mathcal{A}_\mathcal{S}$. -/
theorem iteratedFixedPoint_mem_attractor {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) (i : Fin (iteratedIndexTail m p + 2)) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p i) :
        WeightedPlane (weightTheta x y d)) ∈
      ((isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt).attractor :
        Set (WeightedPlane (weightTheta x y d))) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  have hattr := attractor_iteratedWeightedMap_eq hx y hd_nonneg hd_lt p
  rw [← hattr]
  let hw : Dynamics.IsHyperbolicIFS (iteratedWeightedMap x y d p) :=
    isHyperbolicIFS_iteratedWeightedMap hx y hd_nonneg hd_lt p
  obtain ⟨u₀, hu₀⟩ := hw.attractor.nonempty
  let r := hw.choose
  have hr_lt : r < 1 := hw.choose_spec.1
  have hlip : ∀ j, LipschitzWith r (iteratedWeightedMap x y d p j) := hw.choose_spec.2
  have hfix : iteratedWeightedMap x y d p i
      (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p i)) =
      Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p i) :=
    congrArg Dynamics.WeightedSkewProd.ofProd
      (iteratedAffineMap_iteratedFixedPoint hx y hd_nonneg hd_lt p i)
  have hiter : ∀ n : ℕ, (iteratedWeightedMap x y d p i)^[n] u₀ ∈ (hw.attractor : Set _) := by
    intro n
    induction n with
    | zero => exact hu₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Dynamics.image_attractor_subset hw i (mem_image_of_mem _ ih)
  have hc : ContractingWith r (iteratedWeightedMap x y d p i) := ⟨hr_lt, hlip i⟩
  have hfp : hc.fixedPoint (iteratedWeightedMap x y d p i) =
      Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p i) :=
    (hc.fixedPoint_unique hfix).symm
  have htend : Tendsto (fun n ↦ (iteratedWeightedMap x y d p i)^[n] u₀) atTop
      (𝓝 (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p i))) :=
    hfp ▸ hc.tendsto_iterate_fixedPoint u₀
  exact hw.attractor.isCompact.isClosed.mem_of_tendsto htend (Eventually.of_forall hiter)

/-- Canonical rhombus covering $\mathcal{C}_{p+1}$ of $G_f$ associated to the $(p + 1)$-fold
iterated system $\mathcal{S}_{p+1}$, using `Tuple.sort` to order its branch Lipschitz
constants. -/
@[expose] noncomputable def iteratedGraphCovering (x y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) (p : ℕ) : Set (ℝ × ℝ) :=
  let σ := Tuple.sort (iteratedBranchLip x y d p)
  ⋃ i : Fin (iteratedIndexTail m p + 2),
    rhombus (weightTheta x y d) (iteratedFixedPoint x y d p (σ i))
      (Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ)
        (Finset.univ.sup' Finset.univ_nonempty
          fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
            weightedRho (weightTheta x y d)
              (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2))) i)

/-- Identification of `iteratedGraphCovering` as the `toProd` image of
`Dynamics.localizationCovering` on `WeightedPlane (weightTheta x y d)`. -/
lemma iteratedGraphCovering_eq_toProd_localizationCovering {x : Fin (m + 3) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 3) → ℝ) (d : Fin (m + 2) → ℝ) (p : ℕ) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    let σ := Tuple.sort (iteratedBranchLip x y d p)
    iteratedGraphCovering x y d p =
      Dynamics.WeightedSkewProd.toProd ''
        Dynamics.localizationCovering
          (fun i : Fin (iteratedIndexTail m p + 2) ↦
            (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p (σ i)) :
              WeightedPlane (weightTheta x y d)))
          (iteratedBranchLip x y d p ∘ σ) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  set σ := Tuple.sort (iteratedBranchLip x y d p)
  have hM : (Finset.univ.sup' Finset.univ_nonempty
      fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
        weightedRho (weightTheta x y d)
          (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2))) =
      Dynamics.fixedPointMaxDist
        (fun i : Fin (iteratedIndexTail m p + 2) ↦
          (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p (σ i)) :
            WeightedPlane (weightTheta x y d))) := by
    rw [Dynamics.fixedPointMaxDist_def]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun q _ ↦ ?_
    simp [weightedRho_eq_weightedSkewDist, Dynamics.WeightedSkewProd.dist_ofProd]
  rw [iteratedGraphCovering]
  rw [hM, Dynamics.localizationCovering_def, image_iUnion]
  refine iUnion_congr fun i ↦ ?_
  have hb := rhombus_eq_toProd_closedBall (weightTheta_pos hx y d)
    (iteratedFixedPoint x y d p (σ i))
    (Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ)
      (Dynamics.fixedPointMaxDist fun j : Fin (iteratedIndexTail m p + 2) ↦
        (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p (σ j)) :
          WeightedPlane (weightTheta x y d))) i)
  dsimp only at hb
  rw [hb]

private theorem attractor_iteratedWeightedMap_subset_localizationCovering {x : Fin (m + 3) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) :
    let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
    let σ := Tuple.sort (iteratedBranchLip x y d p)
    ((isHyperbolicIFS_iteratedWeightedMap hx y hd_nonneg hd_lt p).attractor :
        Set (WeightedPlane (weightTheta x y d))) ⊆
      Dynamics.localizationCovering
        (fun i : Fin (iteratedIndexTail m p + 2) ↦
          (Dynamics.WeightedSkewProd.ofProd (iteratedFixedPoint x y d p (σ i)) :
            WeightedPlane (weightTheta x y d)))
        (iteratedBranchLip x y d p ∘ σ) := by
  dsimp only
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  refine Dynamics.attractor_subset_localizationCovering_perm
    (isHyperbolicIFS_iteratedWeightedMap hx y hd_nonneg hd_lt p)
    (fun i ↦ congrArg Dynamics.WeightedSkewProd.ofProd
      (iteratedAffineMap_iteratedFixedPoint hx y hd_nonneg hd_lt p i))
    (fun i ↦ iteratedBranchLip_nonneg x y hd_nonneg p i)
    (fun i ↦ iteratedBranchLip_lt_one hx y hd_nonneg hd_lt p i)
    (fun i u v ↦ ?_)
    (Tuple.sort (iteratedBranchLip x y d p))
    (Tuple.monotone_sort (iteratedBranchLip x y d p))
  have hlip := dist_iteratedWeightedMap_le hx y hd_nonneg p i u v
  dsimp only at hlip
  exact hlip

/-- **Remark 3.3 (Inclusion)**: For every $p \in \mathbb{N}$, the graph $G_f$ is contained in
the $(p + 1)$-th iterated rhombus covering $\mathcal{C}_{p+1}$. -/
theorem graphAffineFIF_subset_iteratedGraphCovering {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) :
    graphAffineFIF hx y hd_nonneg hd_lt ⊆ iteratedGraphCovering x y d p := by
  have h1 := toProd_image_attractor_eq_graphAffineFIF hx y hd_nonneg hd_lt
  have h2 := iteratedGraphCovering_eq_toProd_localizationCovering hx y d p
  have h3 := attractor_iteratedWeightedMap_eq hx y hd_nonneg hd_lt p
  have h4 := attractor_iteratedWeightedMap_subset_localizationCovering hx y hd_nonneg hd_lt p
  dsimp only at h1 h2 h3 h4
  rw [← h1, h2, ← h3]
  exact image_mono h4

private lemma lipschitzWith_toProd {θ : ℝ} (hθ : 0 < θ) :
    let : Fact (0 < θ) := ⟨hθ⟩
    LipschitzWith ⟨max 1 θ⁻¹, zero_le_one.trans (le_max_left _ _)⟩
      (Dynamics.WeightedSkewProd.toProd : WeightedPlane θ → ℝ × ℝ) := by
  dsimp only
  let : Fact (0 < θ) := ⟨hθ⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Prod.dist_eq, Dynamics.WeightedSkewProd.dist_eq, Dynamics.weightedSkewDist_apply,
    Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · calc |u.toProd.1 - v.toProd.1|
        ≤ |u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2| :=
          le_add_of_nonneg_right (mul_nonneg hθ.le (abs_nonneg _))
      _ = 1 * (|u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2|) := (one_mul _).symm
      _ ≤ max 1 θ⁻¹ * (|u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (add_nonneg (abs_nonneg _) (mul_nonneg hθ.le (abs_nonneg _)))
  · calc |u.toProd.2 - v.toProd.2|
        = θ⁻¹ * (θ * |u.toProd.2 - v.toProd.2|) := by field_simp [hθ.ne']
      _ ≤ θ⁻¹ * (|u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
            (inv_nonneg.mpr hθ.le)
      _ ≤ max 1 θ⁻¹ * (|u.toProd.1 - v.toProd.1| + θ * |u.toProd.2 - v.toProd.2|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (add_nonneg (abs_nonneg _) (mul_nonneg hθ.le (abs_nonneg _)))

/-- **Remark 3.3 (Hausdorff convergence)**: As $p \to \infty$, the iterated rhombus coverings
$\mathcal{C}_{p+1}$ converge to the graph $G_f$ in the Hausdorff–Pompeiu metric:
$$\lim_{p\to\infty} h(\mathcal{C}_{p+1}, G_f) = 0.$$ -/
theorem tendsto_hausdorffDist_iteratedGraphCovering {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) :
    Tendsto
      (fun p : ℕ ↦ hausdorffDist (iteratedGraphCovering x y d p)
        (graphAffineFIF hx y hd_nonneg hd_lt))
      atTop (𝓝 0) := by
  let : Fact (0 < weightTheta x y d) := ⟨weightTheta_pos hx y d⟩
  let hwBase := isHyperbolicIFS_weightedAffineMap hx y hd_nonneg hd_lt
  let A : Set (WeightedPlane (weightTheta x y d)) := (hwBase.attractor : Set _)
  have hA_compact : IsCompact A := hwBase.attractor.isCompact
  have hA_ne : A.Nonempty := hwBase.attractor.nonempty
  set rMax := Finset.univ.sup' Finset.univ_nonempty (branchLip x y d)
  let γ : ∀ p : ℕ, Fin (iteratedIndexTail m p + 2) → WeightedPlane (weightTheta x y d) :=
    fun p i ↦ Dynamics.WeightedSkewProd.ofProd
      (iteratedFixedPoint x y d p (Tuple.sort (iteratedBranchLip x y d p) i))
  let s : ∀ p : ℕ, Fin (iteratedIndexTail m p + 2) → ℝ :=
    fun p ↦ iteratedBranchLip x y d p ∘ Tuple.sort (iteratedBranchLip x y d p)
  have hA_sub : ∀ p : ℕ, A ⊆ Dynamics.localizationCovering (γ p) (s p) := by
    intro p
    have hattr := attractor_iteratedWeightedMap_eq hx y hd_nonneg hd_lt p
    have hsub := attractor_iteratedWeightedMap_subset_localizationCovering hx y hd_nonneg hd_lt p
    dsimp only at hattr hsub
    exact hattr.symm.trans_subset hsub
  have hr_tendsto : Tendsto (fun p : ℕ ↦ rMax ^ (p + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (maxBranchLip_nonneg x y hd_nonneg) (maxBranchLip_lt_one hx y hd_lt)).comp
      (tendsto_add_atTop_nat 1)
  have htend_wp :
      Tendsto (fun p : ℕ ↦ hausdorffDist (Dynamics.localizationCovering (γ p) (s p)) A)
        atTop (𝓝 0) :=
    Dynamics.tendsto_hausdorffDist_localizationCovering_attractor
      hA_compact.isBounded
      (fun p i ↦ iteratedFixedPoint_mem_attractor hx y hd_nonneg hd_lt p _)
      (fun p i ↦ iteratedBranchLip_nonneg x y hd_nonneg p _)
      (fun p ↦ Tuple.monotone_sort (iteratedBranchLip x y d p))
      hA_sub
      (fun p ↦ pow_nonneg (maxBranchLip_nonneg x y hd_nonneg) _)
      (fun p ↦ pow_lt_one₀ (maxBranchLip_nonneg x y hd_nonneg) (maxBranchLip_lt_one hx y hd_lt)
        (Nat.succ_ne_zero p))
      (fun p i ↦ iteratedBranchLip_le_pow hx y hd_nonneg p _)
      hr_tendsto
  have htoProd_lip := lipschitzWith_toProd (weightTheta_pos hx y d)
  dsimp only at htoProd_lip
  set L : ℝ≥0 := ⟨max 1 (weightTheta x y d)⁻¹, zero_le_one.trans (le_max_left _ _)⟩
  have hle : ∀ p : ℕ,
      hausdorffDist (iteratedGraphCovering x y d p) (graphAffineFIF hx y hd_nonneg hd_lt) ≤
        L * hausdorffDist (Dynamics.localizationCovering (γ p) (s p)) A := by
    intro p
    have hcov_eq := iteratedGraphCovering_eq_toProd_localizationCovering hx y d p
    have hg_eq := toProd_image_attractor_eq_graphAffineFIF hx y hd_nonneg hd_lt
    dsimp only at hcov_eq hg_eq
    rw [hcov_eq, ← hg_eq]
    have hcov_ne : (Dynamics.localizationCovering (γ p) (s p)).Nonempty :=
      Dynamics.nonempty_localizationCovering (γ p)
        (fun i ↦ iteratedBranchLip_nonneg x y hd_nonneg p _)
        (fun i ↦ iteratedBranchLip_lt_one hx y hd_nonneg hd_lt p _)
    set R := Dynamics.fixedPointMaxDist (γ p) * s p (Fin.last (iteratedIndexTail m p + 1)) *
      (1 + s p (Fin.last (iteratedIndexTail m p)).castSucc) /
      (1 - s p (Fin.last (iteratedIndexTail m p)).castSucc *
        s p (Fin.last (iteratedIndexTail m p + 1)))
    have hle_ed : hausdorffEDist (Dynamics.localizationCovering (γ p) (s p)) A ≤
        ENNReal.ofReal R := by
      refine hausdorffEDist_le_of_mem_edist ?_ ?_
      · intro u hu
        rw [Dynamics.mem_localizationCovering_iff] at hu
        obtain ⟨i, hui⟩ := hu
        refine ⟨γ p i, iteratedFixedPoint_mem_attractor hx y hd_nonneg hd_lt p _, ?_⟩
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (hui.trans (Dynamics.localizationBallRadius_le_uniform
            (fun j ↦ iteratedBranchLip_nonneg x y hd_nonneg p _)
            (fun j ↦ iteratedBranchLip_lt_one hx y hd_nonneg hd_lt p _)
            (Tuple.monotone_sort (iteratedBranchLip x y d p))
            (Dynamics.fixedPointMaxDist_nonneg _) i))
      · intro u hu
        exact ⟨u, hA_sub p hu, by simp⟩
    have hfin : hausdorffEDist (Dynamics.localizationCovering (γ p) (s p)) A ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ed
    exact htoProd_lip.hausdorffDist_image_le hcov_ne hA_ne hfin
  have hlim_L :
      Tendsto (fun p : ℕ ↦ (L : ℝ) * hausdorffDist (Dynamics.localizationCovering (γ p) (s p)) A)
        atTop (𝓝 0) := by
    simpa using htend_wp.const_mul (L : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_L
    (fun _ ↦ hausdorffDist_nonneg) hle

end IteratedSystemsAndConvergence

section IteratedRangeBounds

open Set Metric
open scoped NNReal

variable {m : ℕ}

/-- Iterated lower range bound $A_{p+1}$ obtained by applying Theorem 3.2 to the $(p + 1)$-fold
iterated system $\mathcal{S}_{p+1}$ (used in Section 4 for $p + 1 \in \{1, \dots, 5\}$). -/
@[expose] noncomputable def iteratedRangeLowerBound (x y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) (p : ℕ) : ℝ :=
  let σ := Tuple.sort (iteratedBranchLip x y d p)
  let M := Finset.univ.sup' Finset.univ_nonempty
    fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
      weightedRho (weightTheta x y d)
        (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2))
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (iteratedIndexTail m p + 2) ↦
    (iteratedFixedPoint x y d p (σ i)).2 -
      Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i / weightTheta x y d

/-- Iterated upper range bound $B_{p+1}$ obtained by applying Theorem 3.2 to the $(p + 1)$-fold
iterated system $\mathcal{S}_{p+1}$ (used in Section 4 for $p + 1 \in \{1, \dots, 5\}$). -/
@[expose] noncomputable def iteratedRangeUpperBound (x y : Fin (m + 3) → ℝ)
    (d : Fin (m + 2) → ℝ) (p : ℕ) : ℝ :=
  let σ := Tuple.sort (iteratedBranchLip x y d p)
  let M := Finset.univ.sup' Finset.univ_nonempty
    fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
      weightedRho (weightTheta x y d)
        (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2))
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (iteratedIndexTail m p + 2) ↦
    (iteratedFixedPoint x y d p (σ i)).2 +
      Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i / weightTheta x y d

/-- **Theorem 3.2 for iterated systems $\mathcal{S}_{p+1}$**: For every $p \in \mathbb{N}$,
$$\mathrm{Im}(f) \subseteq [\mathrm{iteratedRangeLowerBound}\ x\ y\ d\ p,\
\mathrm{iteratedRangeUpperBound}\ x\ y\ d\ p].$$ -/
theorem image_affineFIF_subset_iterated_Icc {x : Fin (m + 3) → ℝ} (hx : StrictMono x)
    (y : Fin (m + 3) → ℝ) {d : Fin (m + 2) → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_lt : ∀ k, d k < 1) (p : ℕ) :
    affineFIF hx y hd_nonneg hd_lt '' Icc (x 0) (x (Fin.last (m + 2))) ⊆
      Icc (iteratedRangeLowerBound x y d p) (iteratedRangeUpperBound x y d p) := by
  rintro _ ⟨t, ht, rfl⟩
  have hpt : (t, affineFIF hx y hd_nonneg hd_lt t) ∈ iteratedGraphCovering x y d p :=
    graphAffineFIF_subset_iteratedGraphCovering hx y hd_nonneg hd_lt p ⟨t, ht, rfl⟩
  rw [iteratedGraphCovering, mem_iUnion] at hpt
  obtain ⟨i, hi⟩ := hpt
  set σ := Tuple.sort (iteratedBranchLip x y d p)
  set M := Finset.univ.sup' Finset.univ_nonempty
    fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
      weightedRho (weightTheta x y d)
        (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2))
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ weightedRho (weightTheta x y d)
        (iteratedFixedPoint x y d p (σ 0)) (iteratedFixedPoint x y d p (σ 0)) :=
      (weightedRho_self _ _).ge
    exact h0.trans (Finset.le_sup'
      (fun q : Fin (iteratedIndexTail m p + 2) × Fin (iteratedIndexTail m p + 2) ↦
        weightedRho (weightTheta x y d)
          (iteratedFixedPoint x y d p (σ q.1)) (iteratedFixedPoint x y d p (σ q.2)))
      (Finset.mem_univ (0, 0)))
  have hr_nonneg : 0 ≤ Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i :=
    Dynamics.localizationBallRadius_nonneg
      (fun j ↦ iteratedBranchLip_nonneg x y hd_nonneg p (σ j))
      (fun j ↦ iteratedBranchLip_lt_one hx y hd_nonneg hd_lt p (σ j)) hM_nonneg i
  have hθ : 0 < weightTheta x y d := weightTheta_pos hx y d
  rw [mem_rhombus_iff] at hi
  have hv : weightTheta x y d * |(iteratedFixedPoint x y d p (σ i)).2 -
      affineFIF hx y hd_nonneg hd_lt t| ≤
      Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i := by
    linarith [abs_nonneg ((iteratedFixedPoint x y d p (σ i)).1 - t)]
  have habs : |affineFIF hx y hd_nonneg hd_lt t - (iteratedFixedPoint x y d p (σ i)).2| ≤
      Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i / weightTheta x y d := by
    rw [abs_sub_comm, le_div_iff₀ hθ]
    linarith
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  rw [mem_Icc, iteratedRangeLowerBound, iteratedRangeUpperBound]
  refine ⟨?_, ?_⟩
  · exact (Finset.inf'_le
      (fun j : Fin (iteratedIndexTail m p + 2) ↦
        (iteratedFixedPoint x y d p (σ j)).2 -
          Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M j / weightTheta x y d)
      (Finset.mem_univ i)).trans (by linarith)
  · exact (by linarith : affineFIF hx y hd_nonneg hd_lt t ≤
      (iteratedFixedPoint x y d p (σ i)).2 +
        Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M i /
          weightTheta x y d).trans
      (Finset.le_sup'
        (fun j : Fin (iteratedIndexTail m p + 2) ↦
          (iteratedFixedPoint x y d p (σ j)).2 +
            Dynamics.localizationBallRadius (iteratedBranchLip x y d p ∘ σ) M j /
              weightTheta x y d)
        (Finset.mem_univ i))

end IteratedRangeBounds

end Papers.arxiv_2311_09515
