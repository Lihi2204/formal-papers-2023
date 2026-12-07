module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Théo Guyard, Gilles Monnoyer, Clément Elvira, Cédric Herzet,
"Safe Peeling for L0-Regularized Least-Squares with supplementary material",
arXiv:2302.14471 (v4), https://arxiv.org/abs/2302.14471. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_14471.Defs

/-!
# Branch-and-Bound Relaxation & Scalar Convex Conjugates

Pruning criteria, convex relaxation of the $\ell_0$-norm on box-constrained node subproblems,
quadratic Fenchel–Young duality, and the two scalar convex conjugate formulas from Appendix B of
Guyard, Monnoyer, Elvira, and Herzet (`arXiv:2302.14471v4`).

## Main declarations
- `BnbNode.IsChildOf.isDescendantOf`, `BnbNode.IsDescendantOf.feasibleSet_subset`: tree descent
  inclusions $\mathcal{X}^{\nu'} \subseteq \mathcal{X}^\nu$.
- `pruning_criterion`, `relaxed_pruning_criterion`: branch-and-bound pruning implications.
- `box_equivalence_of_minimizers_subset`: equivalence of Big-$M$ box restriction.
- `l0Norm_ge_convex_relaxation`, `nodeRelaxedVal_le_nodeBoxPrimalVal`,
  `nodeRelaxedVal_mono_box`: convex lower bound $r^\nu(\mathbf{l}, \mathbf{u}) \le
  p^\nu(\mathbf{l}, \mathbf{u})$ and monotonicity under box tightening.
- `scalarConj_indicator_Icc_add_const`, `scalarConj_indicator_Icc_piecewiseLinear`: closed-form
  convex conjugates for node-constrained coordinates.
- `quadratic_fenchel_young`, `inner_mulVecEuclid_eq_sum`: quadratic and matrix adjoint duality
  identities.

## Source correspondence
- `sections/bnb.tex`, `sections/peeling.tex`, `sections/app_proof.tex`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_14471

section TreeStructure

variable {n : ℕ}

lemma BnbNode.disjoint_zeroSet_freeSet (nu : BnbNode n) : Disjoint nu.zeroSet nu.freeSet := by
  rw [Finset.disjoint_left]
  intro i hi0 hif
  exact (BnbNode.mem_freeSet.mp hif).1 hi0

lemma BnbNode.disjoint_oneSet_freeSet (nu : BnbNode n) : Disjoint nu.oneSet nu.freeSet := by
  rw [Finset.disjoint_left]
  intro i hi1 hif
  exact (BnbNode.mem_freeSet.mp hif).2 hi1

lemma BnbNode.union_sets_eq_univ (nu : BnbNode n) :
    nu.zeroSet ∪ nu.oneSet ∪ nu.freeSet = Finset.univ := by
  ext i
  simp only [BnbNode.freeSet_def nu, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  tauto

lemma BnbNode.IsChildOf.isDescendantOf {nu' nu : BnbNode n} (h : nu'.IsChildOf nu) :
    nu'.IsDescendantOf nu := by
  rcases h with ⟨b, _, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · exact ⟨h0 ▸ Finset.subset_insert b nu.zeroSet, h1 ▸ Finset.Subset.rfl⟩
  · exact ⟨h0 ▸ Finset.Subset.rfl, h1 ▸ Finset.subset_insert b nu.oneSet⟩

lemma BnbNode.IsDescendantOf.feasibleSet_subset {nu' nu : BnbNode n}
    (h : nu'.IsDescendantOf nu) :
    nu'.feasibleSet ⊆ nu.feasibleSet := by
  intro x hx
  rcases hx with ⟨hx0, hx1⟩
  exact ⟨fun i hi ↦ hx0 i (h.1 hi), fun i hi ↦ hx1 i (h.2 hi)⟩

end TreeStructure

section PruningAndRelaxation

variable {m n : ℕ}

/-- Any feasible point provides an upper bound $\mathrm{P}(\mathbf{x}) \ge p^\star$
(`sections/bnb.tex`). -/
theorem primalObj_ge_primalOptVal (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    primalOptVal A y lam ≤ (primalObj A y lam x : EReal) :=
  sInf_le ⟨x, rfl⟩

/-- Exact node pruning criterion: if $\bar{p} \ge p^\star$ and $p^\nu > \bar{p}$, then
$\mathcal{X}^\nu \cap \mathcal{X}^\star = \emptyset$
(`sections/bnb.tex`). -/
theorem pruning_criterion {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ}
    (hpBar : primalOptVal A y lam ≤ (pBar : EReal))
    (hprune : (pBar : EReal) < nodePrimalVal nu A y lam) :
    nu.feasibleSet ∩ minimizerSet A y lam = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxnu hxmin
  have hle_opt : (primalObj A y lam x : EReal) ≤ primalOptVal A y lam := by
    apply le_sInf
    rintro _ ⟨z, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hxmin z)
  have hnu_le : nodePrimalVal nu A y lam ≤ (primalObj A y lam x : EReal) := by
    have hval : nodePrimalFun nu A y lam x = (primalObj A y lam x : EReal) := by
      simp [nodePrimalFun_def, hxnu]
    calc
      nodePrimalVal nu A y lam ≤ nodePrimalFun nu A y lam x := sInf_le ⟨x, rfl⟩
      _ = (primalObj A y lam x : EReal) := hval
  exact not_lt_of_ge (le_trans (le_trans hnu_le hle_opt) hpBar) hprune

/-- Relaxed node pruning criterion: if $r^\nu \le p^\nu$ and $r^\nu > \bar{p} \ge p^\star$, then
$\mathcal{X}^\nu \cap \mathcal{X}^\star = \emptyset$
(`sections/bnb.tex`). -/
theorem relaxed_pruning_criterion {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} {rBound : EReal}
    (hr : rBound ≤ nodePrimalVal nu A y lam)
    (hpBar : primalOptVal A y lam ≤ (pBar : EReal))
    (hprune : (pBar : EReal) < rBound) :
    nu.feasibleSet ∩ minimizerSet A y lam = ∅ :=
  pruning_criterion hpBar (lt_of_lt_of_le hprune hr)

/-- Big-$M$ box restriction preserves the optimal value when all global minimizers lie inside
$[\mathbf{l}, \mathbf{u}]$ (`sections/bnb.tex`). -/
theorem box_equivalence_of_minimizers_subset {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam : ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    (hsub : minimizerSet A y lam ⊆ Set.Icc l u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ minimizerSet A y lam) :
    sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
      (primalObj A y lam x : EReal) + indicator (x ∈ Set.Icc l u)) =
      primalOptVal A y lam := by
  apply le_antisymm
  · have hxbox : xStar ∈ Set.Icc l u := hsub hxStar
    have h1 :
        sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
          (primalObj A y lam x : EReal) + indicator (x ∈ Set.Icc l u)) ≤
          (primalObj A y lam xStar : EReal) := by
      calc
        sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
            (primalObj A y lam x : EReal) + indicator (x ∈ Set.Icc l u)) ≤
          (primalObj A y lam xStar : EReal) + indicator (xStar ∈ Set.Icc l u) :=
            sInf_le ⟨xStar, rfl⟩
        _ = (primalObj A y lam xStar : EReal) := by simp [hxbox]
    have h2 : (primalObj A y lam xStar : EReal) ≤ primalOptVal A y lam := by
      apply le_sInf
      rintro _ ⟨z, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hxStar z)
    exact le_trans h1 h2
  · apply le_sInf
    rintro _ ⟨x, rfl⟩
    calc
      primalOptVal A y lam ≤ (primalObj A y lam x : EReal) := primalObj_ge_primalOptVal A y lam x
      _ = (primalObj A y lam x : EReal) + 0 := (add_zero _).symm
      _ ≤ (primalObj A y lam x : EReal) + indicator (x ∈ Set.Icc l u) :=
          add_le_add_right (indicator_nonneg _) _

/-- Scalar convex lower bound on the $\ell_0$ indicator over $[l, u]$ with $l \le x \le u$,
using Lean's division convention $0 / 0 = 0$ (`sections/bnb.tex`). -/
lemma coord_l0_relaxation_le {l u x : ℝ} (hlx : l ≤ x) (hxu : x ≤ u) :
    posPart x / u - posPart (-x) / l ≤ if x ≠ 0 then (1 : ℝ) else 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hpos1 : posPart x = 0 := posPart_of_nonpos (le_of_lt hneg)
    have hpos2 : posPart (-x) = -x := posPart_neg_of_nonpos (le_of_lt hneg)
    have hl_neg : l < 0 := lt_of_le_of_lt hlx hneg
    have hdiv : -((-x) / l) ≤ 1 := by
      rw [neg_div, neg_neg, div_le_iff_of_neg hl_neg]
      linarith
    simp only [hpos1, zero_div, zero_sub, hpos2, ne_of_lt hneg, ne_eq, not_false_eq_true,
      ↓reduceIte]
    exact hdiv
  · simp
  · have hpos1 : posPart x = x := posPart_of_nonneg (le_of_lt hpos)
    have hpos2 : posPart (-x) = 0 := posPart_neg_of_nonneg (le_of_lt hpos)
    have hu_pos : 0 < u := lt_of_lt_of_le hpos hxu
    simp only [hpos1, hpos2, zero_div, sub_zero, ne_of_gt hpos, ne_eq, not_false_eq_true,
      ↓reduceIte]
    exact (div_le_one hu_pos).mpr hxu

/-- Convex lower bound on the $\ell_0$-norm over $\mathcal{X}^\nu \cap [\mathbf{l}, \mathbf{u}]$
(`sections/bnb.tex`). -/
theorem l0Norm_ge_convex_relaxation {nu : BnbNode n} {l u x : EuclideanSpace ℝ (Fin n)}
    (hxnu : x ∈ nu.feasibleSet) (hxbox : x ∈ Set.Icc l u) :
    (nu.oneSet.card : ℝ) +
        ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) ≤
      (EuclideanSpace.l0Norm x : ℝ) := by
  classical
  have hl0_eq :
      (EuclideanSpace.l0Norm x : ℝ) =
        ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.l0Norm_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hl0_eq]
  have hsplit :
      (∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0) =
        (∑ i ∈ nu.zeroSet, if x i ≠ 0 then (1 : ℝ) else 0) +
        (∑ i ∈ nu.oneSet, if x i ≠ 0 then (1 : ℝ) else 0) +
        (∑ i ∈ nu.freeSet, if x i ≠ 0 then (1 : ℝ) else 0) := by
    rw [← nu.union_sets_eq_univ]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨nu.disjoint_zeroSet_freeSet, nu.disjoint_oneSet_freeSet⟩)]
    rw [Finset.sum_union nu.disjoint]
  rw [hsplit]
  have hzero_sum : (∑ i ∈ nu.zeroSet, if x i ≠ 0 then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [hxnu.1 i hi]
  have hone_sum : (∑ i ∈ nu.oneSet, if x i ≠ 0 then (1 : ℝ) else 0) = (nu.oneSet.card : ℝ) := by
    have h1 : ∀ i ∈ nu.oneSet, (if x i ≠ 0 then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
      simp [hxnu.2 i hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hzero_sum, hone_sum, zero_add]
  gcongr with i hi
  exact coord_l0_relaxation_le (hxbox.1 i) (hxbox.2 i)

/-- Pointwise dominance $\mathrm{R}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u}) \le
\mathrm{P}^\nu(\mathbf{x}; \mathbf{l}, \mathbf{u})$ for $\lambda \ge 0$
(`sections/bnb.tex`). -/
theorem nodeRelaxedFun_le_nodeBoxPrimalFun {nu : BnbNode n} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxedFun nu A y lam l u x ≤ nodeBoxPrimalFun nu A y lam l u x := by
  by_cases hxnu : x ∈ nu.feasibleSet
  · by_cases hxbox : x ∈ Set.Icc l u
    · have hl0 := l0Norm_ge_convex_relaxation hxnu hxbox
      have hreal :
          (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 +
              lam * ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) +
              lam * (nu.oneSet.card : ℝ) ≤
            primalObj A y lam x := by
        rw [primalObj_def]
        have hmul :
            lam * ((nu.oneSet.card : ℝ) +
                ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i)) ≤
              lam * (EuclideanSpace.l0Norm x : ℝ) :=
          mul_le_mul_of_nonneg_left hl0 hlam
        linarith
      have hzero : indicator (∀ i ∈ nu.zeroSet, x i = 0) = 0 := indicator_of_true hxnu.1
      simp only [nodeRelaxedFun_def, nodeBoxPrimalFun_def, nodePrimalFun_def,
        hzero, indicator_of_true hxbox, indicator_of_true hxnu, add_zero]
      exact EReal.coe_le_coe_iff.mpr hreal
    · have htop : nodeBoxPrimalFun nu A y lam l u x = ⊤ := by
        rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_true hxnu, add_zero,
          indicator_of_false hxbox]
        exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
      rw [htop]
      exact le_top
  · have htop : nodeBoxPrimalFun nu A y lam l u x = ⊤ := by
      rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_false hxnu,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.top_add_of_ne_bot (by
        by_cases hxbox : x ∈ Set.Icc l u <;> simp [hxbox])
    rw [htop]
    exact le_top

/-- The convex relaxation value $r^\nu(\mathbf{l}, \mathbf{u})$ is a valid lower bound on
$p^\nu(\mathbf{l}, \mathbf{u})$ (`sections/bnb.tex`). -/
theorem nodeRelaxedVal_le_nodeBoxPrimalVal {nu : BnbNode n} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    (l u : EuclideanSpace ℝ (Fin n)) :
    nodeRelaxedVal nu A y lam l u ≤ nodeBoxPrimalVal nu A y lam l u := by
  apply le_sInf
  rintro _ ⟨x, rfl⟩
  exact le_trans (sInf_le ⟨x, rfl⟩)
    (nodeRelaxedFun_le_nodeBoxPrimalFun A y hlam l u x)

/-- Tightening the box bounds $[\mathbf{l}', \mathbf{u}'] \subseteq [\mathbf{l}, \mathbf{u}]$
with $\mathbf{l} \le \mathbf{l}' \le \mathbf{0} \le \mathbf{u}' \le \mathbf{u}$ increases the
convex relaxation lower bound $r^\nu(\mathbf{l}, \mathbf{u}) \le r^\nu(\mathbf{l}', \mathbf{u}')$
(`sections/peeling.tex`). -/
theorem nodeRelaxedVal_mono_box {nu : BnbNode n} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 ≤ lam)
    {l u l' u' : EuclideanSpace ℝ (Fin n)}
    (hll' : l ≤ l') (hl' : l' ≤ 0) (hu' : 0 ≤ u') (hu'u : u' ≤ u) :
    nodeRelaxedVal nu A y lam l u ≤ nodeRelaxedVal nu A y lam l' u' := by
  apply le_sInf
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hx0 : ∀ i ∈ nu.zeroSet, x i = 0
  · by_cases hxbox' : x ∈ Set.Icc l' u'
    · have hxbox : x ∈ Set.Icc l u := ⟨le_trans hll' hxbox'.1, le_trans hxbox'.2 hu'u⟩
      have hsum :
          ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) ≤
            ∑ i ∈ nu.freeSet, (posPart (x i) / u' i - posPart (-x i) / l' i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : posPart (x i) / u i ≤ posPart (x i) / u' i := by
          rcases eq_or_lt_of_le (hu' i) with hu'_zero | hu'_pos
          · have hu'_eq : u' i = 0 := by simpa using hu'_zero.symm
            have hxi_le : x i ≤ 0 := by simpa [hu'_eq] using hxbox'.2 i
            simp [posPart_of_nonpos hxi_le]
          · exact div_le_div_of_nonneg_left (posPart_nonneg _) hu'_pos (hu'u i)
        have h2 : -(posPart (-x i) / l i) ≤ -(posPart (-x i) / l' i) := by
          rcases eq_or_lt_of_le (hl' i) with hl'_zero | hl'_neg
          · have hl'_eq : l' i = 0 := by simpa using hl'_zero
            have hxi_ge : 0 ≤ x i := by simpa [hl'_eq] using hxbox'.1 i
            simp [posPart_neg_of_nonneg hxi_ge]
          · have hpos_le : posPart (-x i) / (-l i) ≤ posPart (-x i) / (-l' i) :=
              div_le_div_of_nonneg_left (posPart_nonneg _) (neg_pos.mpr hl'_neg)
                (neg_le_neg (hll' i))
            simpa [div_neg] using hpos_le
        linarith
      have hreal :
          (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 +
              lam * ∑ i ∈ nu.freeSet, (posPart (x i) / u i - posPart (-x i) / l i) +
              lam * (nu.oneSet.card : ℝ) ≤
            (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 +
              lam * ∑ i ∈ nu.freeSet, (posPart (x i) / u' i - posPart (-x i) / l' i) +
              lam * (nu.oneSet.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsum hlam
        linarith
      have hzero : indicator (∀ i ∈ nu.zeroSet, x i = 0) = 0 := indicator_of_true hx0
      calc
        nodeRelaxedVal nu A y lam l u ≤ nodeRelaxedFun nu A y lam l u x := sInf_le ⟨x, rfl⟩
        _ ≤ nodeRelaxedFun nu A y lam l' u' x := by
            simp only [nodeRelaxedFun_def, hzero, indicator_of_true hxbox,
              indicator_of_true hxbox', add_zero]
            exact EReal.coe_le_coe_iff.mpr hreal
    · have htop : nodeRelaxedFun nu A y lam l' u' x = ⊤ := by
        rw [nodeRelaxedFun_def, indicator_of_true hx0, add_zero, indicator_of_false hxbox']
        exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)
      rw [htop]
      exact le_top
  · have htop : nodeRelaxedFun nu A y lam l' u' x = ⊤ := by
      rw [nodeRelaxedFun_def, indicator_of_false hx0,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact EReal.top_add_of_ne_bot (by
        by_cases hxbox' : x ∈ Set.Icc l' u' <;> simp [hxbox'])
    rw [htop]
    exact le_top

end PruningAndRelaxation

section ScalarConjugates

/-- Convex conjugate of $g(x) = b + \eta(x \in [l, u])$ for $l \le u$
(`sections/app_proof.tex`). -/
theorem scalarConj_indicator_Icc_add_const {b l u : ℝ} (hlu : l ≤ u) (v : ℝ) :
    scalarConj (fun x : ℝ ↦ (b : EReal) + indicator (x ∈ Set.Icc l u)) v =
      ((u * posPart v - l * posPart (-v) - b : ℝ) : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ Set.Icc l u
    · simp only [hx, indicator_of_true, add_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases le_total 0 v with hv | hv
      · rw [posPart_of_nonneg hv, posPart_neg_of_nonneg hv]
        have hvx : v * x ≤ u * v := by
          rw [mul_comm u v]
          exact mul_le_mul_of_nonneg_left hx.2 hv
        linarith
      · rw [posPart_of_nonpos hv, posPart_neg_of_nonpos hv]
        have hvx : v * x ≤ l * v := by
          have := mul_le_mul_of_nonpos_right hx.1 hv
          linarith
        linarith
    · simp [hx]
  · rcases le_total 0 v with hv | hv
    · have hu_mem : u ∈ Set.Icc l u := ⟨hlu, le_rfl⟩
      calc
        ((u * posPart v - l * posPart (-v) - b : ℝ) : EReal) =
            ((v * u : ℝ) : EReal) - ((b : EReal) + indicator (u ∈ Set.Icc l u)) := by
          rw [posPart_of_nonneg hv, posPart_neg_of_nonneg hv]
          simp only [hu_mem, indicator_of_true, add_zero, ← EReal.coe_sub]
          congr 1
          ring
        _ ≤ scalarConj (fun x : ℝ ↦ (b : EReal) + indicator (x ∈ Set.Icc l u)) v :=
            le_sSup ⟨u, rfl⟩
    · have hl_mem : l ∈ Set.Icc l u := ⟨le_rfl, hlu⟩
      calc
        ((u * posPart v - l * posPart (-v) - b : ℝ) : EReal) =
            ((v * l : ℝ) : EReal) - ((b : EReal) + indicator (l ∈ Set.Icc l u)) := by
          rw [posPart_of_nonpos hv, posPart_neg_of_nonpos hv]
          simp only [hl_mem, indicator_of_true, add_zero, ← EReal.coe_sub]
          congr 1
          ring
        _ ≤ scalarConj (fun x : ℝ ↦ (b : EReal) + indicator (x ∈ Set.Icc l u)) v :=
            le_sSup ⟨l, rfl⟩

/-- Auxiliary bound for one-sided linear maximization over $[0, \mu]$ with $\mu \ge 0$ and
$a \ge 0$ (`sections/app_proof.tex`). -/
lemma one_sided_conj_le {a mu beta x : ℝ} (ha : 0 ≤ a) (hmu : 0 ≤ mu)
    (hx0 : 0 ≤ x) (hxmu : x ≤ mu) :
    beta * x - (a / mu) * x ≤ posPart (mu * beta - a) := by
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · have hx_zero : x = 0 := le_antisymm hxmu hx0
    subst hx_zero
    simp [posPart_of_nonpos (neg_nonpos.mpr ha)]
  · have hstep : beta * x - (a / mu) * x = (x / mu) * (mu * beta - a) := by
      field_simp [ne_of_gt hmu_pos]
    rw [hstep]
    have hxdiv_nonneg : 0 ≤ x / mu := div_nonneg hx0 hmu
    have hxdiv_le_one : x / mu ≤ 1 := (div_le_one hmu_pos).mpr hxmu
    calc
      (x / mu) * (mu * beta - a) ≤ (x / mu) * posPart (mu * beta - a) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hxdiv_nonneg
      _ ≤ 1 * posPart (mu * beta - a) :=
        mul_le_mul_of_nonneg_right hxdiv_le_one (posPart_nonneg _)
      _ = posPart (mu * beta - a) := one_mul _

/-- Convex conjugate of
$g(x) = \eta(x \in [l, u]) + \frac{a}{u}[x]_+ - \frac{a}{l}[-x]_+$ for $a \ge 0$ and
$l \le 0 \le u$, with convention $0 / 0 = 0$
(`sections/app_proof.tex`). -/
theorem scalarConj_indicator_Icc_piecewiseLinear {a l u : ℝ}
    (ha : 0 ≤ a) (hl : l ≤ 0) (hu : 0 ≤ u) (v : ℝ) :
    scalarConj (fun x : ℝ ↦
      indicator (x ∈ Set.Icc l u) +
        (((a / u) * posPart x - (a / l) * posPart (-x) : ℝ) : EReal)) v =
      ((posPart (u * v - a) + posPart (l * v - a) : ℝ) : EReal) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hx : x ∈ Set.Icc l u
    · simp only [hx, indicator_of_true, zero_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases le_total 0 x with hx0 | hx0
      · have hval :
            v * x - ((a / u) * posPart x - (a / l) * posPart (-x)) = v * x - (a / u) * x := by
          rw [posPart_of_nonneg hx0, posPart_neg_of_nonneg hx0]
          ring
        rw [hval]
        calc
          v * x - (a / u) * x ≤ posPart (u * v - a) := one_sided_conj_le ha hu hx0 hx.2
          _ ≤ posPart (u * v - a) + posPart (l * v - a) :=
              le_add_of_nonneg_right (posPart_nonneg _)
      · have hval :
            v * x - ((a / u) * posPart x - (a / l) * posPart (-x)) =
              (-v) * (-x) - (a / (-l)) * (-x) := by
          rw [posPart_of_nonpos hx0, posPart_neg_of_nonpos hx0]
          simp only [div_neg]
          ring
        rw [hval]
        have hl_nonneg : 0 ≤ -l := neg_nonneg.mpr hl
        have hx_neg_nonneg : 0 ≤ -x := neg_nonneg.mpr hx0
        have hx_neg_le : -x ≤ -l := neg_le_neg hx.1
        calc
          (-v) * (-x) - (a / (-l)) * (-x) ≤ posPart ((-l) * (-v) - a) :=
            one_sided_conj_le ha hl_nonneg hx_neg_nonneg hx_neg_le
          _ = posPart (l * v - a) := by ring_nf
          _ ≤ posPart (u * v - a) + posPart (l * v - a) :=
              le_add_of_nonneg_left (posPart_nonneg _)
    · rw [indicator_of_false hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      simp
  · have hdisj : posPart (u * v - a) = 0 ∨ posPart (l * v - a) = 0 := by
      rcases le_or_gt (u * v - a) 0 with huv | huv
      · exact Or.inl (posPart_of_nonpos huv)
      · right
        have hu_pos : 0 < u := by
          by_contra hu0
          push Not at hu0
          have hu_eq : u = 0 := le_antisymm hu0 hu
          subst hu_eq
          linarith
        have hv_pos : 0 < v := by
          have : 0 < u * v := by linarith
          exact pos_of_mul_pos_right this hu
        have hlv_le : l * v - a ≤ 0 := by
          have : l * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl (le_of_lt hv_pos)
          linarith
        exact posPart_of_nonpos hlv_le
    rcases hdisj with hu0 | hl0
    · rw [hu0, zero_add]
      rcases le_or_gt (l * v - a) 0 with hlv | hlv
      · rw [posPart_of_nonpos hlv]
        have h0_mem : (0 : ℝ) ∈ Set.Icc l u := ⟨hl, hu⟩
        calc
          ((0 : ℝ) : EReal) =
              ((v * 0 : ℝ) : EReal) -
                (indicator ((0 : ℝ) ∈ Set.Icc l u) +
                  (((a / u) * posPart 0 - (a / l) * posPart (-0) : ℝ) : EReal)) := by
            simp [h0_mem]
          _ ≤ scalarConj (fun x : ℝ ↦
                indicator (x ∈ Set.Icc l u) +
                  (((a / u) * posPart x - (a / l) * posPart (-x) : ℝ) : EReal)) v :=
              le_sSup ⟨0, rfl⟩
      · rw [posPart_of_nonneg (le_of_lt hlv)]
        have hl_neg : l < 0 := by
          by_contra hl_ge
          push Not at hl_ge
          have hl_eq : l = 0 := le_antisymm hl hl_ge
          subst hl_eq
          linarith
        have hl_mem : l ∈ Set.Icc l u := ⟨le_rfl, le_trans hl hu⟩
        calc
          ((l * v - a : ℝ) : EReal) =
              ((v * l : ℝ) : EReal) -
                (indicator (l ∈ Set.Icc l u) +
                  (((a / u) * posPart l - (a / l) * posPart (-l) : ℝ) : EReal)) := by
            simp only [hl_mem, indicator_of_true, zero_add, posPart_of_nonpos hl,
              posPart_neg_of_nonpos hl, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
            field_simp [ne_of_lt hl_neg]
            ring
          _ ≤ scalarConj (fun x : ℝ ↦
                indicator (x ∈ Set.Icc l u) +
                  (((a / u) * posPart x - (a / l) * posPart (-x) : ℝ) : EReal)) v :=
              le_sSup ⟨l, rfl⟩
    · rw [hl0, add_zero]
      rcases le_or_gt (u * v - a) 0 with huv | huv
      · rw [posPart_of_nonpos huv]
        have h0_mem : (0 : ℝ) ∈ Set.Icc l u := ⟨hl, hu⟩
        calc
          ((0 : ℝ) : EReal) =
              ((v * 0 : ℝ) : EReal) -
                (indicator ((0 : ℝ) ∈ Set.Icc l u) +
                  (((a / u) * posPart 0 - (a / l) * posPart (-0) : ℝ) : EReal)) := by
            simp [h0_mem]
          _ ≤ scalarConj (fun x : ℝ ↦
                indicator (x ∈ Set.Icc l u) +
                  (((a / u) * posPart x - (a / l) * posPart (-x) : ℝ) : EReal)) v :=
              le_sSup ⟨0, rfl⟩
      · rw [posPart_of_nonneg (le_of_lt huv)]
        have hu_pos : 0 < u := by
          by_contra hu_le
          push Not at hu_le
          have hu_eq : u = 0 := le_antisymm hu_le hu
          subst hu_eq
          linarith
        have hu_mem : u ∈ Set.Icc l u := ⟨le_trans hl hu, le_rfl⟩
        calc
          ((u * v - a : ℝ) : EReal) =
              ((v * u : ℝ) : EReal) -
                (indicator (u ∈ Set.Icc l u) +
                  (((a / u) * posPart u - (a / l) * posPart (-u) : ℝ) : EReal)) := by
            simp only [hu_mem, indicator_of_true, zero_add, posPart_of_nonneg hu,
              posPart_neg_of_nonneg hu, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
            field_simp [ne_of_gt hu_pos]
            ring
          _ ≤ scalarConj (fun x : ℝ ↦
                indicator (x ∈ Set.Icc l u) +
                  (((a / u) * posPart x - (a / l) * posPart (-x) : ℝ) : EReal)) v :=
              le_sSup ⟨u, rfl⟩

/-- Fenchel–Young lower bound for the squared-error loss
$f(\mathbf{z}) = \frac{1}{2}\|\mathbf{y} - \mathbf{z}\|_2^2$
(`sections/app_proof.tex`). -/
theorem quadratic_fenchel_young {m : ℕ} (y z w : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖y - w‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + inner ℝ w z := by
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - z - w‖ ^ 2 := by positivity
  have hid :
      (1 / 2 : ℝ) * ‖y - z‖ ^ 2 + inner ℝ w z -
          ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖y - w‖ ^ 2) =
        (1 / 2 : ℝ) * ‖y - z - w‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]
    simp only [inner_sub_left, inner_sub_right]
    have h1 : inner ℝ z y = inner ℝ y z := real_inner_comm y z
    have h2 : inner ℝ w y = inner ℝ y w := real_inner_comm y w
    have h3 : inner ℝ z w = inner ℝ w z := real_inner_comm w z
    linarith
  linarith

/-- Column-wise expansion $\langle \mathbf{w}, \mathbf{A}\mathbf{x} \rangle =
\sum_{i=1}^n (\mathbf{a}_i^{\mathrm{T}} \mathbf{w}) x_i$ (`sections/app_proof.tex`). -/
theorem inner_mulVecEuclid_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ w (mulVecEuclid A x) = ∑ i : Fin n, inner ℝ (colVec A i) w * x i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecEuclid_apply, colVec_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

end ScalarConjugates

end Papers.arxiv_2302_14471
