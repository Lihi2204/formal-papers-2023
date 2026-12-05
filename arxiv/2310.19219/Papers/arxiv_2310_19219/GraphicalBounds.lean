module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19219.GraphicalPoisson

/-!
# Graphical Quasipotential Bounds, Four-State Counterexample, and Low-Temperature Uniformity

This module formalizes uniform supremum bounds on solutions of the centered discrete Poisson
equation for finite irreducible continuous-time Markov jump processes via the spanning two-tree
forest graphical representation, documents and resolves the forest-multiplicity statement
discrepancy in the literal vertex-count bound via a four-state complete-graph counterexample and
three sharp repaired bounds, and proves the parameterized uniform bound in the low-temperature
regime:

## Main declarations

1. **Maximum norms on observables and jump rates**:
   `supNorm`, `maxRateNorm`, `maxRateNorm_eq_sup_rate`, `abs_le_supNorm`, `rate_le_maxRateNorm`,
   `arcWeight_le_maxRateNorm`.
2. **Forest product-weight bounds and Cayley two-tree forest count bound**:
   `forestArcWeight_le_maxRateNorm_pow`, `forestArcWeight_le_of_isTwoTreeForest`,
   `twoTreeRootedWeight_le_card_mul_pow`, `totalTwoTreeWeight_le_count_mul_pow`,
   `twoTreeForestCount_le_cayley`, `twoTreeForestCount_unitCompleteRates`,
   `totalTwoTreeWeight_le_cayley_mul_pow`.
3. **Sharp graphical bounds on centered Poisson solutions**:
   `isCentered_of_applyGenerator_add_eq_zero`, `eq_graphicalQuasipotential_of_poisson`,
   `abs_poisson_le_totalTwoTreeWeight_div`, `abs_poisson_le_twoTreeForestCount_mul_pow_div`,
   `abs_poisson_le_cayley_mul_pow_div`, `abs_poisson_le_literal_of_card_le_two`.
4. **Four-state complete-graph counterexample to the literal vertex-count prefactor**:
   `counterexampleSourceFin4`, `counterexamplePotentialFin4`,
   `totalTreeWeight_unitCompleteRates_fin4`, `counterexample_literal_th5_fin4`,
   `exists_counterexample_literal_th5_fin4`.
5. **Parameterized uniform quasipotential bounds and low-temperature application**:
   `sup_spanningTreeWeight_le_totalTreeWeight`, `uniform_lower_bound_totalTreeWeight`,
   `abs_poisson_le_uniform_of_spanningTree`, `eventually_abs_poisson_le_atTop`,
   `lowTempArrheniusRatesFin3`, `eventually_abs_graphicalQuasipotential_lowTempArrheniusFin3`.

All results are proved under standard Lean axioms.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`), Section V.B (lines 798–820):
- Observable and jump-rate maximum norms `\eqref{defmax}` (line 801):
  `supNorm`, `maxRateNorm`, `maxRateNorm_eq_sup_rate`.
- Forest product bounds and rooted two-tree weight bounds (lines 810–815):
  `forestArcWeight_le_of_isTwoTreeForest`, `twoTreeRootedWeight_le_card_mul_pow`,
  `twoTreeRootedWeight_mul_le_card_mul_supNorm_mul_pow`, `totalTwoTreeWeight_le_count_mul_pow`,
  `twoTreeForestCount_le_cayley`.
- Theorem V.3 (`\label{th5}`, `\eqref{bound}`, lines 803–816), statement discrepancy counterexample
  on `Fin 4`, and sharp repaired bounds:
  `abs_poisson_le_totalTwoTreeWeight_div`, `abs_poisson_le_twoTreeForestCount_mul_pow_div`,
  `abs_poisson_le_cayley_mul_pow_div`, `abs_poisson_le_literal_of_card_le_two`,
  `counterexampleSourceFin4`, `counterexamplePotentialFin4`,
  `totalTreeWeight_unitCompleteRates_fin4`, `counterexample_literal_th5_fin4`.
- Parameterized rate families `k_λ`, spanning-tree lower bound `W ≥ max_{T, x} w(T_x)`, and uniform
  quasipotential bound as `λ → ∞` (lines 818–820):
  `sup_spanningTreeWeight_le_totalTreeWeight`, `uniform_lower_bound_totalTreeWeight`,
  `abs_poisson_le_uniform_of_spanningTree`, `eventually_abs_poisson_le_atTop`.

## Formalization notes

In Theorem V.3 (`\label{th5}`, `\eqref{bound}`, `version1.tex` lines 803–816), line 813 bounds the
weight of a single two-tree forest by `‖k‖ ^ (n - 2)` without multiplying by the cardinality of
spanning two-tree forests; `counterexample_literal_th5_fin4` exhibits a 4-state counterexample to
the literal `n * ‖k‖ ^ (n - 2)` prefactor, and `abs_poisson_le_totalTwoTreeWeight_div`,
`abs_poisson_le_twoTreeForestCount_mul_pow_div`, and `abs_poisson_le_cayley_mul_pow_div` prove the
sharp repaired bounds (see `README.md#formalization-notes`).
-/

public section

open Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2310_19219

/-! ### 1. Maximum norms on observables and transition rates -/

section MaximumNorms

variable {K : Type*}

/-- Uniform maximum norm `‖f‖ = max_y |f(y)|` of a real-valued observable on a finite nonempty
state space `K`. -/
noncomputable def supNorm [Fintype K] [Nonempty K] (f : K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y ↦ |f y|)
/-- Definitional expansion of `supNorm`. -/
theorem supNorm_def [Fintype K] [Nonempty K] (f : K → ℝ) :
    supNorm f = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ |f y|) := by rfl
/-- Upper-bound characterization `supNorm f ≤ b ↔ ∀ y, |f y| ≤ b`. -/
@[simp, grind =] theorem supNorm_le_iff [Fintype K] [Nonempty K] {f : K → ℝ} {b : ℝ} :
    supNorm f ≤ b ↔ ∀ y : K, |f y| ≤ b := by
  rw [supNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h y ↦ h y (Finset.mem_univ y), fun h y _ ↦ h y⟩
/-- Pointwise absolute-value bound `|f y| ≤ supNorm f`. -/
theorem abs_le_supNorm [Fintype K] [Nonempty K] (f : K → ℝ) (y : K) : |f y| ≤ supNorm f := by
  rw [supNorm_def]; exact Finset.le_sup' (fun z ↦ |f z|) (Finset.mem_univ y)
/-- Pointwise upper bound `f y ≤ supNorm f`. -/
theorem le_supNorm [Fintype K] [Nonempty K] (f : K → ℝ) (y : K) : f y ≤ supNorm f :=
  (le_abs_self (f y)).trans (abs_le_supNorm f y)
/-- Pointwise negated bound `-f y ≤ supNorm f`. -/
theorem neg_le_supNorm [Fintype K] [Nonempty K] (f : K → ℝ) (y : K) : -f y ≤ supNorm f :=
  (neg_le_abs (f y)).trans (abs_le_supNorm f y)
/-- Nonnegativity `0 ≤ supNorm f` on any finite nonempty state space. -/
theorem supNorm_nonneg [Fintype K] [Nonempty K] (f : K → ℝ) : 0 ≤ supNorm f := by
  obtain ⟨y⟩ := ‹Nonempty K›; exact (abs_nonneg (f y)).trans (abs_le_supNorm f y)
/-- Attainment of `supNorm f` at maximizing state `y : K`. -/
theorem exists_abs_eq_supNorm [Fintype K] [Nonempty K] (f : K → ℝ) :
    ∃ y : K, |f y| = supNorm f := by
  rw [supNorm_def]
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : K ↦ |f z|)
  exact ⟨y, hy.symm⟩
/-- `supNorm` of the zero observable vanishes. -/
@[simp] theorem supNorm_zero [Fintype K] [Nonempty K] : supNorm (0 : K → ℝ) = 0 :=
  le_antisymm (supNorm_le_iff.mpr fun _ ↦ by simp) (supNorm_nonneg 0)
/-- Negation invariance of `supNorm`. -/
@[simp] theorem supNorm_neg [Fintype K] [Nonempty K] (f : K → ℝ) :
    supNorm (-f) = supNorm f := by
  simp only [supNorm_def, Pi.neg_apply, abs_neg]
/-- Evaluation of `supNorm` on a constant observable. -/
theorem supNorm_const [Fintype K] [Nonempty K] (c : ℝ) : supNorm (fun _ : K ↦ c) = |c| := by
  rw [supNorm_def, Finset.sup'_const]

/-- Maximum transition-rate norm `‖k‖ = max_{(u, u')} |k(u, u')|` on a finite nonempty state
space `K`. -/
noncomputable def maxRateNorm [Fintype K] [Nonempty K] (k : K → K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : K × K ↦ |k p.1 p.2|)
/-- Definitional expansion of `maxRateNorm`. -/
theorem maxRateNorm_def [Fintype K] [Nonempty K] (k : K → K → ℝ) :
    maxRateNorm k = Finset.univ.sup' Finset.univ_nonempty (fun p : K × K ↦ |k p.1 p.2|) := by rfl
/-- For irreducible jump rates (`0 ≤ k u v`), `maxRateNorm k` coincides verbatim with the unabsed
maximum `max_{(u, u')} k(u, u')`. -/
theorem maxRateNorm_eq_sup_rate [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    maxRateNorm k = Finset.univ.sup' Finset.univ_nonempty (fun p : K × K ↦ k p.1 p.2) := by
  rw [maxRateNorm_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun p _ ↦ abs_of_nonneg (hk.nonneg p.1 p.2)
/-- Upper-bound characterization `maxRateNorm k ≤ b ↔ ∀ u v, |k u v| ≤ b`. -/
@[simp, grind =] theorem maxRateNorm_le_iff [Fintype K] [Nonempty K] {k : K → K → ℝ} {b : ℝ} :
    maxRateNorm k ≤ b ↔ ∀ u v : K, |k u v| ≤ b := by
  rw [maxRateNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h u v ↦ h (u, v) (Finset.mem_univ (u, v)), fun h p _ ↦ h p.1 p.2⟩
/-- For irreducible jump rates, `maxRateNorm k ≤ b` iff `∀ u v, k u v ≤ b`. -/
theorem maxRateNorm_le_iff_of_irreducible [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {b : ℝ} :
    maxRateNorm k ≤ b ↔ ∀ u v : K, k u v ≤ b := by
  rw [maxRateNorm_le_iff]
  exact ⟨fun h u v ↦ (le_abs_self _).trans (h u v),
    fun h u v ↦ (abs_of_nonneg (hk.nonneg u v)).trans_le (h u v)⟩
/-- Entrywise absolute bound `|k u v| ≤ maxRateNorm k`. -/
theorem abs_rate_le_maxRateNorm [Fintype K] [Nonempty K] (k : K → K → ℝ) (u v : K) :
    |k u v| ≤ maxRateNorm k := by
  rw [maxRateNorm_def]; exact Finset.le_sup' (fun p : K × K ↦ |k p.1 p.2|) (Finset.mem_univ (u, v))
/-- Entrywise signed upper bound `k u v ≤ maxRateNorm k`. -/
theorem rate_le_maxRateNorm [Fintype K] [Nonempty K] (k : K → K → ℝ) (u v : K) :
    k u v ≤ maxRateNorm k :=
  (le_abs_self (k u v)).trans (abs_rate_le_maxRateNorm k u v)
/-- Every jump arc in `JumpArc k` has weight bounded above by `maxRateNorm k`. -/
theorem arcWeight_le_maxRateNorm [Fintype K] [Nonempty K] (k : K → K → ℝ) (e : JumpArc k) :
    arcWeight k e ≤ maxRateNorm k := by
  rw [arcWeight_apply]; exact rate_le_maxRateNorm k e.1.1 e.1.2
/-- Nonnegativity `0 ≤ maxRateNorm k`. -/
theorem maxRateNorm_nonneg [Fintype K] [Nonempty K] (k : K → K → ℝ) : 0 ≤ maxRateNorm k := by
  obtain ⟨u⟩ := ‹Nonempty K›; exact (abs_nonneg (k u u)).trans (abs_rate_le_maxRateNorm k u u)
/-- Strict positivity `0 < maxRateNorm k` for irreducible jump rates on at least two states. -/
theorem maxRateNorm_pos [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (hK : 2 ≤ Fintype.card K) : 0 < maxRateNorm k := by
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card K)
  obtain ⟨z, hxz⟩ := hk.exists_adj_of_ne hxy
  exact (supportDigraph_rate_pos hxz).trans_le (rate_le_maxRateNorm k x z)

end MaximumNorms

/-! ### 2. Forest weight upper bounds and Cayley two-tree forest count bound -/

section ForestWeightBounds

variable {K : Type*}

/-- Every finite arc set `F : Finset (JumpArc k)` has product weight at most
`maxRateNorm k ^ F.card`. -/
theorem forestArcWeight_le_maxRateNorm_pow [Fintype K] [Nonempty K] (k : K → K → ℝ)
    (F : Finset (JumpArc k)) : forestArcWeight k F ≤ maxRateNorm k ^ F.card := by
  rw [forestArcWeight_apply, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun e _ ↦ arcWeight_nonneg k e) fun e _ ↦ arcWeight_le_maxRateNorm k e

/-- Every spanning two-tree in-forest `F` of `rateDigraph k` has product weight bounded above by
`maxRateNorm k ^ (Fintype.card K - 2)`. -/
theorem forestArcWeight_le_of_isTwoTreeForest [Fintype K] [Nonempty K] {k : K → K → ℝ}
    {F : Finset (JumpArc k)} (hF : IsTwoTreeForest k F) :
    forestArcWeight k F ≤ maxRateNorm k ^ (Fintype.card K - 2) := by
  rw [← hF.card_eq]; exact forestArcWeight_le_maxRateNorm_pow k F

/-- Rooted two-tree forest weight sum bound retaining the cardinality factor `|ℱ^{x → y}|`:
`w(x → y) ≤ |ℱ^{x → y}| · ‖k‖^{n - 2}`. -/
theorem twoTreeRootedWeight_le_card_mul_pow [Fintype K] [Nonempty K] (k : K → K → ℝ) (x y : K) :
    twoTreeRootedWeight k x y ≤
      ((@Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ).card : ℝ) *
        maxRateNorm k ^ (Fintype.card K - 2) := by
  rw [twoTreeRootedWeight_apply]
  refine (Finset.sum_le_card_nsmul _ _ (maxRateNorm k ^ (Fintype.card K - 2))
    fun F hF ↦ ?_).trans_eq (nsmul_eq_mul _ _)
  have hmem :=
    (@Finset.mem_filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ F).mp hF
  exact forestArcWeight_le_of_isTwoTreeForest ((isTwoTreeRootedAt_iff.mp hmem.2).1)

/-- Single-term product bound `w(x → y) f(y) ≤ |ℱ^{x → y}| · ‖f‖ · ‖k‖^{n - 2}` retaining the
forest-multiplicity factor `|ℱ^{x → y}|`. -/
theorem twoTreeRootedWeight_mul_le_card_mul_supNorm_mul_pow [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x y : K) :
    twoTreeRootedWeight k x y * f y ≤
      ((@Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ).card : ℝ) *
        supNorm f * maxRateNorm k ^ (Fintype.card K - 2) := by
  calc twoTreeRootedWeight k x y * f y
      ≤ twoTreeRootedWeight k x y * supNorm f :=
        mul_le_mul_of_nonneg_left (le_supNorm f y) (twoTreeRootedWeight_nonneg k x y)
    _ ≤ (((@Finset.filter _ (IsTwoTreeRootedAt k x y)
            (Classical.decPred _) Finset.univ).card : ℝ) *
          maxRateNorm k ^ (Fintype.card K - 2)) * supNorm f :=
        mul_le_mul_of_nonneg_right (twoTreeRootedWeight_le_card_mul_pow k x y) (supNorm_nonneg f)
    _ = ((@Finset.filter _ (IsTwoTreeRootedAt k x y) (Classical.decPred _) Finset.univ).card : ℝ) *
          supNorm f * maxRateNorm k ^ (Fintype.card K - 2) := by ring

/-- Upper bound `totalTwoTreeWeight k ≤ twoTreeForestCount k * maxRateNorm k ^ (card K - 2)` on the
total weight `W_2` of all spanning two-tree in-forests. -/
theorem totalTwoTreeWeight_le_count_mul_pow [Fintype K] [Nonempty K] (k : K → K → ℝ) :
    totalTwoTreeWeight k ≤
      (twoTreeForestCount k : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) := by
  rw [totalTwoTreeWeight_def, twoTreeForestCount_def]
  refine (Finset.sum_le_card_nsmul _ _ (maxRateNorm k ^ (Fintype.card K - 2))
    fun F hF ↦ ?_).trans_eq (nsmul_eq_mul _ _)
  exact forestArcWeight_le_of_isTwoTreeForest
    ((@Finset.mem_filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ F).mp hF).2

private def jumpArcToLooplessEmb (k : K → K → ℝ) : JumpArc k ↪ {p : K × K // p.1 ≠ p.2} where
  toFun e := ⟨e.1, supportDigraph_ne e.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
private lemma src_jumpArcToLooplessEmb (k : K → K → ℝ) (e : JumpArc k) :
    (DirectedMultigraph.completeLooplessDigraph K).src (jumpArcToLooplessEmb k e) =
      (rateDigraph k).src e := by
  rw [DirectedMultigraph.completeLooplessDigraph_src, rateDigraph_src]; rfl
private lemma tgt_jumpArcToLooplessEmb (k : K → K → ℝ) (e : JumpArc k) :
    (DirectedMultigraph.completeLooplessDigraph K).tgt (jumpArcToLooplessEmb k e) =
      (rateDigraph k).tgt e := by
  rw [DirectedMultigraph.completeLooplessDigraph_tgt, rateDigraph_tgt]; rfl
private lemma transGen_step_mono {α : Type*} {r₁ r₂ : α → α → Prop}
    (h : ∀ a b, r₁ a b → r₂ a b) {u w : α} (ht : Relation.TransGen r₁ u w) :
    Relation.TransGen r₂ u w := by
  induction ht with
  | single h₁ => exact Relation.TransGen.single (h _ _ h₁)
  | tail _ h₂ ih => exact Relation.TransGen.tail ih (h _ _ h₂)
private lemma isInForest_map_jumpArcToLooplessEmb {k : K → K → ℝ} {F : Finset (JumpArc k)}
    (hF : (rateDigraph k).IsInForest F) :
    (DirectedMultigraph.completeLooplessDigraph K).IsInForest
      (F.map (jumpArcToLooplessEmb k)) := by
  rw [DirectedMultigraph.isInForest_def] at hF ⊢
  refine ⟨fun v a₁ ha₁ a₂ ha₂ hs₁ hs₂ ↦ ?_, fun v hcyc ↦ hF.2 v ?_⟩
  · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp ha₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp ha₂
    rw [src_jumpArcToLooplessEmb] at hs₁ hs₂
    exact congrArg (jumpArcToLooplessEmb k) (hF.1 v e₁ he₁ e₂ he₂ hs₁ hs₂)
  · refine transGen_step_mono (fun x y ⟨a, ha, hs, ht⟩ ↦ ?_) hcyc
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp ha
    rw [src_jumpArcToLooplessEmb] at hs; rw [tgt_jumpArcToLooplessEmb] at ht
    exact ⟨e, he, hs, ht⟩
private lemma card_completeLoopless_twoTree [Fintype K] [DecidableEq K]
    (hK : 2 ≤ Fintype.card K) :
    (@Finset.filter _ (fun A : Finset {p : K × K // p.1 ≠ p.2} ↦
      (DirectedMultigraph.completeLooplessDigraph K).IsInForest A ∧
        A.card = Fintype.card K - 2) (Classical.decPred _) Finset.univ).card =
      (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card K - 2) := by
  have hsum := DirectedMultigraph.inForestWeightSum_completeLooplessDigraph_sub_two K hK
  rw [DirectedMultigraph.inForestWeightSum_def] at hsum
  simp only [Finset.prod_const_one, Finset.sum_const, Int.nsmul_eq_mul, mul_one] at hsum
  exact Int.ofNat_inj.mp hsum

/-- Universal Cayley upper bound on the number of spanning two-tree in-forests of `rateDigraph k`:
`twoTreeForestCount k ≤ (card K - 1) * card K ^ (card K - 2)`. -/
theorem twoTreeForestCount_le_cayley [Fintype K] (k : K → K → ℝ) :
    twoTreeForestCount k ≤ (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card K - 2) := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · rw [twoTreeForestCount_eq_zero_of_card_lt_two hK]; exact Nat.zero_le _
  · classical
    rw [twoTreeForestCount_def, ← card_completeLoopless_twoTree hK]
    refine Finset.card_le_card_of_injOn (fun F ↦ F.map (jumpArcToLooplessEmb k))
      (fun F hF ↦ ?_) (fun F₁ _ F₂ _ h ↦ Finset.map_injective (jumpArcToLooplessEmb k) h)
    have hF' : IsTwoTreeForest k F :=
      ((@Finset.mem_filter _ (IsTwoTreeForest k) (Classical.decPred _) Finset.univ F).mp hF).2
    exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ _).mpr
      ⟨Finset.mem_univ _, isInForest_map_jumpArcToLooplessEmb hF'.isInForest,
        (Finset.card_map _).trans hF'.card_eq⟩
/-- Real-cast form of the universal Cayley upper bound on `twoTreeForestCount k`. -/
theorem twoTreeForestCount_cast_le_cayley [Fintype K] (k : K → K → ℝ) :
    (twoTreeForestCount k : ℝ) ≤
      ((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) := by
  exact_mod_cast twoTreeForestCount_le_cayley k
/-- Exact Cayley evaluation of `twoTreeForestCount` on the complete unit-rate digraph
`unitCompleteRates K`, confirming tightness of `twoTreeForestCount_le_cayley`. -/
theorem twoTreeForestCount_unitCompleteRates [Fintype K] [DecidableEq K] :
    twoTreeForestCount (unitCompleteRates K) =
      (Fintype.card K - 1) * Fintype.card K ^ (Fintype.card K - 2) := by
  rcases lt_or_ge (Fintype.card K) 2 with hK | hK
  · interval_cases hcard : Fintype.card K <;>
      · rw [twoTreeForestCount_eq_zero_of_card_lt_two (by omega)]; simp
  · apply le_antisymm (twoTreeForestCount_le_cayley _)
    rw [twoTreeForestCount_def, ← card_completeLoopless_twoTree hK]
    let invEmb : {p : K × K // p.1 ≠ p.2} ↪ JumpArc (unitCompleteRates K) :=
      ⟨fun p ↦ ⟨p.1, (supportDigraph_adj _ _ _).mpr
          ⟨p.2, by rw [unitCompleteRates_of_ne K p.2]; exact zero_lt_one⟩⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hsrc : ∀ p, (rateDigraph (unitCompleteRates K)).src (invEmb p) =
        (DirectedMultigraph.completeLooplessDigraph K).src p := fun p ↦ by
      rw [rateDigraph_src, DirectedMultigraph.completeLooplessDigraph_src]; rfl
    have htgt : ∀ p, (rateDigraph (unitCompleteRates K)).tgt (invEmb p) =
        (DirectedMultigraph.completeLooplessDigraph K).tgt p := fun p ↦ by
      rw [rateDigraph_tgt, DirectedMultigraph.completeLooplessDigraph_tgt]; rfl
    refine Finset.card_le_card_of_injOn (fun A ↦ A.map invEmb)
      (fun A hA ↦ ?_) (fun A₁ _ A₂ _ h ↦ Finset.map_injective invEmb h)
    obtain ⟨_, hAf, hAc⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ A).mp hA
    have hfor : (rateDigraph (unitCompleteRates K)).IsInForest (A.map invEmb) := by
      rw [DirectedMultigraph.isInForest_def] at hAf ⊢
      refine ⟨fun v e₁ he₁ e₂ he₂ hs₁ hs₂ ↦ ?_, fun v hcyc ↦ hAf.2 v ?_⟩
      · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.mp he₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.mp he₂
        rw [hsrc] at hs₁ hs₂; exact congrArg invEmb (hAf.1 v p₁ hp₁ p₂ hp₂ hs₁ hs₂)
      · refine transGen_step_mono (fun x y ⟨e, he, hs, ht⟩ ↦ ?_) hcyc
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp he
        rw [hsrc] at hs; rw [htgt] at ht; exact ⟨p, hp, hs, ht⟩
    exact (@Finset.mem_filter _ (IsTwoTreeForest (unitCompleteRates K))
      (Classical.decPred _) Finset.univ _).mpr ⟨Finset.mem_univ _,
        (isTwoTreeForest_iff_card_of_two_le hK _).mpr ⟨hfor, (Finset.card_map _).trans hAc⟩⟩
/-- Graph-independent Cayley upper bound on `totalTwoTreeWeight k`:
`W_2 ≤ (card K - 1) * card K ^ (card K - 2) * maxRateNorm k ^ (card K - 2)`. -/
theorem totalTwoTreeWeight_le_cayley_mul_pow [Fintype K] [Nonempty K] (k : K → K → ℝ) :
    totalTwoTreeWeight k ≤ ((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
      maxRateNorm k ^ (Fintype.card K - 2) :=
  (totalTwoTreeWeight_le_count_mul_pow k).trans <|
    mul_le_mul_of_nonneg_right (twoTreeForestCount_cast_le_cayley k)
      (pow_nonneg (maxRateNorm_nonneg k) _)

end ForestWeightBounds

/-! ### 3. Sharp graphical bounds on centered Poisson solutions -/

section GraphicalPoissonBounds

variable {K : Type*}

/-- Solvability centering necessity: if `L V + f = 0` pointwise for irreducible jump rates `k`,
then `f` has zero stationary mean (`IsCentered k f`). -/
theorem isCentered_of_applyGenerator_add_eq_zero [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) : IsCentered k f := by
  rw [isCentered_iff]
  have hmean := congrArg (stationaryMean k) (funext hpois : applyGenerator k V + f = 0)
  rwa [stationaryMean_add, stationaryMean_applyGenerator_eq_zero hk, zero_add,
    stationaryMean_zero] at hmean

/-- Any centered solution `V` of the discrete Poisson equation `L V + f = 0` under irreducible jump
rates coincides with `graphicalQuasipotential k f`. -/
theorem eq_graphicalQuasipotential_of_poisson [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) (hV : IsCentered k V) :
    V = graphicalQuasipotential k f :=
  (eq_graphicalQuasipotential_iff hk (isCentered_of_applyGenerator_add_eq_zero hk hpois) V).mp
    ⟨funext hpois, hV⟩

/-- Tightest two-tree weight bound on `graphicalQuasipotential k f`:
`|graphicalQuasipotential k f x| ≤ (totalTwoTreeWeight k / totalTreeWeight k) * supNorm f`. -/
theorem abs_graphicalQuasipotential_le_totalTwoTreeWeight_div [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x : K) :
    |graphicalQuasipotential k f x| ≤
      (totalTwoTreeWeight k / totalTreeWeight k) * supNorm f := by
  calc |graphicalQuasipotential k f x|
      = |∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * f y| := by
        rw [graphicalQuasipotential_apply]
    _ ≤ ∑ y : K, |(twoTreeRootedWeight k x y / totalTreeWeight k) * f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * |f y| :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (div_nonneg (twoTreeRootedWeight_nonneg k x y)
            (totalTreeWeight_nonneg k))]
    _ ≤ ∑ y : K, (twoTreeRootedWeight k x y / totalTreeWeight k) * supNorm f :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (abs_le_supNorm f y)
          (div_nonneg (twoTreeRootedWeight_nonneg k x y) (totalTreeWeight_nonneg k))
    _ = (totalTwoTreeWeight k / totalTreeWeight k) * supNorm f := by
        rw [← Finset.sum_mul, ← Finset.sum_div, sum_twoTreeRootedWeight]

/-- Tightest two-tree weight bound for any centered solution `V` of `L V + f = 0`:
`|V x| ≤ (W_2 / W) * ‖f‖`. -/
theorem abs_poisson_le_totalTwoTreeWeight_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) (hV : IsCentered k V) (x : K) :
    |V x| ≤ (totalTwoTreeWeight k / totalTreeWeight k) * supNorm f := by
  rw [eq_graphicalQuasipotential_of_poisson hk hpois hV]
  exact abs_graphicalQuasipotential_le_totalTwoTreeWeight_div k f x

/-- Graph-dependent forest-count bound on `graphicalQuasipotential k f`:
`|graphicalQuasipotential k f x| ≤ (twoTreeForestCount k * ‖k‖^{n - 2} / W) * ‖f‖`. -/
theorem abs_graphicalQuasipotential_le_twoTreeForestCount_mul_pow_div [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x : K) :
    |graphicalQuasipotential k f x| ≤
      ((twoTreeForestCount k : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
        totalTreeWeight k) * supNorm f :=
  (abs_graphicalQuasipotential_le_totalTwoTreeWeight_div k f x).trans <|
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (totalTwoTreeWeight_le_count_mul_pow k) (totalTreeWeight_nonneg k)) (supNorm_nonneg f)
/-- Repaired graph-dependent forest-count bound for any centered solution `V` of `L V + f = 0`:
`|V x| ≤ (|ℱ| · ‖k‖^{n - 2} / W) * ‖f‖`. -/
theorem abs_poisson_le_twoTreeForestCount_mul_pow_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) (hV : IsCentered k V) (x : K) :
    |V x| ≤ ((twoTreeForestCount k : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
      totalTreeWeight k) * supNorm f := by
  rw [eq_graphicalQuasipotential_of_poisson hk hpois hV]
  exact abs_graphicalQuasipotential_le_twoTreeForestCount_mul_pow_div k f x

/-- Graph-independent Cayley bound on `graphicalQuasipotential k f`:
`|graphicalQuasipotential k f x| ≤ ((n - 1) n^{n - 2} ‖k‖^{n - 2} / W) * ‖f‖`. -/
theorem abs_graphicalQuasipotential_le_cayley_mul_pow_div [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (f : K → ℝ) (x : K) :
    |graphicalQuasipotential k f x| ≤
      (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
        maxRateNorm k ^ (Fintype.card K - 2) / totalTreeWeight k) * supNorm f :=
  (abs_graphicalQuasipotential_le_totalTwoTreeWeight_div k f x).trans <|
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (totalTwoTreeWeight_le_cayley_mul_pow k) (totalTreeWeight_nonneg k)) (supNorm_nonneg f)
/-- Repaired graph-independent Cayley bound for any centered solution `V` of `L V + f = 0`, valid
on all finite nonempty state spaces `K`: `|V x| ≤ ((n - 1) n^{n - 2} ‖k‖^{n - 2} / W) * ‖f‖`. -/
theorem abs_poisson_le_cayley_mul_pow_div [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) (hV : IsCentered k V) (x : K) :
    |V x| ≤ (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
      maxRateNorm k ^ (Fintype.card K - 2) / totalTreeWeight k) * supNorm f := by
  rw [eq_graphicalQuasipotential_of_poisson hk hpois hV]
  exact abs_graphicalQuasipotential_le_cayley_mul_pow_div k f x

private lemma cayley_le_card_of_le_two {n : ℕ} (hn : n ≤ 2) : (n - 1) * n ^ (n - 2) ≤ n := by
  interval_cases n <;> decide

/-- On state spaces of cardinality at most `2`, `(n - 1) n^{n - 2} ≤ n`, so the literal vertex-count
formula `(n ‖k‖^{n - 2} / W) * ‖f‖` bounds `|graphicalQuasipotential k f x|`. -/
theorem abs_graphicalQuasipotential_le_literal_of_card_le_two [Fintype K] [Nonempty K]
    (k : K → K → ℝ) (hK : Fintype.card K ≤ 2) (f : K → ℝ) (x : K) :
    |graphicalQuasipotential k f x| ≤
      ((Fintype.card K : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
        totalTreeWeight k) * supNorm f := by
  have hcay : (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ)) ≤
      (Fintype.card K : ℝ) := by exact_mod_cast cayley_le_card_of_le_two hK
  exact (abs_graphicalQuasipotential_le_cayley_mul_pow_div k f x).trans <|
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcay (pow_nonneg (maxRateNorm_nonneg k) _))
      (totalTreeWeight_nonneg k)) (supNorm_nonneg f)
/-- On state spaces with `Fintype.card K ≤ 2`, any centered solution `V` of `L V + f = 0` satisfies
the literal vertex-count bound `|V x| ≤ (n ‖k‖^{n - 2} / W) * ‖f‖`. -/
theorem abs_poisson_le_literal_of_card_le_two [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (hK : Fintype.card K ≤ 2) {f V : K → ℝ}
    (hpois : ∀ y : K, applyGenerator k V y + f y = 0) (hV : IsCentered k V) (x : K) :
    |V x| ≤ ((Fintype.card K : ℝ) * maxRateNorm k ^ (Fintype.card K - 2) /
      totalTreeWeight k) * supNorm f := by
  rw [eq_graphicalQuasipotential_of_poisson hk hpois hV]
  exact abs_graphicalQuasipotential_le_literal_of_card_le_two k hK f x

end GraphicalPoissonBounds

/-! ### 4. Four-state complete-graph counterexample to the literal vertex-count prefactor -/

section CounterexampleFin4

/-- Centered source observable `f = (3, -1, -1, -1)` on `Fin 4` refuting the literal vertex-count
prefactor on the complete unit-rate Markov jump process. -/
def counterexampleSourceFin4 : Fin 4 → ℝ := ![3, -1, -1, -1]
/-- Unapplied definitional expansion of `counterexampleSourceFin4`. -/
theorem counterexampleSourceFin4_def : counterexampleSourceFin4 = ![3, -1, -1, -1] := by rfl
/-- Pointwise evaluation of `counterexampleSourceFin4`. -/
@[simp, grind =] theorem counterexampleSourceFin4_apply (x : Fin 4) :
    counterexampleSourceFin4 x = if x = 0 then 3 else -1 := by fin_cases x <;> rfl

/-- Centered quasipotential `V = (3/4, -1/4, -1/4, -1/4)` solving `L V + f = 0` for
`counterexampleSourceFin4` under `unitCompleteRates (Fin 4)`. -/
noncomputable def counterexamplePotentialFin4 : Fin 4 → ℝ := ![3 / 4, -1 / 4, -1 / 4, -1 / 4]
/-- Unapplied definitional expansion of `counterexamplePotentialFin4`. -/
theorem counterexamplePotentialFin4_def :
    counterexamplePotentialFin4 = ![3 / 4, -1 / 4, -1 / 4, -1 / 4] := by rfl
/-- Pointwise evaluation of `counterexamplePotentialFin4`. -/
@[simp, grind =] theorem counterexamplePotentialFin4_apply (x : Fin 4) :
    counterexamplePotentialFin4 x = if x = 0 then 3 / 4 else -1 / 4 := by
  fin_cases x <;> norm_num [counterexamplePotentialFin4]

/-- `counterexampleSourceFin4` has zero stationary mean under `unitCompleteRates (Fin 4)`. -/
theorem isCentered_counterexampleSourceFin4 :
    IsCentered (unitCompleteRates (Fin 4)) counterexampleSourceFin4 := by
  rw [isCentered_iff, stationaryMean_apply, stationaryDist_unitCompleteRates]
  simp [Fin.sum_univ_four]; norm_num
/-- `counterexamplePotentialFin4` has zero stationary mean under `unitCompleteRates (Fin 4)`. -/
theorem isCentered_counterexamplePotentialFin4 :
    IsCentered (unitCompleteRates (Fin 4)) counterexamplePotentialFin4 := by
  rw [isCentered_iff, stationaryMean_apply, stationaryDist_unitCompleteRates]
  simp [Fin.sum_univ_four]; norm_num
/-- Verification of `(L V)(x) + f(x) = 0` for `counterexamplePotentialFin4` and
`counterexampleSourceFin4` on `Fin 4`. -/
theorem applyGenerator_counterexamplePotentialFin4 (x : Fin 4) :
    applyGenerator (unitCompleteRates (Fin 4)) counterexamplePotentialFin4 x +
      counterexampleSourceFin4 x = 0 := by
  fin_cases x <;> simp [applyGenerator_apply, Fin.sum_univ_four] <;> norm_num
/-- `graphicalQuasipotential` for `counterexampleSourceFin4` under `unitCompleteRates (Fin 4)`
equals `counterexamplePotentialFin4`. -/
theorem graphicalQuasipotential_counterexampleFin4 :
    graphicalQuasipotential (unitCompleteRates (Fin 4)) counterexampleSourceFin4 =
      counterexamplePotentialFin4 := by
  symm
  exact (eq_graphicalQuasipotential_iff isIrreducibleJumpRates_unitCompleteRates
    isCentered_counterexampleSourceFin4 counterexamplePotentialFin4).mp
    ⟨funext applyGenerator_counterexamplePotentialFin4, isCentered_counterexamplePotentialFin4⟩

/-- Maximum norm `supNorm counterexampleSourceFin4 = 3`. -/
theorem supNorm_counterexampleSourceFin4 : supNorm counterexampleSourceFin4 = 3 := by
  apply le_antisymm
  · refine supNorm_le_iff.mpr fun y ↦ ?_; fin_cases y <;> simp
  · exact (by simp : (3 : ℝ) = |counterexampleSourceFin4 0|).trans_le (abs_le_supNorm _ 0)
/-- Maximum rate norm `maxRateNorm (unitCompleteRates (Fin 4)) = 1`. -/
theorem maxRateNorm_unitCompleteRates_fin4 : maxRateNorm (unitCompleteRates (Fin 4)) = 1 := by
  apply le_antisymm
  · refine maxRateNorm_le_iff.mpr fun u v ↦ ?_
    simp only [unitCompleteRates_apply]; split_ifs <;> norm_num
  · exact (by simp : (1 : ℝ) = |unitCompleteRates (Fin 4) 0 1|).trans_le
      (abs_rate_le_maxRateNorm _ 0 1)

private def fin3EquivNeZeroFin4 : Fin 3 ≃ {v : Fin 4 // v ≠ 0} where
  toFun i := ⟨i.succ, Fin.succ_ne_zero i⟩
  invFun v := v.1.pred v.2
  left_inv i := Fin.pred_succ i
  right_inv v := Subtype.ext (Fin.succ_pred v.1 v.2)

/-- Each state of `unitCompleteRates (Fin 4)` has spanning-tree weight `w(r) = 16` (`4^{4 - 2}`). -/
theorem vertexTreeWeight_unitCompleteRates_fin4_zero :
    vertexTreeWeight (unitCompleteRates (Fin 4)) 0 = 16 := by
  set k₄ := unitCompleteRates (Fin 4)
  have hk₄ : IsIrreducibleJumpRates k₄ := isIrreducibleJumpRates_unitCompleteRates
  rw [vertexTreeWeight_apply,
    ← DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum,
    outLaplacianMatrix_rateDigraph hk₄, ← Matrix.det_reindex_self fin3EquivNeZeroFin4.symm]
  have hmat : Matrix.reindex fin3EquivNeZeroFin4.symm fin3EquivNeZeroFin4.symm
      ((-backwardGenerator k₄).submatrix Subtype.val Subtype.val) =
      Matrix.of (fun i j : Fin 3 ↦ if i = j then (3 : ℝ) else -1) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      fin3EquivNeZeroFin4, Equiv.coe_fn_mk, Matrix.neg_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, backwardGenerator_apply_diag hk₄, neg_neg, k₄]
      fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
    · have hsucc : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
      simp only [hij, ↓reduceIte, backwardGenerator_apply_of_ne hsucc, k₄,
        unitCompleteRates_of_ne (Fin 4) hsucc]
  rw [hmat, Matrix.det_fin_three]; norm_num

/-- Total spanning-tree weight `W = 64` for `unitCompleteRates (Fin 4)`. -/
theorem totalTreeWeight_unitCompleteRates_fin4 :
    totalTreeWeight (unitCompleteRates (Fin 4)) = 64 := by
  have hk₄ : IsIrreducibleJumpRates (unitCompleteRates (Fin 4)) :=
    isIrreducibleJumpRates_unitCompleteRates
  have hW_ne : totalTreeWeight (unitCompleteRates (Fin 4)) ≠ 0 := totalTreeWeight_ne_zero hk₄
  have hstat := stationaryDist_eq_vertexTreeWeight_div hk₄ (0 : Fin 4)
  rw [stationaryDist_unitCompleteRates, Fintype.card_fin,
    vertexTreeWeight_unitCompleteRates_fin4_zero] at hstat
  field_simp at hstat; norm_num at hstat; exact hstat

/-- Evaluation of the literal vertex-count bound right-hand side on `Fin 4`, yielding `3 / 16`
against `|V(0)| = 3 / 4`. -/
theorem literal_bound_rhs_counterexampleFin4 :
    ((Fintype.card (Fin 4) : ℝ) *
      maxRateNorm (unitCompleteRates (Fin 4)) ^ (Fintype.card (Fin 4) - 2) /
      totalTreeWeight (unitCompleteRates (Fin 4))) *
        supNorm counterexampleSourceFin4 = 3 / 16 := by
  rw [Fintype.card_fin, maxRateNorm_unitCompleteRates_fin4, totalTreeWeight_unitCompleteRates_fin4,
    supNorm_counterexampleSourceFin4]; norm_num

/-- Counterexample refuting the literal vertex-count prefactor `n ‖k‖^{n - 2} / W` on `Fin 4`:
for `unitCompleteRates (Fin 4)` and `counterexampleSourceFin4`, the literal right-hand side equals
`3 / 16`, which is strictly smaller than `|counterexamplePotentialFin4 0| = 3 / 4`. -/
theorem counterexample_literal_th5_fin4 :
    ((Fintype.card (Fin 4) : ℝ) *
      maxRateNorm (unitCompleteRates (Fin 4)) ^ (Fintype.card (Fin 4) - 2) /
      totalTreeWeight (unitCompleteRates (Fin 4))) *
        supNorm counterexampleSourceFin4 <
      |counterexamplePotentialFin4 0| := by
  rw [literal_bound_rhs_counterexampleFin4, counterexamplePotentialFin4_apply]; norm_num

/-- Complete joint counterexample certificate on `Fin 4` packaging irreducibility, centering of
source and potential, satisfaction of the Poisson equation `L V + f = 0`, and strict violation of
the literal vertex-count inequality at state `0`. -/
theorem exists_counterexample_literal_th5_fin4 :
    ∃ (k : Fin 4 → Fin 4 → ℝ) (f V : Fin 4 → ℝ) (x : Fin 4),
      IsIrreducibleJumpRates k ∧ IsCentered k f ∧ IsCentered k V ∧
      (∀ y : Fin 4, applyGenerator k V y + f y = 0) ∧
      ((Fintype.card (Fin 4) : ℝ) * maxRateNorm k ^ (Fintype.card (Fin 4) - 2) /
        totalTreeWeight k) * supNorm f < |V x| :=
  ⟨unitCompleteRates (Fin 4), counterexampleSourceFin4, counterexamplePotentialFin4, 0,
    isIrreducibleJumpRates_unitCompleteRates, isCentered_counterexampleSourceFin4,
    isCentered_counterexamplePotentialFin4, applyGenerator_counterexamplePotentialFin4,
    counterexample_literal_th5_fin4⟩

end CounterexampleFin4

/-! ### 5. Parameterized low-temperature uniform quasipotential bounds -/

section ParameterizedUniformBounds

variable {Λ K : Type*}

/-- Ensemble maximum spanning-tree lower bound `max_{(x, T_x)} w(T_x) ≤ W` on the normalizing
denominator `totalTreeWeight k` for irreducible jump rates. -/
theorem sup_spanningTreeWeight_le_totalTreeWeight [Fintype K] [Nonempty K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    have hne : (Finset.univ : Finset (AllRootedSpanningTrees k)).Nonempty := by
      obtain ⟨x⟩ := ‹Nonempty K›; obtain ⟨T⟩ := nonempty_rootedSpanningTree hk x
      exact ⟨⟨x, T⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (fun a : AllRootedSpanningTrees k ↦ spanningTreeWeight k a.2) ≤
      totalTreeWeight k := by
  intro hne; rw [Finset.sup'_le_iff]
  exact fun a _ ↦ max_spanningTreeWeight_le_totalTreeWeight k a.2

/-- Uniform lower bound `w_min ≤ totalTreeWeight (k_fam p)` across a parameterized family of jump
rates whenever each parameter value `p : Λ` admits at least one rooted spanning tree of weight at
least `w_min`. -/
theorem uniform_lower_bound_totalTreeWeight [Fintype K] {k_fam : Λ → K → K → ℝ} {w_min : ℝ}
    (htree : ∀ p : Λ, ∃ (r : K) (T : RootedSpanningTree (k_fam p) r),
      w_min ≤ spanningTreeWeight (k_fam p) T) (p : Λ) :
    w_min ≤ totalTreeWeight (k_fam p) := by
  obtain ⟨r, T, hT⟩ := htree p
  exact hT.trans (max_spanningTreeWeight_le_totalTreeWeight (k_fam p) T)

private lemma abs_graphicalQuasipotential_le_of_bounds [Fintype K] [Nonempty K]
    {k : K → K → ℝ} {f : K → ℝ} {K_max F_max w_min : ℝ} (hw_pos : 0 < w_min)
    {r : K} {T : RootedSpanningTree k r} (hT : w_min ≤ spanningTreeWeight k T)
    (hk_max : maxRateNorm k ≤ K_max) (hf_max : supNorm f ≤ F_max) (x : K) :
    |graphicalQuasipotential k f x| ≤
      (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
        K_max ^ (Fintype.card K - 2) / w_min) * F_max := by
  set C : ℝ := ((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ)
  have hC_nonneg : 0 ≤ C := by positivity
  have hW_lower : w_min ≤ totalTreeWeight k :=
    hT.trans (max_spanningTreeWeight_le_totalTreeWeight k T)
  have hnum_le : C * maxRateNorm k ^ (Fintype.card K - 2) ≤ C * K_max ^ (Fintype.card K - 2) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (maxRateNorm_nonneg k) hk_max _) hC_nonneg
  have hK_nonneg : 0 ≤ K_max := (maxRateNorm_nonneg k).trans hk_max
  have hdiv_le : C * maxRateNorm k ^ (Fintype.card K - 2) / totalTreeWeight k ≤
      C * K_max ^ (Fintype.card K - 2) / w_min :=
    (div_le_div_of_nonneg_right hnum_le (hw_pos.le.trans hW_lower)).trans <|
      div_le_div_of_nonneg_left (mul_nonneg hC_nonneg (pow_nonneg hK_nonneg _)) hw_pos hW_lower
  exact (abs_graphicalQuasipotential_le_cayley_mul_pow_div k f x).trans <|
    mul_le_mul hdiv_le hf_max (supNorm_nonneg f)
      (div_nonneg (mul_nonneg hC_nonneg (pow_nonneg hK_nonneg _)) hw_pos.le)

/-- Parameter-uniform Cayley upper bound on `graphicalQuasipotential (k_fam p) (f_fam p) x` from
uniform upper bounds on rates and sources together with a uniform positive spanning-tree weight
lower bound `0 < w_min`. -/
theorem abs_graphicalQuasipotential_le_uniform_of_spanningTree [Fintype K] [Nonempty K]
    {k_fam : Λ → K → K → ℝ} {f_fam : Λ → K → ℝ} {K_max F_max w_min : ℝ} (hw_pos : 0 < w_min)
    (htree : ∀ p : Λ, ∃ (r : K) (T : RootedSpanningTree (k_fam p) r),
      w_min ≤ spanningTreeWeight (k_fam p) T)
    (hk_max : ∀ p : Λ, maxRateNorm (k_fam p) ≤ K_max)
    (hf_max : ∀ p : Λ, supNorm (f_fam p) ≤ F_max) (p : Λ) (x : K) :
    |graphicalQuasipotential (k_fam p) (f_fam p) x| ≤
      (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
        K_max ^ (Fintype.card K - 2) / w_min) * F_max := by
  obtain ⟨r, T, hT⟩ := htree p
  exact abs_graphicalQuasipotential_le_of_bounds hw_pos hT (hk_max p) (hf_max p) x

/-- Parameter-uniform bound for a family of centered Poisson solutions `V_fam p` solving
`L_{k_fam p} (V_fam p) + f_fam p = 0` under uniform rate, source, and positive spanning-tree weight
bounds. -/
theorem abs_poisson_le_uniform_of_spanningTree [Fintype K] [Nonempty K]
    {k_fam : Λ → K → K → ℝ} (hk : ∀ p : Λ, IsIrreducibleJumpRates (k_fam p))
    {f_fam V_fam : Λ → K → ℝ}
    (hpois : ∀ p : Λ, ∀ y : K, applyGenerator (k_fam p) (V_fam p) y + f_fam p y = 0)
    (hV : ∀ p : Λ, IsCentered (k_fam p) (V_fam p))
    {K_max F_max w_min : ℝ} (hw_pos : 0 < w_min)
    (htree : ∀ p : Λ, ∃ (r : K) (T : RootedSpanningTree (k_fam p) r),
      w_min ≤ spanningTreeWeight (k_fam p) T)
    (hk_max : ∀ p : Λ, maxRateNorm (k_fam p) ≤ K_max)
    (hf_max : ∀ p : Λ, supNorm (f_fam p) ≤ F_max) (p : Λ) (x : K) :
    |V_fam p x| ≤
      (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
        K_max ^ (Fintype.card K - 2) / w_min) * F_max := by
  rw [eq_graphicalQuasipotential_of_poisson (hk p) (hpois p) (hV p)]
  exact abs_graphicalQuasipotential_le_uniform_of_spanningTree hw_pos htree hk_max hf_max p x

/-- Asymptotic low-temperature (`λ → ∞` along `Filter.atTop` on `ℝ`) uniform quasipotential bound:
if eventually as `lam → ∞` the jump rates `k_fam lam` are irreducible, bounded by `K_max`, admit a
rooted spanning tree of weight at least `w_min > 0`, and `V_fam lam` solves the centered Poisson
equation for `f_fam lam` with `supNorm (f_fam lam) ≤ F_max`, then `|V_fam lam x|` is eventually
uniformly bounded across all states `x : K`. -/
theorem eventually_abs_poisson_le_atTop [Fintype K] [Nonempty K]
    {k_fam : ℝ → K → K → ℝ} {f_fam V_fam : ℝ → K → ℝ} {K_max F_max w_min : ℝ}
    (hw_pos : 0 < w_min)
    (hev : ∀ᶠ lam : ℝ in atTop,
      IsIrreducibleJumpRates (k_fam lam) ∧
      (∀ y : K, applyGenerator (k_fam lam) (V_fam lam) y + f_fam lam y = 0) ∧
      IsCentered (k_fam lam) (V_fam lam) ∧
      (∃ (r : K) (T : RootedSpanningTree (k_fam lam) r),
        w_min ≤ spanningTreeWeight (k_fam lam) T) ∧
      maxRateNorm (k_fam lam) ≤ K_max ∧ supNorm (f_fam lam) ≤ F_max) :
    ∀ᶠ lam : ℝ in atTop, ∀ x : K,
      |V_fam lam x| ≤
        (((Fintype.card K - 1 : ℕ) * Fintype.card K ^ (Fintype.card K - 2) : ℝ) *
          K_max ^ (Fintype.card K - 2) / w_min) * F_max := by
  refine hev.mono fun lam ⟨hk, hpois, hV, ⟨_, _, hT⟩, hk_max, hf_max⟩ x ↦ ?_
  rw [eq_graphicalQuasipotential_of_poisson hk hpois hV]
  exact abs_graphicalQuasipotential_le_of_bounds hw_pos hT hk_max hf_max x

/-- Non-reversible low-temperature Arrhenius jump rate family on `Fin 3`, with unit rate `1` along
the driven cycle `0 → 1 → 2 → 0` and thermally suppressed reverse rate `exp (-lam)` along
`0 → 2 → 1 → 0`. -/
noncomputable def lowTempArrheniusRatesFin3 (lam : ℝ) (x y : Fin 3) : ℝ :=
  if x = y then 0 else if y = x + 1 then 1 else Real.exp (-lam)
/-- Unapplied definitional expansion of `lowTempArrheniusRatesFin3`. -/
theorem lowTempArrheniusRatesFin3_def (lam : ℝ) :
    lowTempArrheniusRatesFin3 lam =
      fun x y : Fin 3 ↦ if x = y then 0 else if y = x + 1 then 1 else Real.exp (-lam) := by rfl
/-- Pointwise evaluation of `lowTempArrheniusRatesFin3`. -/
@[simp, grind =] theorem lowTempArrheniusRatesFin3_apply (lam : ℝ) (x y : Fin 3) :
    lowTempArrheniusRatesFin3 lam x y =
      if x = y then 0 else if y = x + 1 then 1 else Real.exp (-lam) := by rfl

/-- `lowTempArrheniusRatesFin3 lam` is irreducible for every real parameter `lam : ℝ`. -/
theorem isIrreducibleJumpRates_lowTempArrheniusRatesFin3 (lam : ℝ) :
    IsIrreducibleJumpRates (lowTempArrheniusRatesFin3 lam) := by
  rw [isIrreducibleJumpRates_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ by simp, fun x y ↦ ?_⟩
  · simp only [lowTempArrheniusRatesFin3_apply]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  · by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ((supportDigraph_adj _ _ _).mpr ⟨hxy, ?_⟩)
      simp only [lowTempArrheniusRatesFin3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      split_ifs
      · exact zero_lt_one
      · exact Real.exp_pos _

/-- Intended-domain witness for the low-temperature uniform bound on `lowTempArrheniusRatesFin3`:
for all `lam ≥ 0`, `maxRateNorm ≤ 1`, the forward spanning tree `1 → 2 → 0` rooted at `0` has
unit weight `1` uniformly in `lam`, yielding the uniform bound `6 * supNorm f`. -/
theorem eventually_abs_graphicalQuasipotential_lowTempArrheniusFin3 (f : Fin 3 → ℝ) :
    ∀ᶠ lam : ℝ in atTop, ∀ x : Fin 3,
      |graphicalQuasipotential (lowTempArrheniusRatesFin3 lam) f x| ≤ 6 * supNorm f := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam x
  have hk_max : maxRateNorm (lowTempArrheniusRatesFin3 lam) ≤ 1 := by
    refine maxRateNorm_le_iff.mpr fun u v ↦ ?_
    simp only [lowTempArrheniusRatesFin3_apply]; split_ifs
    · norm_num
    · norm_num
    · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hadj12 : (supportDigraph (lowTempArrheniusRatesFin3 lam)).Adj 1 2 :=
    (supportDigraph_adj _ _ _).mpr ⟨by decide, by simp⟩
  have hadj20 : (supportDigraph (lowTempArrheniusRatesFin3 lam)).Adj 2 0 :=
    (supportDigraph_adj _ _ _).mpr ⟨by decide, by simp⟩
  let e12 : JumpArc (lowTempArrheniusRatesFin3 lam) := ⟨(1, 2), hadj12⟩
  let e20 : JumpArc (lowTempArrheniusRatesFin3 lam) := ⟨(2, 0), hadj20⟩
  let φ : {v : Fin 3 // v ≠ 0} → JumpArc (lowTempArrheniusRatesFin3 lam) :=
    fun v ↦ if v.1 = 1 then e12 else e20
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hstep12 : ∃ hv : (1 : Fin 3) ≠ 0,
      (rateDigraph (lowTempArrheniusRatesFin3 lam)).tgt (φ ⟨1, hv⟩) = 2 :=
    ⟨h10, by simp [φ, e12]⟩
  have hstep20 : ∃ hv : (2 : Fin 3) ≠ 0,
      (rateDigraph (lowTempArrheniusRatesFin3 lam)).tgt (φ ⟨2, hv⟩) = 0 :=
    ⟨h20, by simp [φ, e20]⟩
  have hφ : (rateDigraph (lowTempArrheniusRatesFin3 lam)).IsAcyclicChoice 0 φ := by
    rw [DirectedMultigraph.isAcyclicChoice_def]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · revert hv; fin_cases v <;> intro hv
      · exact absurd rfl hv
      · simp [φ, e12]
      · simp [φ, e20]
    · revert hv; fin_cases v <;> intro hv
      · exact absurd rfl hv
      · exact Relation.ReflTransGen.head hstep12 (Relation.ReflTransGen.single hstep20)
      · exact Relation.ReflTransGen.single hstep20
  let T₀ : RootedSpanningTree (lowTempArrheniusRatesFin3 lam) 0 :=
    ((rateDigraph (lowTempArrheniusRatesFin3 lam)).inArborescenceEquivAcyclicChoice 0).symm
      ⟨φ, hφ⟩
  have hT₀_wt : (1 : ℝ) ≤ spanningTreeWeight (lowTempArrheniusRatesFin3 lam) T₀ := by
    rw [spanningTreeWeight_apply]
    refine le_of_eq (Finset.prod_eq_one fun e he ↦ ?_).symm
    obtain ⟨⟨v, hv⟩, rfl⟩ :=
      ((rateDigraph _).mem_inArborescenceEquivAcyclicChoice_symm 0 ⟨φ, hφ⟩ e).mp he
    revert hv; fin_cases v <;> intro hv
    · exact absurd rfl hv
    · simp [φ, e12, arcWeight_apply]
    · simp [φ, e20, arcWeight_apply]
  calc |graphicalQuasipotential (lowTempArrheniusRatesFin3 lam) f x|
      ≤ (((Fintype.card (Fin 3) - 1 : ℕ) * Fintype.card (Fin 3) ^ (Fintype.card (Fin 3) - 2) : ℝ) *
          (1 : ℝ) ^ (Fintype.card (Fin 3) - 2) / 1) * supNorm f :=
        abs_graphicalQuasipotential_le_of_bounds zero_lt_one hT₀_wt hk_max le_rfl x
    _ = 6 * supNorm f := by rw [Fintype.card_fin]; norm_num

end ParameterizedUniformBounds

end Papers.arxiv_2310_19219
