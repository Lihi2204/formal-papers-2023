module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_02805.PartitionTreeBijection
public import Papers.arxiv_2312_02805.SpectralCoupling

import Mathlib.Probability.Independence.Integration

/-!
# Closed-Walk Trace Expansion and Partition-Graph Combinatorics

Closed-walk trace formulas, tuple-fiber vertex embeddings, upper-triangular edge lifts, independent
Bernoulli edge-product expectations, tree multi-traversal bounds, and coupled pair-walk vertex-edge
estimates (`arXiv:2312.02805v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».integrable_pow_spectralMeasure`,
  `Papers.«arxiv-2312.02805».integral_pow_spectralMeasure_eq_normalized_trace`,
  `Papers.«arxiv-2312.02805».trace_pow_eq_sum_closedWalk`: closed-walk matrix trace expansions.
* `Papers.«arxiv-2312.02805».embOfTupleFiber`, `Papers.«arxiv-2312.02805».liftUpperOfEmb`,
  `Papers.«arxiv-2312.02805».walkUpperEdges`, `Papers.«arxiv-2312.02805».walkProd`,
  `Papers.«arxiv-2312.02805».integral_prod_upperTriFinset`,
  `Papers.«arxiv-2312.02805».indepFun_prod_upperTriFinset_of_disjoint`: walk-edge combinatorics and
  independent Bernoulli product formulas.
* `Papers.«arxiv-2312.02805».walkSym2Finset`,
  `Papers.«arxiv-2312.02805».card_parts_le_card_walkSym2Finset_of_not_loopless_or_not_tree`,
  `Papers.«arxiv-2312.02805».two_le_card_steps_of_mem_walkEdges_isTree`,
  `Papers.«arxiv-2312.02805».pair_walk_vertex_edge_bound`: bridge-cut double-traversal and coupled
  two-walk vertex-edge estimates for trace expectations and variances.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 3.1
(`\label{pap1-traceRMTeqn}`, Remark `\label{pap1-oneedgeremark}`,
Lemma `\label{pap1-integrability}`)
and Section 3.2 (`\label{pap1-traceconcentrate}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_02805

open Asymptotics Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology
/-! ### 1. Spectral moments and closed-walk trace expansion -/

/-- Monomials are integrable with respect to any finite-dimensional empirical spectral measure. -/
theorem integrable_pow_spectralMeasure {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (A.spectralMeasure hA : Measure ℝ) := by
  obtain ⟨s, hs⟩ := exists_finset_ae_mem_empiricalMeasureOfFintype hA.eigenvalues
  rw [spectralMeasure_def]
  refine Integrable.of_bound (continuous_id.pow k).aestronglyMeasurable (∑ x ∈ s, |x| ^ k)
    (hs.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact single_le_sum (f := fun y : ℝ ↦ |y| ^ k) (fun y _ ↦ pow_nonneg (abs_nonneg y) k) hx

/-- Normalized trace identity `∫ x^k dESD(A) = N⁻¹ tr(A^k)` for real Hermitian `N × N` matrices. -/
theorem integral_pow_spectralMeasure_eq_normalized_trace {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (k : ℕ) :
    ∫ x, x ^ k ∂(A.spectralMeasure hA : Measure ℝ) = ((N : ℝ))⁻¹ * (A ^ k).trace := by
  rw [Matrix.integral_pow_spectralMeasure A hA k, Fintype.card_fin, RCLike.re_to_real]

private lemma matrix_pow_apply_eq_sum_openWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∀ (m : ℕ) (a b : Fin N),
      (A ^ (m + 1)) a b =
        ∑ idx : Fin (m + 1) → Fin N,
          if idx 0 = a then
            ∏ j : Fin (m + 1),
              A (idx j) (if h : j.val + 1 < m + 1 then idx ⟨j.val + 1, h⟩ else b)
          else 0
  | 0, a, b => by
    rw [pow_one, ← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp, sum_eq_single a]
    · simp
    · intro c _ hca; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hca
    · intro ha; exact absurd (mem_univ a) ha
  | m + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]; simp_rw [matrix_pow_apply_eq_sum_openWalk A m a]
    conv_lhs => arg 2; ext c; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    let snocEquiv : (Fin (m + 1) → Fin N) × Fin N ≃ (Fin (m + 2) → Fin N) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun idx ↦ (Fin.init idx, idx (Fin.last (m + 1)))
        left_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := Fin.snoc_init_self }
    rw [← Equiv.sum_comp snocEquiv]
    simp only [Fintype.sum_prod_type, snocEquiv, Equiv.coe_fn_mk]
    refine sum_congr rfl fun init _ ↦ sum_congr rfl fun c _ ↦ ?_
    have hsnoc0 : Fin.snoc (α := fun _ ↦ Fin N) init c (0 : Fin (m + 2)) = init 0 := by
      change Fin.snoc (α := fun _ ↦ Fin N) init c (Fin.castSucc (0 : Fin (m + 1))) = init 0
      rw [Fin.snoc_castSucc]
    rw [hsnoc0]
    split_ifs with hinit
    · conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_last, show ¬ ((Fin.last (m + 1)).val + 1 < m + 2) by simp, ↓reduceDIte]
      congr 1; refine prod_congr rfl fun j _ ↦ ?_
      rw [Fin.snoc_castSucc]; by_cases hj : j.val + 1 < m + 1
      · have hj' : j.castSucc.val + 1 < m + 2 := by simp [Fin.val_castSucc]; omega
        have heq : (⟨j.castSucc.val + 1, hj'⟩ : Fin (m + 2)) =
            (⟨j.val + 1, hj⟩ : Fin (m + 1)).castSucc := by ext; simp
        simp only [hj, hj', ↓reduceDIte, heq, Fin.snoc_castSucc]
      · have hj' : j.castSucc.val + 1 < m + 2 := by simp [Fin.val_castSucc]; omega
        have heq : (⟨j.castSucc.val + 1, hj'⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp [show j.val + 1 = m + 1 by omega]
        simp only [hj, hj', ↓reduceDIte, heq, Fin.snoc_last]
    · simp

/-- Closed-walk expansion `(A ^ k).trace = ∑ idx : Fin k → Fin N, ∏ j, A (idx j) (idx (γ j))` for
`1 ≤ k`. -/
theorem trace_pow_eq_sum_closedWalk {N k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin N) (Fin N) ℝ) :
    (A ^ k).trace = ∑ idx : Fin k → Fin N, ∏ j : Fin k, A (idx j) (idx (cyclicShiftPerm k j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Matrix.trace, Matrix.diag_apply]; simp_rw [matrix_pow_apply_eq_sum_openWalk A m]
  rw [Finset.sum_comm]; refine sum_congr rfl fun idx _ ↦ ?_
  rw [sum_eq_single (idx 0)]
  · simp only [↓reduceIte]; refine prod_congr rfl fun j _ ↦ congrArg (A (idx j)) ?_
    split_ifs with hj
    · exact congrArg idx (cyclicShiftPerm_of_lt hj).symm
    · exact congrArg idx (Fin.ext (by
        rw [val_cyclicShiftPerm, show j.val + 1 = m + 1 by omega, Nat.mod_self, Fin.val_zero]))
  · intro a _ ha; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm ha
  · intro h0; exact absurd (mem_univ (idx 0)) h0


/-! ### 2. Walk-edge embeddings, partition graphs, and pair-walk estimates -/

private lemma sym2_mk_upperTriOfPair {N : ℕ} (i j : Fin N) :
    s((upperTriOfPair i j).1.1, (upperTriOfPair i j).1.2) = s(i, j) := by
  rw [upperTriOfPair_def]; split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- Equality of upper-triangular projections iff the unordered vertex pairs coincide. -/
theorem upperTriOfPair_eq_iff_sym2 {N : ℕ} (a b c d : Fin N) :
    upperTriOfPair a b = upperTriOfPair c d ↔ s(a, b) = s(c, d) := by
  refine ⟨fun h ↦ by rw [← sym2_mk_upperTriOfPair a b, ← sym2_mk_upperTriOfPair c d, h], fun h ↦ ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact upperTriOfPair_symm a b

/-- Vertex embedding `σ.parts ↪ Fin N` associated to a tuple `idx ∈ tupleFiber N σ`. -/
def embOfTupleFiber {N k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (idx : Fin k → Fin N) (hidx : idx ∈ tupleFiber N σ) : σ.parts ↪ Fin N where
  toFun U := idx (U.1.min' (σ.nonempty_of_mem_parts U.2))
  inj' U W h := by
    have hpart := (mem_tupleFiber.mp hidx _ _).mp h
    rw [σ.part_eq_of_mem U.2 (min'_mem _ _), σ.part_eq_of_mem W.2 (min'_mem _ _)] at hpart
    exact Subtype.ext hpart

theorem embOfTupleFiber_apply {N k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (idx : Fin k → Fin N) (hidx : idx ∈ tupleFiber N σ) (U : σ.parts) :
    embOfTupleFiber idx hidx U = idx (U.1.min' (σ.nonempty_of_mem_parts U.2)) := by rfl

theorem embOfTupleFiber_part {N k : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    (idx : Fin k → Fin N) (hidx : idx ∈ tupleFiber N σ) (j : Fin k) :
    embOfTupleFiber idx hidx ⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩ = idx j :=
  (mem_tupleFiber.mp hidx _ j).mpr (σ.part_eq_of_mem (σ.part_mem.mpr (mem_univ j)) (min'_mem _ _))

/-- Lift of a vertex embedding `V ↪ Fin N` to unordered vertex pairs `Sym2 V → UpperTriIndex N`. -/
def liftUpperOfEmb {N : ℕ} {V : Type*} (emb : V ↪ Fin N) : Sym2 V → UpperTriIndex N :=
  Sym2.lift ⟨fun U W ↦ upperTriOfPair (emb U) (emb W), fun _ _ ↦ upperTriOfPair_symm _ _⟩

theorem liftUpperOfEmb_def {N : ℕ} {V : Type*} (emb : V ↪ Fin N) :
    liftUpperOfEmb emb =
      Sym2.lift ⟨fun U W ↦ upperTriOfPair (emb U) (emb W), fun _ _ ↦ upperTriOfPair_symm _ _⟩ := by
  rfl

theorem liftUpperOfEmb_injective {N : ℕ} {V : Type*} (emb : V ↪ Fin N) :
    Function.Injective (liftUpperOfEmb emb) := by
  intro e₁ e₂ heq
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      rcases Sym2.eq_iff.mp ((upperTriOfPair_eq_iff_sym2 _ _ _ _).mp heq) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨emb.injective h1, emb.injective h2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨emb.injective h1, emb.injective h2⟩)

/-- Finset of distinct upper-triangular edges traversed by a closed walk `idx : Fin k → Fin N`. -/
def walkUpperEdges {N k : ℕ} (idx : Fin k → Fin N) : Finset (UpperTriIndex N) :=
  univ.image fun j : Fin k ↦ upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))

theorem walkUpperEdges_def {N k : ℕ} (idx : Fin k → Fin N) :
    walkUpperEdges idx =
      univ.image fun j : Fin k ↦ upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) := by rfl

/-- Closed-walk edge product `∏ j : Fin k, M ω (idx j) (idx (cyclicShiftPerm k j))`. -/
def walkProd {Ω : Type*} {N k : ℕ} (M : Ω → Matrix (Fin N) (Fin N) ℝ)
    (idx : Fin k → Fin N) (ω : Ω) : ℝ :=
  ∏ j : Fin k, M ω (idx j) (idx (cyclicShiftPerm k j))

theorem walkProd_def {Ω : Type*} {N k : ℕ} (M : Ω → Matrix (Fin N) (Fin N) ℝ)
    (idx : Fin k → Fin N) (ω : Ω) :
    walkProd M idx ω = ∏ j : Fin k, M ω (idx j) (idx (cyclicShiftPerm k j)) := by rfl

theorem walkProd_zeroDiag_eq_zero_of_not_isLooplessWalk {Ω : Type*} {N k : ℕ}
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) {σ : Finpartition (univ : Finset (Fin k))}
    (hnot : ¬ IsLooplessWalk σ) {idx : Fin k → Fin N} (hidx : idx ∈ tupleFiber N σ) (ω : Ω) :
    walkProd (fun ω' ↦ zeroDiag (M ω')) idx ω = 0 := by
  rw [isLooplessWalk_def, not_forall] at hnot
  obtain ⟨j, hj⟩ := hnot
  have hij : idx j = idx (cyclicShiftPerm k j) :=
    (mem_tupleFiber.mp hidx j (cyclicShiftPerm k j)).mpr (not_not.mp hj)
  rw [walkProd_def]
  exact prod_eq_zero (mem_univ j) (by rw [hij, zeroDiag_apply_diag])

theorem walkProd_zeroDiag_eq_of_isLooplessWalk {Ω : Type*} {N k : ℕ}
    (M : Ω → Matrix (Fin N) (Fin N) ℝ) {σ : Finpartition (univ : Finset (Fin k))}
    (hloop : IsLooplessWalk σ) {idx : Fin k → Fin N} (hidx : idx ∈ tupleFiber N σ) (ω : Ω) :
    walkProd (fun ω' ↦ zeroDiag (M ω')) idx ω = walkProd M idx ω := by
  rw [walkProd_def, walkProd_def]
  refine prod_congr rfl fun j _ ↦ ?_
  have hne : idx j ≠ idx (cyclicShiftPerm k j) := fun h ↦
    (isLooplessWalk_def σ).mp hloop j ((mem_tupleFiber.mp hidx j _).mp h)
  exact zeroDiag_apply_of_ne (M ω) hne

private lemma prod_image_of_zero_or_one {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (X : β → ℝ) (hX : ∀ b, X b = 0 ∨ X b = 1) :
    ∏ a ∈ s, X (g a) = ∏ b ∈ s.image g, X b := by
  by_cases hall : ∀ b ∈ s.image g, X b = 1
  · rw [prod_eq_one hall, prod_eq_one fun a ha ↦ hall (g a) (mem_image_of_mem g ha)]
  · push Not at hall; obtain ⟨b, hb, hb1⟩ := hall
    have hb0 : X b = 0 := (hX b).resolve_right hb1
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [prod_eq_zero ha hb0, prod_eq_zero hb hb0]

theorem prod_union_of_zero_or_one {β : Type*} [DecidableEq β] (s₁ s₂ : Finset β)
    (X : β → ℝ) (hX : ∀ b, X b = 0 ∨ X b = 1) :
    (∏ b ∈ s₁, X b) * (∏ b ∈ s₂, X b) = ∏ b ∈ s₁ ∪ s₂, X b := by
  by_cases hall : ∀ b ∈ s₁ ∪ s₂, X b = 1
  · rw [prod_eq_one hall, prod_eq_one fun b hb ↦ hall b (mem_union_left s₂ hb),
      prod_eq_one fun b hb ↦ hall b (mem_union_right s₁ hb), mul_one]
  · push Not at hall; obtain ⟨b, hb, hb1⟩ := hall
    have hb0 : X b = 0 := (hX b).resolve_right hb1
    rw [prod_eq_zero hb hb0]
    rcases mem_union.mp hb with hb₁ | hb₂
    · rw [prod_eq_zero hb₁ hb0, zero_mul]
    · rw [prod_eq_zero hb₂ hb0, mul_zero]

theorem walkProd_eq_prod_walkUpperEdges {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx : Fin k → Fin N) (ω : Ω) :
    walkProd M idx ω = ∏ e ∈ walkUpperEdges idx, M ω e.1.1 e.1.2 := by
  rw [isSymmetricBernoulliMatrix_def] at hM
  have hstep (j : Fin k) : M ω (idx j) (idx (cyclicShiftPerm k j)) =
      M ω (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.1
        (upperTriOfPair (idx j) (idx (cyclicShiftPerm k j))).1.2 := by
    rw [upperTriOfPair_def]; split_ifs
    · rfl
    · exact (hM.2.2.1 ω).1.apply _ _
  dsimp only [walkProd, walkUpperEdges]; simp_rw [hstep]
  exact prod_image_of_zero_or_one univ _ (fun e : UpperTriIndex N ↦ M ω e.1.1 e.1.2)
    fun e ↦ (hM.2.2.1 ω).2 e.1.1 e.1.2

/-- Product expectation across distinct upper-triangular indices for symmetric Bernoulli
matrices. -/
theorem integral_prod_upperTriFinset {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (S : Finset (UpperTriIndex N)) :
    ∫ ω, (∏ e ∈ S, M ω e.1.1 e.1.2) ∂P = ∏ e ∈ S, p e.1.1 e.1.2 := by
  have hind : iIndepFun (fun (e : S) ω ↦ M ω e.1.1.1 e.1.1.2) P :=
    (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.2.1.precomp Subtype.val_injective
  have hm : ∀ e : S, AEStronglyMeasurable (fun ω ↦ M ω e.1.1.1 e.1.1.2) P := fun e ↦
    ((isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.1 e.1.1.1 e.1.1.2).aestronglyMeasurable
  simp_rw [show ∀ ω, (∏ e ∈ S, M ω e.1.1 e.1.2) = ∏ e : S, M ω e.1.1.1 e.1.1.2 from
    fun ω ↦ (Finset.prod_coe_sort S fun e : UpperTriIndex N ↦ M ω e.1.1 e.1.2).symm]
  rw [hind.integral_fun_prod_eq_prod_integral hm,
    ← Finset.prod_coe_sort S fun e : UpperTriIndex N ↦ p e.1.1 e.1.2]
  exact Fintype.prod_congr _ _ fun e ↦ hM.integral_entry e.1.1.1 e.1.1.2

theorem memLp_walkProd {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx : Fin k → Fin N) (q : ℝ≥0∞) :
    MemLp (walkProd M idx) q P := by
  have hprob : IsProbabilityMeasure P := (isSymmetricBernoulliMatrix_def P M p ▸ hM).1
  have hm : Measurable (walkProd M idx) := Finset.measurable_prod univ fun j _ ↦
    (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.2.1 (idx j) (idx (cyclicShiftPerm k j))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [walkProd_eq_prod_walkUpperEdges hM, Real.norm_eq_abs]
  have h01 := (isSymmetricBernoulliMatrix_def P M p ▸ hM).2.2.1 ω
  by_cases hall : ∀ e ∈ walkUpperEdges idx, M ω e.1.1 e.1.2 = 1
  · rw [prod_eq_one hall]; norm_num
  · push Not at hall; obtain ⟨e, he, he1⟩ := hall
    rw [prod_eq_zero he ((h01.2 e.1.1 e.1.2).resolve_right he1)]; norm_num

theorem integral_walkProd {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) (idx : Fin k → Fin N) :
    ∫ ω, walkProd M idx ω ∂P = ∏ e ∈ walkUpperEdges idx, p e.1.1 e.1.2 := by
  simp_rw [walkProd_eq_prod_walkUpperEdges hM]
  exact integral_prod_upperTriFinset hM (walkUpperEdges idx)

theorem indepFun_prod_upperTriFinset_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (hM : IsSymmetricBernoulliMatrix P M p) {S T : Finset (UpperTriIndex N)}
    (hST : Disjoint S T) :
    IndepFun (fun ω ↦ ∏ e ∈ S, M ω e.1.1 e.1.2) (fun ω ↦ ∏ e ∈ T, M ω e.1.1 e.1.2) P := by
  have hdef := isSymmetricBernoulliMatrix_def P M p ▸ hM
  have hind := hdef.2.2.2.2.1.indepFun_finset S T hST fun e ↦ hdef.2.2.2.1 e.1.1 e.1.2
  have hmS : Measurable fun x : S → ℝ ↦ ∏ e : S, x e :=
    Finset.measurable_prod univ fun e _ ↦ measurable_pi_apply e
  have hmT : Measurable fun x : T → ℝ ↦ ∏ e : T, x e :=
    Finset.measurable_prod univ fun e _ ↦ measurable_pi_apply e
  have hcomp := hind.comp hmS hmT
  have hS : (fun x : S → ℝ ↦ ∏ e : S, x e) ∘ (fun ω (e : S) ↦ M ω e.1.1.1 e.1.1.2) =
      fun ω ↦ ∏ e ∈ S, M ω e.1.1 e.1.2 :=
    funext fun ω ↦ Finset.prod_coe_sort S fun e : UpperTriIndex N ↦ M ω e.1.1 e.1.2
  have hT : (fun x : T → ℝ ↦ ∏ e : T, x e) ∘ (fun ω (e : T) ↦ M ω e.1.1.1 e.1.1.2) =
      fun ω ↦ ∏ e ∈ T, M ω e.1.1 e.1.2 :=
    funext fun ω ↦ Finset.prod_coe_sort T fun e : UpperTriIndex N ↦ M ω e.1.1 e.1.2
  simpa only [hS, hT] using hcomp

/-- For any connected finite graph `G`, `|V| ≤ |E| + 1`, and if `¬ G.IsTree` then `|V| ≤ |E|`. -/
theorem card_vert_le_card_edgeFinset_add_one_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 ∧
      (¬ G.IsTree → Fintype.card V ≤ G.edgeFinset.card) := by
  classical
  obtain ⟨T, _, hTG, hT⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic (H := ⊥) bot_le SimpleGraph.isAcyclic_bot
  let _instT : DecidableRel T.Adj := Classical.decRel T.Adj
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hTG he
  have hcardT : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  refine ⟨by linarith [Finset.card_le_card hsub], fun hnt ↦ ?_⟩
  by_contra hlt
  have heq : T.edgeFinset = G.edgeFinset := eq_of_subset_of_card_le hsub (by omega)
  have hTG_eq : T = G := by
    ext u v; rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet,
      ← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, heq]
  exact hnt (hTG_eq ▸ hT)

/-- Finset of unordered block pairs traversed along a closed walk with partition `σ`. -/
def walkSym2Finset {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    Finset (Sym2 σ.parts) :=
  univ.image fun j : Fin k ↦
    s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
      ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩)

theorem walkSym2Finset_def {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    walkSym2Finset σ = univ.image fun j : Fin k ↦
      s(⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩,
        ⟨σ.part (cyclicShiftPerm k j), σ.part_mem.mpr (mem_univ _)⟩) := by rfl

theorem walkGraph_edgeFinset_subset_walkSym2Finset {k : ℕ}
    (σ : Finpartition (univ : Finset (Fin k))) :
    (walkGraph σ).edgeFinset ⊆ walkSym2Finset σ := by
  intro e he; rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ U W =>
    obtain ⟨_, j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (walkGraph_adj σ U W).mp he
    · exact mem_image.mpr ⟨j, mem_univ j, by
        simp only [Sym2.eq_iff, Subtype.ext_iff]
        exact Or.inl ⟨σ.part_eq_of_mem U.2 h1, σ.part_eq_of_mem W.2 h2⟩⟩
    · exact mem_image.mpr ⟨j, mem_univ j, by
        simp only [Sym2.eq_iff, Subtype.ext_iff]
        exact Or.inr ⟨σ.part_eq_of_mem W.2 h1, σ.part_eq_of_mem U.2 h2⟩⟩

theorem walkSym2Finset_eq_edgeFinset_of_isLooplessWalk {k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} (hloop : IsLooplessWalk σ) :
    walkSym2Finset σ = (walkGraph σ).edgeFinset := by
  refine Subset.antisymm ?_ (walkGraph_edgeFinset_subset_walkSym2Finset σ)
  intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, walkGraph_adj]
  exact ⟨fun h ↦ (isLooplessWalk_def σ).mp hloop j (congrArg Subtype.val h),
    j, Or.inl ⟨σ.mem_part (mem_univ j), σ.mem_part (mem_univ _)⟩⟩

theorem card_parts_le_card_walkSym2Finset_of_not_loopless_or_not_tree {k : ℕ} (hk : 1 ≤ k)
    {σ : Finpartition (univ : Finset (Fin k))}
    (h : ¬ IsLooplessWalk σ ∨ ¬ (walkGraph σ).IsTree) :
    σ.parts.card ≤ (walkSym2Finset σ).card ∧ (walkSym2Finset σ).card ≤ k := by
  have hle_k : (walkSym2Finset σ).card ≤ k :=
    Finset.card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
  have hconn := card_vert_le_card_edgeFinset_add_one_of_connected (connected_walkGraph hk σ)
  rw [Fintype.card_coe] at hconn
  refine ⟨?_, hle_k⟩
  by_cases hloop : IsLooplessWalk σ
  · rw [walkSym2Finset_eq_edgeFinset_of_isLooplessWalk hloop]
    exact hconn.2 (h.resolve_left (not_not.mpr hloop))
  · rw [isLooplessWalk_def, not_forall] at hloop; obtain ⟨j₀, hj₀⟩ := hloop; rw [not_ne_iff] at hj₀
    let d : Sym2 σ.parts := s(⟨σ.part j₀, σ.part_mem.mpr (mem_univ j₀)⟩,
      ⟨σ.part (cyclicShiftPerm k j₀), σ.part_mem.mpr (mem_univ _)⟩)
    have hd_not : d ∉ (walkGraph σ).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact fun hadj ↦ hadj.ne (Subtype.ext hj₀)
    have hcard_ins := Finset.card_le_card
      (insert_subset (mem_image.mpr ⟨j₀, mem_univ j₀, rfl⟩)
        (walkGraph_edgeFinset_subset_walkSym2Finset σ))
    rw [card_insert_of_notMem hd_not] at hcard_ins
    change (walkGraph σ).edgeFinset.card + 1 ≤ (walkSym2Finset σ).card at hcard_ins
    linarith [hconn.1]

theorem walkUpperEdges_eq_image_liftUpperOfEmb {N k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} {idx : Fin k → Fin N}
    (hidx : idx ∈ tupleFiber N σ) :
    walkUpperEdges idx = (walkSym2Finset σ).image (liftUpperOfEmb (embOfTupleFiber idx hidx)) := by
  have hidx_eq (j : Fin k) :
      idx j = embOfTupleFiber idx hidx ⟨σ.part j, σ.part_mem.mpr (mem_univ j)⟩ :=
    (embOfTupleFiber_part idx hidx j).symm
  ext e; simp only [walkUpperEdges, walkSym2Finset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, ?_⟩, fun ⟨s, ⟨j, hsj⟩, hs⟩ ↦ ⟨j, ?_⟩⟩
  · dsimp only [liftUpperOfEmb, Sym2.lift_mk]; rwa [← hidx_eq j, ← hidx_eq (cyclicShiftPerm k j)]
  · subst hsj; dsimp only [liftUpperOfEmb, Sym2.lift_mk] at hs
    rwa [← hidx_eq j, ← hidx_eq (cyclicShiftPerm k j)] at hs

theorem card_walkUpperEdges_eq_card_walkSym2Finset {N k : ℕ}
    {σ : Finpartition (univ : Finset (Fin k))} {idx : Fin k → Fin N}
    (hidx : idx ∈ tupleFiber N σ) :
    (walkUpperEdges idx).card = (walkSym2Finset σ).card := by
  rw [walkUpperEdges_eq_image_liftUpperOfEmb hidx,
    Finset.card_image_of_injective _ (liftUpperOfEmb_injective _)]

/-- Closed walks in a tree cross every traversed edge at least twice (bridge cut argument). -/
theorem two_le_card_steps_of_mem_walkEdges_isTree {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hT : G.IsTree) {k : ℕ} (v : Fin k → V)
    (hstep : ∀ j : Fin k, G.Adj (v j) (v (cyclicShiftPerm k j)))
    {j₀ : Fin k} :
    2 ≤ (univ.filter fun j : Fin k ↦
      s(v j, v (cyclicShiftPerm k j)) = s(v j₀, v (cyclicShiftPerm k j₀))).card := by
  classical
  set a := v j₀; set b := v (cyclicShiftPerm k j₀)
  have hab : G.Adj a b := hstep j₀
  have hbr : G.IsBridge s(a, b) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic
      ((SimpleGraph.mem_edgeSet G).mpr hab)
  have hnot_reach : ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
    SimpleGraph.isBridge_iff.mp hbr
  by_contra hlt
  have hcard_le : (univ.filter fun j : Fin k ↦
      s(v j, v (cyclicShiftPerm k j)) = s(a, b)).card ≤ ({j₀} : Finset (Fin k)).card := by
    rw [card_singleton]; omega
  have hsub : (univ.filter fun j : Fin k ↦
      s(v j, v (cyclicShiftPerm k j)) = s(a, b)) = {j₀} := by
    refine (eq_of_subset_of_card_le ?_ hcard_le).symm
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ j₀, rfl⟩)
  have hne_edge : ∀ j : Fin k, j ≠ j₀ → s(v j, v (cyclicShiftPerm k j)) ≠ s(a, b) := fun j hj h ↦
    hj (mem_singleton.mp (hsub ▸ mem_filter.mpr ⟨mem_univ j, h⟩))
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ (hk0 ▸ j₀).elim0
  have hreach_step : ∀ n : ℕ, n < k →
      (G.deleteEdges {s(a, b)}).Reachable b
        (v ((cyclicShiftPerm k ^ (n + 1)) j₀)) := by
    intro n; induction n with
    | zero => intro _; simp [b]
    | succ m ih =>
      intro hm
      have hcur : (cyclicShiftPerm k ^ (m + 1)) j₀ ≠ j₀ := by
        intro heq
        have hval : ((cyclicShiftPerm k ^ (m + 1)) j₀).val = (j₀.val + (m + 1)) % k := by
          clear heq
          induction (m + 1) with
          | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
          | succ r ihr =>
            rw [pow_succ', Equiv.Perm.mul_apply, val_cyclicShiftPerm, ihr,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hmod : j₀.val + (m + 1) ≡ j₀.val + 0 [MOD k] := by
          simpa [Nat.ModEq, ← hval, heq] using (Nat.mod_eq_of_lt j₀.isLt).symm
        have hdvd : k ∣ m + 1 :=
          Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' j₀.val hmod)
        have hle := Nat.le_of_dvd (Nat.succ_pos m) hdvd; omega
      refine (ih (Nat.lt_of_succ_lt hm)).trans (SimpleGraph.Adj.reachable ?_)
      nth_rw 2 [pow_succ']
      rw [Equiv.Perm.mul_apply, SimpleGraph.deleteEdges_adj]
      exact ⟨hstep _, fun hmem ↦ hne_edge _ hcur (Set.mem_singleton_iff.mp hmem)⟩
  have hlast := hreach_step (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
  have hpowk : (cyclicShiftPerm k ^ k) j₀ = j₀ := by
    have hval : ((cyclicShiftPerm k ^ k) j₀).val = (j₀.val + k) % k := by
      suffices ∀ r : ℕ, ((cyclicShiftPerm k ^ r) j₀).val = (j₀.val + r) % k from this k
      intro r; induction r with
      | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
      | succ s ihs =>
        rw [pow_succ', Equiv.Perm.mul_apply, val_cyclicShiftPerm, ihs,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    exact Fin.ext (by rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt])
  rw [Nat.sub_add_cancel hk_pos, hpowk] at hlast
  exact hnot_reach hlast.symm

/-- For two closed `k`-walks sharing an edge, if `E_u` is the union of their `UpperTriIndex` edges
and `V_u` is the union of their visited vertices, then either `V_u.card ≤ E_u.card` or
(`V_u.card = E_u.card + 1` and `E_u.card ≤ k - 1`). -/
theorem pair_walk_vertex_edge_bound {N k : ℕ} (hk : 1 ≤ k)
    (idx₁ idx₂ : Fin k → Fin N)
    (hinter : (walkUpperEdges idx₁ ∩ walkUpperEdges idx₂).Nonempty) :
    let V_u : Finset (Fin N) := univ.image idx₁ ∪ univ.image idx₂
    let E_u : Finset (UpperTriIndex N) := walkUpperEdges idx₁ ∪ walkUpperEdges idx₂
    V_u.card ≤ E_u.card ∨ (V_u.card = E_u.card + 1 ∧ E_u.card ≤ k - 1) := by
  classical
  intro V_u E_u
  let G : SimpleGraph V_u :=
    { Adj := fun u v ↦ u ≠ v ∧ upperTriOfPair u.1 v.1 ∈ E_u
      symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, by rwa [upperTriOfPair_symm]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hmem₁ (j : Fin k) : idx₁ j ∈ V_u := mem_union_left _ (mem_image_of_mem _ (mem_univ j))
  have hmem₂ (j : Fin k) : idx₂ j ∈ V_u := mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have hwalk_reach (idx : Fin k → Fin N) (hmem : ∀ j, idx j ∈ V_u)
      (hsub : walkUpperEdges idx ⊆ E_u) (j₁ j₂ : Fin k) :
      G.Reachable ⟨idx j₁, hmem j₁⟩ ⟨idx j₂, hmem j₂⟩ := by
    have h0 : ∀ n : ℕ, (hn : n < k) →
        G.Reachable ⟨idx ⟨0, hk⟩, hmem _⟩ ⟨idx ⟨n, hn⟩, hmem _⟩ := by
      intro n; induction n with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        refine (ih (Nat.lt_of_succ_lt hm)).trans ?_
        by_cases heq : idx ⟨m, Nat.lt_of_succ_lt hm⟩ = idx ⟨m + 1, hm⟩
        · exact ((Subtype.ext heq : (⟨idx ⟨m, _⟩, hmem _⟩ : V_u) = ⟨idx ⟨m + 1, hm⟩, hmem _⟩) ▸
            SimpleGraph.Reachable.refl _)
        · refine SimpleGraph.Adj.reachable ⟨fun h ↦ heq (congrArg Subtype.val h), hsub ?_⟩
          refine mem_image.mpr ⟨⟨m, Nat.lt_of_succ_lt hm⟩, mem_univ _, ?_⟩
          rw [cyclicShiftPerm_of_lt hm]
    exact (h0 j₁.val j₁.isLt).symm.trans (h0 j₂.val j₂.isLt)
  have hG_conn : G.Connected := by
    obtain ⟨e₀, he₀⟩ := hinter
    obtain ⟨he₁, he₂⟩ := mem_inter.mp he₀
    obtain ⟨j₁, _, hj₁⟩ := mem_image.mp he₁
    obtain ⟨j₂, _, hj₂⟩ := mem_image.mp he₂
    have hs : s(idx₁ j₁, idx₁ (cyclicShiftPerm k j₁)) =
        s(idx₂ j₂, idx₂ (cyclicShiftPerm k j₂)) :=
      (upperTriOfPair_eq_iff_sym2 _ _ _ _).mp (hj₁.trans hj₂.symm)
    have hbridge : G.Reachable ⟨idx₁ ⟨0, hk⟩, hmem₁ _⟩ ⟨idx₂ ⟨0, hk⟩, hmem₂ _⟩ := by
      rcases Sym2.eq_iff.mp hs with ⟨ha, _⟩ | ⟨ha, _⟩
      · have hpt : (⟨idx₁ j₁, hmem₁ j₁⟩ : V_u) = ⟨idx₂ j₂, hmem₂ j₂⟩ := Subtype.ext ha
        exact (hwalk_reach idx₁ hmem₁ subset_union_left ⟨0, hk⟩ j₁).trans
          (by rw [hpt]; exact hwalk_reach idx₂ hmem₂ subset_union_right j₂ ⟨0, hk⟩)
      · have hpt : (⟨idx₁ j₁, hmem₁ j₁⟩ : V_u) = ⟨idx₂ (cyclicShiftPerm k j₂), hmem₂ _⟩ :=
          Subtype.ext ha
        exact (hwalk_reach idx₁ hmem₁ subset_union_left ⟨0, hk⟩ j₁).trans
          (by
            rw [hpt]
            exact hwalk_reach idx₂ hmem₂ subset_union_right (cyclicShiftPerm k j₂) ⟨0, hk⟩)
    have : Nonempty V_u := ⟨⟨idx₁ ⟨0, hk⟩, hmem₁ _⟩⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hreach0 (w : V_u) : G.Reachable ⟨idx₁ ⟨0, hk⟩, hmem₁ _⟩ w := by
      rcases mem_union.mp w.2 with hw₁ | hw₂
      · obtain ⟨j, _, hj⟩ := mem_image.mp hw₁
        have hpt : (⟨idx₁ j, hmem₁ j⟩ : V_u) = w := Subtype.ext hj
        rw [← hpt]; exact hwalk_reach idx₁ hmem₁ subset_union_left ⟨0, hk⟩ j
      · obtain ⟨j, _, hj⟩ := mem_image.mp hw₂
        have hpt : (⟨idx₂ j, hmem₂ j⟩ : V_u) = w := Subtype.ext hj
        exact hbridge.trans (by
          rw [← hpt]; exact hwalk_reach idx₂ hmem₂ subset_union_right ⟨0, hk⟩ j)
    exact (hreach0 u).symm.trans (hreach0 v)
  let embV : V_u ↪ Fin N := Function.Embedding.subtype _
  have himg_sub : G.edgeFinset.image (liftUpperOfEmb embV) ⊆ E_u := by
    intro e he; obtain ⟨s, hs, rfl⟩ := mem_image.mp he; rw [SimpleGraph.mem_edgeFinset] at hs
    induction s using Sym2.ind with | _ u v => exact hs.2
  have hcard_ge : G.edgeFinset.card ≤ E_u.card := by
    rw [← Finset.card_image_of_injective G.edgeFinset (liftUpperOfEmb_injective embV)]
    exact Finset.card_le_card himg_sub
  have hconn_bd := card_vert_le_card_edgeFinset_add_one_of_connected hG_conn
  rw [Fintype.card_coe] at hconn_bd
  by_cases hloop_or_cyc : (∃ e ∈ E_u, e.1.1 = e.1.2) ∨ ¬ G.IsTree
  · refine Or.inl ?_
    rcases hloop_or_cyc with ⟨e, he_mem, he_diag⟩ | hnot_tree
    · have he_not : e ∉ G.edgeFinset.image (liftUpperOfEmb embV) := by
        intro hmem; obtain ⟨s, hs, hse⟩ := mem_image.mp hmem; rw [SimpleGraph.mem_edgeFinset] at hs
        induction s using Sym2.ind with
        | _ u v =>
          have hsym := (upperTriOfPair_eq_iff_sym2 u.1 v.1 e.1.1 e.1.2).mp
            (hse.trans (upperTriOfPair_coe e).symm)
          rw [he_diag] at hsym
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact hs.1 (Subtype.ext (h1.trans h2.symm))
      have hlt : G.edgeFinset.card < E_u.card := by
        rw [← Finset.card_image_of_injective G.edgeFinset (liftUpperOfEmb_injective embV)]
        have := Finset.card_le_card (insert_subset he_mem himg_sub)
        rw [card_insert_of_notMem he_not] at this; omega
      omega
    · exact (hconn_bd.2 hnot_tree).trans hcard_ge
  · push Not at hloop_or_cyc; obtain ⟨hno_loop, hT⟩ := hloop_or_cyc
    have hcard_eq : G.edgeFinset.card = E_u.card := by
      refine le_antisymm hcard_ge ?_
      rw [← Finset.card_image_of_injective G.edgeFinset (liftUpperOfEmb_injective embV)]
      refine Finset.card_le_card fun e he ↦ ?_
      have hne : e.1.1 ≠ e.1.2 := hno_loop e he
      have hmem_pair : e.1.1 ∈ V_u ∧ e.1.2 ∈ V_u := by
        rcases mem_union.mp he with h1 | h2
        · obtain ⟨j, _, hj⟩ := mem_image.mp h1
          have hsym := (upperTriOfPair_eq_iff_sym2 _ _ _ _).mp
            (hj.trans (upperTriOfPair_coe e).symm)
          rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨ha ▸ hmem₁ j, hb ▸ hmem₁ (cyclicShiftPerm k j)⟩
          · exact ⟨hb ▸ hmem₁ (cyclicShiftPerm k j), ha ▸ hmem₁ j⟩
        · obtain ⟨j, _, hj⟩ := mem_image.mp h2
          have hsym := (upperTriOfPair_eq_iff_sym2 _ _ _ _).mp
            (hj.trans (upperTriOfPair_coe e).symm)
          rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨ha ▸ hmem₂ j, hb ▸ hmem₂ (cyclicShiftPerm k j)⟩
          · exact ⟨hb ▸ hmem₂ (cyclicShiftPerm k j), ha ▸ hmem₂ j⟩
      refine mem_image.mpr ⟨s(⟨e.1.1, hmem_pair.1⟩, ⟨e.1.2, hmem_pair.2⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact ⟨fun h ↦ hne (congrArg Subtype.val h), by simpa [upperTriOfPair_coe] using he⟩
      · exact upperTriOfPair_coe e
    have hV_eq : V_u.card = E_u.card + 1 := by
      have ht := hT.card_edgeFinset; rw [Fintype.card_coe, hcard_eq] at ht; exact ht.symm
    refine Or.inr ⟨hV_eq, ?_⟩
    have hstep_adj (idx : Fin k → Fin N) (hmem : ∀ j, idx j ∈ V_u)
        (hsub : walkUpperEdges idx ⊆ E_u) (j : Fin k) :
        G.Adj ⟨idx j, hmem j⟩ ⟨idx (cyclicShiftPerm k j), hmem _⟩ := by
      have he : upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) ∈ E_u :=
        hsub (mem_image_of_mem _ (mem_univ j))
      refine ⟨fun h ↦ hno_loop _ he ?_, he⟩
      have hdiag : idx j = idx (cyclicShiftPerm k j) := congrArg Subtype.val h
      rw [hdiag, upperTriOfPair_def]; split_ifs <;> rfl
    have hmult (idx : Fin k → Fin N) (hmem : ∀ j, idx j ∈ V_u)
        (hsub : walkUpperEdges idx ⊆ E_u) {e : UpperTriIndex N} (he : e ∈ walkUpperEdges idx) :
        2 ≤ (univ.filter fun j : Fin k ↦
          upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e).card := by
      obtain ⟨j₀, _, rfl⟩ := mem_image.mp he
      have h2 := two_le_card_steps_of_mem_walkEdges_isTree hT (fun j ↦ ⟨idx j, hmem j⟩)
        (hstep_adj idx hmem hsub) (j₀ := j₀)
      refine h2.trans_eq (congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_))
      rw [upperTriOfPair_eq_iff_sym2]; simp only [Sym2.eq_iff, Subtype.mk.injEq]
    have htwo_le (idx : Fin k → Fin N) (hmem : ∀ j, idx j ∈ V_u)
        (hsub : walkUpperEdges idx ⊆ E_u) : 2 * (walkUpperEdges idx).card ≤ k := by
      have hsum_k : ∑ e ∈ walkUpperEdges idx, (univ.filter fun j : Fin k ↦
          upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e).card = k := by
        rw [← card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hne (h1.symm.trans h2)]
        have hbu : (walkUpperEdges idx).biUnion (fun e ↦ univ.filter fun j : Fin k ↦
            upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e) = univ := by
          ext j; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨_, mem_image_of_mem _ (mem_univ j), rfl⟩
        rw [hbu, card_univ, Fintype.card_fin]
      calc 2 * (walkUpperEdges idx).card = ∑ _e ∈ walkUpperEdges idx, 2 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ walkUpperEdges idx, (univ.filter fun j : Fin k ↦
              upperTriOfPair (idx j) (idx (cyclicShiftPerm k j)) = e).card :=
            sum_le_sum fun _ he ↦ hmult idx hmem hsub he
        _ = k := hsum_k
    have h1 := htwo_le idx₁ hmem₁ subset_union_left
    have h2 := htwo_le idx₂ hmem₂ subset_union_right
    have hcard_inter : 1 ≤ (walkUpperEdges idx₁ ∩ walkUpperEdges idx₂).card :=
      Finset.card_pos.mpr hinter
    have hcard_union := Finset.card_union_add_card_inter (walkUpperEdges idx₁) (walkUpperEdges idx₂)
    change E_u.card + (walkUpperEdges idx₁ ∩ walkUpperEdges idx₂).card =
      (walkUpperEdges idx₁).card + (walkUpperEdges idx₂).card at hcard_union
    omega


end Papers.arxiv_2312_02805

end
