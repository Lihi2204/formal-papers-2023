module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.HofmeisterOdd

import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Second Largest Adjacency Eigenvalue of Trees

This module completes Hofmeister's maximum theorem for the second largest adjacency eigenvalue
$\lambda_2(T)$ of finite trees (re-exporting Yuan's minimum theorem and Hofmeister's cubic/root
infrastructure from `HofmeisterOdd`) from Section 2 of Iswar Mahato and M. Rajesh Kannan,
*Extremal problems for the eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`),
under standard Lean axioms:

1. **Even-order extremal family**: $\lambda_2(T_{2s+4,5}^{s-1,s-1}) = \mathrm{hofmeisterRoot}(s)$.
2. **Hofmeister's maximum $\lambda_2(T)$ theorem**: for every tree $T$ on $n \ge 4$ vertices not
   isomorphic to $T_{n,5}^{s-1,s-1}$, $\lambda_2(T) \le \sqrt{(n - 3)/2}$, with equality iff
   $n = 2s + 3$ and $T \cong T_{n,4}^{s-1,s-1}, T_{n,5}^{s-2,s-1}$, or $T_{n,6}^{s-2,s-2}$.
3. **Misprinted cubic counterexample**: on $T_{6,5}^{0,0} \cong P_6$ ($s = 1$), any positive root
   of $x^3 + x^2 - (s + 1) - s = 0$ is strictly below $\sqrt{3/2} < \lambda_2(T_{6,5}^{0,0})$.

## Main declarations

- `adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot`,
  `adjSecondEigenvalue_eq_hofmeisterRoot_of_iso_endStarTree_five`.
- `adjSecondEigenvalue_le_sqrt_div_two`, `adjSecondEigenvalue_eq_sqrt_div_two_iff`.
- `exists_counterexample_thm_2_6_misprinted_cubic`.

## Source correspondence

- Section 2 (`\label{sec-larg-max}`, `24-12-22.tex`, lines 208–214):
  `adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot`, `adjSecondEigenvalue_le_sqrt_div_two`,
  `adjSecondEigenvalue_eq_sqrt_div_two_iff`.
-/

@[expose] public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708

private noncomputable def isTreeIsoOfInjectiveHom {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (f : T₁ →g T₂) (hf : Function.Injective f) :
    T₁ ≃g T₂ := by
  classical
  let e : V ≃ W :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  let H : SimpleGraph W := T₁.map e
  have hH_le : H ≤ T₂ := fun x y hxy ↦ by
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := (map_adj' e T₁ x y).mp hxy; exact f.map_adj huv
  have hiso₁ : T₁ ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
          obtain ⟨_, a, b, hab, ha, hb⟩ := (map_adj' e T₁ (e u) (e v)).mp h
          rwa [← e.injective ha, ← e.injective hb],
         fun h ↦ (map_adj' e T₁ (e u) (e v)).mpr ⟨e.injective.ne h.ne, u, v, h, rfl, rfl⟩⟩ }
  have hH_edges : H.edgeFinset.card = T₂.edgeFinset.card := by
    have hc1 := h₁.card_edgeFinset; have hc2 := h₂.card_edgeFinset
    have heq : T₁.edgeFinset.card = H.edgeFinset.card := by
      simpa only [← coe_edgeFinset, Finset.coe_sort_coe, Fintype.card_coe] using
        Fintype.card_congr (Iso.mapEdgeSet hiso₁)
    omega
  have hed_eq : H.edgeFinset = T₂.edgeFinset := Finset.eq_of_subset_of_card_le
    (fun ed hed ↦ mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hH_le (mem_edgeFinset.mp hed)))
    hH_edges.ge
  have hH_eq : H = T₂ := by
    ext x y; rw [← mem_edgeSet, ← mem_edgeSet, ← coe_edgeFinset, ← coe_edgeFinset, hed_eq]
  exact hH_eq ▸ hiso₁

/-! ### 5. Even-Order Trees, Hofmeister's Maximum $\lambda_2(T)$ Theorem, and Errata Witness -/

section HofmeisterMaxSecondEigenvalue

private def bridgeJoinStarUnitIsoSucc (k : ℕ) :
    SimpleGraph.bridgeJoin (canonicalStarGraph k) (⊥ : SimpleGraph Unit) none () ≃g
      canonicalStarGraph (k + 1) where
  toFun
    | .inl none => none
    | .inl (some j) => some j.castSucc
    | .inr () => some (Fin.last k)
  invFun
    | none => .inl none
    | some i => if hi : i.1 < k then .inl (some ⟨i.1, hi⟩) else .inr ()
  left_inv
    | .inl none => rfl
    | .inl (some j) => by
      dsimp; split_ifs with hi
      · rfl
      · exact absurd j.2 hi
    | .inr () => by
      dsimp; split_ifs with hi
      · exact absurd hi (Nat.lt_irrefl k)
      · rfl
  right_inv
    | none => rfl
    | some i => by
      dsimp; split_ifs with hi
      · exact congrArg some (Fin.ext rfl)
      · exact congrArg some (Fin.ext (by have := i.2; dsimp; omega))
  map_rel_iff' {a b} := by
    rcases a with ((_ | a) | ⟨⟩) <;> rcases b with ((_ | b) | ⟨⟩) <;>
      simp [canonicalStarGraph_def, starGraph_adj]

private lemma isTree_bot_unit : (⊥ : SimpleGraph Unit).IsTree :=
  ⟨(connected_iff_exists_forall_reachable _).mpr ⟨(), fun ⟨⟩ ↦ .rfl⟩,
   isAcyclic_iff_forall_adj_isBridge.mpr fun _ _ h ↦ h.elim⟩

private lemma isTree_canonicalStarGraph (k : ℕ) : (canonicalStarGraph k).IsTree := by
  induction k with
  | zero =>
    refine ⟨(connected_iff_exists_forall_reachable _).mpr
      ⟨none, fun x ↦ by cases x with | none => exact .rfl | some i => exact i.elim0⟩,
      isAcyclic_iff_forall_adj_isBridge.mpr fun u v h ↦ ?_⟩
    cases u with
    | none =>
      cases v with
      | none => simp [canonicalStarGraph_def] at h
      | some j => exact j.elim0
    | some i => exact i.elim0
  | succ k ih =>
    exact (bridgeJoinStarUnitIsoSucc k).isTree_iff.mp
      (SimpleGraph.bridgeJoin_isTree ih isTree_bot_unit none ())

private def canonicalStarInduceNeSomeZeroIso (k : ℕ) :
    canonicalStarGraph k ≃g
      (canonicalStarGraph (k + 1)).induce {v : Option (Fin (k + 1)) | v ≠ some 0} where
  toFun
    | none => ⟨none, by simp⟩
    | some j => ⟨some j.succ, by simp⟩
  invFun
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some (i.pred (by simpa using hi))
  left_inv x := by cases x <;> simp
  right_inv x := by rcases x with ⟨_ | i, hi⟩ <;> simp
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [canonicalStarGraph_def, starGraph_adj]

private lemma charpoly_induce_ne_none_canonicalStarGraph (k : ℕ) :
    (((canonicalStarGraph k).induce {v : Option (Fin k) | v ≠ none}).adjMatrix ℝ).charpoly =
      X ^ k := by
  have hzero : ((canonicalStarGraph k).induce {v : Option (Fin k) | v ≠ none}).adjMatrix ℝ = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_ofPred_eq] at ha hb
    cases a with
    | none => exact (ha rfl).elim
    | some _ =>
      cases b with
      | none => exact (hb rfl).elim
      | some _ => simp [adjMatrix_apply, canonicalStarGraph_def, starGraph_adj]
  have hcard : Fintype.card {v : Option (Fin k) | v ≠ none} = k := by
    change Fintype.card {v : Option (Fin k) // v ≠ none} = k
    simp [Fintype.card_subtype_compl]
  rw [hzero, Matrix.charpoly_zero, hcard]

private lemma charpoly_adjMatrix_canonicalStarGraph {k : ℕ} (hk : 1 ≤ k) :
    ((canonicalStarGraph k).adjMatrix ℝ).charpoly = X ^ (k - 1) * (X ^ 2 - C (k : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction m with
  | zero =>
    have hiso := (bridgeJoinStarUnitIsoSucc 0).symm
    have h0 : ((canonicalStarGraph 0).adjMatrix ℝ).charpoly = X := by
      have : Unique (Option (Fin 0)) :=
        { default := none, uniq := fun x ↦ by cases x with | none => rfl | some i => exact i.elim0 }
      exact SimpleGraph.charpoly_adjMatrix_of_unique _ ℝ
    have hemp : IsEmpty {w : Unit | w ≠ ()} := ⟨fun ⟨⟨⟩, h⟩ ↦ h rfl⟩
    rw [hiso.charpoly_adjMatrix_eq ℝ, SimpleGraph.charpoly_adjMatrix_bridgeJoin, h0,
      SimpleGraph.charpoly_adjMatrix_of_unique, charpoly_induce_ne_none_canonicalStarGraph,
      SimpleGraph.charpoly_adjMatrix_of_isEmpty]
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, map_one]; ring
  | succ m ih =>
    have hiso := (bridgeJoinStarUnitIsoSucc (m + 1)).symm
    have hemp : IsEmpty {w : Unit | w ≠ ()} := ⟨fun ⟨⟨⟩, h⟩ ↦ h rfl⟩
    rw [hiso.charpoly_adjMatrix_eq ℝ, SimpleGraph.charpoly_adjMatrix_bridgeJoin,
      ih (Nat.succ_pos m), SimpleGraph.charpoly_adjMatrix_of_unique,
      charpoly_induce_ne_none_canonicalStarGraph, SimpleGraph.charpoly_adjMatrix_of_isEmpty]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private noncomputable def endStarTreeFiveEvenIsoBridgeJoin {s : ℕ} (hs : 1 ≤ s) :
    endStarTree 5 (s - 1) (s - 1) ≃g
      SimpleGraph.bridgeJoin (canonicalStarGraph (s + 1)) (canonicalStarGraph (s + 1))
        (some 0) (some 0) := by
  let f : Option (Fin (s + 1)) ⊕ Option (Fin (s + 1)) → EndStarVertex 5 (s - 1) (s - 1)
    | .inl none => .spine 1
    | .inl (some i) => if _ : i.1 = 0 then .spine 2 else if _ : i.1 = 1 then .spine 0
        else .leftLeaf ⟨i.1 - 2, by have := i.2; omega⟩
    | .inr none => .spine 4
    | .inr (some i) => if _ : i.1 = 0 then .spine 3 else if _ : i.1 = 1 then .spine 5
        else .rightLeaf ⟨i.1 - 2, by have := i.2; omega⟩
  let g : EndStarVertex 5 (s - 1) (s - 1) → Option (Fin (s + 1)) ⊕ Option (Fin (s + 1))
    | .spine ⟨0, _⟩ => .inl (some ⟨1, by omega⟩)
    | .spine ⟨1, _⟩ => .inl none
    | .spine ⟨2, _⟩ => .inl (some 0)
    | .spine ⟨3, _⟩ => .inr (some 0)
    | .spine ⟨4, _⟩ => .inr none
    | .spine ⟨5, _⟩ => .inr (some ⟨1, by omega⟩)
    | .leftLeaf j => .inl (some ⟨j.1 + 2, by omega⟩)
    | .rightLeaf k => .inr (some ⟨k.1 + 2, by omega⟩)
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := g) fun x ↦ by
    rcases x with ((_ | i) | (_ | i))
    · rfl
    · dsimp [f, g]; split_ifs with h0 h1
      · exact congrArg (Sum.inl ∘ some) (Fin.ext h0.symm)
      · exact congrArg (Sum.inl ∘ some) (Fin.ext h1.symm)
      · exact congrArg (Sum.inl ∘ some) (Fin.ext (by dsimp; omega))
    · rfl
    · dsimp [f, g]; split_ifs with h0 h1
      · exact congrArg (Sum.inr ∘ some) (Fin.ext h0.symm)
      · exact congrArg (Sum.inr ∘ some) (Fin.ext h1.symm)
      · exact congrArg (Sum.inr ∘ some) (Fin.ext (by dsimp; omega))
  have htree := SimpleGraph.bridgeJoin_isTree (isTree_canonicalStarGraph (s + 1))
    (isTree_canonicalStarGraph (s + 1)) (some 0) (some 0)
  have hcard : Fintype.card (Option (Fin (s + 1)) ⊕ Option (Fin (s + 1))) =
      Fintype.card (EndStarVertex 5 (s - 1) (s - 1)) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, card_endStarVertex]; omega
  refine (isTreeIsoOfInjectiveHom htree (isTree_endStarTree 5 (s - 1) (s - 1)) hcard
    ⟨f, fun {u v} hadj ↦ ?_⟩ hinj).symm
  have hL : ∀ i : Fin (s + 1),
      (endStarTree 5 (s - 1) (s - 1)).Adj (.spine 1) (f (.inl (some i))) :=
    fun i ↦ by dsimp [f]; split_ifs with h0 h1 <;> simp [pathGraph_adj]
  have hR : ∀ i : Fin (s + 1),
      (endStarTree 5 (s - 1) (s - 1)).Adj (.spine 4) (f (.inr (some i))) :=
    fun i ↦ by dsimp [f]; split_ifs with h0 h1 <;> simp [pathGraph_adj]
  rcases u with ((_ | i) | (_ | i)) <;> rcases v with ((_ | j) | (_ | j))
  · simp [canonicalStarGraph_def] at hadj
  · exact hL j
  · simp at hadj
  · simp at hadj
  · exact (hL i).symm
  · simp [canonicalStarGraph_def, starGraph_adj] at hadj
  · simp at hadj
  · obtain ⟨hi, hj⟩ := (SimpleGraph.bridgeJoin_adj_inl_inr _ _ _ _ _ _).mp hadj
    cases Option.some.inj hi; cases Option.some.inj hj; dsimp [f]; simp [pathGraph_adj]
  · simp at hadj
  · simp at hadj
  · simp [canonicalStarGraph_def] at hadj
  · exact hR j
  · simp at hadj
  · obtain ⟨hi, hj⟩ := (SimpleGraph.bridgeJoin_adj_inr_inl _ _ _ _ _ _).mp hadj
    cases Option.some.inj hi; cases Option.some.inj hj; dsimp [f]; simp [pathGraph_adj]
  · exact (hR i).symm
  · simp [canonicalStarGraph_def, starGraph_adj] at hadj

/-- **Hofmeister's theorem on the even-order extremal family**: for every `1 ≤ s`,
`adjSecondEigenvalue (endStarTree 5 (s - 1) (s - 1)) = hofmeisterRoot s`. -/
theorem adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot {s : ℕ} (hs : 1 ≤ s) :
    adjSecondEigenvalue (endStarTree 5 (s - 1) (s - 1)) = hofmeisterRoot s := by
  obtain ⟨r₁, r₂, hr₁_lt, hr₂_gt, hr₂_lt, hfac⟩ := exists_factorization_hofmeisterCubic hs
  let r₃ := hofmeisterRoot s
  have hr₃_gt : 1 < r₃ := one_lt_hofmeisterRoot hs
  have hcomp : -((hofmeisterCubic s).comp (-X)) =
      (X - C (-r₁)) * (X - C (-r₂)) * (X - C (-r₃)) := by
    rw [hfac]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      map_neg]
    dsimp [r₃]; ring
  have hcomp_def : -((hofmeisterCubic s).comp (-X)) =
      X ^ 3 - X ^ 2 - C ((s : ℝ) + 1) * X + C (s : ℝ) := by
    rw [hofmeisterCubic_def]
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp]; ring
  have hch : ((endStarTree 5 (s - 1) (s - 1)).adjMatrix ℝ).charpoly =
      X ^ (2 * s - 2) * (X - C (-r₁)) * (X - C r₃) * (X - C (-r₂)) *
        (X - C r₂) * (X - C (-r₃)) * (X - C r₁) := by
    rw [(endStarTreeFiveEvenIsoBridgeJoin hs).charpoly_adjMatrix_eq ℝ,
      SimpleGraph.charpoly_adjMatrix_bridgeJoin,
      ← (canonicalStarInduceNeSomeZeroIso s).charpoly_adjMatrix_eq ℝ,
      charpoly_adjMatrix_canonicalStarGraph (by omega : 1 ≤ s + 1),
      charpoly_adjMatrix_canonicalStarGraph hs]
    have hpow : X ^ s = X ^ (s - 1) * (X : ℝ[X]) := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    have hpow2 : (X : ℝ[X]) ^ (s - 1) * X ^ (s - 1) = X ^ (2 * s - 2) := by
      rw [← pow_add, show (s - 1) + (s - 1) = 2 * s - 2 by omega]
    have hdiff : (X * (X ^ 2 - C ((s : ℝ) + 1))) ^ 2 - (X ^ 2 - C (s : ℝ)) ^ 2 =
        hofmeisterCubic s * -((hofmeisterCubic s).comp (-X)) := by
      rw [hcomp_def, hofmeisterCubic_def]; ring
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) * (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) -
          (X ^ (s - 1) * (X ^ 2 - C (s : ℝ))) * (X ^ (s - 1) * (X ^ 2 - C (s : ℝ)))
        = (X ^ (s - 1) * X ^ (s - 1)) *
            ((X * (X ^ 2 - C ((s : ℝ) + 1))) ^ 2 - (X ^ 2 - C (s : ℝ)) ^ 2) := by
          rw [hpow]; ring
      _ = X ^ (2 * s - 2) * (hofmeisterCubic s * -((hofmeisterCubic s).comp (-X))) := by
          rw [hpow2, hdiff]
      _ = _ := by rw [hcomp, hfac]; dsimp [r₃]; ring
  refine adjSecondEigenvalue_eq_of_roots_cons
    (r₁ := -r₁) (r₂ := r₃)
    (S := (-r₂) ::ₘ r₂ ::ₘ (-r₃) ::ₘ r₁ ::ₘ Multiset.replicate (2 * s - 2) 0)
    (by linarith) (fun x hx ↦ ?_) ?_
  · simp only [Multiset.mem_cons, Multiset.mem_replicate] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨-, rfl⟩ <;> linarith
  · rw [hch]
    have hx : (X ^ (2 * s - 2) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hn : ∀ a : ℝ, (X - C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hx (hn _)) (hn _)) (hn _)) (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hx (hn _)) (hn _)) (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          hx (hn _)) (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero hx (hn _)), Polynomial.roots_pow, Polynomial.roots_X,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]
    simp only [← Multiset.singleton_add]; abel

/-- Any finite graph `T` isomorphic to `endStarTree 5 (s - 1) (s - 1)` (`1 ≤ s`) has
`adjSecondEigenvalue T = hofmeisterRoot s`. -/
theorem adjSecondEigenvalue_eq_hofmeisterRoot_of_iso_endStarTree_five
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {s : ℕ} (hs : 1 ≤ s)
    (hiso : Nonempty (T ≃g endStarTree 5 (s - 1) (s - 1))) :
    adjSecondEigenvalue T = hofmeisterRoot s := by
  obtain ⟨φ⟩ := hiso
  rw [adjSecondEigenvalue_iso φ, adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot hs]

private lemma card_filter_ge_X_sq_sub_C {t μ : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    (((X ^ 2 - C t : ℝ[X]).roots).filter (fun x ↦ μ ≤ x)).card =
      if μ ^ 2 ≤ t then 1 else 0 := by
  have hfac : (X ^ 2 - C t : ℝ[X]) = (X - C (Real.sqrt t)) * (X - C (-Real.sqrt t)) := by
    conv_lhs => rw [← Real.sq_sqrt ht]
    simp only [C_pow, map_neg]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton, Multiset.filter_singleton]
  have hneg : ¬ (μ ≤ -Real.sqrt t) := by linarith [Real.sqrt_nonneg t]
  have hiff : μ ≤ Real.sqrt t ↔ μ ^ 2 ≤ t :=
    ⟨fun h ↦ by
      have := mul_self_le_mul_self hμ.le h
      rwa [← sq, ← sq, Real.sq_sqrt ht] at this,
     Real.le_sqrt_of_sq_le⟩
  by_cases h : μ ^ 2 ≤ t
  · simp [h, hiff.mpr h, hneg]
  · simp [h, mt hiff.mp h, hneg]

private lemma adjSecondEigenvalue_lt_of_biquadratic
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {b c μ : ℝ}
    (hμ : 0 < μ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hdisc : 4 * c ≤ b ^ 2)
    (ht₂ : b - Real.sqrt (b ^ 2 - 4 * c) < 2 * μ ^ 2)
    (hch : (G.adjMatrix ℝ).charpoly = X ^ m * (X ^ 4 - C b * X ^ 2 + C c)) :
    adjSecondEigenvalue G < μ := by
  let d := Real.sqrt (b ^ 2 - 4 * c)
  let t₁ := (b + d) / 2
  let t₂ := (b - d) / 2
  have hd_sq : d ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (by linarith)
  have hd_le_b : d ≤ b := Real.sqrt_le_iff.mpr ⟨hb, by linarith⟩
  have ht₂_nn : 0 ≤ t₂ := by dsimp [t₂]; linarith
  have ht₁_nn : 0 ≤ t₁ := by dsimp [t₁]; linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]
  have hvieta_sum : t₁ + t₂ = b := by dsimp [t₁, t₂]; ring
  have hvieta_mul : t₁ * t₂ = c := by dsimp [t₁, t₂]; nlinarith [hd_sq]
  have hfac : (X ^ 4 - C b * X ^ 2 + C c : ℝ[X]) = (X ^ 2 - C t₁) * (X ^ 2 - C t₂) := by
    rw [← hvieta_sum, ← hvieta_mul]; simp only [C_add, C_mul]; ring
  have hne1 : (X ^ 2 - C t₁ : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    have h2 := congrArg (Polynomial.eval 1) h0
    simp at h1 h2; linarith
  have hne2 : (X ^ 2 - C t₂ : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    have h2 := congrArg (Polynomial.eval 1) h0
    simp at h1 h2; linarith
  have hxm : (X ^ m : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  refine adjSecondEigenvalue_lt_of_card_filter_ge_le_one ?_
  rw [hch, hfac, ← mul_assoc, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hxm hne1) hne2),
    Polynomial.roots_mul (mul_ne_zero hxm hne1), Polynomial.roots_pow, Polynomial.roots_X,
    Multiset.nsmul_singleton, Multiset.filter_add, Multiset.filter_add, Multiset.card_add,
    Multiset.card_add, Multiset.filter_eq_nil.mpr (fun x hx ↦ by
      rw [Multiset.mem_replicate] at hx; linarith [hx.2]),
    card_filter_ge_X_sq_sub_C hμ ht₁_nn, card_filter_ge_X_sq_sub_C hμ ht₂_nn]
  have hnot2 : ¬ (μ ^ 2 ≤ t₂) := by dsimp [t₂]; linarith
  simp only [Multiset.card_zero, zero_add, hnot2, ↓reduceIte, add_zero]
  split_ifs <;> omega

private lemma adjSecondEigenvalue_bridgeJoin_two_stars_lt {s : ℕ} (hs : 1 ≤ s)
    (u v : Option (Fin (s + 1))) (hnot : ¬ (u = some 0 ∧ v = some 0))
    (hu : u = none ∨ u = some 0) (hv : v = none ∨ v = some 0) :
    adjSecondEigenvalue (SimpleGraph.bridgeJoin
      (canonicalStarGraph (s + 1)) (canonicalStarGraph (s + 1)) u v) <
      Real.sqrt ((s : ℝ) + 1 / 2) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set μ := Real.sqrt ((s : ℝ) + 1 / 2)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by linarith)
  have hμ_sq : μ ^ 2 = (s : ℝ) + 1 / 2 := Real.sq_sqrt (by linarith)
  have hstar_ch := charpoly_adjMatrix_canonicalStarGraph (by omega : 1 ≤ s + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hstar_ch
  have hleaf_ch : (((canonicalStarGraph (s + 1)).induce
      {w : Option (Fin (s + 1)) | w ≠ some 0}).adjMatrix ℝ).charpoly =
      X ^ (s - 1) * (X ^ 2 - C (s : ℝ)) := by
    rw [← (canonicalStarInduceNeSomeZeroIso s).charpoly_adjMatrix_eq ℝ,
      charpoly_adjMatrix_canonicalStarGraph hs]
  have hnone_some : adjSecondEigenvalue (SimpleGraph.bridgeJoin
      (canonicalStarGraph (s + 1)) (canonicalStarGraph (s + 1)) none (some 0)) < μ := by
    refine adjSecondEigenvalue_lt_of_biquadratic (m := 2 * s)
      (b := 2 * (s : ℝ) + 3) (c := (s : ℝ) ^ 2 + 3 * s + 1) hμ_pos (by positivity) (by positivity)
      (by nlinarith) ?_ ?_
    · rw [hμ_sq, show (2 * (s : ℝ) + 3) ^ 2 - 4 * ((s : ℝ) ^ 2 + 3 * s + 1) = 5 by ring]
      linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2 : ℝ) ^ 2 < 5)]
    · rw [SimpleGraph.charpoly_adjMatrix_bridgeJoin, hstar_ch,
        charpoly_induce_ne_none_canonicalStarGraph, hleaf_ch]
      have hp1 : (X : ℝ[X]) ^ s * X ^ s = X ^ (2 * s) := by rw [← pow_add, two_mul]
      have hp2 : (X : ℝ[X]) ^ (s + 1) * X ^ (s - 1) = X ^ (2 * s) := by
        rw [← pow_add]; congr 1; omega
      calc (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) * (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) -
            X ^ (s + 1) * (X ^ (s - 1) * (X ^ 2 - C (s : ℝ)))
          = (X ^ s * X ^ s) * (X ^ 2 - C ((s : ℝ) + 1)) ^ 2 -
              (X ^ (s + 1) * X ^ (s - 1)) * (X ^ 2 - C (s : ℝ)) := by ring
        _ = X ^ (2 * s) *
              (X ^ 4 - C (2 * (s : ℝ) + 3) * X ^ 2 + C ((s : ℝ) ^ 2 + 3 * s + 1)) := by
            rw [hp1, hp2]; simp only [C_add, C_mul, C_pow, C_ofNat, map_one]; ring
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · refine adjSecondEigenvalue_lt_of_biquadratic (m := 2 * s)
      (b := 2 * (s : ℝ) + 3) (c := ((s : ℝ) + 1) ^ 2) hμ_pos (by positivity) (sq_nonneg _)
      (by nlinarith) ?_ ?_
    · rw [hμ_sq, show (2 * (s : ℝ) + 3) ^ 2 - 4 * ((s : ℝ) + 1) ^ 2 = 4 * s + 5 by ring]
      linarith [(Real.lt_sqrt (by norm_num)).mpr (by linarith : (2 : ℝ) ^ 2 < 4 * s + 5)]
    · rw [SimpleGraph.charpoly_adjMatrix_bridgeJoin, hstar_ch,
        charpoly_induce_ne_none_canonicalStarGraph]
      have hp1 : (X : ℝ[X]) ^ s * X ^ s = X ^ (2 * s) := by rw [← pow_add, two_mul]
      have hp2 : (X : ℝ[X]) ^ (s + 1) * X ^ (s + 1) = X ^ (2 * s) * X ^ 2 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) * (X ^ s * (X ^ 2 - C ((s : ℝ) + 1))) -
            X ^ (s + 1) * X ^ (s + 1)
          = (X ^ s * X ^ s) * (X ^ 2 - C ((s : ℝ) + 1)) ^ 2 - (X ^ (s + 1) * X ^ (s + 1)) := by ring
        _ = X ^ (2 * s) * (X ^ 4 - C (2 * (s : ℝ) + 3) * X ^ 2 + C (((s : ℝ) + 1) ^ 2)) := by
            rw [hp1, hp2]; simp only [C_add, C_mul, C_pow, C_ofNat, map_one]; ring
  · exact hnone_some
  · rw [adjSecondEigenvalue_iso (SimpleGraph.bridgeJoinSymmIso _ _ _ _)]; exact hnone_some
  · exact (hnot ⟨rfl, rfl⟩).elim

private lemma nonStar_tree_adjSpectralRadius_lt_of_three_le {W : Type*} [Fintype W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (hB : B.IsTree) {s : ℕ} (hs : 3 ≤ s)
    (hcard : Fintype.card W = s + 2) (hnot : ¬ Nonempty (B ≃g canonicalStarGraph (s + 1))) :
    B.adjSpectralRadius < Real.sqrt ((s : ℝ) + 1 / 2) := by
  classical
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hW4 : 4 ≤ Fintype.card W := by omega
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases ht3 : Nonempty (B ≃g treeT3 0 (s - 2))
  · obtain ⟨φ⟩ := ht3; rw [φ.adjSpectralRadius_eq]
    have hmem : (treeT3 0 (s - 2)).adjSpectralRadius ∈
        ((treeT3 0 (s - 2)).adjMatrix ℝ).charpoly.roots := by
      rw [SimpleGraph.roots_charpoly_adjMatrix_real, Multiset.mem_map]
      exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _),
        (treeT3 0 (s - 2)).adjSpectralRadius_eq_adjEigenvalues_zero.symm⟩
    set D := Real.sqrt
      (((0 : ℕ) + (s - 2 : ℕ) + 3 : ℝ) ^ 2 - 4 * ((0 : ℕ) + 1 : ℝ) * ((s - 2 : ℕ) + 1 : ℝ))
    have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
    have hs2_nn : (0 : ℝ) ≤ (s - 2 : ℕ) := Nat.cast_nonneg _
    have hc0 : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
    have hr1_ge : treeT3AdjPosRoot2 0 (s - 2) ≤ treeT3AdjPosRoot1 0 (s - 2) := by
      rw [treeT3AdjPosRoot1_def, treeT3AdjPosRoot2_def]
      change Real.sqrt ((((0 : ℕ) + (s - 2 : ℕ) + 3 : ℝ) - D) / 2) ≤
        Real.sqrt ((((0 : ℕ) + (s - 2 : ℕ) + 3 : ℝ) + D) / 2)
      exact Real.sqrt_le_sqrt (by linarith)
    have hr1_nn : 0 ≤ treeT3AdjPosRoot1 0 (s - 2) := by
      rw [treeT3AdjPosRoot1_def]; exact Real.sqrt_nonneg _
    have hr2_nn : 0 ≤ treeT3AdjPosRoot2 0 (s - 2) := by
      rw [treeT3AdjPosRoot2_def]; exact Real.sqrt_nonneg _
    have hle_r1 : (treeT3 0 (s - 2)).adjSpectralRadius ≤ treeT3AdjPosRoot1 0 (s - 2) := by
      have h0 : Polynomial.eval ((treeT3 0 (s - 2)).adjSpectralRadius)
          (((treeT3 0 (s - 2)).adjMatrix ℝ).charpoly) = 0 :=
        Polynomial.isRoot_of_mem_roots hmem
      rw [charpoly_adjMatrix_treeT3] at h0
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
      rcases mul_eq_zero.mp h0 with h0 | h0
      · rcases mul_eq_zero.mp h0 with h0 | h0
        · rcases mul_eq_zero.mp h0 with h0 | h0
          · rcases mul_eq_zero.mp h0 with h0 | h0
            · linarith [eq_zero_of_pow_eq_zero h0]
            · linarith
          · linarith
        · linarith
      · linarith
    refine hle_r1.trans_lt ?_
    rw [treeT3AdjPosRoot1_def]
    change Real.sqrt ((((0 : ℕ) + (s - 2 : ℕ) + 3 : ℝ) + D) / 2) < Real.sqrt ((s : ℝ) + 1 / 2)
    refine Real.sqrt_lt_sqrt (by linarith) ?_
    have hs2_eq : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]
    have hD_lt : D < s := by
      dsimp [D]
      exact (Real.sqrt_lt' (by linarith)).mpr (by rw [hc0, hs2_eq]; nlinarith)
    linarith
  · have hyuan : 1 ≤ adjSecondEigenvalue B := one_le_adjSecondEigenvalue hB hW4
      (by rwa [show Fintype.card W - 1 = s + 1 by omega])
      (by rwa [show Fintype.card W - 4 = s - 2 by omega])
    let i0 : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
    let i1 : Fin (Fintype.card W) := ⟨1, Fintype.one_lt_card⟩
    let S4 : Finset (Fin (Fintype.card W)) := {i0, i1, Fin.rev i1, Fin.rev i0}
    have hbip := isBipartite_of_isTree hB
    have he0 : B.adjEigenvalues i0 = B.adjSpectralRadius :=
      B.adjSpectralRadius_eq_adjEigenvalues_zero.symm
    have hel0 : B.adjEigenvalues (Fin.rev i0) = -B.adjSpectralRadius := by
      rw [hbip.adjEigenvalues_rev i0, he0]
    have hel1 : B.adjEigenvalues (Fin.rev i1) = -adjSecondEigenvalue B :=
      hbip.adjEigenvalues_rev i1
    have hsum4 : ∑ i ∈ S4, B.adjEigenvalues i ^ 2 =
        2 * B.adjSpectralRadius ^ 2 + 2 * adjSecondEigenvalue B ^ 2 := by
      dsimp [S4]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            i0, i1, Fin.val_rev]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            i0, i1, Fin.val_rev]; omega),
        Finset.sum_pair (Fin.rev_injective.ne (by simp [Fin.ext_iff, i0, i1])),
        he0, hel0, hel1]
      change B.adjSpectralRadius ^ 2 + (adjSecondEigenvalue B ^ 2 +
        ((-adjSecondEigenvalue B) ^ 2 + (-B.adjSpectralRadius) ^ 2)) = _; ring
    have hle_tot : ∑ i ∈ S4, B.adjEigenvalues i ^ 2 ≤ ∑ i, B.adjEigenvalues i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hedges : B.edgeFinset.card = s + 1 := by have := hB.card_edgeFinset; omega
    rw [hsum4, B.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hedges] at hle_tot
    push_cast at hle_tot
    have hsq1 : 1 ≤ adjSecondEigenvalue B ^ 2 := by nlinarith
    have hrho_le : B.adjSpectralRadius ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by linarith)
    exact hrho_le.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by linarith))

private lemma charpoly_pathGraph_four_and_deletions (u : Fin 4) :
    ((pathGraph 4).adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 ∧
      (((pathGraph 4).induce {v : Fin 4 | v ≠ u}).adjMatrix ℝ).charpoly ∈
        ({X ^ 3 - 2 * X, X ^ 3 - X} : Set ℝ[X]) := by
  have hp2 := SimpleGraph.charpoly_adjMatrix_pathGraph_two ℝ
  have hp3 : ((pathGraph 3).adjMatrix ℝ).charpoly = X ^ 3 - 2 * X := by
    rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 1, hp2,
      SimpleGraph.charpoly_adjMatrix_pathGraph_one]; ring
  have hp4 : ((pathGraph 4).adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 := by
    rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 2, hp3, hp2]; ring
  refine ⟨hp4, ?_⟩
  have hiso0 : pathGraph 3 ≃g (pathGraph 4).induce {v : Fin 4 | v ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun ⟨v, hv⟩ ↦ v.pred hv
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.succ_pred v hv)
      map_rel_iff' := fun {i j} ↦ by simp [pathGraph_adj] }
  have hiso3 : pathGraph 3 ≃g (pathGraph 4).induce {v : Fin 4 | v ≠ 3} :=
    { toFun := fun i ↦ ⟨i.castSucc, by have := i.2; simp [Fin.ext_iff]; omega⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v.1, by have := v.2; simp [Fin.ext_iff] at hv; omega⟩
      left_inv := fun i ↦ Fin.ext rfl
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Fin.ext rfl)
      map_rel_iff' := fun {i j} ↦ by simp [pathGraph_adj] }
  have hiso1 : ((⊥ : SimpleGraph Unit) ⊕g pathGraph 2) ≃g
      (pathGraph 4).induce {v : Fin 4 | v ≠ 1} :=
    { toFun := fun x ↦ match x with
        | .inl () => ⟨0, by decide⟩ | .inr 0 => ⟨2, by decide⟩ | .inr 1 => ⟨3, by decide⟩
      invFun := fun ⟨v, _⟩ ↦ if v = 0 then .inl () else if v = 2 then .inr 0 else .inr 1
      left_inv := fun x ↦ by
        rcases x with (⟨⟩ | i)
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢
      map_rel_iff' := fun {x y} ↦ by
        rcases x with (⟨⟩ | i) <;> rcases y with (⟨⟩ | j)
        · simp
        · fin_cases j <;> simp [pathGraph_adj]
        · fin_cases i <;> simp [pathGraph_adj]
        · fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] }
  have hiso2 : ((⊥ : SimpleGraph Unit) ⊕g pathGraph 2) ≃g
      (pathGraph 4).induce {v : Fin 4 | v ≠ 2} :=
    { toFun := fun x ↦ match x with
        | .inl () => ⟨3, by decide⟩ | .inr 0 => ⟨0, by decide⟩ | .inr 1 => ⟨1, by decide⟩
      invFun := fun ⟨v, _⟩ ↦ if v = 3 then .inl () else if v = 0 then .inr 0 else .inr 1
      left_inv := fun x ↦ by
        rcases x with (⟨⟩ | i)
        · rfl
        · fin_cases i <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢
      map_rel_iff' := fun {x y} ↦ by
        rcases x with (⟨⟩ | i) <;> rcases y with (⟨⟩ | j)
        · simp
        · fin_cases j <;> simp [pathGraph_adj]
        · fin_cases i <;> simp [pathGraph_adj]
        · fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] }
  have hsum_ch : (((⊥ : SimpleGraph Unit) ⊕g pathGraph 2).adjMatrix ℝ).charpoly = X ^ 3 - X := by
    rw [SimpleGraph.charpoly_adjMatrix_sum, SimpleGraph.charpoly_adjMatrix_of_unique, hp2]; ring
  fin_cases u
  · exact Or.inl ((hiso0.symm.charpoly_adjMatrix_eq ℝ).trans hp3)
  · exact Or.inr ((hiso1.symm.charpoly_adjMatrix_eq ℝ).trans hsum_ch)
  · exact Or.inr ((hiso2.symm.charpoly_adjMatrix_eq ℝ).trans hsum_ch)
  · exact Or.inl ((hiso3.symm.charpoly_adjMatrix_eq ℝ).trans hp3)

private lemma adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℝ[X]}
    (hq_m : q.Monic) (hq_d : q.natDegree = 4)
    {a₀ a₁ a₂ a₃ a₄ : ℝ} (ha0 : 0 ≤ a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h3_le : a₃ ≤ 5 / 2) (h34 : a₃ < a₄)
    (he0 : 0 ≤ q.eval a₀) (he1 : q.eval a₁ < 0) (he2 : 0 < q.eval a₂)
    (he3 : q.eval a₃ < 0) (he4 : 0 < q.eval a₄)
    (hch : (G.adjMatrix ℝ).charpoly = q.comp (X ^ 2)) :
    adjSecondEigenvalue G < Real.sqrt (5 / 2) := by
  obtain ⟨r₀, ⟨hr₀_lo, hr₀_hi⟩, hr₀⟩ := intermediate_value_Icc' h01.le q.continuous.continuousOn
    ⟨he1.le, he0⟩
  have hr₀_lt : r₀ < a₁ := hr₀_hi.lt_of_ne fun h ↦ by subst h; linarith
  obtain ⟨r₁, ⟨hr₁_lo, hr₁_hi⟩, hr₁⟩ := intermediate_value_Icc h12.le q.continuous.continuousOn
    ⟨he1.le, he2.le⟩
  have hr₁_gt : a₁ < r₁ := hr₁_lo.lt_of_ne fun h ↦ by subst h; linarith
  have hr₁_lt : r₁ < a₂ := hr₁_hi.lt_of_ne fun h ↦ by subst h; linarith
  obtain ⟨r₂, ⟨hr₂_lo, hr₂_hi⟩, hr₂⟩ := intermediate_value_Icc' h23.le q.continuous.continuousOn
    ⟨he3.le, he2.le⟩
  have hr₂_gt : a₂ < r₂ := hr₂_lo.lt_of_ne fun h ↦ by subst h; linarith
  have hr₂_lt : r₂ < a₃ := hr₂_hi.lt_of_ne fun h ↦ by subst h; linarith
  obtain ⟨r₃, ⟨hr₃_lo, _⟩, hr₃⟩ := intermediate_value_Icc h34.le q.continuous.continuousOn
    ⟨he3.le, he4.le⟩
  have hr₃_gt : a₃ < r₃ := hr₃_lo.lt_of_ne fun h ↦ by subst h; linarith
  have hprod := monic_eq_prod_of_strictMono_roots hq_m hq_d (r := ![r₀, r₁, r₂, r₃])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    (fun i ↦ by
      fin_cases i
      · exact hr₀
      · exact hr₁
      · exact hr₂
      · exact hr₃)
  have hprod' : q = (X - C r₀) * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [hprod, Fin.prod_univ_four]; simp only [mul_assoc]; rfl
  have hμ : (0 : ℝ) < Real.sqrt (5 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hμ_sq : Real.sqrt (5 / 2) ^ 2 = 5 / 2 := Real.sq_sqrt (by norm_num)
  have hne : ∀ t : ℝ, (X ^ 2 - C t : ℝ[X]) ≠ 0 := fun t h0 ↦ by
    have h1 := congrArg (Polynomial.eval 0) h0
    have h2 := congrArg (Polynomial.eval 1) h0
    simp at h1 h2; linarith
  refine adjSecondEigenvalue_lt_of_card_filter_ge_le_one ?_
  have hch' : (G.adjMatrix ℝ).charpoly =
      (X ^ 2 - C r₀) * (X ^ 2 - C r₁) * (X ^ 2 - C r₂) * (X ^ 2 - C r₃) := by
    rw [hch, hprod']
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      mul_assoc]
  rw [hch', Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne r₀) (hne r₁))
        (hne r₂)) (hne r₃)),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne r₀) (hne r₁)) (hne r₂)),
    Polynomial.roots_mul (mul_ne_zero (hne r₀) (hne r₁)), Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_add, Multiset.card_add, Multiset.card_add, Multiset.card_add,
    card_filter_ge_X_sq_sub_C hμ (by linarith), card_filter_ge_X_sq_sub_C hμ (by linarith),
    card_filter_ge_X_sq_sub_C hμ (by linarith), card_filter_ge_X_sq_sub_C hμ (by linarith),
    hμ_sq]
  have hn0 : ¬ ((5 : ℝ) / 2 ≤ r₀) := by linarith
  have hn1 : ¬ ((5 : ℝ) / 2 ≤ r₁) := by linarith
  have hn2 : ¬ ((5 : ℝ) / 2 ≤ r₂) := by linarith
  simp only [hn0, hn1, hn2, ↓reduceIte, zero_add]; split_ifs <;> omega

private lemma adjSecondEigenvalue_bridgeJoin_eight_lt
    {W₂ : Type*} [Fintype W₂] [DecidableEq W₂] {B₂ : SimpleGraph W₂} [DecidableRel B₂.Adj]
    (hB₂_ch : ((B₂.adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 ∧
        ∀ v : W₂, ((B₂.induce {w : W₂ | w ≠ v}).adjMatrix ℝ).charpoly ∈
          ({X ^ 3 - 2 * X, X ^ 3 - X} : Set ℝ[X])) ∨
      ((B₂.adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 ∧
        ∀ v : W₂, ((B₂.induce {w : W₂ | w ≠ v}).adjMatrix ℝ).charpoly ∈
          ({X ^ 3, X ^ 3 - 2 * X} : Set ℝ[X])))
    (u : Fin 4) (v : W₂) :
    adjSecondEigenvalue (SimpleGraph.bridgeJoin (pathGraph 4) B₂ u v) < Real.sqrt (5 / 2) := by
  obtain ⟨hp4, hdu⟩ := charpoly_pathGraph_four_and_deletions u
  have hbr := SimpleGraph.charpoly_adjMatrix_bridgeJoin (R := ℝ) (pathGraph 4) B₂ u v
  rw [hp4] at hbr
  rcases hB₂_ch with ⟨hb2, hdv⟩ | ⟨hb2, hdv⟩
  · rw [hb2] at hbr
    rcases hdu with hu | hu <;> rcases hdv v with hv | hv <;> rw [hu, hv] at hbr
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 15 * X ^ 2 - 10 * X + 1)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 2) (a₂ := 3 / 2) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 14 * X ^ 2 - 8 * X + 1)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 2) (a₂ := 3 / 2) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 14 * X ^ 2 - 8 * X + 1)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 2) (a₂ := 3 / 2) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 13 * X ^ 2 - 7 * X + 1)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 2) (a₂ := 3 / 2) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
  · rw [hb2] at hbr
    rcases hdu with hu | hu <;> rcases hdv v with hv | hv <;> rw [hu, hv] at hbr
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 12 * X ^ 2 - 3 * X)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 5) (a₂ := 1) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 14 * X ^ 2 - 7 * X)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 5) (a₂ := 1) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 11 * X ^ 2 - 3 * X)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 5) (a₂ := 1) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring
    · refine adjSecondEigenvalue_lt_sqrt_five_halves_of_even_quartic
        (q := X ^ 4 - 7 * X ^ 3 + 13 * X ^ 2 - 5 * X)
        (by monicity!) (by compute_degree!) (a₀ := 0) (a₁ := 1 / 5) (a₂ := 1) (a₃ := 5 / 2)
        (a₄ := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      rw [hbr]; simp [Polynomial.X_comp]; ring

private noncomputable def bridgeTreeIsoBridgeJoin {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (hxy : T.Adj x y)
    [Fintype (T.bridgeReachSet x y)] [Fintype (T.bridgeReachSet y x)] :
    T ≃g SimpleGraph.bridgeJoin
      (T.induce (T.bridgeReachSet x y)) (T.induce (T.bridgeReachSet y x))
      ⟨x, T.self_mem_bridgeReachSet x y⟩ ⟨y, T.self_mem_bridgeReachSet y x⟩ := by
  have hbr := hT.isBridge_of_adj hxy
  have hdisj : Disjoint (T.bridgeReachSet x y) (T.bridgeReachSet y x) :=
    Set.disjoint_left.mpr fun z hzx hzy ↦
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr z).mp hzy hzx
  let f : T.bridgeReachSet x y ⊕ T.bridgeReachSet y x → V := Sum.elim Subtype.val Subtype.val
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) h <;> dsimp [f] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (Set.disjoint_left.mp hdisj a.2 (h ▸ b.2)).elim
    · exact (Set.disjoint_right.mp hdisj a.2 (h ▸ b.2)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have hcard : Fintype.card (T.bridgeReachSet x y ⊕ T.bridgeReachSet y x) = Fintype.card V := by
    rw [Fintype.card_sum, ← hT.ncard_bridgeReachSet_add_swap hxy,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
      Set.toFinset_card, Set.toFinset_card]
  have htree := SimpleGraph.bridgeJoin_isTree (hT.isTree_induce_bridgeReachSet x y)
    (hT.isTree_induce_bridgeReachSet y x)
    ⟨x, T.self_mem_bridgeReachSet x y⟩ ⟨y, T.self_mem_bridgeReachSet y x⟩
  refine (isTreeIsoOfInjectiveHom htree hT hcard ⟨f, fun {u v} hadj ↦ ?_⟩ hinj).symm
  rcases u with (a | a) <;> rcases v with (b | b)
  · exact (SimpleGraph.bridgeJoin_adj_inl_inl
      (T.induce (T.bridgeReachSet x y)) (T.induce (T.bridgeReachSet y x)) _ _ a b).mp hadj
  · obtain ⟨rfl, rfl⟩ := (SimpleGraph.bridgeJoin_adj_inl_inr _ _ _ _ _ _).mp hadj; exact hxy
  · obtain ⟨rfl, rfl⟩ := (SimpleGraph.bridgeJoin_adj_inr_inl _ _ _ _ _ _).mp hadj; exact hxy.symm
  · exact (SimpleGraph.bridgeJoin_adj_inr_inr
      (T.induce (T.bridgeReachSet x y)) (T.induce (T.bridgeReachSet y x)) _ _ a b).mp hadj

private lemma tree_three_iso_star {W : Type*} [Fintype W] {B : SimpleGraph W}
    (hB : B.IsTree) (hcard : Fintype.card W = 3) :
    Nonempty (B ≃g canonicalStarGraph 2) := by
  have : Nonempty W := hB.connected.nonempty
  by_contra hns
  have hns' : ¬ Nonempty (B ≃g canonicalStarGraph (Fintype.card W - 1)) := by
    rw [hcard]; exact hns
  have hd3 : 3 ≤ B.diam := (compl_connected_iff_three_le_diam hB (by omega)).mp
    ((compl_connected_iff_not_iso_starGraph hB (by omega)).mpr hns')
  obtain ⟨u, v, huv⟩ := B.exists_dist_eq_diam
  obtain ⟨emb⟩ := hB.exists_embedding_pathGraph_of_le_dist (k := 3) (by rw [huv]; exact hd3)
  have := Fintype.card_le_of_embedding emb.toEmbedding; simp [hcard] at this

private lemma tree_four_iso_star_or_path {W : Type*} [Fintype W] {B : SimpleGraph W}
    (hB : B.IsTree) (hcard : Fintype.card W = 4) :
    Nonempty (B ≃g canonicalStarGraph 3) ∨ Nonempty (B ≃g pathGraph 4) := by
  have : Nonempty W := hB.connected.nonempty
  by_cases hstar : Nonempty (B ≃g canonicalStarGraph 3)
  · exact Or.inl hstar
  · right
    have hstar' : ¬ Nonempty (B ≃g canonicalStarGraph (Fintype.card W - 1)) := by
      rw [hcard]; exact hstar
    have hd3 : 3 ≤ B.diam := (compl_connected_iff_three_le_diam hB (by omega)).mp
      ((compl_connected_iff_not_iso_starGraph hB (by omega)).mpr hstar')
    obtain ⟨u, v, huv⟩ := B.exists_dist_eq_diam
    obtain ⟨emb⟩ := hB.exists_embedding_pathGraph_of_le_dist (k := 3) (by rw [huv]; exact hd3)
    exact ⟨(isTreeIsoOfInjectiveHom (isTree_pathGraph.mpr (by decide)) hB (by simp [hcard])
      emb.toHom emb.injective).symm⟩

private lemma adjSecondEigenvalue_even_lt {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : ℕ}
    (hcard : Fintype.card V = 2 * s + 4)
    (hnot : ∀ s' : ℕ, 1 ≤ s' → ¬ Nonempty (T ≃g endStarTree 5 (s' - 1) (s' - 1))) :
    adjSecondEigenvalue T < Real.sqrt (((Fintype.card V : ℝ) - 3) / 2) := by
  classical
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [hcard]; push_cast
    rcases tree_four_iso_star_or_path hT hcard with hφ | hφ
    · obtain ⟨φ⟩ := hφ; rw [adjSecondEigenvalue_iso φ]
      refine adjSecondEigenvalue_lt_of_biquadratic (m := 0) (b := 3) (c := 0)
        (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) le_rfl (by norm_num) ?_ ?_
      · rw [Real.sq_sqrt (by norm_num)]
        rw [show (3 : ℝ) ^ 2 - 4 * 0 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      · rw [charpoly_adjMatrix_canonicalStarGraph (by decide : 1 ≤ 3)]
        simp only [pow_zero, one_mul, Nat.reduceSub, Nat.cast_ofNat, map_ofNat, map_zero]; ring
    · obtain ⟨φ⟩ := hφ; rw [adjSecondEigenvalue_iso φ]
      refine adjSecondEigenvalue_lt_of_biquadratic (m := 0) (b := 3) (c := 1)
        (Real.sqrt_pos.mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
      · rw [Real.sq_sqrt (by norm_num)]; norm_num
        linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (2 : ℝ) ^ 2 < 5)]
      · rw [(charpoly_pathGraph_four_and_deletions 0).1]
        simp only [pow_zero, one_mul, map_ofNat, map_one]
  · have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have htarget : (((Fintype.card V : ℝ) - 3) / 2) = (s : ℝ) + 1 / 2 := by
      rw [hcard]; push_cast; ring
    rw [htarget]
    set μ := Real.sqrt ((s : ℝ) + 1 / 2)
    have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨c, hc⟩ := hT.exists_centroid
    by_cases hall : ∀ y : V, T.Adj c y → (T.bridgeReachSet y c).ncard ≤ s + 1
    · refine (adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton
          T (by omega) c).trans_lt
        (adjSpectralRadius_induce_compl_lt_of_branches hT c hμ_pos fun y hcy _ _ ↦ ?_)
      exact (branch_adjSpectralRadius_le_of_ncard_le hT (hall y hcy)).trans_lt
        (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    · push Not at hall; obtain ⟨y, hcy, hgt⟩ := hall
      have hnc_yc : (T.bridgeReachSet y c).ncard = s + 2 := by have := hc y hcy; omega
      have hnc_cy : (T.bridgeReachSet c y).ncard = s + 2 := by
        have := hT.ncard_bridgeReachSet_add_swap hcy; omega
      let B₁ := T.induce (T.bridgeReachSet c y)
      let B₂ := T.induce (T.bridgeReachSet y c)
      have hB₁_tree : B₁.IsTree := hT.isTree_induce_bridgeReachSet c y
      have hB₂_tree : B₂.IsTree := hT.isTree_induce_bridgeReachSet y c
      have hB₁_card : Fintype.card (T.bridgeReachSet c y) = s + 2 := by
        rw [← hnc_cy, Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hB₂_card : Fintype.card (T.bridgeReachSet y c) = s + 2 := by
        rw [← hnc_yc, Set.ncard_eq_toFinset_card', Set.toFinset_card]
      by_cases hstars : Nonempty (B₁ ≃g canonicalStarGraph (s + 1)) ∧
          Nonempty (B₂ ≃g canonicalStarGraph (s + 1))
      · obtain ⟨⟨φ₁⟩, ⟨φ₂⟩⟩ := hstars
        let cSub : T.bridgeReachSet c y := ⟨c, T.self_mem_bridgeReachSet c y⟩
        let ySub : T.bridgeReachSet y c := ⟨y, T.self_mem_bridgeReachSet y c⟩
        have hisoT := bridgeTreeIsoBridgeJoin hT hcy
        rcases normStarIso (by omega : 1 ≤ s + 1) φ₁ cSub with ⟨ψ₁, h₁⟩ | ⟨-, ψ₁, h₁⟩ <;>
          rcases normStarIso (by omega : 1 ≤ s + 1) φ₂ ySub with ⟨ψ₂, h₂⟩ | ⟨-, ψ₂, h₂⟩
        · rw [adjSecondEigenvalue_iso (hisoT.trans (ψ₁.bridgeJoin ψ₂ cSub ySub)), h₁, h₂]
          exact adjSecondEigenvalue_bridgeJoin_two_stars_lt hs none none (by simp)
            (Or.inl rfl) (Or.inl rfl)
        · rw [adjSecondEigenvalue_iso (hisoT.trans (ψ₁.bridgeJoin ψ₂ cSub ySub)), h₁, h₂]
          exact adjSecondEigenvalue_bridgeJoin_two_stars_lt hs none (some 0) (by simp)
            (Or.inl rfl) (Or.inr rfl)
        · rw [adjSecondEigenvalue_iso (hisoT.trans (ψ₁.bridgeJoin ψ₂ cSub ySub)), h₁, h₂]
          exact adjSecondEigenvalue_bridgeJoin_two_stars_lt hs (some 0) none (by simp)
            (Or.inr rfl) (Or.inl rfl)
        · exfalso
          have hiso5 : T ≃g endStarTree 5 (s - 1) (s - 1) :=
            (hisoT.trans (ψ₁.bridgeJoin ψ₂ cSub ySub)).trans
              (by simpa [h₁, h₂] using (endStarTreeFiveEvenIsoBridgeJoin hs).symm)
          exact hnot s hs ⟨hiso5⟩
      · rcases lt_trichotomy s 2 with hs1 | rfl | hs3
        · have hs_eq1 : s = 1 := by omega
          exfalso; subst hs_eq1
          exact hstars ⟨tree_three_iso_star hB₁_tree hB₁_card,
            tree_three_iso_star hB₂_tree hB₂_card⟩
        · have hstar3_ch : ((canonicalStarGraph 3).adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 ∧
              ∀ v : Option (Fin 3),
                (((canonicalStarGraph 3).induce {w | w ≠ v}).adjMatrix ℝ).charpoly ∈
                  ({X ^ 3, X ^ 3 - 2 * X} : Set ℝ[X]) := by
            refine ⟨by
              rw [charpoly_adjMatrix_canonicalStarGraph (by decide : 1 ≤ 3)]
              simp only [Nat.reduceSub, Nat.cast_ofNat, map_ofNat]; ring,
              fun v ↦ ?_⟩
            rcases normStarIso (by decide : 1 ≤ 3) Iso.refl v with ⟨ψ, hψ⟩ | ⟨-, ψ, hψ⟩
            · left
              have hsub : (canonicalStarGraph 3).induce {w | w ≠ v} ≃g
                  (canonicalStarGraph 3).induce {w | w ≠ none} :=
                { toEquiv := Equiv.subtypeEquiv ψ.toEquiv fun w ↦ by
                    dsimp; rw [← hψ]; exact ψ.toEquiv.injective.ne_iff.symm
                  map_rel_iff' := fun {a b} ↦ ψ.map_adj_iff }
              rw [hsub.charpoly_adjMatrix_eq ℝ, charpoly_induce_ne_none_canonicalStarGraph]
            · right
              change ψ v = some 0 at hψ
              have hsub : (canonicalStarGraph 3).induce {w | w ≠ v} ≃g
                  (canonicalStarGraph 3).induce {w | w ≠ some 0} :=
                { toEquiv := Equiv.subtypeEquiv ψ.toEquiv fun w ↦ by
                    dsimp; rw [← hψ]; exact ψ.toEquiv.injective.ne_iff.symm
                  map_rel_iff' := fun {a b} ↦ ψ.map_adj_iff }
              rw [hsub.charpoly_adjMatrix_eq ℝ,
                ← (canonicalStarInduceNeSomeZeroIso 2).charpoly_adjMatrix_eq ℝ,
                charpoly_adjMatrix_canonicalStarGraph (by decide : 1 ≤ 2)]
              simp only [Set.mem_singleton_iff, Nat.reduceSub, pow_one, Nat.cast_ofNat, map_ofNat]
              ring
          have hp4_ch : ((pathGraph 4).adjMatrix ℝ).charpoly = X ^ 4 - 3 * X ^ 2 + 1 ∧
              ∀ v : Fin 4, (((pathGraph 4).induce {w | w ≠ v}).adjMatrix ℝ).charpoly ∈
                ({X ^ 3 - 2 * X, X ^ 3 - X} : Set ℝ[X]) :=
            ⟨(charpoly_pathGraph_four_and_deletions 0).1,
             fun v ↦ (charpoly_pathGraph_four_and_deletions v).2⟩
          have hisoT := bridgeTreeIsoBridgeJoin hT hcy
          let cSub : T.bridgeReachSet c y := ⟨c, T.self_mem_bridgeReachSet c y⟩
          let ySub : T.bridgeReachSet y c := ⟨y, T.self_mem_bridgeReachSet y c⟩
          have hμ_eq : μ = Real.sqrt (5 / 2) := by
            dsimp [μ]; congr 1; norm_num
          rw [hμ_eq]
          by_cases hB₁_star : Nonempty (B₁ ≃g canonicalStarGraph 3)
          · have hB₂_ns : ¬ Nonempty (B₂ ≃g canonicalStarGraph 3) := fun h2 ↦ hstars ⟨hB₁_star, h2⟩
            obtain ⟨φ₂⟩ := (tree_four_iso_star_or_path hB₂_tree hB₂_card).resolve_left hB₂_ns
            obtain ⟨φ₁⟩ := hB₁_star
            have hiso8 := (hisoT.trans (SimpleGraph.bridgeJoinSymmIso _ _ _ _)).trans
              (φ₂.bridgeJoin φ₁ ySub cSub)
            rw [adjSecondEigenvalue_iso hiso8]
            exact adjSecondEigenvalue_bridgeJoin_eight_lt (Or.inr hstar3_ch) (φ₂ ySub) (φ₁ cSub)
          · obtain ⟨φ₁⟩ := (tree_four_iso_star_or_path hB₁_tree hB₁_card).resolve_left hB₁_star
            rcases tree_four_iso_star_or_path hB₂_tree hB₂_card with hφ₂ | hφ₂
            · obtain ⟨φ₂⟩ := hφ₂
              rw [adjSecondEigenvalue_iso (hisoT.trans (φ₁.bridgeJoin φ₂ cSub ySub))]
              exact adjSecondEigenvalue_bridgeJoin_eight_lt (Or.inr hstar3_ch) (φ₁ cSub) (φ₂ ySub)
            · obtain ⟨φ₂⟩ := hφ₂
              rw [adjSecondEigenvalue_iso (hisoT.trans (φ₁.bridgeJoin φ₂ cSub ySub))]
              exact adjSecondEigenvalue_bridgeJoin_eight_lt (Or.inl hp4_ch) (φ₁ cSub) (φ₂ ySub)
        · have hcut_lt : ∀ {a b : V} (hab : T.Adj a b),
              (T.bridgeReachSet b a).ncard = s + 2 →
              ¬ Nonempty (T.induce (T.bridgeReachSet b a) ≃g canonicalStarGraph (s + 1)) →
              adjSecondEigenvalue T < μ := by
            intro a b hab hnc_ba hns
            refine (adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton
              T (by omega) a).trans_lt
              (adjSpectralRadius_induce_compl_lt_of_branches hT a hμ_pos fun z haz _ _ ↦ ?_)
            rcases eq_or_ne z b with rfl | hzb
            · have hcard_ba : Fintype.card (T.bridgeReachSet z a) = s + 2 := by
                rw [← hnc_ba, Set.ncard_eq_toFinset_card', Set.toFinset_card]
              exact nonStar_tree_adjSpectralRadius_lt_of_three_le
                (hT.isTree_induce_bridgeReachSet z a) hs3 hcard_ba hns
            · have hsum := hT.sum_ncard_bridgeReachSet_neighborFinset a
              rw [← Finset.add_sum_erase _ _ ((mem_neighborFinset T a b).mpr hab),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
                  ⟨hzb, (mem_neighborFinset T a z).mpr haz⟩)] at hsum
              have hnc_le : (T.bridgeReachSet z a).ncard ≤ s + 1 := by omega
              exact (branch_adjSpectralRadius_le_of_ncard_le hT hnc_le).trans_lt
                (Real.sqrt_lt_sqrt (by positivity) (by linarith))
          by_cases hB₂_s : Nonempty (B₂ ≃g canonicalStarGraph (s + 1))
          · exact hcut_lt hcy.symm hnc_cy fun h1 ↦ hstars ⟨h1, hB₂_s⟩
          · exact hcut_lt hcy hnc_yc hB₂_s

/-- **Hofmeister's maximum $\lambda_2(T)$ upper bound**: for any finite tree `T` on
`4 ≤ Fintype.card V` vertices that is not isomorphic to `endStarTree 5 (s - 1) (s - 1)` for any
`1 ≤ s`, `adjSecondEigenvalue T ≤ √((Fintype.card V - 3) / 2)`. -/
theorem adjSecondEigenvalue_le_sqrt_div_two {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hnot : ∀ s : ℕ, 1 ≤ s → ¬ Nonempty (T ≃g endStarTree 5 (s - 1) (s - 1))) :
    adjSecondEigenvalue T ≤ Real.sqrt (((Fintype.card V : ℝ) - 3) / 2) := by
  rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hcard : Fintype.card V = 2 * (k - 2) + 4 := by omega
    exact (adjSecondEigenvalue_even_lt hT hcard hnot).le
  · have hs : 1 ≤ k - 1 := by omega
    have hcard : Fintype.card V = 2 * (k - 1) + 3 := by omega
    have htarget : (((Fintype.card V : ℝ) - 3) / 2) = ((k - 1 : ℕ) : ℝ) := by
      rw [hcard]; push_cast; ring
    rw [htarget]
    exact (adjSecondEigenvalue_odd_le_and_eq_iff hT hs hcard).1

/-- **Hofmeister's maximum $\lambda_2(T)$ equality characterization**: for every finite tree `T` on
`4 ≤ Fintype.card V` vertices, `adjSecondEigenvalue T = √((Fintype.card V - 3) / 2)` holds if and
only if `Fintype.card V = 2 * s + 3` for some `1 ≤ s` and `T` is isomorphic to
`endStarTree 4 (s - 1) (s - 1)`, `endStarTree 5 (s - 2) (s - 1)` (`2 ≤ s`), or
`endStarTree 6 (s - 2) (s - 2)` (`2 ≤ s`). -/
theorem adjSecondEigenvalue_eq_sqrt_div_two_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 4 ≤ Fintype.card V) :
    adjSecondEigenvalue T = Real.sqrt (((Fintype.card V : ℝ) - 3) / 2) ↔
      ∃ s : ℕ, 1 ≤ s ∧ Fintype.card V = 2 * s + 3 ∧
        (Nonempty (T ≃g endStarTree 4 (s - 1) (s - 1)) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 5 (s - 2) (s - 1))) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 6 (s - 2) (s - 2)))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨s, hs, hcard, hiso⟩ ↦ ?_⟩
  · rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      by_cases hex : ∃ s' : ℕ, 1 ≤ s' ∧ Nonempty (T ≃g endStarTree 5 (s' - 1) (s' - 1))
      · obtain ⟨s', hs', ⟨φ⟩⟩ := hex
        have hc : Fintype.card V = 2 * s' + 4 := by
          rw [Fintype.card_congr φ.toEquiv, card_endStarVertex]; omega
        rw [adjSecondEigenvalue_eq_hofmeisterRoot_of_iso_endStarTree_five hs' ⟨φ⟩, hc] at heq
        push_cast at heq; linarith [sqrt_lt_hofmeisterRoot hs']
      · have hcard : Fintype.card V = 2 * (k - 2) + 4 := by omega
        linarith [adjSecondEigenvalue_even_lt hT hcard fun s' hs' h ↦ hex ⟨s', hs', h⟩]
    · refine ⟨k - 1, by omega, by omega, ?_⟩
      have hs : 1 ≤ k - 1 := by omega
      have hcard : Fintype.card V = 2 * (k - 1) + 3 := by omega
      have htarget : (((Fintype.card V : ℝ) - 3) / 2) = ((k - 1 : ℕ) : ℝ) := by
        rw [hcard]; push_cast; ring
      rw [htarget] at heq
      exact (adjSecondEigenvalue_odd_le_and_eq_iff hT hs hcard).2.mp heq
  · have htarget : (((Fintype.card V : ℝ) - 3) / 2) = (s : ℝ) := by
      rw [hcard]; push_cast; ring
    rw [htarget]
    exact (adjSecondEigenvalue_odd_le_and_eq_iff hT hs hcard).2.mpr hiso

/-- **Errata witness for the misprinted cubic in `arXiv:2301.01708v1`**: on `endStarTree 5 0 0`
($s = 1$, $n = 2s + 4 = 6$, isomorphic to $P_6$), `adjSecondEigenvalue` equals `hofmeisterRoot 1`
($> \sqrt{3/2}$), whereas every positive real solution $x$ of the printed equation
$x^3 + x^2 - (s + 1) - s = 0$ satisfies $x < \sqrt{3/2} < \lambda_2(T_{6,5}^{0,0})$. -/
theorem exists_counterexample_thm_2_6_misprinted_cubic :
    (endStarTree 5 0 0).IsTree ∧
      Fintype.card (EndStarVertex 5 0 0) = 2 * 1 + 4 ∧
      adjSecondEigenvalue (endStarTree 5 0 0) = hofmeisterRoot 1 ∧
      ∀ x : ℝ, 0 < x → x ^ 3 + x ^ 2 - ((1 : ℝ) + 1) - (1 : ℝ) = 0 →
        x < adjSecondEigenvalue (endStarTree 5 0 0) := by
  refine ⟨isTree_endStarTree 5 0 0, by rw [card_endStarVertex],
    adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot (s := 1) le_rfl, fun x hx hmis ↦ ?_⟩
  rw [adjSecondEigenvalue_endStarTree_five_eq_hofmeisterRoot (s := 1) le_rfl]
  have hlt_sqrt : x < Real.sqrt (((2 * (1 : ℝ) + 4) - 3) / 2) := by
    by_contra! hge
    have hx_gt_one : 1 < x := lt_of_lt_of_le (by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hge
    have hx_sq : 3 / 2 ≤ x ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hge
      rw [← sq, ← sq, Real.sq_sqrt (by norm_num)] at this; linarith
    nlinarith
  have hhof := sqrt_lt_hofmeisterRoot (s := 1) le_rfl
  rw [Nat.cast_one] at hhof
  exact hlt_sqrt.trans hhof

end HofmeisterMaxSecondEigenvalue

end Papers.arxiv_2301_01708
