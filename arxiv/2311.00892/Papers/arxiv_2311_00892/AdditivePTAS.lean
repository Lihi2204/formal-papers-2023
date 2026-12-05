module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.Supercore
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alphabet Reduction, Dense Max-2-CSP, and Additive PTAS (`main.tex` §3 & §4.3)

Formalizes Proposition `prop:maxptas-blackbox`, the dense bipartite Max-2-CSP additive PTAS, and
Theorem `thm:additive` of `arXiv:2311.00892` on top of the supercore theorem (`Supercore.lean`).

## Main results

* `exists_restricted_alphabet_family`: Proposition `prop:maxptas-blackbox` (`main.tex:1181–1204`).
* `dense_bipartite_max2csp_additive_approx`: sample-and-greedy additive PTAS for dense bipartite
  Max-2-CSP (`main.tex:696, 728`).
* `exists_additive_l0_approx`: Theorem `thm:additive` (`main.tex:230–232, 641`).
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped BigOperators

/-! ### Proposition `prop:maxptas-blackbox` (`main.tex:1181–1204`) -/

/-- Upper bound `t(ε, k) = 2^{(1 / ε)^{poly(k)}}` on alphabet sizes in Proposition
`prop:maxptas-blackbox` (`main.tex:1182`). -/
noncomputable def alphabetSizeBound (ε : ℝ) (k : ℕ) : ℕ :=
  1 + ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k) * ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k)

/-- `alphabetSizeBound ε k` is always at least `1`. -/
theorem one_le_alphabetSizeBound (ε : ℝ) (k : ℕ) : 1 ≤ alphabetSizeBound ε k := by
  unfold alphabetSizeBound; omega

/-- Upper bound `X(nR, nC, ε, k) = n^{(1 / ε)^{poly(k)}}` on the number of enumerated supercores
in Proposition `prop:maxptas-blackbox` (`main.tex:1182`). -/
noncomputable def supercoreCountBound (nR nC : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  (nR + 1) ^ kappa1 ε k * (nC + 1) ^ kappa1 ε k *
    2 ^ (kappa1 ε k * kappa1 ε k) *
    2 ^ ((kappa1 ε k + 1) ^ k) * 2 ^ ((kappa1 ε k + 1) ^ k)

/-- Construct a canonical valid row alphabet of size at most `alphabetSizeBound ε k` from a
supercore solution `(uS, wS)`. -/
private theorem exists_bounded_valid_row_alphabet {nR nC k tR tC : ℕ} {ε : ℝ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {sc : Supercore nR nC}
    (hRcard : sc.rows.card ≤ kappa1 ε k) (hCcard : sc.cols.card ≤ kappa1 ε k)
    (hIndR : ∀ I ∈ sc.indepR, I.card ≤ k) (hIndC : ∀ J ∈ sc.indepC, J.card ≤ k)
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    (hSol : sc.IsSolution A pc uS wS) :
    ∃ αR : Fin nR → Finset (Fin k → ℝ),
      sc.IsValidRowAlphabet A pc uS wS αR ∧ ∀ i, (αR i).card ≤ alphabetSizeBound ε k := by
  classical
  have hSol' := Supercore.isSolution_iff.1 hSol
  let Pairs := (sc.indepR.powerset.filter fun ΦR => ΦR.card ≤ 2 * k) ×ˢ
    (sc.indepC.powerset.filter fun ΦC => ΦC.card ≤ 2 * k)
  have hIndRcard : sc.indepR.card ≤ (kappa1 ε k + 1) ^ k := by
    have hsub : sc.indepR ⊆ sc.rows.powerset.filter fun I => I.card ≤ k := fun I hI =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepR_subset I hI), hIndR I hI⟩
    calc sc.indepR.card ≤ (sc.rows.powerset.filter fun I => I.card ≤ k).card :=
          Finset.card_le_card hsub
      _ ≤ (sc.rows.card + 1) ^ k := card_powerset_le_card sc.rows k
      _ ≤ (kappa1 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hRcard 1) k
  have hIndCcard : sc.indepC.card ≤ (kappa1 ε k + 1) ^ k := by
    have hsub : sc.indepC ⊆ sc.cols.powerset.filter fun J => J.card ≤ k := fun J hJ =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepC_subset J hJ), hIndC J hJ⟩
    calc sc.indepC.card ≤ (sc.cols.powerset.filter fun J => J.card ≤ k).card :=
          Finset.card_le_card hsub
      _ ≤ (sc.cols.card + 1) ^ k := card_powerset_le_card sc.cols k
      _ ≤ (kappa1 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hCcard 1) k
  have hPairsCard : Pairs.card ≤
      ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k) * ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k) := by
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ ?_
    · exact (card_powerset_le_card sc.indepR (2 * k)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hIndRcard 1) (2 * k))
    · exact (card_powerset_le_card sc.indepC (2 * k)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hIndCcard 1) (2 * k))
  let goodPairs (i : Fin nR) := Pairs.filter fun p =>
    ∃ x, Supercore.SatisfiesRowConstraints A pc uS wS i p.1 p.2 x
  let pick (i : Fin nR) (p : Finset (Finset (Fin nR)) × Finset (Finset (Fin nC))) : Fin k → ℝ :=
    if h : ∃ x, Supercore.SatisfiesRowConstraints A pc uS wS i p.1 p.2 x then
      Classical.choose h
    else 0
  let αR (i : Fin nR) : Finset (Fin k → ℝ) :=
    (if i ∈ sc.rows then {uS i} else ∅) ∪ (goodPairs i).image (pick i)
  refine ⟨αR, Supercore.isValidRowAlphabet_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i x hx
    rcases Finset.mem_union.1 hx with h1 | h2
    · split_ifs at h1 with hi
      · rw [Finset.mem_singleton.1 h1]; exact hSol'.2.2.2.1 i hi
      · exact (Finset.notMem_empty _ h1).elim
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
      have hex := (Finset.mem_filter.1 hp).2
      simp only [pick, hex, ↓reduceDIte]
      exact (Supercore.satisfiesRowConstraints_iff.1 (Classical.choose_spec hex)).1
  · intro i hi
    refine Finset.mem_union_left _ ?_
    simp [hi]
  · intro i ΦR hΦR ΦC hΦC hcard hex
    have hpMem : (ΦR, ΦC) ∈ goodPairs i := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hex⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΦR, by dsimp only; omega⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΦC, by dsimp only; omega⟩
    refine ⟨pick i (ΦR, ΦC), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpMem), ?_⟩
    simp only [pick, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  · intro i
    calc (αR i).card
        ≤ (if i ∈ sc.rows then ({uS i} : Finset (Fin k → ℝ)) else ∅).card +
            ((goodPairs i).image (pick i)).card := Finset.card_union_le _ _
      _ ≤ 1 + (goodPairs i).card := by
          refine Nat.add_le_add ?_ Finset.card_image_le
          split_ifs <;> simp
      _ ≤ 1 + Pairs.card := Nat.add_le_add_left (Finset.card_filter_le _ _) 1
      _ ≤ alphabetSizeBound ε k := Nat.add_le_add_left hPairsCard 1

/-- Symmetric canonical valid column alphabet of size at most `alphabetSizeBound ε k`. -/
private theorem exists_bounded_valid_col_alphabet {nR nC k tR tC : ℕ} {ε : ℝ}
    {A : Matrix (Fin nR) (Fin nC) ℝ} {pc : ProjectionConstraints nR nC k tR tC}
    {sc : Supercore nR nC}
    (hRcard : sc.rows.card ≤ kappa1 ε k) (hCcard : sc.cols.card ≤ kappa1 ε k)
    (hIndR : ∀ I ∈ sc.indepR, I.card ≤ k) (hIndC : ∀ J ∈ sc.indepC, J.card ≤ k)
    {uS : Fin nR → Fin k → ℝ} {wS : Fin nC → Fin k → ℝ}
    (hSol : sc.IsSolution A pc uS wS) :
    ∃ αC : Fin nC → Finset (Fin k → ℝ),
      sc.IsValidColAlphabet A pc uS wS αC ∧ ∀ j, (αC j).card ≤ alphabetSizeBound ε k := by
  classical
  have hSol' := Supercore.isSolution_iff.1 hSol
  let Pairs := (sc.indepR.powerset.filter fun ΦR => ΦR.card ≤ 2 * k) ×ˢ
    (sc.indepC.powerset.filter fun ΦC => ΦC.card ≤ 2 * k)
  have hIndRcard : sc.indepR.card ≤ (kappa1 ε k + 1) ^ k := by
    have hsub : sc.indepR ⊆ sc.rows.powerset.filter fun I => I.card ≤ k := fun I hI =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepR_subset I hI), hIndR I hI⟩
    calc sc.indepR.card ≤ (sc.rows.powerset.filter fun I => I.card ≤ k).card :=
          Finset.card_le_card hsub
      _ ≤ (sc.rows.card + 1) ^ k := card_powerset_le_card sc.rows k
      _ ≤ (kappa1 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hRcard 1) k
  have hIndCcard : sc.indepC.card ≤ (kappa1 ε k + 1) ^ k := by
    have hsub : sc.indepC ⊆ sc.cols.powerset.filter fun J => J.card ≤ k := fun J hJ =>
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepC_subset J hJ), hIndC J hJ⟩
    calc sc.indepC.card ≤ (sc.cols.powerset.filter fun J => J.card ≤ k).card :=
          Finset.card_le_card hsub
      _ ≤ (sc.cols.card + 1) ^ k := card_powerset_le_card sc.cols k
      _ ≤ (kappa1 ε k + 1) ^ k := Nat.pow_le_pow_left (Nat.add_le_add_right hCcard 1) k
  have hPairsCard : Pairs.card ≤
      ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k) * ((kappa1 ε k + 1) ^ k + 1) ^ (2 * k) := by
    rw [Finset.card_product]
    refine Nat.mul_le_mul ?_ ?_
    · exact (card_powerset_le_card sc.indepR (2 * k)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hIndRcard 1) (2 * k))
    · exact (card_powerset_le_card sc.indepC (2 * k)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hIndCcard 1) (2 * k))
  let goodPairs (j : Fin nC) := Pairs.filter fun p =>
    ∃ y, Supercore.SatisfiesColConstraints A pc uS wS j p.1 p.2 y
  let pick (j : Fin nC) (p : Finset (Finset (Fin nR)) × Finset (Finset (Fin nC))) : Fin k → ℝ :=
    if h : ∃ y, Supercore.SatisfiesColConstraints A pc uS wS j p.1 p.2 y then
      Classical.choose h
    else 0
  let αC (j : Fin nC) : Finset (Fin k → ℝ) :=
    (if j ∈ sc.cols then {wS j} else ∅) ∪ (goodPairs j).image (pick j)
  refine ⟨αC, Supercore.isValidColAlphabet_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j y hy
    rcases Finset.mem_union.1 hy with h1 | h2
    · split_ifs at h1 with hj
      · rw [Finset.mem_singleton.1 h1]; exact hSol'.2.2.2.2 j hj
      · exact (Finset.notMem_empty _ h1).elim
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h2
      have hex := (Finset.mem_filter.1 hp).2
      simp only [pick, hex, ↓reduceDIte]
      exact (Supercore.satisfiesColConstraints_iff.1 (Classical.choose_spec hex)).1
  · intro j hj
    refine Finset.mem_union_left _ ?_
    simp [hj]
  · intro j ΦR hΦR ΦC hΦC hcard hex
    have hpMem : (ΦR, ΦC) ∈ goodPairs j := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hex⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΦR, by dsimp only; omega⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hΦC, by dsimp only; omega⟩
    refine ⟨pick j (ΦR, ΦC), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpMem), ?_⟩
    simp only [pick, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  · intro j
    calc (αC j).card
        ≤ (if j ∈ sc.cols then ({wS j} : Finset (Fin k → ℝ)) else ∅).card +
            ((goodPairs j).image (pick j)).card := Finset.card_union_le _ _
      _ ≤ 1 + (goodPairs j).card := by
          refine Nat.add_le_add ?_ Finset.card_image_le
          split_ifs <;> simp
      _ ≤ 1 + Pairs.card := Nat.add_le_add_left (Finset.card_filter_le _ _) 1
      _ ≤ alphabetSizeBound ε k := Nat.add_le_add_left hPairsCard 1

private noncomputable def supercoreTupleFinset (nR nC κ₁ k : ℕ) :
    Finset (Finset (Fin nR) × Finset (Fin nC) ×
      Finset (Fin nR × Fin nC) × Finset (Finset (Fin nR)) × Finset (Finset (Fin nC))) := by
  classical
  let RowsSet := (Finset.univ : Finset (Fin nR)).powerset.filter fun RS => RS.card ≤ κ₁
  let ColsSet := (Finset.univ : Finset (Fin nC)).powerset.filter fun CS => CS.card ≤ κ₁
  exact (RowsSet ×ˢ ColsSet).biUnion fun rc =>
    ((rc.1 ×ˢ rc.2).powerset ×ˢ
      ((rc.1.powerset.filter fun I => I.card ≤ k).powerset ×ˢ
       (rc.2.powerset.filter fun J => J.card ≤ k).powerset)).image
      fun rest => (rc.1, rc.2, rest.1, rest.2.1, rest.2.2)

private theorem card_supercoreTupleFinset_le (nR nC κ₁ k : ℕ) :
    (supercoreTupleFinset nR nC κ₁ k).card ≤
      (nR + 1) ^ κ₁ * (nC + 1) ^ κ₁ *
        2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k) := by
  classical
  unfold supercoreTupleFinset
  let RowsSet := (Finset.univ : Finset (Fin nR)).powerset.filter fun RS => RS.card ≤ κ₁
  let ColsSet := (Finset.univ : Finset (Fin nC)).powerset.filter fun CS => CS.card ≤ κ₁
  have hR : RowsSet.card ≤ (nR + 1) ^ κ₁ := by
    simpa [RowsSet, Finset.card_univ, Fintype.card_fin] using
      card_powerset_le_card (Finset.univ : Finset (Fin nR)) κ₁
  have hC : ColsSet.card ≤ (nC + 1) ^ κ₁ := by
    simpa [ColsSet, Finset.card_univ, Fintype.card_fin] using
      card_powerset_le_card (Finset.univ : Finset (Fin nC)) κ₁
  have hFiber : ∀ rc ∈ RowsSet ×ˢ ColsSet,
      (((rc.1 ×ˢ rc.2).powerset ×ˢ
        ((rc.1.powerset.filter fun I => I.card ≤ k).powerset ×ˢ
         (rc.2.powerset.filter fun J => J.card ≤ k).powerset)).image
        fun rest => (rc.1, rc.2, rest.1, rest.2.1, rest.2.2)).card ≤
        2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k) := by
    intro rc hrc
    obtain ⟨hrc1, hrc2⟩ := Finset.mem_product.1 hrc
    have hr1 : rc.1.card ≤ κ₁ := (Finset.mem_filter.1 hrc1).2
    have hr2 : rc.2.card ≤ κ₁ := (Finset.mem_filter.1 hrc2).2
    have h1 : (rc.1 ×ˢ rc.2).powerset.card ≤ 2 ^ (κ₁ * κ₁) := by
      rw [Finset.card_powerset, Finset.card_product]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hr1 hr2)
    have h2 : (rc.1.powerset.filter fun I => I.card ≤ k).powerset.card ≤
        2 ^ ((κ₁ + 1) ^ k) := by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num)
        ((card_powerset_le_card rc.1 k).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right hr1 1) k))
    have h3 : (rc.2.powerset.filter fun J => J.card ≤ k).powerset.card ≤
        2 ^ ((κ₁ + 1) ^ k) := by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num)
        ((card_powerset_le_card rc.2 k).trans
          (Nat.pow_le_pow_left (Nat.add_le_add_right hr2 1) k))
    calc _ ≤ ((rc.1 ×ˢ rc.2).powerset ×ˢ
            ((rc.1.powerset.filter fun I => I.card ≤ k).powerset ×ˢ
             (rc.2.powerset.filter fun J => J.card ≤ k).powerset)).card := Finset.card_image_le
      _ = (rc.1 ×ˢ rc.2).powerset.card *
            ((rc.1.powerset.filter fun I => I.card ≤ k).powerset.card *
             (rc.2.powerset.filter fun J => J.card ≤ k).powerset.card) := by
          rw [Finset.card_product, Finset.card_product]
      _ ≤ 2 ^ (κ₁ * κ₁) * (2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      _ = 2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k) := by ring
  calc _ ≤ ∑ rc ∈ RowsSet ×ˢ ColsSet,
          (((rc.1 ×ˢ rc.2).powerset ×ˢ
            ((rc.1.powerset.filter fun I => I.card ≤ k).powerset ×ˢ
             (rc.2.powerset.filter fun J => J.card ≤ k).powerset)).image
            fun rest => (rc.1, rc.2, rest.1, rest.2.1, rest.2.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _rc ∈ RowsSet ×ˢ ColsSet,
          (2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k)) :=
        Finset.sum_le_sum hFiber
    _ = (RowsSet.card * ColsSet.card) *
          (2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k)) := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
    _ ≤ ((nR + 1) ^ κ₁ * (nC + 1) ^ κ₁) *
          (2 ^ (κ₁ * κ₁) * 2 ^ ((κ₁ + 1) ^ k) * 2 ^ ((κ₁ + 1) ^ k)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hR hC)
    _ = _ := by ring

private theorem mem_supercoreTupleFinset_props {nR nC κ₁ k : ℕ}
    {t : Finset (Fin nR) × Finset (Fin nC) × Finset (Fin nR × Fin nC) ×
      Finset (Finset (Fin nR)) × Finset (Finset (Fin nC))}
    (ht : t ∈ supercoreTupleFinset nR nC κ₁ k) :
    t.1.card ≤ κ₁ ∧ t.2.1.card ≤ κ₁ ∧
    t.2.2.1 ⊆ t.1 ×ˢ t.2.1 ∧
    (∀ I ∈ t.2.2.2.1, I ⊆ t.1 ∧ I.card ≤ k) ∧
    (∀ J ∈ t.2.2.2.2, J ⊆ t.2.1 ∧ J.card ≤ k) := by
  classical
  unfold supercoreTupleFinset at ht
  obtain ⟨rc, hrc, hmem⟩ := Finset.mem_biUnion.1 ht
  obtain ⟨rest, hrest, heq⟩ := Finset.mem_image.1 hmem
  obtain ⟨hrc1, hrc2⟩ := Finset.mem_product.1 hrc
  obtain ⟨hE, hrest2⟩ := Finset.mem_product.1 hrest
  obtain ⟨hIR, hIC⟩ := Finset.mem_product.1 hrest2
  rw [← heq]
  refine ⟨(Finset.mem_filter.1 hrc1).2, (Finset.mem_filter.1 hrc2).2, Finset.mem_powerset.1 hE,
    ?_, ?_⟩
  · intro I hI
    have h1 := Finset.mem_filter.1 (Finset.mem_powerset.1 hIR hI)
    exact ⟨Finset.mem_powerset.1 h1.1, h1.2⟩
  · intro J hJ
    have h1 := Finset.mem_filter.1 (Finset.mem_powerset.1 hIC hJ)
    exact ⟨Finset.mem_powerset.1 h1.1, h1.2⟩

private theorem mem_supercoreTupleFinset_of_supercore {nR nC κ₁ k : ℕ}
    (sc : Supercore nR nC) (hR : sc.rows.card ≤ κ₁) (hC : sc.cols.card ≤ κ₁)
    (hIR : ∀ I ∈ sc.indepR, I.card ≤ k) (hIC : ∀ J ∈ sc.indepC, J.card ≤ k) :
    (sc.rows, sc.cols, sc.edges, sc.indepR, sc.indepC) ∈ supercoreTupleFinset nR nC κ₁ k := by
  classical
  unfold supercoreTupleFinset
  refine Finset.mem_biUnion.2 ⟨(sc.rows, sc.cols), Finset.mem_product.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hR⟩,
     Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hC⟩⟩,
    Finset.mem_image.2 ⟨(sc.edges, sc.indepR, sc.indepC),
      Finset.mem_product.2 ⟨Finset.mem_powerset.2 sc.edges_subset,
        Finset.mem_product.2
          ⟨Finset.mem_powerset.2 fun I hI =>
              Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepR_subset I hI), hIR I hI⟩,
           Finset.mem_powerset.2 fun J hJ =>
              Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sc.indepC_subset J hJ), hIC J hJ⟩⟩⟩,
      rfl⟩⟩

private theorem exists_alphabets_for_supercore {nR nC k tR tC : ℕ} {ε : ℝ}
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC)
    (sc : Supercore nR nC)
    (hR : sc.rows.card ≤ kappa1 ε k) (hC : sc.cols.card ≤ kappa1 ε k)
    (hIR : ∀ I ∈ sc.indepR, I.card ≤ k) (hIC : ∀ J ∈ sc.indepC, J.card ≤ k) :
    ∃ (αR : Fin nR → Finset (Fin k → ℝ)) (αC : Fin nC → Finset (Fin k → ℝ)),
      (∀ p, ∀ u ∈ αR p, pc.SatisfiesRow p u) ∧
      (∀ q, ∀ w ∈ αC q, pc.SatisfiesCol q w) ∧
      (∀ p, (αR p).card ≤ alphabetSizeBound ε k) ∧
      (∀ q, (αC q).card ≤ alphabetSizeBound ε k) ∧
      ((∃ u₀ w₀, sc.IsSolution A pc u₀ w₀) →
        ∃ uS wS, sc.IsSolution A pc uS wS ∧
          sc.IsValidRowAlphabet A pc uS wS αR ∧ sc.IsValidColAlphabet A pc uS wS αC) := by
  classical
  by_cases h : ∃ u₀ w₀, sc.IsSolution A pc u₀ w₀
  · obtain ⟨uS, wS, hSol⟩ := h
    obtain ⟨αR, hαR, hαRcard⟩ := exists_bounded_valid_row_alphabet hR hC hIR hIC hSol
    obtain ⟨αC, hαC, hαCcard⟩ := exists_bounded_valid_col_alphabet hR hC hIR hIC hSol
    refine ⟨αR, αC, (Supercore.isValidRowAlphabet_iff.1 hαR).1,
      (Supercore.isValidColAlphabet_iff.1 hαC).1, hαRcard, hαCcard,
      fun _ => ⟨uS, wS, hSol, hαR, hαC⟩⟩
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ _ hu => (Finset.notMem_empty _ hu).elim,
      fun _ _ hw => (Finset.notMem_empty _ hw).elim, fun _ => Nat.zero_le _,
      fun _ => Nat.zero_le _, fun hex => (h hex).elim⟩

/-- **Proposition `prop:maxptas-blackbox` (`main.tex:1181–1204`)**: For any `ε > 0`, `k : ℕ`,
matrix `A`, and projection constraints `pc`, there exist `X ≤ supercoreCountBound nR nC ε k` and
alphabet families `alphR : Fin X → Fin nR → Finset (Fin k → ℝ)`,
`alphC : Fin X → Fin nC → Finset (Fin k → ℝ)` such that:
1. every vector in `alphR x p` satisfies row `p`'s linear constraint,
2. every vector in `alphC x q` satisfies column `q`'s linear constraint,
3. `|(alphR x p)|, |(alphC x q)| ≤ alphabetSizeBound ε k` for every `x`, and
4. for **every** submatrix `SR × SC` on which `pc` is feasible, there exist `x : Fin X` and
   vectors `u p ∈ alphR x p` (`p ∈ SR`), `w q ∈ alphC x q` (`q ∈ SC`) with
   `submatrixL0Error A SR SC u w ≤ restrictedL0Opt A pc SR SC + ε |SR| |SC|`. -/
theorem exists_restricted_alphabet_family {nR nC k tR tC : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ) (pc : ProjectionConstraints nR nC k tR tC) :
    ∃ (X : ℕ) (alphR : Fin X → Fin nR → Finset (Fin k → ℝ))
      (alphC : Fin X → Fin nC → Finset (Fin k → ℝ)),
      X ≤ supercoreCountBound nR nC ε k ∧
      (∀ x p, ∀ u ∈ alphR x p, pc.SatisfiesRow p u) ∧
      (∀ x q, ∀ w ∈ alphC x q, pc.SatisfiesCol q w) ∧
      (∀ x p, (alphR x p).card ≤ alphabetSizeBound ε k) ∧
      (∀ x q, (alphC x q).card ≤ alphabetSizeBound ε k) ∧
      ∀ (SR : Finset (Fin nR)) (SC : Finset (Fin nC)),
        pc.FeasibleOn SR SC →
        ∃ (x : Fin X) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ),
          (∀ p ∈ SR, u p ∈ alphR x p) ∧
          (∀ q ∈ SC, w q ∈ alphC x q) ∧
          (submatrixL0Error A SR SC u w : ℝ) ≤
            (restrictedL0Opt A pc SR SC : ℝ) + ε * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  let S := supercoreTupleFinset nR nC (kappa1 ε k) k
  have hScard : S.card ≤ supercoreCountBound nR nC ε k :=
    card_supercoreTupleFinset_le nR nC (kappa1 ε k) k
  let eX : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let toSC (x : Fin S.card) : Supercore nR nC :=
    let t := (eX x).1
    have hp := mem_supercoreTupleFinset_props (eX x).2
    { rows := t.1
      cols := t.2.1
      edges := t.2.2.1
      indepR := t.2.2.2.1
      indepC := t.2.2.2.2
      edges_subset := hp.2.2.1
      indepR_subset := fun I hI => (hp.2.2.2.1 I hI).1
      indepC_subset := fun J hJ => (hp.2.2.2.2 J hJ).1 }
  have hExAlph (x : Fin S.card) :=
    let hp := mem_supercoreTupleFinset_props (eX x).2
    exists_alphabets_for_supercore A pc (toSC x) hp.1 hp.2.1
      (fun I hI => (hp.2.2.2.1 I hI).2) (fun J hJ => (hp.2.2.2.2 J hJ).2)
  let alphR (x : Fin S.card) := Classical.choose (hExAlph x)
  let alphC (x : Fin S.card) := Classical.choose (Classical.choose_spec (hExAlph x))
  have hSpec (x : Fin S.card) := Classical.choose_spec (Classical.choose_spec (hExAlph x))
  refine ⟨S.card, alphR, alphC, hScard,
    fun x => (hSpec x).1, fun x => (hSpec x).2.1,
    fun x => (hSpec x).2.2.1, fun x => (hSpec x).2.2.2.1, ?_⟩
  intro SR SC hfeas
  obtain ⟨sc, _, _, hRcard, hCcard, hIndR, hIndC, hExSol, hExt⟩ :=
    exists_supercore_near_opt hε A pc SR SC hfeas
  have hMem : (sc.rows, sc.cols, sc.edges, sc.indepR, sc.indepC) ∈ S :=
    mem_supercoreTupleFinset_of_supercore sc hRcard hCcard hIndR hIndC
  let x : Fin S.card := eX.symm ⟨(sc.rows, sc.cols, sc.edges, sc.indepR, sc.indepC), hMem⟩
  have hSCeq : toSC x = sc := by
    have hval : (eX x).1 = (sc.rows, sc.cols, sc.edges, sc.indepR, sc.indepC) := by
      simp [x]
    exact Supercore.ext (congrArg Prod.fst hval)
      (congrArg (fun p => p.2.1) hval)
      (congrArg (fun p => p.2.2.1) hval)
      (congrArg (fun p => p.2.2.2.1) hval)
      (congrArg (fun p => p.2.2.2.2) hval)
  obtain ⟨uS, wS, hSolX, hαRX, hαCX⟩ := (hSpec x).2.2.2.2 (hSCeq.symm ▸ hExSol)
  have hSol' : sc.IsSolution A pc uS wS := hSCeq ▸ hSolX
  have hαRX' : sc.IsValidRowAlphabet A pc uS wS (alphR x) :=
    Eq.mp (congrArg (fun s : Supercore nR nC => s.IsValidRowAlphabet A pc uS wS (alphR x)) hSCeq)
      hαRX
  have hαCX' : sc.IsValidColAlphabet A pc uS wS (alphC x) :=
    Eq.mp (congrArg (fun s : Supercore nR nC => s.IsValidColAlphabet A pc uS wS (alphC x)) hSCeq)
      hαCX
  obtain ⟨u', w', _, _, hu'α, hw'α, _, _, herr⟩ :=
    hExt uS wS hSol' (alphR x) (alphC x) hαRX' hαCX'
  refine ⟨x, u', w', hu'α, hw'α, ?_⟩
  have hnn : 0 ≤ (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by positivity
  linarith

/-! ### Dense Bipartite Max-2-CSP Additive PTAS & Theorem `thm:additive` (`main.tex:696, 728`) -/

/-- Sample size `t = O(log(q / ε) / ε²)` for dense bipartite Max-2-CSP additive approximation
(`main.tex:728`). -/
noncomputable def max2CSPSampleSize (q : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε)) + 1

/-- Greedy row assignment maximizing satisfied constraints against a sampled column sequence
`(s, b)`. -/
private noncomputable def greedyRowAssign {nR nC t : ℕ} {A B : Type*}
    (SR : Finset (Fin nR)) (αR : Fin nR → Finset A) (hαRne : ∀ i ∈ SR, (αR i).Nonempty)
    (sat : Fin nR → Fin nC → A → B → Prop) (s : Fin t → Fin nC) (b : Fin t → B)
    (aDefault : A) : Fin nR → A := by
  classical
  exact fun i =>
    if hi : i ∈ SR then
      Classical.choose (Finset.exists_max_image (αR i)
        (fun a => (Finset.univ.filter fun r : Fin t => sat i (s r) a (b r)).card)
        (hαRne i hi))
    else aDefault

/-- Greedy column assignment maximizing satisfied constraints against a fixed row assignment `u`. -/
private noncomputable def greedyColAssign {nR nC : ℕ} {A B : Type*}
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) (αC : Fin nC → Finset B)
    (hαCne : ∀ j ∈ SC, (αC j).Nonempty)
    (sat : Fin nR → Fin nC → A → B → Prop) (u : Fin nR → A) (bDefault : B) : Fin nC → B := by
  classical
  exact fun j =>
    if hj : j ∈ SC then
      Classical.choose (Finset.exists_max_image (αC j)
        (fun b => (SR.filter fun i => sat i j (u i) b).card)
        (hαCne j hj))
    else bDefault

private theorem dense_bipartite_max2csp_of_sample_bound {nR nC q t : ℕ} {A B : Type*} {ε : ℝ}
    (hε : 0 < ε) (htpos : 0 < t)
    (htbound : 2 * Real.exp (-(t * (ε / 4) ^ 2) / 2) ≤ ε / (2 * (max q 1 : ℝ)))
    (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) (hSCne : SC.Nonempty)
    (αR : Fin nR → Finset A) (αC : Fin nC → Finset B)
    (hαRcard : ∀ i ∈ SR, (αR i).card ≤ q)
    (hαRne : ∀ i ∈ SR, (αR i).Nonempty) (hαCne : ∀ j ∈ SC, (αC j).Nonempty)
    (sat : Fin nR → Fin nC → A → B → Prop)
    (uStar : Fin nR → A) (wStar : Fin nC → B)
    (huStar : ∀ i ∈ SR, uStar i ∈ αR i) (hwStar : ∀ j ∈ SC, wStar j ∈ αC j) :
    ∃ (s : Fin t → Fin nC) (b : Fin t → B) (u : Fin nR → A) (w : Fin nC → B),
      (∀ r, s r ∈ SC ∧ b r ∈ αC (s r)) ∧
      (∀ i ∈ SR, u i ∈ αR i) ∧ (∀ j ∈ SC, w j ∈ αC j) ∧
      (({p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (uStar p.1) (wStar p.2)}.ncard : ℝ)
        - ε * (SR.card : ℝ) * (SC.card : ℝ)) ≤
        ({p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (u p.1) (w p.2)}.ncard : ℝ) := by
  classical
  rcases SR.eq_empty_or_nonempty with rfl | hSRne
  · obtain ⟨j₀, hj₀⟩ := hSCne
    refine ⟨fun _ => j₀, fun _ => wStar j₀, uStar, wStar, fun _ => ⟨hj₀, hwStar j₀ hj₀⟩,
      huStar, hwStar, ?_⟩
    simp
  have : Nonempty {j : Fin nC // j ∈ SC} := ⟨⟨hSCne.choose, hSCne.choose_spec⟩⟩
  let Col := {j : Fin nC // j ∈ SC}
  let Ω := Fin t → Col
  have hColCard : Fintype.card Col = SC.card := Fintype.card_coe SC
  have hSCpos : (0 : ℝ) < (SC.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hSCne)
  have htRpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 htpos
  have hΩpos : 0 < Fintype.card Ω := Fintype.card_pos
  let pTrue (i : Fin nR) (a : A) : ℝ :=
    ((SC.filter fun j => sat i j a (wStar j)).card : ℝ) / (SC.card : ℝ)
  let pHat (ω : Ω) (i : Fin nR) (a : A) : ℝ :=
    ((Finset.univ.filter fun r : Fin t => sat i (ω r).1 a (wStar (ω r).1)).card : ℝ) / (t : ℝ)
  -- For fixed `i ∈ SR` and `a ∈ αR i`, Hoeffding bounds the deviation event probability.
  have hHoeff : ∀ i ∈ SR, ∀ a : A,
      ((Finset.univ.filter fun ω : Ω => ε / 4 ≤ |pHat ω i a - pTrue i a|).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * (ε / (2 * (max q 1 : ℝ))) := by
    intro i _ a
    let sFun : Col → ℝ := fun j => if sat i j.1 a (wStar j.1) then 1 else 0
    have hsFun : ∀ j : Col, |sFun j| ≤ 1 := fun j => by
      dsimp only [sFun]; split_ifs <;> norm_num
    have hH := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := t) sFun hsFun
      (γ := ε / 4) (by positivity)
    have hAvgEq : ∀ ω : Ω, (∑ r : Fin t, sFun (ω r)) / (t : ℝ) = pHat ω i a := fun ω => by
      simp [sFun, pHat, Finset.sum_boole]
    have hExpEq : (𝔼 j : Col, sFun j) = pTrue i a := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hColCard]
      congr 1
      have hsum : (∑ j : Col, sFun j) =
          ((Finset.univ.filter fun j : Col => sat i j.1 a (wStar j.1)).card : ℝ) := by
        simp [sFun, Finset.sum_boole]
      rw [hsum]
      congr 1
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro j hj
        obtain ⟨hjSC, hsat⟩ := Finset.mem_filter.1 hj
        exact ⟨⟨j, hjSC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsat⟩, rfl⟩
    have hSetEq : {ω : Ω | ε / 4 ≤ |pHat ω i a - pTrue i a|} =
        {ω : Ω | ε / 4 ≤ |(∑ r : Fin t, sFun (ω r)) / (t : ℝ) - 𝔼 j : Col, sFun j|} := by
      ext ω; simp [hAvgEq, hExpEq]
    have hToReal :
        ((Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure
          {ω : Ω | ε / 4 ≤ |pHat ω i a - pTrue i a|}).toReal ≤
          ε / (2 * (max q 1 : ℝ)) := by
      rw [hSetEq]
      have h1 : ((Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure
          {ω : Ω | ε / 4 ≤ |(∑ r : Fin t, sFun (ω r)) / (t : ℝ) - 𝔼 j : Col, sFun j|}).toReal ≤
          2 * Real.exp (-(t * (ε / 4) ^ 2) / 2) := by
        exact (ENNReal.le_ofReal_iff_toReal_le
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH) (by positivity)).1 hH
      exact h1.trans htbound
    exact Cslib.Probability.PMF.card_filter_univ_le_of_toOuterMeasure_uniformOfFintype_le
      (fun ω : Ω => ε / 4 ≤ |pHat ω i a - pTrue i a|) hToReal
  -- Union bound over `a ∈ αR i` for each row `i ∈ SR`.
  have hBadRow : ∀ i ∈ SR,
      ((Finset.univ.filter fun ω : Ω =>
        ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|).card : ℝ) ≤
        (ε / 2) * (Fintype.card Ω : ℝ) := by
    intro i hi
    have hsub : (Finset.univ.filter fun ω : Ω =>
        ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|) ⊆
        (αR i).biUnion fun a => Finset.univ.filter fun ω : Ω =>
          ε / 4 ≤ |pHat ω i a - pTrue i a| := by
      intro ω hω
      obtain ⟨a, ha, hdev⟩ := (Finset.mem_filter.1 hω).2
      exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdev⟩⟩
    have hcard : ((Finset.univ.filter fun ω : Ω =>
        ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|).card : ℝ) ≤
        ∑ a ∈ αR i, ((Finset.univ.filter fun ω : Ω =>
          ε / 4 ≤ |pHat ω i a - pTrue i a|).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc _ ≤ ∑ a ∈ αR i, ((Finset.univ.filter fun ω : Ω =>
              ε / 4 ≤ |pHat ω i a - pTrue i a|).card : ℝ) := hcard
      _ ≤ ∑ _a ∈ αR i, ((Fintype.card Ω : ℝ) * (ε / (2 * (max q 1 : ℝ)))) :=
          Finset.sum_le_sum fun a _ => hHoeff i hi a
      _ = ((αR i).card : ℝ) * ((Fintype.card Ω : ℝ) * (ε / (2 * (max q 1 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (max q 1 : ℝ) * ((Fintype.card Ω : ℝ) * (ε / (2 * (max q 1 : ℝ)))) := by
          have hqle : ((αR i).card : ℝ) ≤ (max q 1 : ℝ) := by
            exact_mod_cast (hαRcard i hi).trans (le_max_left q 1)
          gcongr
      _ = (ε / 2) * (Fintype.card Ω : ℝ) := by
          have hqpos : (0 : ℝ) < (max q 1 : ℝ) := by positivity
          field_simp
  let aDef : A := uStar hSRne.choose
  let bDef : B := wStar hSCne.choose
  let uOf (ω : Ω) : Fin nR → A :=
    greedyRowAssign SR αR hαRne sat (fun r => (ω r).1) (fun r => wStar (ω r).1) aDef
  have huOf_mem : ∀ ω i, i ∈ SR → uOf ω i ∈ αR i := by
    intro ω i hi
    simp only [uOf, greedyRowAssign, hi, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image (αR i)
      (fun a => (Finset.univ.filter fun r : Fin t => sat i (ω r).1 a (wStar (ω r).1)).card)
      (hαRne i hi))).1
  have huOf_max : ∀ ω i, i ∈ SR → ∀ a ∈ αR i, pHat ω i a ≤ pHat ω i (uOf ω i) := by
    intro ω i hi a ha
    dsimp only [pHat]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) htRpos.le
    simp only [uOf, greedyRowAssign, hi, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image (αR i)
      (fun x => (Finset.univ.filter fun r : Fin t => sat i (ω r).1 x (wStar (ω r).1)).card)
      (hαRne i hi))).2 a ha
  -- Per-row expected loss over `ω : Ω` is at most `ε`.
  have hRowLoss : ∀ i ∈ SR,
      ∑ ω : Ω, (pTrue i (uStar i) - pTrue i (uOf ω i)) ≤ ε * (Fintype.card Ω : ℝ) := by
    intro i hi
    let Bad := Finset.univ.filter fun ω : Ω => ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|
    let Good := Finset.univ.filter fun ω : Ω => ¬ ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ω : Ω => ∃ a ∈ αR i, ε / 4 ≤ |pHat ω i a - pTrue i a|)]
    have hBadSum : ∑ ω ∈ Bad, (pTrue i (uStar i) - pTrue i (uOf ω i)) ≤
        (ε / 2) * (Fintype.card Ω : ℝ) := by
      have hle1 : ∀ ω ∈ Bad, pTrue i (uStar i) - pTrue i (uOf ω i) ≤ 1 := by
        intro ω _
        have h1 : pTrue i (uStar i) ≤ 1 := by
          dsimp only [pTrue]
          rw [div_le_one hSCpos]
          exact_mod_cast Finset.card_filter_le SC _
        have h2 : 0 ≤ pTrue i (uOf ω i) := by dsimp only [pTrue]; positivity
        linarith
      calc ∑ ω ∈ Bad, (pTrue i (uStar i) - pTrue i (uOf ω i))
          ≤ ∑ _ω ∈ Bad, (1 : ℝ) := Finset.sum_le_sum hle1
        _ = (Bad.card : ℝ) := by simp
        _ ≤ (ε / 2) * (Fintype.card Ω : ℝ) := hBadRow i hi
    have hGoodSum : ∑ ω ∈ Good, (pTrue i (uStar i) - pTrue i (uOf ω i)) ≤
        (ε / 2) * (Fintype.card Ω : ℝ) := by
      have hle : ∀ ω ∈ Good, pTrue i (uStar i) - pTrue i (uOf ω i) ≤ ε / 2 := by
        intro ω hω
        have hno := (Finset.mem_filter.1 hω).2
        have h1 : |pHat ω i (uStar i) - pTrue i (uStar i)| < ε / 4 :=
          lt_of_not_ge fun h => hno ⟨uStar i, huStar i hi, h⟩
        have h2 : |pHat ω i (uOf ω i) - pTrue i (uOf ω i)| < ε / 4 :=
          lt_of_not_ge fun h => hno ⟨uOf ω i, huOf_mem ω i hi, h⟩
        have h3 : pHat ω i (uStar i) ≤ pHat ω i (uOf ω i) := huOf_max ω i hi (uStar i) (huStar i hi)
        linarith [(abs_lt.1 h1).1, (abs_lt.1 h2).2]
      calc ∑ ω ∈ Good, (pTrue i (uStar i) - pTrue i (uOf ω i))
          ≤ ∑ _ω ∈ Good, (ε / 2) := Finset.sum_le_sum hle
        _ = (Good.card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card Ω : ℝ) * (ε / 2) := by
            have hleΩ : (Good.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
              exact_mod_cast (Finset.card_le_univ Good)
            gcongr
        _ = (ε / 2) * (Fintype.card Ω : ℝ) := by ring
    linarith
  -- Sum over `i ∈ SR` and pick a sample `ω₀` achieving at most the average loss.
  let rowScore (u : Fin nR → A) (w : Fin nC → B) : ℝ :=
    ∑ i ∈ SR, ((SC.filter fun j => sat i j (u i) (w j)).card : ℝ)
  have hAvgLoss :
      ∑ ω : Ω, (rowScore uStar wStar - rowScore (uOf ω) wStar) ≤
        (Fintype.card Ω : ℝ) * (ε * (SR.card : ℝ) * (SC.card : ℝ)) := by
    have hrew : ∀ ω : Ω, rowScore uStar wStar - rowScore (uOf ω) wStar =
        (SC.card : ℝ) * ∑ i ∈ SR, (pTrue i (uStar i) - pTrue i (uOf ω i)) := by
      intro ω
      simp only [rowScore, pTrue, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    simp_rw [hrew, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (SC.card : ℝ) * ∑ i ∈ SR, ∑ ω : Ω, (pTrue i (uStar i) - pTrue i (uOf ω i))
        ≤ (SC.card : ℝ) * ∑ _i ∈ SR, (ε * (Fintype.card Ω : ℝ)) := by
          gcongr with i hi
          exact hRowLoss i hi
      _ = (Fintype.card Ω : ℝ) * (ε * (SR.card : ℝ) * (SC.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hΩne : (Finset.univ : Finset Ω).Nonempty := Finset.card_pos.1 hΩpos
  obtain ⟨ω₀, _, hω₀⟩ : ∃ ω ∈ (Finset.univ : Finset Ω),
      rowScore uStar wStar - rowScore (uOf ω) wStar ≤ ε * (SR.card : ℝ) * (SC.card : ℝ) := by
    by_contra hAll
    have hlt : ∑ _ω ∈ (Finset.univ : Finset Ω), (ε * (SR.card : ℝ) * (SC.card : ℝ)) <
        ∑ ω ∈ (Finset.univ : Finset Ω), (rowScore uStar wStar - rowScore (uOf ω) wStar) :=
      Finset.sum_lt_sum_of_nonempty hΩne fun ω hω => lt_of_not_ge fun hle => hAll ⟨ω, hω, hle⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    exact (not_le_of_gt hlt) hAvgLoss
  -- Choose column assignments greedily against `uOf ω₀`.
  let uFin := uOf ω₀
  let wFin := greedyColAssign SR SC αC hαCne sat uFin bDef
  have hwFin_mem : ∀ j ∈ SC, wFin j ∈ αC j := by
    intro j hj
    simp only [wFin, greedyColAssign, hj, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image (αC j)
      (fun b => (SR.filter fun i => sat i j (uFin i) b).card) (hαCne j hj))).1
  have hColGain : rowScore uFin wStar ≤ rowScore uFin wFin := by
    have hswap : ∀ w : Fin nC → B,
        ∑ i ∈ SR, (SC.filter fun j => sat i j (uFin i) (w j)).card =
        ∑ j ∈ SC, (SR.filter fun i => sat i j (uFin i) (w j)).card := fun w => by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have hswapR : ∀ w : Fin nC → B,
        rowScore uFin w = ∑ j ∈ SC, ((SR.filter fun i => sat i j (uFin i) (w j)).card : ℝ) := by
      intro w
      dsimp only [rowScore]
      rw [← Nat.cast_sum, ← Nat.cast_sum, hswap w]
    rw [hswapR wStar, hswapR wFin]
    refine Finset.sum_le_sum fun j hj => Nat.cast_le.2 ?_
    simp only [wFin, greedyColAssign, hj, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image (αC j)
      (fun b => (SR.filter fun i => sat i j (uFin i) b).card) (hαCne j hj))).2
      (wStar j) (hwStar j hj)
  have hScoreEq : ∀ (u : Fin nR → A) (w : Fin nC → B),
      ({p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (u p.1) (w p.2)}.ncard : ℝ) =
      rowScore u w := by
    intro u w
    have h1 : {p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (u p.1) (w p.2)}.ncard =
        ((SR ×ˢ SC).filter fun p => sat p.1 p.2 (u p.1) (w p.2)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext ⟨i, j⟩; simp [and_assoc]
    have h2 : ((SR ×ˢ SC).filter fun p => sat p.1 p.2 (u p.1) (w p.2)).card =
        ∑ i ∈ SR, (SC.filter fun j => sat i j (u i) (w j)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    dsimp only [rowScore]
    rw [h1, h2, Nat.cast_sum]
  refine ⟨fun r => (ω₀ r).1, fun r => wStar (ω₀ r).1, uFin, wFin,
    fun r => ⟨(ω₀ r).2, hwStar (ω₀ r).1 (ω₀ r).2⟩, huOf_mem ω₀, hwFin_mem, ?_⟩
  rw [hScoreEq uStar wStar, hScoreEq uFin wFin]
  linarith

/-- **Sample-and-greedy additive PTAS for dense bipartite Max-2-CSP (`main.tex:696, 728`)**:
Given finite alphabets of size at most `q` on a nonempty column set `SC`, sampling
`t = max2CSPSampleSize q ε` columns and enumerating all `q^t` column assignments yields a greedy
solution `(u, w)` losing at most `ε |SR| |SC|` satisfied constraints compared to `(u*, w*)`. -/
theorem dense_bipartite_max2csp_additive_approx {nR nC q : ℕ} {A B : Type*} {ε : ℝ}
    (hε : 0 < ε) (SR : Finset (Fin nR)) (SC : Finset (Fin nC)) (hSCne : SC.Nonempty)
    (αR : Fin nR → Finset A) (αC : Fin nC → Finset B)
    (hαRcard : ∀ i ∈ SR, (αR i).card ≤ q)
    (hαRne : ∀ i ∈ SR, (αR i).Nonempty) (hαCne : ∀ j ∈ SC, (αC j).Nonempty)
    (sat : Fin nR → Fin nC → A → B → Prop)
    (uStar : Fin nR → A) (wStar : Fin nC → B)
    (huStar : ∀ i ∈ SR, uStar i ∈ αR i) (hwStar : ∀ j ∈ SC, wStar j ∈ αC j) :
    ∃ (s : Fin (max2CSPSampleSize q ε) → Fin nC) (b : Fin (max2CSPSampleSize q ε) → B)
      (u : Fin nR → A) (w : Fin nC → B),
      (∀ r, s r ∈ SC ∧ b r ∈ αC (s r)) ∧
      (∀ i ∈ SR, u i ∈ αR i) ∧ (∀ j ∈ SC, w j ∈ αC j) ∧
      (({p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (uStar p.1) (wStar p.2)}.ncard : ℝ)
        - ε * (SR.card : ℝ) * (SC.card : ℝ)) ≤
        ({p : Fin nR × Fin nC | p.1 ∈ SR ∧ p.2 ∈ SC ∧ sat p.1 p.2 (u p.1) (w p.2)}.ncard : ℝ) := by
  let t := max2CSPSampleSize q ε
  have htpos : 0 < t := Nat.succ_pos _
  have htbound : 2 * Real.exp (-((t : ℝ) * (ε / 4) ^ 2) / 2) ≤ ε / (2 * (max q 1 : ℝ)) := by
    have hqpos : (0 : ℝ) < (max q 1 : ℝ) := by positivity
    by_cases h1 : 4 * (max q 1 : ℝ) / ε ≤ 1
    · have hge2 : 2 ≤ ε / (2 * (max q 1 : ℝ)) := by
        rw [div_le_one hε] at h1
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hexp : Real.exp (-((t : ℝ) * (ε / 4) ^ 2) / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (t : ℝ) * (ε / 4) ^ 2 / 2 := by positivity
        linarith
      linarith
    · push Not at h1
      have hceil : (32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε) ≤ (t : ℝ) := by
        have h1' : (32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε) ≤
            Nat.ceil ((32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε)) := Nat.le_ceil _
        have h2' : (Nat.ceil ((32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε)) : ℝ) ≤ (t : ℝ) :=
          Nat.cast_le.2 (Nat.le_succ _)
        exact h1'.trans h2'
      have harg : Real.log (4 * (max q 1 : ℝ) / ε) ≤ (t : ℝ) * (ε / 4) ^ 2 / 2 := by
        have hpos : 0 < ε ^ 2 / 32 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hceil hpos.le
        have hlhs : ε ^ 2 / 32 * ((32 / ε ^ 2) * Real.log (4 * (max q 1 : ℝ) / ε)) =
            Real.log (4 * (max q 1 : ℝ) / ε) := by field_simp
        have hrhs : ε ^ 2 / 32 * (t : ℝ) = (t : ℝ) * (ε / 4) ^ 2 / 2 := by ring
        linarith
      have hexp : Real.exp (-((t : ℝ) * (ε / 4) ^ 2) / 2) ≤
          Real.exp (-Real.log (4 * (max q 1 : ℝ) / ε)) :=
        Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
      calc 2 * Real.exp (-((t : ℝ) * (ε / 4) ^ 2) / 2)
          ≤ 2 * (ε / (4 * (max q 1 : ℝ))) := by gcongr
        _ = ε / (2 * (max q 1 : ℝ)) := by ring
  exact dense_bipartite_max2csp_of_sample_bound hε htpos htbound SR SC hSCne αR αC hαRcard
    hαRne hαCne sat uStar wStar huStar hwStar

/-- **Theorem `thm:additive` (`main.tex:230–232, 641, 728`)**: For any `nR × nC` real matrix `A`,
rank bound `k : ℕ`, and `ε > 0`, the supercore + dense Max-2-CSP algorithm of Figure 2 produces
factors `U ∈ ℝ^{nR × k}` and `W ∈ ℝ^{nC × k}` from a supercore alphabet of size at most
`alphabetSizeBound ε k` (via `max2CSPSampleSize (alphabetSizeBound ε k) (ε / 2)` column samples)
achieving `(l0Error A U W : ℝ) ≤ (l0Opt A k : ℝ) + ε * nR * nC`. -/
theorem exists_additive_l0_approx {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ) :
    ∃ (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ),
      (l0Error A U W : ℝ) ≤ (l0Opt A k : ℝ) + ε * (nR : ℝ) * (nC : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos nC with rfl | hnC
  · refine ⟨0, 0, ?_⟩
    have h0 : l0Error A (0 : Matrix (Fin nR) (Fin k) ℝ) (0 : Matrix (Fin 0) (Fin k) ℝ) = 0 := by
      rw [l0Error_eq_card_filter]; simp
    rw [h0, Nat.cast_zero]
    positivity
  let pc := ProjectionConstraints.trivial nR nC k
  have hfeas := ProjectionConstraints.trivial_feasibleOn nR nC k Finset.univ Finset.univ
  obtain ⟨sc, _, _, hRcard, hCcard, hIndR, hIndC, ⟨uS, wS, hSol⟩, hExt⟩ :=
    exists_supercore_near_opt hε A pc Finset.univ Finset.univ hfeas
  obtain ⟨αR, hαR, hαRcard⟩ :=
    exists_bounded_valid_row_alphabet hRcard hCcard hIndR hIndC hSol
  obtain ⟨αC, hαC, _⟩ :=
    exists_bounded_valid_col_alphabet hRcard hCcard hIndR hIndC hSol
  obtain ⟨uNear, wNear, _, _, huNear, hwNear, _, _, hNearErr⟩ :=
    hExt uS wS hSol αR αC hαR hαC
  have hSCne : (Finset.univ : Finset (Fin nC)).Nonempty := ⟨⟨0, hnC⟩, Finset.mem_univ _⟩
  have hαRne : ∀ i ∈ (Finset.univ : Finset (Fin nR)), (αR i).Nonempty := fun i hi =>
    ⟨uNear i, huNear i hi⟩
  have hαCne : ∀ j ∈ (Finset.univ : Finset (Fin nC)), (αC j).Nonempty := fun j hj =>
    ⟨wNear j, hwNear j hj⟩
  obtain ⟨_, _, uFin, wFin, _, _, _, hCSP⟩ := dense_bipartite_max2csp_additive_approx
    (ε := ε / 2) (by positivity) Finset.univ Finset.univ hSCne αR αC
    (fun i _ => hαRcard i) hαRne hαCne (fun i j x y => dotProduct x y = A i j)
    uNear wNear huNear hwNear
  refine ⟨Matrix.of uFin, Matrix.of wFin, ?_⟩
  have hAgrEq : ∀ (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ),
      {p : Fin nR × Fin nC | p.1 ∈ (Finset.univ : Finset (Fin nR)) ∧
        p.2 ∈ (Finset.univ : Finset (Fin nC)) ∧ dotProduct (u p.1) (w p.2) = A p.1 p.2}.ncard =
      (agreementGraph A Finset.univ Finset.univ u w).card := by
    intro u w
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [mem_agreementGraph]
  rw [hAgrEq uNear wNear, hAgrEq uFin wFin] at hCSP
  have hcompNear := card_agreementGraph_add_submatrixL0Error A Finset.univ Finset.univ uNear wNear
  have hcompFin := card_agreementGraph_add_submatrixL0Error A Finset.univ Finset.univ uFin wFin
  have hFinErr : l0Error A (Matrix.of uFin) (Matrix.of wFin) =
      submatrixL0Error A Finset.univ Finset.univ uFin wFin :=
    (submatrixL0Error_univ A (Matrix.of uFin) (Matrix.of wFin)).symm
  rw [hFinErr]
  rw [restrictedL0Opt_trivial_univ] at hNearErr
  simp only [Finset.card_univ, Fintype.card_fin] at hCSP hNearErr hcompNear hcompFin
  have hNearR : ((agreementGraph A Finset.univ Finset.univ uNear wNear).card : ℝ) +
      (submatrixL0Error A Finset.univ Finset.univ uNear wNear : ℝ) = (nR : ℝ) * (nC : ℝ) := by
    exact_mod_cast hcompNear
  have hFinR : ((agreementGraph A Finset.univ Finset.univ uFin wFin).card : ℝ) +
      (submatrixL0Error A Finset.univ Finset.univ uFin wFin : ℝ) = (nR : ℝ) * (nC : ℝ) := by
    exact_mod_cast hcompFin
  linarith

end Papers.arxiv_2311_00892
