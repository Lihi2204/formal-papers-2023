module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Data.ZMod.LocalStructure

/-!
# Basic Graph Properties of Unitary Addition Cayley Graphs and Their Complements

Formalizes (under standard Lean axioms) the structural, degree, edge-count, connectedness, Zagreb
index, and Frobenius norm properties of the unitary addition Cayley graph
`unitaryAdditionCayleyGraph n` ($G_n$) and its complement `(unitaryAdditionCayleyGraph n)ᶜ`
($\overline{G_n}$), together with an explicit counterexample to the paper's complement Zagreb
index formula at $n = 3$.

## Main declarations

- `Papers.arxiv_2304_02905.isUnit_two_iff_odd`,
  `Papers.arxiv_2304_02905.isUnit_two_mul_iff`: invertibility of `2` and `2 * v` in `ZMod n`.
- `Papers.arxiv_2304_02905.isRegularOfDegree_unitaryCayleyGraph`: $\phi(n)$-regularity of $X_n$.
- `Papers.arxiv_2304_02905.uacgIsoUnitaryCayleyOfEven`,
  `Papers.arxiv_2304_02905.nonempty_iso_unitaryCayleyGraph_iff_even`: Theorem 2.1
  ($G_n \simeq X_n \iff n$ is even).
- `Papers.arxiv_2304_02905.degree_unitaryAdditionCayleyGraph`,
  `Papers.arxiv_2304_02905.isRegularOfDegree_uacg_of_even`: Theorem 2.2
  (vertex degrees of $G_n$).
- `Papers.arxiv_2304_02905.two_mul_card_edgeFinset_uacg`,
  `Papers.arxiv_2304_02905.card_edgeFinset_uacg_real`: Corollary 2.3 ($|E(G_n)|$).
- `Papers.arxiv_2304_02905.connected_unitaryCayleyGraph`,
  `Papers.arxiv_2304_02905.connected_unitaryAdditionCayleyGraph`,
  `Papers.arxiv_2304_02905.not_connected_uacg_compl_primePow`: connectedness of $G_n$ for all
  $n \ge 2$ and disconnectedness of $\overline{G_{p^m}}$ for prime $p \ge 3$, $m \ge 1$.
- `Papers.arxiv_2304_02905.firstZagrebIndex_uacg_of_odd`,
  `Papers.arxiv_2304_02905.degree_uacg_compl`,
  `Papers.arxiv_2304_02905.two_mul_card_edgeFinset_uacg_compl`,
  `Papers.arxiv_2304_02905.firstZagrebIndex_uacg_compl_of_odd`,
  `Papers.arxiv_2304_02905.frobenius_norm_sq_adjMatrix_uacg_of_odd`,
  `Papers.arxiv_2304_02905.frobenius_norm_sq_adjMatrix_uacg_compl_of_odd`: Zagreb indices and
  squared Frobenius norms of $G_n$ and $\overline{G_n}$ for odd $n \ge 3$.
- `Papers.arxiv_2304_02905.uacg_compl_three_firstZagrebIndex_ne_paper`: refutation of the
  reported formula for the first Zagreb index of $\overline{G_n}$ at $n = 3$.

## Source correspondence

Corresponds to `UACG.tex` (`arXiv:2304.02905`):
- Definition 2.1 (`UACG.tex:183-186`): regularity of $X_n$.
- Theorem 2.1 (`UACG.tex:257-259`): $G_n \simeq X_n \iff n$ is even.
- Theorem 2.2 (`UACG.tex:261-266`): vertex degrees of $G_n$.
- Corollary 2.3 (`UACG.tex:268-273`): edge count of $G_n$.
- Proposition 3.3 proof (`UACG.tex:557`): Zagreb index and $\|A(G_n)\|_F^2$ for odd $n \ge 3$.
- Proposition 4.3 proof (`UACG.tex:720`): degree/edge/Frobenius/Zagreb identities for
  $\overline{G_n}$ (and connectedness check needed for Theorem 2.7 at `UACG.tex:298`).

## Formalization Notes

In `UACG.tex:720`, the first Zagreb index of $\overline{G_n}$ for odd $n \ge 3$ is stated as
$(n - \phi(n))^2 n + \phi(n)(2(n - \phi(n)) + 1)$, which evaluates to $9$ at $n = 3$ whereas
the true value is $M_1(\overline{G_3}) = 2$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_02905

/-! ### 1. Parity, Units in `ZMod n`, and Regularity of $X_n$ -/

section ZModUnits

/-- `2` is a unit in `ZMod n` if and only if `n` is odd. -/
theorem isUnit_two_iff_odd {n : ℕ} : IsUnit (2 : ZMod n) ↔ Odd n :=
  ⟨fun hu ↦ Nat.not_even_iff_odd.mp fun he ↦ ZMod.not_isUnit_two_of_even he hu,
    ZMod.isUnit_two_of_odd⟩

/-- `2 * v` is a unit in `ZMod n` if and only if `n` is odd and `v` is a unit. -/
theorem isUnit_two_mul_iff {n : ℕ} (v : ZMod n) : IsUnit (2 * v) ↔ Odd n ∧ IsUnit v := by
  rw [IsUnit.mul_iff, isUnit_two_iff_odd]

private lemma card_filter_isUnit_zmod (n : ℕ) [NeZero n] (hn : 1 ≤ n)
    [DecidablePred fun z : ZMod n ↦ IsUnit z] :
    (Finset.univ.filter fun z : ZMod n ↦ IsUnit z).card = n.totient := by
  have hsub : (Finset.univ.filter fun z : ZMod n ↦ IsUnit z).card =
      Fintype.card {z : ZMod n // IsUnit z} := (Fintype.card_subtype _).symm
  rw [hsub, ← Nat.card_eq_fintype_card, ZMod.card_isUnit hn]

private lemma card_filter_not_isUnit_zmod (n : ℕ) [NeZero n]
    [DecidablePred fun z : ZMod n ↦ IsUnit z] :
    (Finset.univ.filter fun z : ZMod n ↦ ¬ IsUnit z).card = n - n.totient := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
    (p := fun z : ZMod n ↦ IsUnit z)
  rw [card_filter_isUnit_zmod n (Nat.pos_of_ne_zero (NeZero.ne n)),
    Finset.card_univ, ZMod.card] at hsum
  omega

private lemma totient_lt_of_two_le {n : ℕ} (hn : 2 ≤ n) : n.totient < n := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le hn
  have h0 : (0 : ZMod n) ∉ Finset.univ.filter fun z : ZMod n ↦ IsUnit z := by
    simp
  have hss : (Finset.univ.filter fun z : ZMod n ↦ IsUnit z) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ by
      have hm : (0 : ZMod n) ∈ Finset.univ.filter fun z : ZMod n ↦ IsUnit z := by
        rw [heq]; exact Finset.mem_univ 0
      exact h0 hm
  simpa [card_filter_isUnit_zmod n (by omega : 1 ≤ n), ZMod.card] using Finset.card_lt_card hss

/-- The unitary Cayley graph `SimpleGraph.unitaryCayleyGraph n` is `n.totient`-regular for all
`n ≥ 2`. -/
theorem isRegularOfDegree_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).IsRegularOfDegree n.totient := by
  classical
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter_isUnit_zmod n (by omega)]
  refine Finset.card_bij (fun y _ ↦ v - y)
    (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun y₁ _ y₂ _ h ↦ by simpa using h)
    (fun z hz ↦ ⟨v - z, (SimpleGraph.mem_neighborFinset _ v (v - z)).mpr ?_, by ring⟩)
  · rw [SimpleGraph.mem_neighborFinset,
      SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)] at hy
    exact hy
  · rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega), sub_sub_cancel]
    exact (Finset.mem_filter.mp hz).2

/-- Every vertex of `SimpleGraph.unitaryCayleyGraph n` (`n ≥ 2`) has degree `n.totient`. -/
theorem degree_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : ZMod n) :
    (SimpleGraph.unitaryCayleyGraph n).degree v = n.totient :=
  isRegularOfDegree_unitaryCayleyGraph hn v

end ZModUnits

/-! ### 2. Theorem 2.1: Isomorphism $G_n \simeq X_n \iff n$ Is Even -/

section IsoUnitaryCayley

private lemma zmod_castHom_two_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (x : ZMod n) :
    ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) x = 0 ↔ Even x.val := by
  have : NeZero n := ⟨by omega⟩
  let π : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2)
  have hπ : π x = ((x.val : ℕ) : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    simp [π]
  rw [hπ, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma neg_val_even_iff_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (x : ZMod n) :
    Even (-x).val ↔ Even x.val := by
  have : NeZero n := ⟨by omega⟩
  rw [← zmod_castHom_two_eq_zero_iff hn heven, ← zmod_castHom_two_eq_zero_iff hn heven,
    map_neg, neg_eq_zero]

private lemma isUnit_castHom_two_ne_zero {n : ℕ} (heven : Even n) {z : ZMod n}
    (hz : IsUnit z) : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) z ≠ 0 := by
  intro h0
  have hu : IsUnit (0 : ZMod 2) := h0 ▸ hz.map (ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2))
  exact not_isUnit_zero hu

private lemma not_isUnit_of_castHom_two_eq_zero {n : ℕ} (heven : Even n) {z : ZMod n}
    (h0 : ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2) z = 0) : ¬ IsUnit z :=
  fun hz ↦ isUnit_castHom_two_ne_zero heven hz h0

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- Explicit graph isomorphism `unitaryAdditionCayleyGraph n ≃g SimpleGraph.unitaryCayleyGraph n`
for even `n ≥ 2`, mapping `x ↦ x` when `x.val` is even and `x ↦ -x` when `x.val` is odd. -/
@[expose] def uacgIsoUnitaryCayleyOfEven {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    unitaryAdditionCayleyGraph n ≃g SimpleGraph.unitaryCayleyGraph n where
  toFun x := if Even x.val then x else -x
  invFun x := if Even x.val then x else -x
  left_inv x := by
    by_cases hx : Even x.val
    · simp [hx]
    · have hnx : ¬ Even (-x).val := fun h ↦ hx ((neg_val_even_iff_of_even hn heven x).mp h)
      simp [hx, hnx]
  right_inv x := by
    by_cases hx : Even x.val
    · simp [hx]
    · have hnx : ¬ Even (-x).val := fun h ↦ hx ((neg_val_even_iff_of_even hn heven x).mp h)
      simp [hx, hnx]
  map_rel_iff' {x y} := by
    let π : ZMod n →+* ZMod 2 := ZMod.castHom (even_iff_two_dvd.mp heven) (ZMod 2)
    have hinv : ∀ z : ZMod n,
        (if Even (if Even z.val then z else -z).val then
          (if Even z.val then z else -z) else -(if Even z.val then z else -z)) = z := by
      intro z
      by_cases hz : Even z.val
      · simp [hz]
      · have hnz : ¬ Even (-z).val := fun h ↦ hz ((neg_val_even_iff_of_even hn heven z).mp h)
        simp [hz, hnz]
    have hxy_ne : ((if Even x.val then x else -x) ≠ (if Even y.val then y else -y)) ↔ x ≠ y :=
      ⟨fun h hxy ↦ h (by rw [hxy]), fun h hfx ↦ h (by
        have h1 := congrArg
          (fun z : ZMod n ↦ if Even z.val then z else -z) hfx
        rwa [hinv x, hinv y] at h1)⟩
    simp only [SimpleGraph.unitaryCayleyGraph_adj, unitaryAdditionCayleyGraph_adj]
    change ((if Even x.val then x else -x) ≠ (if Even y.val then y else -y) ∧
        IsUnit ((if Even x.val then x else -x) - (if Even y.val then y else -y))) ↔
      (x ≠ y ∧ IsUnit (x + y))
    rw [hxy_ne]
    refine and_congr_right fun _ ↦ ?_
    by_cases hx : Even x.val <;> by_cases hy : Even y.val
    · have hpx : π x = 0 := (zmod_castHom_two_eq_zero_iff hn heven x).mpr hx
      have hpy : π y = 0 := (zmod_castHom_two_eq_zero_iff hn heven y).mpr hy
      have hsub : ¬ IsUnit (x - y) := not_isUnit_of_castHom_two_eq_zero heven
        (by rw [map_sub, hpx, hpy, sub_zero])
      have hadd : ¬ IsUnit (x + y) := not_isUnit_of_castHom_two_eq_zero heven
        (by rw [map_add, hpx, hpy, add_zero])
      simp only [hx, hy, ↓reduceIte]
      exact iff_of_false hsub hadd
    · simp only [hx, hy, ↓reduceIte, sub_neg_eq_add]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      rw [show (-x) - y = -(x + y) by ring]
      exact ⟨fun hu ↦ by simpa using hu.neg, fun hu ↦ hu.neg⟩
    · have hpx1 : π x = 1 := zmod_two_eq_one_of_ne_zero
        fun h ↦ hx ((zmod_castHom_two_eq_zero_iff hn heven x).mp h)
      have hpy1 : π y = 1 := zmod_two_eq_one_of_ne_zero
        fun h ↦ hy ((zmod_castHom_two_eq_zero_iff hn heven y).mp h)
      have hsub : ¬ IsUnit (-x - -y) := not_isUnit_of_castHom_two_eq_zero heven
        (by rw [map_sub, map_neg, map_neg, hpx1, hpy1, sub_self])
      have hadd : ¬ IsUnit (x + y) := not_isUnit_of_castHom_two_eq_zero heven
        (by rw [map_add, hpx1, hpy1]; decide)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      exact iff_of_false hsub hadd

/-- Pointwise evaluation of `uacgIsoUnitaryCayleyOfEven`. -/
@[simp]
theorem uacgIsoUnitaryCayleyOfEven_apply {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (x : ZMod n) :
    uacgIsoUnitaryCayleyOfEven hn heven x = if Even x.val then x else -x := rfl

/-- Pointwise inverse evaluation of `uacgIsoUnitaryCayleyOfEven`. -/
@[simp]
theorem uacgIsoUnitaryCayleyOfEven_symm_apply {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (x : ZMod n) :
    (uacgIsoUnitaryCayleyOfEven hn heven).symm x = if Even x.val then x else -x := rfl

end IsoUnitaryCayley

/-! ### 3. Theorem 2.2 and Corollary 2.3: Degrees, Regularity, and Edge Count -/

section DegreesAndEdges

/-- Degree of every vertex `v : ZMod n` in `unitaryAdditionCayleyGraph n` for `n ≥ 2`. -/
theorem degree_unitaryAdditionCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : ZMod n) :
    (unitaryAdditionCayleyGraph n).degree v =
      if Even n ∨ ¬ IsUnit v then n.totient else n.totient - 1 := by
  classical
  have hdeg : (unitaryAdditionCayleyGraph n).degree v =
      ((Finset.univ.filter fun z : ZMod n ↦ IsUnit z).erase (2 * v)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ v + y)
      (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ h ↦ add_left_cancel h)
      (fun z hz ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, unitaryAdditionCayleyGraph_adj] at hy
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun h2 ↦ hy.1 ?_, Finset.mem_univ _, hy.2⟩
      apply add_left_cancel (a := v)
      rw [h2, two_mul]
    · rw [Finset.mem_erase, Finset.mem_filter] at hz
      refine ⟨z - v, (SimpleGraph.mem_neighborFinset _ v (z - v)).mpr ?_, by ring⟩
      rw [unitaryAdditionCayleyGraph_adj]
      refine ⟨fun hvz ↦ hz.1 ?_, by simpa [add_sub_cancel] using hz.2.2⟩
      exact (eq_add_of_sub_eq hvz.symm).trans (two_mul v).symm
  rw [hdeg]
  have hmem : (2 * v ∈ Finset.univ.filter fun z : ZMod n ↦ IsUnit z) ↔ ¬ Even n ∧ IsUnit v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_two_mul_iff,
      Nat.not_even_iff_odd]
  have hn1 : 1 ≤ n := by omega
  by_cases hcond : Even n ∨ ¬ IsUnit v
  · have hnot : 2 * v ∉ Finset.univ.filter fun z : ZMod n ↦ IsUnit z := by
      rw [hmem]; tauto
    rw [Finset.erase_eq_of_notMem hnot, card_filter_isUnit_zmod n hn1]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hcond h).symm
  · have htwo : 2 * v ∈ Finset.univ.filter fun z : ZMod n ↦ IsUnit z := by
      rw [hmem]; tauto
    rw [Finset.card_erase_of_mem htwo, card_filter_isUnit_zmod n hn1]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hcond).symm

/-- For even `n ≥ 2`, `unitaryAdditionCayleyGraph n` is `n.totient`-regular. -/
theorem isRegularOfDegree_uacg_of_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) (heven : Even n) :
    (unitaryAdditionCayleyGraph n).IsRegularOfDegree n.totient := fun v ↦ by
  simp [degree_unitaryAdditionCayleyGraph hn v, heven]

/-- For `n ≥ 2`, `unitaryAdditionCayleyGraph n` is isomorphic to
`SimpleGraph.unitaryCayleyGraph n` if and only if `n` is even. -/
theorem nonempty_iso_unitaryCayleyGraph_iff_even {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (unitaryAdditionCayleyGraph n ≃g SimpleGraph.unitaryCayleyGraph n) ↔ Even n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun heven ↦ ⟨uacgIsoUnitaryCayleyOfEven hn heven⟩⟩
  by_contra hnot
  have : NeZero n := ⟨by omega⟩
  have h1 : (unitaryAdditionCayleyGraph n).degree (1 : ZMod n) = n.totient - 1 := by
    simp [degree_unitaryAdditionCayleyGraph hn 1, hnot, isUnit_one]
  have h2 : (SimpleGraph.unitaryCayleyGraph n).degree (e 1) = n.totient :=
    degree_unitaryCayleyGraph hn (e 1)
  have heq : (unitaryAdditionCayleyGraph n).degree (1 : ZMod n) =
      (SimpleGraph.unitaryCayleyGraph n).degree (e 1) := (e.degree_eq 1).symm
  have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  omega

/-- For `n ≥ 2`, `unitaryAdditionCayleyGraph n` is regular if and only if `n` is even. -/
theorem isRegular_uacg_iff_even {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (unitaryAdditionCayleyGraph n).IsRegular ↔ Even n := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun heven ↦ (isRegularOfDegree_uacg_of_even hn heven).isRegular⟩
  by_contra hnot
  have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le hn
  have h0 : (unitaryAdditionCayleyGraph n).degree (0 : ZMod n) = n.totient := by
    simp [degree_unitaryAdditionCayleyGraph hn 0]
  have h1 : (unitaryAdditionCayleyGraph n).degree (1 : ZMod n) = n.totient - 1 := by
    simp [degree_unitaryAdditionCayleyGraph hn 1, hnot, isUnit_one]
  have e0 := hd 0
  have e1 := hd 1
  have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  omega

/-- Twice the number of edges of `unitaryAdditionCayleyGraph n` (`n ≥ 2`). -/
theorem two_mul_card_edgeFinset_uacg {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    2 * (unitaryAdditionCayleyGraph n).edgeFinset.card =
      if Even n then n * n.totient else (n - 1) * n.totient := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  by_cases heven : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h]
    rw [Finset.sum_congr rfl fun v _ ↦ isRegularOfDegree_uacg_of_even hn heven v,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven]
    have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
    have hadd : (∑ v : ZMod n, (unitaryAdditionCayleyGraph n).degree v) +
        (∑ v : ZMod n, if IsUnit v then 1 else 0) = n * n.totient := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ v : ZMod n,
          (unitaryAdditionCayleyGraph n).degree v + (if IsUnit v then 1 else 0) = n.totient := by
        intro v
        rw [degree_unitaryAdditionCayleyGraph hn v]
        by_cases hv : IsUnit v
        · simp [heven, hv]; omega
        · simp [heven, hv]
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul]
    have hu : (∑ v : ZMod n, if IsUnit v then 1 else 0) = n.totient := by
      rw [← Finset.card_filter, card_filter_isUnit_zmod n (by omega)]
    have hmul : (n - 1) * n.totient + n.totient = n * n.totient := by
      calc (n - 1) * n.totient + n.totient = (n - 1 + 1) * n.totient := by ring
        _ = n * n.totient := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    omega

/-- Real-valued edge-count formula for `unitaryAdditionCayleyGraph n` (`n ≥ 2`). -/
theorem card_edgeFinset_uacg_real {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ((unitaryAdditionCayleyGraph n).edgeFinset.card : ℝ) =
      if Even n then (n : ℝ) * (n.totient : ℝ) / 2
      else ((n : ℝ) - 1) * (n.totient : ℝ) / 2 := by
  have h := two_mul_card_edgeFinset_uacg hn
  by_cases heven : Even n
  · simp only [heven, ↓reduceIte] at h ⊢
    have hR : 2 * ((unitaryAdditionCayleyGraph n).edgeFinset.card : ℝ) =
        (n : ℝ) * (n.totient : ℝ) := by exact_mod_cast h
    linarith
  · simp only [heven, ↓reduceIte] at h ⊢
    have hR : 2 * ((unitaryAdditionCayleyGraph n).edgeFinset.card : ℝ) =
        ((n - 1 : ℕ) : ℝ) * (n.totient : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR
    linarith

end DegreesAndEdges

/-! ### 4. Connectedness of $G_n$ and Disconnectedness of $\overline{G_{p^m}}$ -/

section Connectedness

/-- For all `n ≥ 2`, `SimpleGraph.unitaryCayleyGraph n` is connected. -/
theorem connected_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.unitaryCayleyGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hreach : ∀ k : ℕ, (SimpleGraph.unitaryCayleyGraph n).Reachable 0 (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.unitaryCayleyGraph_adj_of_ne_one (by omega)]
      have hdiff : (k : ZMod n) - ((k + 1 : ℕ) : ZMod n) = -1 := by push_cast; ring
      rw [hdiff]
      exact isUnit_one.neg
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hu : (SimpleGraph.unitaryCayleyGraph n).Reachable 0 u := by
    simpa [ZMod.natCast_zmod_val] using hreach u.val
  have hv : (SimpleGraph.unitaryCayleyGraph n).Reachable 0 v := by
    simpa [ZMod.natCast_zmod_val] using hreach v.val
  exact hu.symm.trans hv

private lemma exists_int_avoid_zero_and_neg_add_of_primes (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (v : ℤ) :
    ∃ u : ℤ, ∀ p ∈ S, ¬ ((p : ℤ) ∣ u) ∧ ¬ ((p : ℤ) ∣ v + u) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun p hp ↦ by simp at hp⟩
  | @insert p S hpS ih =>
    have hp_spec : p.Prime ∧ 3 ≤ p := hS p (Finset.mem_insert_self p S)
    have hS_spec : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨u₀, hu₀⟩ := ih hS_spec
    let P : ℕ := ∏ q ∈ S, q
    have hP_dvd : ∀ q ∈ S, (q : ℤ) ∣ (P : ℤ) := fun q hq ↦
      Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hq)
    have hcop : Nat.Coprime p P := Nat.Coprime.prod_right fun q hqS ↦
      hp_spec.1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hpS ((Nat.prime_dvd_prime_iff_eq hp_spec.1 (hS_spec q hqS).1).mp hdvd ▸ hqS)
    have hp_ndvd_P : ¬ ((p : ℤ) ∣ (P : ℤ)) := by
      rw [Int.natCast_dvd_natCast]
      exact fun hd ↦ hp_spec.1.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hd dvd_rfl)
    have hstep : ∀ (k : ℤ) (q : ℕ), q ∈ S →
        ¬ ((q : ℤ) ∣ u₀ + k * P) ∧ ¬ ((q : ℤ) ∣ v + (u₀ + k * P)) := by
      intro k q hq
      have hqd := hP_dvd q hq
      refine ⟨fun hd ↦ (hu₀ q hq).1 ?_, fun hd ↦ (hu₀ q hq).2 ?_⟩
      · have hsub : (q : ℤ) ∣ (u₀ + k * P) - k * P := dvd_sub hd (dvd_mul_of_dvd_right hqd k)
        exact (show u₀ + k * (P : ℤ) - k * (P : ℤ) = u₀ by ring) ▸ hsub
      · have hsub : (q : ℤ) ∣ (v + (u₀ + k * P)) - k * P :=
          dvd_sub hd (dvd_mul_of_dvd_right hqd k)
        exact (show v + (u₀ + k * (P : ℤ)) - k * (P : ℤ) = v + u₀ by ring) ▸ hsub
    have hndvd_diff_P : ∀ {d : ℕ}, 1 ≤ d → d ≤ 2 → ¬ ((p : ℤ) ∣ ((d : ℕ) : ℤ) * (P : ℤ)) := by
      intro d hd1 hd2 hdvd
      rw [← Nat.cast_mul, Int.natCast_dvd_natCast] at hdvd
      rcases hp_spec.1.dvd_mul.mp hdvd with hpd | hpP
      · have := Nat.le_of_dvd (by omega) hpd; omega
      · exact hp_ndvd_P (Int.natCast_dvd_natCast.mpr hpP)
    have hno2_f : ∀ {i j : ℕ}, i < j → j ≤ 2 →
        (p : ℤ) ∣ u₀ + (i : ℤ) * P → (p : ℤ) ∣ u₀ + (j : ℤ) * P → False := by
      intro i j hij hj2 hi hj
      have hsub := dvd_sub hj hi
      have hdiff : u₀ + (j : ℤ) * P - (u₀ + (i : ℤ) * P) = (((j - i : ℕ) : ℤ) * (P : ℤ)) := by
        rw [Nat.cast_sub hij.le]; ring
      rw [hdiff] at hsub
      exact hndvd_diff_P (by omega) (by omega) hsub
    have hno2_v : ∀ {i j : ℕ}, i < j → j ≤ 2 →
        (p : ℤ) ∣ v + (u₀ + (i : ℤ) * P) → (p : ℤ) ∣ v + (u₀ + (j : ℤ) * P) → False := by
      intro i j hij hj2 hi hj
      have hsub := dvd_sub hj hi
      have hdiff : v + (u₀ + (j : ℤ) * P) - (v + (u₀ + (i : ℤ) * P)) =
          (((j - i : ℕ) : ℤ) * (P : ℤ)) := by
        rw [Nat.cast_sub hij.le]; ring
      rw [hdiff] at hsub
      exact hndvd_diff_P (by omega) (by omega) hsub
    have hp_cand : ∃ k : ℕ, k ≤ 2 ∧
        ¬ ((p : ℤ) ∣ u₀ + (k : ℤ) * P) ∧ ¬ ((p : ℤ) ∣ v + (u₀ + (k : ℤ) * P)) := by
      by_contra! hbad
      have h0 := hbad 0 (by omega)
      have h1 := hbad 1 (by omega)
      have h2 := hbad 2 (by omega)
      by_cases ha0 : (p : ℤ) ∣ u₀ + ((0 : ℕ) : ℤ) * P
      · have hb1 : ¬ ((p : ℤ) ∣ u₀ + ((1 : ℕ) : ℤ) * P) := fun h ↦
          hno2_f (by omega) (by omega) ha0 h
        have hb2 : ¬ ((p : ℤ) ∣ u₀ + ((2 : ℕ) : ℤ) * P) := fun h ↦
          hno2_f (by omega) (by omega) ha0 h
        exact hno2_v (by omega) (by omega) (h1 hb1) (h2 hb2)
      · have hc0 := h0 ha0
        by_cases ha1 : (p : ℤ) ∣ u₀ + ((1 : ℕ) : ℤ) * P
        · have hb2 : ¬ ((p : ℤ) ∣ u₀ + ((2 : ℕ) : ℤ) * P) := fun h ↦
            hno2_f (by omega) (by omega) ha1 h
          exact hno2_v (by omega) (by omega) hc0 (h2 hb2)
        · exact hno2_v (by omega) (by omega) hc0 (h1 ha1)
    obtain ⟨k, _, hkp1, hkp2⟩ := hp_cand
    refine ⟨u₀ + (k : ℤ) * P, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact ⟨hkp1, hkp2⟩
    · exact hstep (k : ℤ) q hqS

private lemma isUnit_intCast_zmod_of_forall_primeFactors_not_dvd {n : ℕ} [NeZero n] (a : ℤ)
    (ha : ∀ p ∈ n.primeFactors, ¬ ((p : ℤ) ∣ a)) : IsUnit (a : ZMod n) := by
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let m : ℕ := (a % (n : ℤ)).toNat
  have hm_eq : (m : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hn_pos.ne')
  have hcast : (a : ZMod n) = (m : ZMod n) := by
    rw [← Int.cast_natCast m, ZMod.intCast_eq_intCast_iff_dvd_sub, hm_eq]
    exact ⟨-(a / (n : ℤ)), by linarith [Int.emod_def a (n : ℤ)]⟩
  rw [hcast, ZMod.isUnit_iff_coprime]
  by_contra hncop
  obtain ⟨p, hp_prime, hp_m, hp_n⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_n, NeZero.ne n⟩
  have hp_mod : (p : ℤ) ∣ a % (n : ℤ) := hm_eq ▸ Int.natCast_dvd_natCast.mpr hp_m
  have hp_n' : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hp_n
  have hdiv : a = (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) := by
    linarith [Int.emod_def a (n : ℤ)]
  have hp_a : (p : ℤ) ∣ a := by
    rw [hdiv]
    exact dvd_add (dvd_mul_of_dvd_left hp_n' _) hp_mod
  exact ha p hp_mem hp_a

/-- For all `n ≥ 2`, `unitaryAdditionCayleyGraph n` is connected. -/
theorem connected_unitaryAdditionCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (unitaryAdditionCayleyGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_of_two_le hn
  by_cases heven : Even n
  · refine SimpleGraph.Connected.mk fun u v ↦ ?_
    let e := uacgIsoUnitaryCayleyOfEven hn heven
    obtain ⟨w⟩ := (connected_unitaryCayleyGraph hn) (e u) (e v)
    exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
  · have hprime3 : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p := fun p hp ↦ by
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h2 ↦ heven (even_iff_two_dvd.mpr (h2 ▸ hp_dvd))
      have hp2 := hp_prime.two_le
      exact ⟨hp_prime, by omega⟩
    have hadj0 : ∀ u : ZMod n, IsUnit u → (unitaryAdditionCayleyGraph n).Adj 0 u := by
      intro u hu
      rw [unitaryAdditionCayleyGraph_adj, zero_add]
      exact ⟨fun h0 ↦ not_isUnit_zero (h0 ▸ hu), hu⟩
    have hreach0 : ∀ v : ZMod n, (unitaryAdditionCayleyGraph n).Reachable 0 v := by
      intro v
      by_cases hv : IsUnit v
      · exact (hadj0 v hv).reachable
      · obtain ⟨u, hu⟩ := exists_int_avoid_zero_and_neg_add_of_primes n.primeFactors hprime3 v.val
        have hu_unit : IsUnit (u : ZMod n) :=
          isUnit_intCast_zmod_of_forall_primeFactors_not_dvd u fun p hp ↦ (hu p hp).1
        have hvu_unit : IsUnit (v + (u : ZMod n)) := by
          have hcast : v + (u : ZMod n) = (((v.val : ℤ) + u : ℤ) : ZMod n) := by
            push_cast; simp
          rw [hcast]
          exact isUnit_intCast_zmod_of_forall_primeFactors_not_dvd ((v.val : ℤ) + u)
            fun p hp ↦ (hu p hp).2
        have hne : (u : ZMod n) ≠ v := fun huv ↦ hv (huv ▸ hu_unit)
        have h0u : (unitaryAdditionCayleyGraph n).Adj 0 (u : ZMod n) := hadj0 (u : ZMod n) hu_unit
        have huv : (unitaryAdditionCayleyGraph n).Adj (u : ZMod n) v := by
          rw [unitaryAdditionCayleyGraph_adj, add_comm]
          exact ⟨hne, hvu_unit⟩
        exact h0u.reachable.trans huv.reachable
    exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

private lemma not_connected_uacg_compl_aux {p m : ℕ} (hp : p.Prime) (hp2 : 2 ≤ p)
    (hm : 1 ≤ m) : ¬ (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Connected := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_of_two_le hp2
  let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hnot_unit : ∀ z : ZMod (p ^ m), ¬ IsUnit z ↔ π z = 0 := fun z ↦ by
    refine ⟨fun hnu ↦ ?_, fun h0 hu ↦ not_isUnit_zero (h0 ▸ hu.map π)⟩
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime] at hnu
    have hpdvd : p ∣ z.val := by
      by_contra hndvd
      exact hnu ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right m)
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    simpa [π] using (ZMod.natCast_eq_zero_iff z.val p).mpr hpdvd
  have hstep : ∀ {x y : ZMod (p ^ m)},
      (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Adj x y → π x = 0 → π y = 0 := by
    intro x y hadj hx0
    rw [SimpleGraph.compl_adj, unitaryAdditionCayleyGraph_adj, not_and_or] at hadj
    rcases hadj.2 with hxy | hnu
    · exact absurd hadj.1 hxy
    · have h0 : π (x + y) = 0 := (hnot_unit (x + y)).mp hnu
      rw [map_add, hx0, zero_add] at h0
      exact h0
  have hwalk : ∀ {x y : ZMod (p ^ m)},
      (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Walk x y → π x = 0 → π y = 0 := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hx ↦ ih (hstep hadj hx)
  intro hconn
  obtain ⟨w⟩ := hconn (0 : ZMod (p ^ m)) 1
  have h10 : π 1 = 0 := hwalk w (map_zero π)
  rw [map_one] at h10
  exact one_ne_zero h10

/-- For every prime `p` and `m ≥ 1`, the complement `(unitaryAdditionCayleyGraph (p ^ m))ᶜ` is
disconnected (the non-units `{x | p ∣ x.val}` have no edges to units). -/
theorem not_connected_uacg_compl_of_primePow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ¬ (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Connected :=
  not_connected_uacg_compl_aux hp hp.two_le hm

/-- For every prime `p ≥ 3` and `m ≥ 1`, `(unitaryAdditionCayleyGraph (p ^ m))ᶜ` is not
connected. -/
theorem not_connected_uacg_compl_primePow {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ¬ (unitaryAdditionCayleyGraph (p ^ m))ᶜ.Connected :=
  not_connected_uacg_compl_aux hp (by omega) hm

end Connectedness

/-! ### 5. Complement Degrees, Edge Counts, Zagreb Indices, Frobenius Norms, and L720 Erratum -/

section ZagrebAndFrobenius

/-- Degree of every vertex `v : ZMod n` in `(unitaryAdditionCayleyGraph n)ᶜ` for `n ≥ 2`. -/
theorem degree_uacg_compl {n : ℕ} [NeZero n] (hn : 2 ≤ n) (v : ZMod n) :
    (unitaryAdditionCayleyGraph n)ᶜ.degree v =
      if Even n ∨ ¬ IsUnit v then n - 1 - n.totient else n - n.totient := by
  rw [SimpleGraph.degree_compl, ZMod.card, degree_unitaryAdditionCayleyGraph hn v]
  have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have hlt : n.totient < n := totient_lt_of_two_le hn
  split_ifs <;> omega

/-- Twice the edge count of `(unitaryAdditionCayleyGraph n)ᶜ` for odd `n ≥ 3`. -/
theorem two_mul_card_edgeFinset_uacg_compl {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    2 * (unitaryAdditionCayleyGraph n)ᶜ.edgeFinset.card = (n - 1) * (n - n.totient) := by
  have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hle : n.totient ≤ n := Nat.totient_le n
  have hsum : ∑ v : ZMod n,
      ((unitaryAdditionCayleyGraph n).degree v + (unitaryAdditionCayleyGraph n)ᶜ.degree v) =
      n * (n - 1) := by
    have hdeg : ∀ v : ZMod n,
        (unitaryAdditionCayleyGraph n).degree v + (unitaryAdditionCayleyGraph n)ᶜ.degree v =
          n - 1 := fun v ↦ by
      rw [SimpleGraph.degree_compl, ZMod.card]
      have hle' : (unitaryAdditionCayleyGraph n).degree v ≤ n - 1 := by
        simpa [ZMod.card] using Nat.le_pred_of_lt
          ((unitaryAdditionCayleyGraph n).degree_lt_card_verts v)
      omega
    rw [Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
  rw [Finset.sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.sum_degrees_eq_twice_card_edges, two_mul_card_edgeFinset_uacg (by omega)] at hsum
  simp only [heven, ↓reduceIte] at hsum
  have hfac : (n - 1) * n.totient + (n - 1) * (n - n.totient) = n * (n - 1) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hle, mul_comm]
  omega

/-- First Zagreb index of `unitaryAdditionCayleyGraph n` for odd `n ≥ 3`. -/
theorem firstZagrebIndex_uacg_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (unitaryAdditionCayleyGraph n).firstZagrebIndex =
      (n.totient : ℝ) ^ 2 * ((n : ℝ) - 2) + (n.totient : ℝ) := by
  classical
  have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hpos : 1 ≤ n.totient := Nat.totient_pos.mpr (by omega)
  have hle : n.totient ≤ n := Nat.totient_le n
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  have hcongr : ∑ v : ZMod n, ((unitaryAdditionCayleyGraph n).degree v : ℝ) ^ 2 =
      ∑ v : ZMod n, if IsUnit v then ((n.totient : ℝ) - 1) ^ 2 else (n.totient : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_unitaryAdditionCayleyGraph (by omega) v]
    by_cases hv : IsUnit v
    · simp [heven, hv, Nat.cast_sub hpos]
    · simp [heven, hv]
  rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    card_filter_isUnit_zmod n (by omega), card_filter_not_isUnit_zmod, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hle]
  ring

/-- First Zagreb index of `(unitaryAdditionCayleyGraph n)ᶜ` for odd `n ≥ 3`. -/
theorem firstZagrebIndex_uacg_compl_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (unitaryAdditionCayleyGraph n)ᶜ.firstZagrebIndex =
      ((n : ℝ) - (n.totient : ℝ)) * ((n : ℝ) - 1 - (n.totient : ℝ)) ^ 2 +
        (n.totient : ℝ) * ((n : ℝ) - (n.totient : ℝ)) ^ 2 := by
  classical
  have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have hle : n.totient ≤ n := Nat.totient_le n
  have hlt : n.totient < n := totient_lt_of_two_le (by omega)
  have hle1 : n.totient ≤ n - 1 := by omega
  rw [SimpleGraph.firstZagrebIndex_eq_sum_degree_sq]
  have hcongr : ∑ v : ZMod n, ((unitaryAdditionCayleyGraph n)ᶜ.degree v : ℝ) ^ 2 =
      ∑ v : ZMod n, if IsUnit v then ((n : ℝ) - (n.totient : ℝ)) ^ 2
        else ((n : ℝ) - 1 - (n.totient : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [degree_uacg_compl (by omega) v]
    by_cases hv : IsUnit v
    · simp [heven, hv, Nat.cast_sub hle]
    · simp only [heven, hv, not_false_eq_true, or_true, ↓reduceIte]
      rw [Nat.cast_sub hle1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    card_filter_isUnit_zmod n (by omega), card_filter_not_isUnit_zmod, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub hle]
  ring

/-- Simplified polynomial form of `firstZagrebIndex_uacg_compl_of_odd`. -/
theorem firstZagrebIndex_uacg_compl_of_odd_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    (unitaryAdditionCayleyGraph n)ᶜ.firstZagrebIndex =
      ((n : ℝ) - (n.totient : ℝ)) ^ 2 * ((n : ℝ) - 2) + ((n : ℝ) - (n.totient : ℝ)) := by
  rw [firstZagrebIndex_uacg_compl_of_odd hn hodd]
  ring

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- For any finite simple graph `G`, the squared Frobenius norm of `G.adjMatrix ℝ` equals
`2 * #G.edgeFinset`. -/
theorem frobenius_norm_sq_adjMatrix_eq_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ‖G.adjMatrix ℝ‖ ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  have hsum : ∑ i : V, ∑ j : V, ‖(G.adjMatrix ℝ) i j‖ ^ (2 : ℝ) =
      2 * (G.edgeFinset.card : ℝ) := by
    have hentry : ∀ i j : V, ‖(G.adjMatrix ℝ) i j‖ ^ (2 : ℝ) = if G.Adj i j then 1 else 0 := by
      intro i j
      by_cases hij : G.Adj i j
      · simp [SimpleGraph.adjMatrix_apply, hij]
      · simp [SimpleGraph.adjMatrix_apply, hij]
    simp_rw [hentry]
    have hdeg : ∀ i : V, (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
      intro i
      have hfil : G.neighborFinset i = Finset.univ.filter fun j : V ↦ G.Adj i j := by
        ext j; simp
      rw [← G.card_neighborFinset_eq_degree, hfil, Finset.card_filter, Nat.cast_sum]
      simp
    simp_rw [hdeg]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  have hnn : 0 ≤ ∑ i : V, ∑ j : V, ‖(G.adjMatrix ℝ) i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, hsum]

/-- Squared Frobenius norm of the adjacency matrix of `unitaryAdditionCayleyGraph n` for odd
`n ≥ 3`. -/
theorem frobenius_norm_sq_adjMatrix_uacg_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    ‖(unitaryAdditionCayleyGraph n).adjMatrix ℝ‖ ^ 2 = ((n : ℝ) - 1) * (n.totient : ℝ) := by
  rw [frobenius_norm_sq_adjMatrix_eq_two_mul_card_edgeFinset]
  have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
  have h := two_mul_card_edgeFinset_uacg (by omega : 2 ≤ n)
  simp only [heven, ↓reduceIte] at h
  have hR : 2 * ((unitaryAdditionCayleyGraph n).edgeFinset.card : ℝ) =
      ((n - 1 : ℕ) : ℝ) * (n.totient : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hR

/-- Squared Frobenius norm of the adjacency matrix of `(unitaryAdditionCayleyGraph n)ᶜ` for odd
`n ≥ 3`. -/
theorem frobenius_norm_sq_adjMatrix_uacg_compl_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) :
    ‖(unitaryAdditionCayleyGraph n)ᶜ.adjMatrix ℝ‖ ^ 2 =
      ((n : ℝ) - 1) * ((n : ℝ) - (n.totient : ℝ)) := by
  rw [frobenius_norm_sq_adjMatrix_eq_two_mul_card_edgeFinset]
  have h := two_mul_card_edgeFinset_uacg_compl hn hodd
  have hR : 2 * ((unitaryAdditionCayleyGraph n)ᶜ.edgeFinset.card : ℝ) =
      ((n - 1 : ℕ) : ℝ) * ((n - n.totient : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_sub (Nat.totient_le n)] at hR

end FrobeniusNorm

/-- For every odd `n ≥ 3`, the true first Zagreb index of `(unitaryAdditionCayleyGraph n)ᶜ` is
strictly smaller than `(n - φ(n))^2 * n + φ(n) * (2*(n - φ(n)) + 1)`. -/
theorem firstZagrebIndex_uacg_compl_lt_paper_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) :
    (unitaryAdditionCayleyGraph n)ᶜ.firstZagrebIndex <
      ((n : ℝ) - (n.totient : ℝ)) ^ 2 * (n : ℝ) +
        (n.totient : ℝ) * (2 * ((n : ℝ) - (n.totient : ℝ)) + 1) := by
  rw [firstZagrebIndex_uacg_compl_of_odd_eq hn hodd]
  have hlt : (n.totient : ℝ) < (n : ℝ) := by exact_mod_cast totient_lt_of_two_le (by omega)
  have hd : 1 ≤ (n : ℝ) - (n.totient : ℝ) := by
    have : n.totient + 1 ≤ n := totient_lt_of_two_le (by omega)
    have h' : (n.totient : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hphi : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  nlinarith

/-- Concrete counterexample at `n = 3`: `(unitaryAdditionCayleyGraph 3)ᶜ.firstZagrebIndex = 2`
whereas `(n - φ(n))^2 * n + φ(n) * (2*(n - φ(n)) + 1)` evaluates to `9 ≠ 2`. -/
theorem uacg_compl_three_firstZagrebIndex_ne_paper :
    (unitaryAdditionCayleyGraph 3)ᶜ.firstZagrebIndex = 2 ∧
      ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) ^ 2 * (3 : ℝ) +
        ((3 : ℕ).totient : ℝ) * (2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) + 1) = 9 ∧
      (unitaryAdditionCayleyGraph 3)ᶜ.firstZagrebIndex ≠
        ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) ^ 2 * (3 : ℝ) +
          ((3 : ℕ).totient : ℝ) * (2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) + 1) := by
  have htot : (3 : ℕ).totient = 2 := by decide
  have hzag : (unitaryAdditionCayleyGraph 3)ᶜ.firstZagrebIndex = 2 := by
    rw [firstZagrebIndex_uacg_compl_of_odd (n := 3) (by omega) (by decide), htot]
    norm_num
  have hpap : ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) ^ 2 * (3 : ℝ) +
      ((3 : ℕ).totient : ℝ) * (2 * ((3 : ℝ) - ((3 : ℕ).totient : ℝ)) + 1) = 9 := by
    rw [htot]; norm_num
  refine ⟨hzag, hpap, ?_⟩
  rw [hzag, hpap]
  norm_num

end ZagrebAndFrobenius

end Papers.arxiv_2304_02905
