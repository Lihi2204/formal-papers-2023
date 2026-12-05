module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06054.GeneralBound
public import Papers.arxiv_2307_06054.LatticeCovers
public import Papers.arxiv_2307_06054.TorusConvexity

/-!
# Exact Asymptotic Transit Region of the Two-Dimensional Discrete Torus

Complete characterization of the $2$-step asymptotic transit region $\mathcal{P}(\mathcal{T}^2)$ of
the $2$-dimensional discrete torus sequence $\mathcal{T}^2 = (T^2_k)_{k \ge 1}$ via the Type 1 /
Type 2 / Type 3 decomposition of degree-$1$ vertices in $B_1$, the auxiliary bipartite graph $H$
between Type 1--2 vertices and $R_1 \cup R_2 \cup R_3$, degree-bound double counting, and linear
combination bounds on $P_2(R)$ and $P_2(B)$, proved under standard Lean axioms.

## Main declarations

* **Torus coordinate shifts and Moore neighbourhoods**: `finShift`, `torusShift`,
  `IsMooreNeighbor`, `perpNeighbors`.
* **Classification of $B_1$ into three types**: `typeThreeSet`, `typeOneSet`, `typeTwoSet`,
  `disjoint_typeOneSet_typeThreeSet`, `card_degreeClass_one_eq_add_types`,
  `mem_typeOneSet_of_adj_degreeClass_one`, `card_typeThreeSet_le`.
* **Auxiliary bipartite graph $H$ and double counting**: `auxLeft`, `auxRight`, `auxEdges`,
  `two_le_auxDegree_left`, `auxDegree_right_le_three`, `two_mul_types_le_card_auxEdges`,
  `card_auxEdges_le_three_mul_auxRight`, `two_mul_types_le_three_mul_degreeClass`.
* **Half-plane inequality and exact region $\mathcal{P}(\mathcal{T}^2)$**:
  `stayProb_two_internalDegreeSum_bound`, `internalDegreeSum_le_stayProb_two_bound`,
  `stayProb_two_le_two_mul_of_torusGraph_two`, `stayProb_two_ge_of_eq_quarter_add`,
  `stayProbPair_torusGraph_two_mem`, `stayProbPair_torusSeq_two_mem`,
  `fst_le_two_mul_snd_of_mem_asymptoticTransitSet`,
  `one_eighth_le_of_quarter_mem_asymptoticTransitSet`,
  `quarter_sixteenth_notMem_asymptoticTransitSet_torusSeq_two`,
  `asymptoticTransitSet_torusSeq_two`, `asymptoticTransitSet_torusSeq_two_eq_convexHull`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Abstract (line 46) & Section 1 (line 94): `asymptoticTransitSet_torusSeq_two_eq_convexHull`.
* Section 5, `\label{2d-torus}` (lines 387--502): `typeOneSet`, `typeTwoSet`, `typeThreeSet`,
  `auxEdges`, `two_le_auxDegree_left`, `auxDegree_right_le_three`,
  `two_mul_types_le_three_mul_degreeClass`, `stayProb_two_internalDegreeSum_bound`,
  `stayProb_two_le_two_mul_of_torusGraph_two`, `stayProb_two_ge_of_eq_quarter_add`,
  `asymptoticTransitSet_torusSeq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph
open scoped Finset BigOperators

/-! ### 1. Cyclic Coordinate Shifts and Moore Neighbourhoods on $T^2_k$ -/

section CoordinateShifts

/-- Cyclic shift of `a : Fin k` by an integer offset `δ : ℤ` modulo `k`. -/
def finShift {k : ℕ} (a : Fin k) (δ : ℤ) : Fin k :=
  ⟨(((a.val : ℤ) + δ) % (k : ℤ)).toNat, by
    have hk : (0 : ℤ) < k := Nat.cast_pos.mpr a.pos
    have := Int.emod_nonneg ((a.val : ℤ) + δ) hk.ne'
    have := Int.emod_lt_of_pos ((a.val : ℤ) + δ) hk; omega⟩

lemma finShift_def {k : ℕ} (a : Fin k) (δ : ℤ) :
    finShift a δ = ⟨(((a.val : ℤ) + δ) % (k : ℤ)).toNat, by
      have hk : (0 : ℤ) < k := Nat.cast_pos.mpr a.pos
      have := Int.emod_nonneg ((a.val : ℤ) + δ) hk.ne'
      have := Int.emod_lt_of_pos ((a.val : ℤ) + δ) hk; omega⟩ := by rfl

private lemma finShift_coe {k : ℕ} (a : Fin k) (δ : ℤ) :
    ((finShift a δ).val : ℤ) = ((a.val : ℤ) + δ) % (k : ℤ) := by
  dsimp [finShift]; have hk : (0 : ℤ) < k := Nat.cast_pos.mpr a.pos
  have := Int.emod_nonneg ((a.val : ℤ) + δ) hk.ne'; omega

@[simp] lemma finShift_zero {k : ℕ} (a : Fin k) : finShift a 0 = a :=
  Fin.ext (Nat.cast_injective (R := ℤ) (by
    rw [finShift_coe, add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr a.isLt)]))

lemma finShift_finShift {k : ℕ} (a : Fin k) (δ₁ δ₂ : ℤ) :
    finShift (finShift a δ₁) δ₂ = finShift a (δ₁ + δ₂) :=
  Fin.ext (Nat.cast_injective (R := ℤ) (by
    rw [finShift_coe, finShift_coe, finShift_coe, Int.add_emod (((a.val : ℤ) + δ₁) % k) δ₂,
      Int.emod_emod, ← Int.add_emod, add_assoc]))

private lemma finShift_eq_iff_of_lt {k : ℕ} (a : Fin k) {δ₁ δ₂ : ℤ}
    (hlo : -(k : ℤ) < δ₁ - δ₂) (hhi : δ₁ - δ₂ < k) :
    finShift a δ₁ = finShift a δ₂ ↔ δ₁ = δ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hc := congrArg (fun x : Fin k ↦ (x.val : ℤ)) h; rw [finShift_coe, finShift_coe] at hc
  have hmod : (δ₁ - δ₂) % (k : ℤ) = 0 := by
    rw [show δ₁ - δ₂ = ((a.val : ℤ) + δ₁) - ((a.val : ℤ) + δ₂) by ring, Int.sub_emod, hc,
      sub_self, Int.zero_emod]
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
  have hq0 : q = 0 := by nlinarith
  simp [hq0] at hq; omega

private lemma cycleGraph_adj_iff_finShift {k : ℕ} (hk : 2 ≤ k) {a b : Fin k} :
    (cycleGraph k).Adj a b ↔ b = finShift a 1 ∨ b = finShift a (-1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hp1 : ∀ x : Fin (n + 2), x + 1 = finShift x 1 := fun x ↦
    Fin.ext (Nat.cast_injective (R := ℤ) (by
      rw [finShift_coe]
      change (((x.val + 1 % (n + 2)) % (n + 2) : ℕ) : ℤ) = ((x.val : ℤ) + 1) % (n + 2 : ℤ)
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 2), Int.natCast_emod]; push_cast; rfl))
  have hm1 : a - 1 = finShift a (-1) :=
    sub_eq_of_eq_add ((hp1 (finShift a (-1))).trans (by simp [finShift_finShift])).symm
  rw [← mem_neighborFinset, cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
    hm1, hp1, or_comm]

/-- Coordinatewise cyclic shift of a vertex `v : Fin 2 → Fin k` on `torusGraph 2 k` by an integer
offset `δ ∈ ℤ × ℤ`. -/
def torusShift {k : ℕ} (v : Fin 2 → Fin k) (δ : ℤ × ℤ) : Fin 2 → Fin k :=
  fun i ↦ finShift (v i) (if i = 0 then δ.1 else δ.2)

lemma torusShift_def {k : ℕ} (v : Fin 2 → Fin k) (δ : ℤ × ℤ) :
    torusShift v δ = fun i ↦ finShift (v i) (if i = 0 then δ.1 else δ.2) := by rfl

lemma torusShift_apply {k : ℕ} (v : Fin 2 → Fin k) (δ : ℤ × ℤ) (i : Fin 2) :
    torusShift v δ i = finShift (v i) (if i = 0 then δ.1 else δ.2) := by rfl

@[simp] lemma torusShift_zero {k : ℕ} (v : Fin 2 → Fin k) : torusShift v 0 = v := by
  ext i; simp [torusShift_apply]

lemma torusShift_torusShift {k : ℕ} (v : Fin 2 → Fin k) (δ₁ δ₂ : ℤ × ℤ) :
    torusShift (torusShift v δ₁) δ₂ = torusShift v (δ₁ + δ₂) := by
  ext i; rw [torusShift_apply, torusShift_apply, torusShift_apply, finShift_finShift]
  split_ifs <;> rfl

lemma torusShift_symm_eq {k : ℕ} {v w : Fin 2 → Fin k} {δ : ℤ × ℤ} :
    w = torusShift v δ ↔ v = torusShift w (-δ) :=
  ⟨fun h ↦ by rw [h, torusShift_torusShift, add_neg_cancel, torusShift_zero],
    fun h ↦ by rw [h, torusShift_torusShift, neg_add_cancel, torusShift_zero]⟩

private def cardinalOffsets : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}
private def diagonalOffsets : Finset (ℤ × ℤ) := {(1, 1), (1, -1), (-1, 1), (-1, -1)}
private def mooreOffsets : Finset (ℤ × ℤ) := cardinalOffsets ∪ diagonalOffsets

/-- Predicate expressing that `r` is one of the eight Moore neighbours `(i, j ± 1)`, `(i ± 1, j)`,
`(i ± 1, j ± 1)` of `v = (i, j)` on `Fin 2 → Fin k`. -/
def IsMooreNeighbor {k : ℕ} (v r : Fin 2 → Fin k) : Prop :=
  ∃ δ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ)),
    r = torusShift v δ

lemma isMooreNeighbor_def {k : ℕ} (v r : Fin 2 → Fin k) :
    IsMooreNeighbor v r = (∃ δ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1),
      (-1, -1)} : Finset (ℤ × ℤ)), r = torusShift v δ) := by rfl

lemma isMooreNeighbor_iff {k : ℕ} {v r : Fin 2 → Fin k} :
    IsMooreNeighbor v r ↔ ∃ δ ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1),
      (-1, -1)} : Finset (ℤ × ℤ)), r = torusShift v δ := by rfl

/-- Decidability of `IsMooreNeighbor`. -/
instance instDecidableIsMooreNeighbor {k : ℕ} (v r : Fin 2 → Fin k) :
    Decidable (IsMooreNeighbor v r) := decidable_of_iff' _ isMooreNeighbor_iff

private lemma isMooreNeighbor_iff_mooreOffsets {k : ℕ} {v r : Fin 2 → Fin k} :
    IsMooreNeighbor v r ↔ ∃ δ ∈ mooreOffsets, r = torusShift v δ := by
  have heq : ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} :
      Finset (ℤ × ℤ)) = mooreOffsets := by decide
  rw [isMooreNeighbor_iff, heq]

private lemma mooreOffsets_coord_bounds :
    ∀ δ ∈ mooreOffsets, (-1 ≤ δ.1 ∧ δ.1 ≤ 1) ∧ (-1 ≤ δ.2 ∧ δ.2 ≤ 1) := by decide

private lemma torusShift_injOn_mooreOffsets {k : ℕ} (hk : 3 ≤ k) (v : Fin 2 → Fin k) :
    (mooreOffsets : Set (ℤ × ℤ)).InjOn (torusShift v) := fun δ₁ h₁ δ₂ h₂ h ↦ by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := mooreOffsets_coord_bounds δ₁ h₁
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := mooreOffsets_coord_bounds δ₂ h₂
  refine Prod.ext ((finShift_eq_iff_of_lt (v 0) (by omega) (by omega)).mp ?_)
    ((finShift_eq_iff_of_lt (v 1) (by omega) (by omega)).mp ?_)
  · simpa [torusShift_def] using congrFun h 0
  · simpa [torusShift_def] using congrFun h 1

private lemma torusShift_ne_of_ne {k : ℕ} (hk : 3 ≤ k) (v : Fin 2 → Fin k) {δ₁ δ₂ : ℤ × ℤ}
    (h₁ : δ₁ ∈ mooreOffsets) (h₂ : δ₂ ∈ mooreOffsets) (hne : δ₁ ≠ δ₂) :
    torusShift v δ₁ ≠ torusShift v δ₂ :=
  fun h ↦ hne (torusShift_injOn_mooreOffsets hk v h₁ h₂ h)

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma torusGraph_two_adj_iff {k : ℕ} (hk : 2 ≤ k) {v w : Fin 2 → Fin k} :
    (torusGraph 2 k).Adj v w ↔ ∃ δ ∈ cardinalOffsets, w = torusShift v δ := by
  rw [torusGraph_adj]; refine ⟨fun ⟨i, hadj, heq⟩ ↦ ?_, fun ⟨δ, hδ, h⟩ ↦ ?_⟩
  · rw [cycleGraph_adj_iff_finShift hk] at hadj
    rcases fin2_cases i with rfl | rfl
    · have h1 : w 1 = v 1 := (heq 1 (by decide)).symm
      rcases hadj with h0 | h0 <;> [refine ⟨(1, 0), by decide, funext fun j ↦ ?_⟩;
        refine ⟨(-1, 0), by decide, funext fun j ↦ ?_⟩] <;>
        (rcases fin2_cases j with rfl | rfl; exacts [by simp [torusShift_def, h0],
          by simp [torusShift_def, h1]])
    · have h0 : w 0 = v 0 := (heq 0 (by decide)).symm
      rcases hadj with h1 | h1 <;> [refine ⟨(0, 1), by decide, funext fun j ↦ ?_⟩;
        refine ⟨(0, -1), by decide, funext fun j ↦ ?_⟩] <;>
        (rcases fin2_cases j with rfl | rfl; exacts [by simp [torusShift_def, h0],
          by simp [torusShift_def, h1]])
  · subst h
    rcases (show δ = (1, 0) ∨ δ = (-1, 0) ∨ δ = (0, 1) ∨ δ = (0, -1) by
        simpa [cardinalOffsets] using hδ) with rfl | rfl | rfl | rfl
    · exact ⟨0, (cycleGraph_adj_iff_finShift hk).mpr (Or.inl rfl), fun j hj ↦ by
        rcases fin2_cases j with rfl | rfl; exacts [(hj rfl).elim, by simp [torusShift_def]]⟩
    · exact ⟨0, (cycleGraph_adj_iff_finShift hk).mpr (Or.inr rfl), fun j hj ↦ by
        rcases fin2_cases j with rfl | rfl; exacts [(hj rfl).elim, by simp [torusShift_def]]⟩
    · exact ⟨1, (cycleGraph_adj_iff_finShift hk).mpr (Or.inl rfl), fun j hj ↦ by
        rcases fin2_cases j with rfl | rfl; exacts [by simp [torusShift_def], (hj rfl).elim]⟩
    · exact ⟨1, (cycleGraph_adj_iff_finShift hk).mpr (Or.inr rfl), fun j hj ↦ by
        rcases fin2_cases j with rfl | rfl; exacts [by simp [torusShift_def], (hj rfl).elim]⟩

private lemma adj_torusShift {k : ℕ} (hk : 2 ≤ k) (v : Fin 2 → Fin k) {δ : ℤ × ℤ}
    (hδ : δ ∈ cardinalOffsets) : (torusGraph 2 k).Adj v (torusShift v δ) :=
  (torusGraph_two_adj_iff hk).mpr ⟨δ, hδ, rfl⟩

private lemma torusGraph_two_neighborFinset {k : ℕ} (hk : 2 ≤ k) (v : Fin 2 → Fin k) :
    (torusGraph 2 k).neighborFinset v = cardinalOffsets.image (torusShift v) := by
  ext w; simp only [mem_neighborFinset, Finset.mem_image, torusGraph_two_adj_iff hk, eq_comm]

private lemma IsMooreNeighbor.of_adj {k : ℕ} (hk : 2 ≤ k) {v r : Fin 2 → Fin k}
    (hadj : (torusGraph 2 k).Adj v r) : IsMooreNeighbor v r := by
  obtain ⟨δ, hδ, hr⟩ := (torusGraph_two_adj_iff hk).mp hadj
  exact isMooreNeighbor_iff_mooreOffsets.mpr ⟨δ, Finset.mem_union_left _ hδ, hr⟩

private lemma IsMooreNeighbor.symm {k : ℕ} {v r : Fin 2 → Fin k} (h : IsMooreNeighbor v r) :
    IsMooreNeighbor r v := by
  obtain ⟨δ, hδ, hr⟩ := isMooreNeighbor_iff_mooreOffsets.mp h
  have hneg : ∀ d ∈ mooreOffsets, -d ∈ mooreOffsets := by decide
  exact isMooreNeighbor_iff_mooreOffsets.mpr ⟨-δ, hneg δ hδ, torusShift_symm_eq.mp hr⟩

private lemma not_adj_torusShift_of_mem_diagonalOffsets {k : ℕ} (hk : 3 ≤ k)
    (r : Fin 2 → Fin k) {δ : ℤ × ℤ} (hδ : δ ∈ diagonalOffsets) :
    ¬(torusGraph 2 k).Adj (torusShift r δ) r := by
  rw [(torusGraph 2 k).adj_comm, torusGraph_two_adj_iff (by omega)]
  rintro ⟨δ', hδ', heq⟩
  have h_eq := torusShift_injOn_mooreOffsets hk r (Finset.mem_union_left _ hδ')
    (Finset.mem_union_right _ hδ) heq.symm
  exact Finset.disjoint_left.mp (by decide : Disjoint cardinalOffsets diagonalOffsets)
    hδ' (h_eq ▸ hδ)

end CoordinateShifts

/-! ### 2. Type 1, Type 2, and Type 3 Classification of $B_1$ -/

section TypeClassification

/-- For adjacent vertices `v` and `w` on `torusGraph 2 k`, the set of neighbours of `w` obtained
by stepping `±1` perpendicularly to the edge `vw`. -/
def perpNeighbors {k : ℕ} (v w : Fin 2 → Fin k) : Finset (Fin 2 → Fin k) :=
  (({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ))).biUnion fun δ ↦
    if w = torusShift v δ then {torusShift w δ.swap, torusShift w (-δ.swap)} else ∅

lemma perpNeighbors_def {k : ℕ} (v w : Fin 2 → Fin k) :
    perpNeighbors v w = (({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ))).biUnion fun δ ↦
      if w = torusShift v δ then {torusShift w δ.swap, torusShift w (-δ.swap)} else ∅ := by rfl

private lemma perpNeighbors_torusShift {k : ℕ} (hk : 3 ≤ k) (v : Fin 2 → Fin k) {δ : ℤ × ℤ}
    (hδ : δ ∈ cardinalOffsets) :
    perpNeighbors v (torusShift v δ) =
      {torusShift (torusShift v δ) δ.swap, torusShift (torusShift v δ) (-δ.swap)} := by
  ext u; simp only [perpNeighbors_def, show ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) =
    cardinalOffsets from rfl, Finset.mem_biUnion]
  refine ⟨fun ⟨δ', hδ', hu⟩ ↦ ?_, fun hu ↦ ⟨δ, hδ, by simp [hu]⟩⟩
  by_cases heq : torusShift v δ = torusShift v δ'
  · have hEq := torusShift_injOn_mooreOffsets hk v (Finset.mem_union_left _ hδ)
      (Finset.mem_union_left _ hδ') heq
    subst hEq; simpa using hu
  · simp [heq] at hu

/-- The Type 3 subset of $B_1$: vertices $v \in B_1$ whose unique $B$-neighbour $w$ lies in
$B_3 \cup B_4$. -/
def typeThreeSet {k : ℕ} (B : Finset (Fin 2 → Fin k)) : Finset (Fin 2 → Fin k) :=
  (degreeClass (torusGraph 2 k) B 1).filter fun v ↦
    ∃ w ∈ degreeClass (torusGraph 2 k) B 3 ∪ degreeClass (torusGraph 2 k) B 4,
      (torusGraph 2 k).Adj v w

lemma typeThreeSet_def {k : ℕ} (B : Finset (Fin 2 → Fin k)) :
    typeThreeSet B = (degreeClass (torusGraph 2 k) B 1).filter fun v ↦
      ∃ w ∈ degreeClass (torusGraph 2 k) B 3 ∪ degreeClass (torusGraph 2 k) B 4,
        (torusGraph 2 k).Adj v w := by rfl

lemma mem_typeThreeSet {k : ℕ} {B : Finset (Fin 2 → Fin k)} {v : Fin 2 → Fin k} :
    v ∈ typeThreeSet B ↔ v ∈ degreeClass (torusGraph 2 k) B 1 ∧
      ∃ w ∈ degreeClass (torusGraph 2 k) B 3 ∪ degreeClass (torusGraph 2 k) B 4,
        (torusGraph 2 k).Adj v w := Finset.mem_filter

/-- The Type 1 subset of $B_1$: vertices $v \in B_1$ whose unique $B$-neighbour $w$ has both
perpendicular neighbours in $R$. -/
def typeOneSet {k : ℕ} (R B : Finset (Fin 2 → Fin k)) : Finset (Fin 2 → Fin k) :=
  (degreeClass (torusGraph 2 k) B 1).filter fun v ↦
    ∃ w ∈ B, (torusGraph 2 k).Adj v w ∧ perpNeighbors v w ⊆ R

lemma typeOneSet_def {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    typeOneSet R B = (degreeClass (torusGraph 2 k) B 1).filter fun v ↦
      ∃ w ∈ B, (torusGraph 2 k).Adj v w ∧ perpNeighbors v w ⊆ R := by rfl

lemma mem_typeOneSet {k : ℕ} {R B : Finset (Fin 2 → Fin k)} {v : Fin 2 → Fin k} :
    v ∈ typeOneSet R B ↔ v ∈ degreeClass (torusGraph 2 k) B 1 ∧
      ∃ w ∈ B, (torusGraph 2 k).Adj v w ∧ perpNeighbors v w ⊆ R := Finset.mem_filter

/-- The Type 2 subset of $B_1$: vertices in $B_1$ of neither Type 1 nor Type 3. -/
def typeTwoSet {k : ℕ} (R B : Finset (Fin 2 → Fin k)) : Finset (Fin 2 → Fin k) :=
  degreeClass (torusGraph 2 k) B 1 \ (typeOneSet R B ∪ typeThreeSet B)

lemma typeTwoSet_def {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    typeTwoSet R B = degreeClass (torusGraph 2 k) B 1 \ (typeOneSet R B ∪ typeThreeSet B) := by rfl

lemma mem_typeTwoSet {k : ℕ} {R B : Finset (Fin 2 → Fin k)} {v : Fin 2 → Fin k} :
    v ∈ typeTwoSet R B ↔
      v ∈ degreeClass (torusGraph 2 k) B 1 ∧ v ∉ typeOneSet R B ∧ v ∉ typeThreeSet B := by
  rw [typeTwoSet_def, Finset.mem_sdiff, Finset.mem_union, not_or]

private lemma cardinal_props :
    ∀ δ ∈ cardinalOffsets, ({-δ, δ, δ.swap, -δ.swap} : Finset (ℤ × ℤ)) = cardinalOffsets ∧
      -δ ∈ cardinalOffsets ∧ δ.swap ∈ cardinalOffsets ∧ -δ.swap ∈ cardinalOffsets ∧
      δ.swap ≠ -δ.swap ∧ δ.swap ≠ δ ∧ -δ.swap ≠ δ ∧ δ.swap ≠ -δ ∧ -δ.swap ≠ -δ ∧
      δ + δ.swap ∈ diagonalOffsets ∧ δ + (-δ.swap) ∈ diagonalOffsets := by decide

/-- For `3 ≤ k` and disjoint colour classes `R` and `B`, `typeOneSet R B` and `typeThreeSet B` are
disjoint. -/
theorem disjoint_typeOneSet_typeThreeSet {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hdisj : Disjoint R B) :
    Disjoint (typeOneSet R B) (typeThreeSet B) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₃ ↦ ?_
  obtain ⟨hvB₁, w₁, hw₁B, hadj₁, hperp⟩ := mem_typeOneSet.mp hv₁
  obtain ⟨_, w₃, hw₃, hadj₃⟩ := mem_typeThreeSet.mp hv₃
  obtain ⟨_, _, huniq⟩ := inducedDegree_eq_one_iff.mp (mem_degreeClass.mp hvB₁).2
  have hw_eq : w₃ = w₁ := (huniq w₃ ⟨(Finset.mem_union.mp hw₃).elim
    (fun h ↦ (mem_degreeClass.mp h).1) (fun h ↦ (mem_degreeClass.mp h).1), hadj₃⟩).trans
    (huniq w₁ ⟨hw₁B, hadj₁⟩).symm
  subst hw_eq; obtain ⟨δ, hδ, rfl⟩ := (torusGraph_two_adj_iff (by omega)).mp hadj₁
  rw [perpNeighbors_torusShift hk v hδ] at hperp
  set w := torusShift v δ
  obtain ⟨hcard_eq, _⟩ := cardinal_props δ hδ
  have hw_nb : (torusGraph 2 k).neighborFinset w ∩ B ⊆ {torusShift w (-δ), torusShift w δ} := by
    intro u hu; obtain ⟨huN, huB⟩ := Finset.mem_inter.mp hu
    rw [torusGraph_two_neighborFinset (by omega) w, ← hcard_eq] at huN
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp huN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hε ⊢
    rcases hε with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (Finset.disjoint_left.mp hdisj (hperp (Finset.mem_insert_self _ _)) huB).elim
    · exact (Finset.disjoint_left.mp hdisj
        (hperp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) huB).elim
  have hle2 : inducedDegree (torusGraph 2 k) B w ≤ 2 := by
    rw [inducedDegree_def]
    exact (Finset.card_le_card hw_nb).trans ((Finset.card_insert_le _ _).trans (by simp))
  rcases Finset.mem_union.mp hw₃ with h3 | h4 <;> [have := (mem_degreeClass.mp h3).2;
    have := (mem_degreeClass.mp h4).2] <;> omega

/-- For `3 ≤ k` and disjoint `R, B`, `#B₁ = #typeOneSet + #typeTwoSet + #typeThreeSet`. -/
theorem card_degreeClass_one_eq_add_types {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hdisj : Disjoint R B) :
    #(degreeClass (torusGraph 2 k) B 1) =
      #(typeOneSet R B) + #(typeTwoSet R B) + #(typeThreeSet B) := by
  have hsub : typeOneSet R B ∪ typeThreeSet B ⊆ degreeClass (torusGraph 2 k) B 1 :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hun : (typeOneSet R B ∪ typeThreeSet B) ∪ typeTwoSet R B =
      degreeClass (torusGraph 2 k) B 1 := by
    rw [typeTwoSet_def, Finset.union_sdiff_of_subset hsub]
  have hd2 : Disjoint (typeOneSet R B ∪ typeThreeSet B) (typeTwoSet R B) := by
    rw [typeTwoSet_def]; exact disjoint_sdiff_self_right
  rw [← hun, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint (disjoint_typeOneSet_typeThreeSet hk hdisj)]; ring

private lemma mem_left_of_adj_degreeClass_one_ne {k : ℕ}
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B)
    {v w u : Fin 2 → Fin k} (hv : v ∈ degreeClass (torusGraph 2 k) B 1)
    (hwB : w ∈ B) (hadj_vw : (torusGraph 2 k).Adj v w)
    (hadj_vu : (torusGraph 2 k).Adj v u) (hne : u ≠ w) : u ∈ R := by
  obtain ⟨_, _, huniq⟩ := inducedDegree_eq_one_iff.mp (mem_degreeClass.mp hv).2
  exact hbal.mem_left_iff.mpr fun huB ↦ hne ((huniq u ⟨huB, hadj_vu⟩).trans
    (huniq w ⟨hwB, hadj_vw⟩).symm)

/-- If `v ∈ B₁` is adjacent to `w ∈ B₁` on `torusGraph 2 k` (`3 ≤ k`) for a balanced colouring
`(R, B)`, then `v` has Type 1. -/
theorem mem_typeOneSet_of_adj_degreeClass_one {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B)
    {v w : Fin 2 → Fin k} (hv : v ∈ degreeClass (torusGraph 2 k) B 1)
    (hw : w ∈ degreeClass (torusGraph 2 k) B 1) (hadj : (torusGraph 2 k).Adj v w) :
    v ∈ typeOneSet R B := by
  obtain ⟨δ, hδ, rfl⟩ := (torusGraph_two_adj_iff (by omega)).mp hadj
  obtain ⟨_, hneg, hsw, hnsw, _, _, _, hne₁, hne₂, _, _⟩ := cardinal_props δ hδ
  refine mem_typeOneSet.mpr ⟨hv, torusShift v δ, (mem_degreeClass.mp hw).1, hadj, ?_⟩
  rw [perpNeighbors_torusShift hk v hδ]
  set w := torusShift v δ with hw_def
  have hv_eq : v = torusShift w (-δ) := torusShift_symm_eq.mp hw_def
  intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
  · exact mem_left_of_adj_degreeClass_one_ne hbal hw (mem_degreeClass.mp hv).1 hadj.symm
      (adj_torusShift (by omega) w hsw) (hv_eq ▸ torusShift_ne_of_ne hk w
        (Finset.mem_union_left _ hsw) (Finset.mem_union_left _ hneg) hne₁)
  · rw [Finset.mem_singleton.mp hu']
    exact mem_left_of_adj_degreeClass_one_ne hbal hw (mem_degreeClass.mp hv).1 hadj.symm
      (adj_torusShift (by omega) w hnsw) (hv_eq ▸ torusShift_ne_of_ne hk w
        (Finset.mem_union_left _ hnsw) (Finset.mem_union_left _ hneg) hne₂)

/-- Counting Type 3 vertices via their neighbours in $B_3 \cup B_4$ yields
`#(typeThreeSet B) ≤ 3 * #B₃ + 4 * #B₄`. -/
theorem card_typeThreeSet_le {k : ℕ} (B : Finset (Fin 2 → Fin k)) :
    #(typeThreeSet B) ≤
      3 * #(degreeClass (torusGraph 2 k) B 3) + 4 * #(degreeClass (torusGraph 2 k) B 4) := by
  let G := torusGraph 2 k; let B₃ := degreeClass G B 3; let B₄ := degreeClass G B 4
  have hsub : typeThreeSet B ⊆ (B₃ ∪ B₄).biUnion (fun w ↦ G.neighborFinset w ∩ B) := fun v hv ↦ by
    obtain ⟨hvB₁, w, hw, hadj⟩ := mem_typeThreeSet.mp hv
    exact Finset.mem_biUnion.mpr ⟨w, hw,
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, (mem_degreeClass.mp hvB₁).1⟩⟩
  calc #(typeThreeSet B)
      ≤ ∑ w ∈ B₃ ∪ B₄, #(G.neighborFinset w ∩ B) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = (∑ w ∈ B₃, inducedDegree G B w) + ∑ w ∈ B₄, inducedDegree G B w := by
          simp_rw [← inducedDegree_def]; exact Finset.sum_union (disjoint_degreeClass (by decide))
    _ = 3 * #B₃ + 4 * #B₄ := by
          rw [Finset.sum_congr rfl fun w hw ↦ (mem_degreeClass.mp hw).2,
            Finset.sum_congr rfl fun w hw ↦ (mem_degreeClass.mp hw).2,
            Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]; ring

end TypeClassification

/-! ### 3. Auxiliary Bipartite Graph $H$, Degree Bounds, and Double Counting -/

section AuxiliaryBipartiteGraph

/-- Left bipartition class $X = \{v \in B_1 : v \text{ has Type } 1 \text{ or Type } 2\}$ of $H$. -/
def auxLeft {k : ℕ} (R B : Finset (Fin 2 → Fin k)) : Finset (Fin 2 → Fin k) :=
  typeOneSet R B ∪ typeTwoSet R B

lemma auxLeft_def {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    auxLeft R B = typeOneSet R B ∪ typeTwoSet R B := by rfl

lemma mem_auxLeft {k : ℕ} {R B : Finset (Fin 2 → Fin k)} {v : Fin 2 → Fin k} :
    v ∈ auxLeft R B ↔ v ∈ typeOneSet R B ∨ v ∈ typeTwoSet R B := Finset.mem_union

/-- Right bipartition class $Y = R_1 \cup R_2 \cup R_3$ of $H$. -/
def auxRight {k : ℕ} (R : Finset (Fin 2 → Fin k)) : Finset (Fin 2 → Fin k) :=
  degreeClass (torusGraph 2 k) R 1 ∪ degreeClass (torusGraph 2 k) R 2 ∪
    degreeClass (torusGraph 2 k) R 3

lemma auxRight_def {k : ℕ} (R : Finset (Fin 2 → Fin k)) :
    auxRight R = degreeClass (torusGraph 2 k) R 1 ∪ degreeClass (torusGraph 2 k) R 2 ∪
      degreeClass (torusGraph 2 k) R 3 := by rfl

lemma mem_auxRight {k : ℕ} {R : Finset (Fin 2 → Fin k)} {r : Fin 2 → Fin k} :
    r ∈ auxRight R ↔ r ∈ degreeClass (torusGraph 2 k) R 1 ∨
      r ∈ degreeClass (torusGraph 2 k) R 2 ∨ r ∈ degreeClass (torusGraph 2 k) R 3 := by
  simp only [auxRight_def, Finset.mem_union, or_assoc]

/-- Edge set $E(H) \subseteq X \times Y$ of the auxiliary bipartite graph $H$. -/
def auxEdges {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    Finset ((Fin 2 → Fin k) × (Fin 2 → Fin k)) :=
  (auxLeft R B ×ˢ auxRight R).filter fun p ↦
    (p.1 ∈ typeOneSet R B ∧ (torusGraph 2 k).Adj p.1 p.2) ∨
      (p.1 ∈ typeTwoSet R B ∧ IsMooreNeighbor p.1 p.2)

lemma auxEdges_def {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    auxEdges R B = (auxLeft R B ×ˢ auxRight R).filter fun p ↦
      (p.1 ∈ typeOneSet R B ∧ (torusGraph 2 k).Adj p.1 p.2) ∨
        (p.1 ∈ typeTwoSet R B ∧ IsMooreNeighbor p.1 p.2) := by rfl

lemma mem_auxEdges {k : ℕ} {R B : Finset (Fin 2 → Fin k)} {v r : Fin 2 → Fin k} :
    (v, r) ∈ auxEdges R B ↔ v ∈ auxLeft R B ∧ r ∈ auxRight R ∧
      ((v ∈ typeOneSet R B ∧ (torusGraph 2 k).Adj v r) ∨
        (v ∈ typeTwoSet R B ∧ IsMooreNeighbor v r)) := by
  rw [auxEdges_def, Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma mem_auxRight_of_adj_both {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B)
    {u x y : Fin 2 → Fin k} (hu : u ∈ R) (hx : x ∈ R) (hy : y ∈ B)
    (hadjR : (torusGraph 2 k).Adj u x) (hadjB : (torusGraph 2 k).Adj u y) :
    u ∈ auxRight R := by
  have hsum := inducedDegree_add_of_isBalancedColoring (isRegularOfDegree_torusGraph (m := 2) hk)
    hbal u
  have hposR : 0 < inducedDegree (torusGraph 2 k) R u := pos_inducedDegree_iff.mpr ⟨x, hx, hadjR⟩
  have hposB : 0 < inducedDegree (torusGraph 2 k) B u := pos_inducedDegree_iff.mpr ⟨y, hy, hadjB⟩
  rw [mem_auxRight, mem_degreeClass, mem_degreeClass, mem_degreeClass]
  rcases (by omega : inducedDegree (torusGraph 2 k) R u = 1 ∨
      inducedDegree (torusGraph 2 k) R u = 2 ∨ inducedDegree (torusGraph 2 k) R u = 3) with
    h1 | h2 | h3 <;> simp [*]

private lemma mem_degreeClass_three_or_four {k : ℕ} (hk : 3 ≤ k)
    {B : Finset (Fin 2 → Fin k)} {u : Fin 2 → Fin k} (huB : u ∈ B) {δ₁ δ₂ δ₃ : ℤ × ℤ}
    (h₁ : δ₁ ∈ cardinalOffsets) (h₂ : δ₂ ∈ cardinalOffsets) (h₃ : δ₃ ∈ cardinalOffsets)
    (h12 : δ₁ ≠ δ₂) (h13 : δ₁ ≠ δ₃) (h23 : δ₂ ≠ δ₃)
    (hb₁ : torusShift u δ₁ ∈ B) (hb₂ : torusShift u δ₂ ∈ B) (hb₃ : torusShift u δ₃ ∈ B) :
    u ∈ degreeClass (torusGraph 2 k) B 3 ∪ degreeClass (torusGraph 2 k) B 4 := by
  let F : Finset (ℤ × ℤ) := {δ₁, δ₂, δ₃}
  have hinj : (F : Set (ℤ × ℤ)).InjOn (torusShift u) :=
    (torusShift_injOn_mooreOffsets hk u).mono fun x hx ↦ Finset.mem_union_left _ (by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h₁
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact h₂
        · exact Finset.mem_singleton.mp hx'' ▸ h₃)
  have hsub : F.image (torusShift u) ⊆ (torusGraph 2 k).neighborFinset u ∩ B := fun z hz ↦ by
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.mp hz
    rw [torusGraph_two_neighborFinset (by omega) u]
    rcases Finset.mem_insert.mp hε with rfl | hε'
    · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h₁, hb₁⟩
    · rcases Finset.mem_insert.mp hε' with rfl | hε''
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h₂, hb₂⟩
      · rw [Finset.mem_singleton.mp hε'']
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h₃, hb₃⟩
  have hcard3 : #F = 3 := by
    dsimp [F]; rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdeg3 : 3 ≤ inducedDegree (torusGraph 2 k) B u := by
    rw [inducedDegree_def, ← hcard3, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hdeg_le := inducedDegree_le_of_isRegularOfDegree
    (isRegularOfDegree_torusGraph (m := 2) hk) B u
  rw [Finset.mem_union, mem_degreeClass, mem_degreeClass]
  rcases (by omega : inducedDegree (torusGraph 2 k) B u = 3 ∨
    inducedDegree (torusGraph 2 k) B u = 4) with h3 | h4 <;> simp [*]

/-- Every vertex $v \in X = \mathrm{typeOneSet}(R, B) \cup \mathrm{typeTwoSet}(R, B)$ has degree
at least $2$ in the auxiliary bipartite graph $H$. -/
theorem two_le_auxDegree_left {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B)
    {v : Fin 2 → Fin k} (hv : v ∈ auxLeft R B) :
    2 ≤ #((auxRight R).filter fun r ↦ (v, r) ∈ auxEdges R B) := by
  rcases mem_auxLeft.mp hv with hv₁ | hv₂
  · obtain ⟨hvB₁, w, hwB, hadj_vw, hperp⟩ := mem_typeOneSet.mp hv₁
    obtain ⟨δ, hδ, rfl⟩ := (torusGraph_two_adj_iff (by omega)).mp hadj_vw
    obtain ⟨_, _, hsw, hnsw, hsw_ne, hsw_d, hnsw_d, _, _, _, _⟩ := cardinal_props δ hδ
    rw [perpNeighbors_torusShift hk v hδ] at hperp
    let u₁ := torusShift v δ.swap; let u₂ := torusShift v (-δ.swap)
    have hadj_vu₁ := adj_torusShift (by omega) v hsw
    have hadj_vu₂ := adj_torusShift (by omega) v hnsw
    have hu₁R := mem_left_of_adj_degreeClass_one_ne hbal hvB₁ hwB hadj_vw hadj_vu₁
      (torusShift_ne_of_ne hk v (Finset.mem_union_left _ hsw) (Finset.mem_union_left _ hδ) hsw_d)
    have hu₂R := mem_left_of_adj_degreeClass_one_ne hbal hvB₁ hwB hadj_vw hadj_vu₂
      (torusShift_ne_of_ne hk v (Finset.mem_union_left _ hnsw) (Finset.mem_union_left _ hδ)
        hnsw_d)
    have hu₁Y := mem_auxRight_of_adj_both hk hbal hu₁R (hperp (Finset.mem_insert_self _ _))
      (mem_degreeClass.mp hvB₁).1 ((torusGraph_two_adj_iff (by omega)).mpr ⟨δ, hδ, by
        simp only [torusShift_torusShift, add_comm]⟩) hadj_vu₁.symm
    have hu₂Y := mem_auxRight_of_adj_both hk hbal hu₂R
      (hperp (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (mem_degreeClass.mp hvB₁).1 ((torusGraph_two_adj_iff (by omega)).mpr ⟨δ, hδ, by
        simp only [torusShift_torusShift, add_comm]⟩) hadj_vu₂.symm
    have hu₁_ne_u₂ := torusShift_ne_of_ne hk v (Finset.mem_union_left _ hsw)
      (Finset.mem_union_left _ hnsw) hsw_ne
    refine (Finset.card_pair hu₁_ne_u₂).symm.trans_le (Finset.card_le_card fun r hr ↦ ?_)
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_filter.mpr ⟨hu₁Y, mem_auxEdges.mpr ⟨hv, hu₁Y, Or.inl ⟨hv₁, hadj_vu₁⟩⟩⟩
    · rw [Finset.mem_singleton.mp hr']
      exact Finset.mem_filter.mpr ⟨hu₂Y, mem_auxEdges.mpr ⟨hv, hu₂Y, Or.inl ⟨hv₁, hadj_vu₂⟩⟩⟩
  · obtain ⟨hvB₁, _, hv_not₃⟩ := mem_typeTwoSet.mp hv₂
    obtain ⟨w, ⟨hwB, hadj_vw⟩, _⟩ := inducedDegree_eq_one_iff.mp (mem_degreeClass.mp hvB₁).2
    obtain ⟨δ, hδ, rfl⟩ := (torusGraph_two_adj_iff (by omega)).mp hadj_vw
    set w := torusShift v δ with hw_def
    obtain ⟨_, hneg, hsw, hnsw, hsw_ne, hsw_d, hnsw_d, hne13, hne23, hdiag₁, hdiag₂⟩ :=
      cardinal_props δ hδ
    have hex_perp : ∃ ε ∈ ({δ.swap, -δ.swap} : Finset (ℤ × ℤ)), torusShift w ε ∈ R := by
      by_contra! hall
      have hb₃ : torusShift w (-δ) ∈ B :=
        (torusShift_symm_eq.mp hw_def) ▸ (mem_degreeClass.mp hvB₁).1
      exact hv_not₃ (mem_typeThreeSet.mpr ⟨hvB₁, w,
        mem_degreeClass_three_or_four hk hwB hsw hnsw hneg hsw_ne hne13 hne23
          (hbal.mem_right_iff.mpr (hall _ (by simp))) (hbal.mem_right_iff.mpr (hall _ (by simp)))
          hb₃, hadj_vw⟩)
    obtain ⟨ε, hε, hw'R⟩ := hex_perp
    have hε_card : ε ∈ cardinalOffsets ∧ ε ≠ δ ∧ δ + ε ∈ diagonalOffsets := by
      rcases Finset.mem_insert.mp hε with rfl | hε'
      · exact ⟨hsw, hsw_d, hdiag₁⟩
      · rw [Finset.mem_singleton.mp hε']; exact ⟨hnsw, hnsw_d, hdiag₂⟩
    let v' := torusShift v ε; let w' := torusShift w ε
    have hadj_vv' := adj_torusShift (by omega) v hε_card.1
    have hv'R := mem_left_of_adj_degreeClass_one_ne hbal hvB₁ hwB hadj_vw hadj_vv'
      (torusShift_ne_of_ne hk v (Finset.mem_union_left _ hε_card.1)
        (Finset.mem_union_left _ hδ) hε_card.2.1)
    have hadj_v'w' : (torusGraph 2 k).Adj v' w' := (torusGraph_two_adj_iff (by omega)).mpr
      ⟨δ, hδ, by simp only [v', w', w, torusShift_torusShift, add_comm]⟩
    have hv'Y := mem_auxRight_of_adj_both hk hbal hv'R hw'R (mem_degreeClass.mp hvB₁).1
      hadj_v'w' hadj_vv'.symm
    have hw'Y := mem_auxRight_of_adj_both hk hbal hw'R hv'R hwB hadj_v'w'.symm
      (adj_torusShift (by omega) w hε_card.1).symm
    have hm_v' : IsMooreNeighbor v v' :=
      isMooreNeighbor_iff_mooreOffsets.mpr ⟨ε, Finset.mem_union_left _ hε_card.1, rfl⟩
    have hm_w' : IsMooreNeighbor v w' := isMooreNeighbor_iff_mooreOffsets.mpr
      ⟨δ + ε, Finset.mem_union_right _ hε_card.2.2, torusShift_torusShift v δ ε⟩
    have hv'_ne_w' : v' ≠ w' := by
      rw [show w' = torusShift v (δ + ε) from torusShift_torusShift v δ ε]
      refine torusShift_ne_of_ne hk v (Finset.mem_union_left _ hε_card.1)
        (Finset.mem_union_right _ hε_card.2.2) fun hEq ↦ ?_
      have h0 : δ = 0 := right_eq_add.mp hEq
      exact (by decide : (0 : ℤ × ℤ) ∉ cardinalOffsets) (h0 ▸ hδ)
    refine (Finset.card_pair hv'_ne_w').symm.trans_le (Finset.card_le_card fun r hr ↦ ?_)
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_filter.mpr ⟨hv'Y, mem_auxEdges.mpr ⟨hv, hv'Y, Or.inr ⟨hv₂, hm_v'⟩⟩⟩
    · rw [Finset.mem_singleton.mp hr']
      exact Finset.mem_filter.mpr ⟨hw'Y, mem_auxEdges.mpr ⟨hv, hw'Y, Or.inr ⟨hv₂, hm_w'⟩⟩⟩

private lemma diag_nonadj_card_bound :
    ∀ A ∈ diagonalOffsets.powerset, A.Nonempty → A ≠ diagonalOffsets →
      #A + #(cardinalOffsets.filter fun δ_c ↦
        ∀ δ_d ∈ A, δ_d - δ_c ∉ cardinalOffsets) ≤ 3 := by decide

private lemma mooreOffsets_subset_dichotomy {S : Finset (ℤ × ℤ)} (hS : S ⊆ mooreOffsets)
    (hcard : 4 ≤ #S)
    (hconf : ∀ δ_d ∈ diagonalOffsets, ∀ δ_c ∈ cardinalOffsets,
      δ_d - δ_c ∈ cardinalOffsets → ¬(δ_d ∈ S ∧ δ_c ∈ S)) :
    S = cardinalOffsets ∨ S = diagonalOffsets := by
  let A := S ∩ diagonalOffsets; let C := S ∩ cardinalOffsets
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun _ hA hC ↦
    Finset.disjoint_left.mp (by decide : Disjoint diagonalOffsets cardinalOffsets)
      (Finset.mem_inter.mp hA).2 (Finset.mem_inter.mp hC).2
  have hun : A ∪ C = S := Finset.ext fun x ↦ by
    simp only [A, C, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (Finset.mem_union.mp (hS hx)).elim (fun hc ↦ Or.inr ⟨hx, hc⟩) (fun hd ↦ Or.inl ⟨hx, hd⟩)⟩
  have hC_sub : C ⊆ cardinalOffsets.filter (fun δ_c ↦
      ∀ δ_d ∈ A, δ_d - δ_c ∉ cardinalOffsets) := fun δ_c hδ_c ↦ by
    obtain ⟨hcS, hc⟩ := Finset.mem_inter.mp hδ_c
    exact Finset.mem_filter.mpr ⟨hc, fun δ_d hδ_d hdiff ↦
      hconf δ_d (Finset.mem_inter.mp hδ_d).2 δ_c hc hdiff ⟨(Finset.mem_inter.mp hδ_d).1, hcS⟩⟩
  rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
  · left; have hSC : S = C := by rw [← hun, hA_emp, Finset.empty_union]
    exact Finset.eq_of_subset_of_card_le (hSC ▸ Finset.inter_subset_right)
      (by simpa [show #cardinalOffsets = 4 by decide] using hcard)
  · by_cases hA_full : A = diagonalOffsets
    · right
      have hC_emp : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun δ_c hδ_c ↦ by
        have hall : ∀ c ∈ cardinalOffsets, ∃ d ∈ diagonalOffsets, d - c ∈ cardinalOffsets := by
          decide
        obtain ⟨δ_d, hδ_d, hdiff⟩ := hall δ_c (Finset.mem_inter.mp hδ_c).2
        exact (Finset.mem_filter.mp (hC_sub hδ_c)).2 δ_d (hA_full.symm ▸ hδ_d) hdiff
      rw [← hun, hC_emp, Finset.union_empty, hA_full]
    · have hle3 := diag_nonadj_card_bound A (Finset.mem_powerset.mpr Finset.inter_subset_right)
        hA_ne hA_full
      have hScard : #S = #A + #C := by rw [← hun, Finset.card_union_of_disjoint hdisj]
      have := Finset.card_le_card hC_sub; omega

/-- Every vertex $r \in Y = \mathrm{auxRight}(R)$ has degree at most $3$ in $H$. -/
theorem auxDegree_right_le_three {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B)
    {r : Fin 2 → Fin k} (hr : r ∈ auxRight R) :
    #((auxLeft R B).filter fun v ↦ (v, r) ∈ auxEdges R B) ≤ 3 := by
  by_contra! hgt
  let N := (auxLeft R B).filter fun v ↦ (v, r) ∈ auxEdges R B
  have hgt' : 3 < #N := hgt
  let S := mooreOffsets.filter fun δ ↦ torusShift r δ ∈ N
  have hN_sub : N ⊆ S.image (torusShift r) := fun v hv ↦ by
    obtain ⟨_, _, hcase⟩ := mem_auxEdges.mp (Finset.mem_filter.mp hv).2
    obtain ⟨δ, hδ, rfl⟩ := isMooreNeighbor_iff_mooreOffsets.mp
      (hcase.elim (fun h ↦ IsMooreNeighbor.of_adj (by omega) h.2) And.right).symm
    exact Finset.mem_image.mpr ⟨δ, Finset.mem_filter.mpr ⟨hδ, hv⟩, rfl⟩
  have hcard_le : #N ≤ #S := (Finset.card_le_card hN_sub).trans_eq
    (Finset.card_image_of_injOn ((torusShift_injOn_mooreOffsets hk r).mono
      (Finset.filter_subset _ _)))
  have hmem_B₁ : ∀ v ∈ auxLeft R B, v ∈ degreeClass (torusGraph 2 k) B 1 := fun v hv ↦
    (mem_auxLeft.mp hv).elim (fun h ↦ (mem_typeOneSet.mp h).1) (fun h ↦ (mem_typeTwoSet.mp h).1)
  have hdiag_type2 : ∀ {δ_d : ℤ × ℤ}, δ_d ∈ diagonalOffsets → δ_d ∈ S →
      torusShift r δ_d ∈ typeTwoSet R B := fun hδ_d hS_d ↦ by
    obtain ⟨_, _, hcase⟩ := mem_auxEdges.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS_d).2).2
    exact hcase.elim
      (fun ⟨_, hadj⟩ ↦ (not_adj_torusShift_of_mem_diagonalOffsets hk r hδ_d hadj).elim) And.left
  have hconf : ∀ δ_d ∈ diagonalOffsets, ∀ δ_c ∈ cardinalOffsets,
      δ_d - δ_c ∈ cardinalOffsets → ¬(δ_d ∈ S ∧ δ_c ∈ S) := by
    intro δ_d hδ_d δ_c _ hdiff ⟨hS_d, hS_c⟩
    have hv_d₂ := hdiag_type2 hδ_d hS_d
    have hv_cB₁ := hmem_B₁ _ (Finset.mem_filter.mp (Finset.mem_filter.mp hS_c).2).1
    have hadj : (torusGraph 2 k).Adj (torusShift r δ_d) (torusShift r δ_c) :=
      (torusGraph_two_adj_iff (by omega)).mpr ⟨δ_c - δ_d, by
        simpa using (cardinal_props (δ_d - δ_c) hdiff).2.1, by simp [torusShift_torusShift]⟩
    exact (mem_typeTwoSet.mp hv_d₂).2.1
      (mem_typeOneSet_of_adj_degreeClass_one hk hbal (mem_typeTwoSet.mp hv_d₂).1 hv_cB₁ hadj)
  have hr_deg : r ∈ R ∧ inducedDegree (torusGraph 2 k) R r ≠ 0 ∧
      inducedDegree (torusGraph 2 k) R r ≠ 4 := by
    rcases mem_auxRight.mp hr with h1 | h2 | h3 <;>
      [obtain ⟨hrR, hd⟩ := mem_degreeClass.mp h1; obtain ⟨hrR, hd⟩ := mem_degreeClass.mp h2;
        obtain ⟨hrR, hd⟩ := mem_degreeClass.mp h3] <;> exact ⟨hrR, by omega, by omega⟩
  have hS_sub : S ⊆ mooreOffsets := Finset.filter_subset _ _
  have hS_card4 : 4 ≤ #S := by omega
  rcases mooreOffsets_subset_dichotomy hS_sub hS_card4 hconf with hS_card | hS_diag
  · refine hr_deg.2.1 (inducedDegree_eq_zero_iff.mpr fun u huR hadj ↦ ?_)
    obtain ⟨δ, hδ, rfl⟩ := (torusGraph_two_adj_iff (by omega)).mp hadj
    have hδS : δ ∈ S := hS_card.symm ▸ hδ
    exact hbal.not_mem_of_mem_left huR
      (mem_degreeClass.mp (hmem_B₁ _ (Finset.mem_filter.mp (Finset.mem_filter.mp hδS).2).1)).1
  · have hsub_R : (torusGraph 2 k).neighborFinset r ⊆ R := fun u huN ↦ by
      rw [torusGraph_two_neighborFinset (by omega) r] at huN
      obtain ⟨δ_c, hδ_c, rfl⟩ := Finset.mem_image.mp huN
      by_contra hu_notR
      set u := torusShift r δ_c with hu_def
      have huB : u ∈ B := hbal.mem_right_iff.mpr hu_notR
      obtain ⟨_, _, hsw, hnsw, hsw_ne, hsw_d, hnsw_d, _, _, hdiag₁, hdiag₂⟩ :=
        cardinal_props δ_c hδ_c
      let v := torusShift u δ_c.swap
      have hv₂ : v ∈ typeTwoSet R B := by
        dsimp [v]; rw [hu_def, torusShift_torusShift]
        exact hdiag_type2 hdiag₁ (hS_diag.symm ▸ hdiag₁)
      obtain ⟨hvB₁, hv_not₁, hv_not₃⟩ := mem_typeTwoSet.mp hv₂
      have hu_from_v : u = torusShift v (-δ_c.swap) := torusShift_symm_eq.mp rfl
      have hadj_vu : (torusGraph 2 k).Adj v u :=
        (torusGraph_two_adj_iff (by omega)).mpr ⟨-δ_c.swap, hnsw, hu_from_v⟩
      have hperp_eq : perpNeighbors v u = {torusShift u δ_c, r} := by
        have hpair : ∀ d ∈ cardinalOffsets,
            ({(-d.swap).swap, -((-d.swap).swap)} : Finset (ℤ × ℤ)) = {d, -d} := by decide
        have himg := congrArg (fun T : Finset (ℤ × ℤ) ↦ T.image (torusShift u)) (hpair δ_c hδ_c)
        simp only [Finset.image_insert, Finset.image_singleton,
          (torusShift_symm_eq.mp hu_def).symm] at himg
        rw [hu_from_v, perpNeighbors_torusShift hk v hnsw, ← hu_from_v, himg]
      by_cases hzR : torusShift u δ_c ∈ R
      · refine hv_not₁ (mem_typeOneSet.mpr ⟨hvB₁, u, huB, hadj_vu, ?_⟩)
        rw [hperp_eq]; intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hzR
        · exact Finset.mem_singleton.mp hx' ▸ hr_deg.1
      · have hv'B : torusShift u (-δ_c.swap) ∈ B := by
          rw [hu_def, torusShift_torusShift]
          exact (mem_degreeClass.mp (mem_typeTwoSet.mp
            (hdiag_type2 hdiag₂ (hS_diag.symm ▸ hdiag₂))).1).1
        exact hv_not₃ (mem_typeThreeSet.mpr ⟨hvB₁, u,
          mem_degreeClass_three_or_four hk huB hsw hnsw hδ_c hsw_ne hsw_d hnsw_d
            (mem_degreeClass.mp hvB₁).1 hv'B (hbal.mem_right_iff.mpr hzR), hadj_vu⟩)
    exact hr_deg.2.2 ((inducedDegree_eq_degree_iff.mpr hsub_R).trans
      ((isRegularOfDegree_torusGraph (m := 2) hk).degree_eq r))

private lemma card_auxEdges_fibers {k : ℕ} (R B : Finset (Fin 2 → Fin k)) :
    #(auxEdges R B) = ∑ v ∈ auxLeft R B, #((auxRight R).filter fun r ↦ (v, r) ∈ auxEdges R B) ∧
      #(auxEdges R B) =
        ∑ r ∈ auxRight R, #((auxLeft R B).filter fun v ↦ (v, r) ∈ auxEdges R B) := by
  have hf : auxEdges R B = (auxLeft R B ×ˢ auxRight R).filter (fun p ↦ p ∈ auxEdges R B) :=
    Finset.ext fun p ↦ ⟨fun h ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(mem_auxEdges.mp h).1, (mem_auxEdges.mp h).2.1⟩, h⟩,
      fun h ↦ (Finset.mem_filter.mp h).2⟩
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hf]
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  · conv_lhs => rw [hf]
    rw [Finset.card_filter, Finset.sum_product_right]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm

/-- Lower double-counting bound `2 (t₁ + t₂) ≤ |E(H)|` on the auxiliary bipartite graph `H`. -/
theorem two_mul_types_le_card_auxEdges {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    2 * (#(typeOneSet R B) + #(typeTwoSet R B)) ≤ #(auxEdges R B) := by
  have hdisj : Disjoint (typeOneSet R B) (typeTwoSet R B) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_typeTwoSet.mp h₂).2.1 h₁
  rw [(card_auxEdges_fibers R B).1, ← Finset.card_union_of_disjoint hdisj, ← auxLeft_def]
  calc 2 * #(auxLeft R B) = ∑ _v ∈ auxLeft R B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ auxLeft R B, #((auxRight R).filter fun r ↦ (v, r) ∈ auxEdges R B) :=
          Finset.sum_le_sum fun _ hv ↦ two_le_auxDegree_left hk hbal hv

/-- Upper double-counting bound `|E(H)| ≤ 3 (r₁ + r₂ + r₃)` on the auxiliary bipartite graph `H`. -/
theorem card_auxEdges_le_three_mul_auxRight {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    #(auxEdges R B) ≤
      3 * (#(degreeClass (torusGraph 2 k) R 1) + #(degreeClass (torusGraph 2 k) R 2) +
        #(degreeClass (torusGraph 2 k) R 3)) := by
  have hd12 : Disjoint (degreeClass (torusGraph 2 k) R 1) (degreeClass (torusGraph 2 k) R 2) :=
    disjoint_degreeClass (by decide)
  have hd123 : Disjoint (degreeClass (torusGraph 2 k) R 1 ∪ degreeClass (torusGraph 2 k) R 2)
      (degreeClass (torusGraph 2 k) R 3) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_degreeClass (by decide),
      disjoint_degreeClass (by decide)⟩
  have hcardY : #(auxRight R) = #(degreeClass (torusGraph 2 k) R 1) +
      #(degreeClass (torusGraph 2 k) R 2) + #(degreeClass (torusGraph 2 k) R 3) := by
    rw [auxRight_def, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  rw [(card_auxEdges_fibers R B).2, ← hcardY]
  calc ∑ r ∈ auxRight R, #((auxLeft R B).filter fun v ↦ (v, r) ∈ auxEdges R B)
      ≤ ∑ _r ∈ auxRight R, 3 := Finset.sum_le_sum fun _ hr ↦ auxDegree_right_le_three hk hbal hr
    _ = 3 * #(auxRight R) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Combined double-counting inequality `2 (t₁ + t₂) ≤ 3 (r₁ + r₂ + r₃)` on `torusGraph 2 k`
(`3 ≤ k`). -/
theorem two_mul_types_le_three_mul_degreeClass {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    2 * (#(typeOneSet R B) + #(typeTwoSet R B)) ≤
      3 * (#(degreeClass (torusGraph 2 k) R 1) + #(degreeClass (torusGraph 2 k) R 2) +
        #(degreeClass (torusGraph 2 k) R 3)) :=
  (two_mul_types_le_card_auxEdges hk hbal).trans (card_auxEdges_le_three_mul_auxRight hk hbal)

end AuxiliaryBipartiteGraph

/-! ### 4. Linear Combination Bounds and Exact Region $\mathcal{P}(\mathcal{T}^2)$ -/

section ExactRegion

private lemma sum_Icc_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} by decide]; simp [add_assoc]

private lemma eight_mul_sq_stayProb_two {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    8 * (k : ℝ) ^ 2 * stayProb (torusGraph 2 k) 2 R =
      (#(degreeClass (torusGraph 2 k) R 1) : ℝ) +
        4 * #(degreeClass (torusGraph 2 k) R 2) +
        9 * #(degreeClass (torusGraph 2 k) R 3) +
        16 * #(degreeClass (torusGraph 2 k) R 4) := by
  have _ : Nonempty (Fin 2 → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hreg : (torusGraph 2 k).IsRegularOfDegree 4 := isRegularOfDegree_torusGraph (m := 2) hk
  have hcard : (Fintype.card (Fin 2 → Fin k) : ℝ) = (k : ℝ) ^ 2 := by simp [Fintype.card_fin]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [stayProb_two_eq_sum_degreeClass hreg (by decide) hbal, hcard, sum_Icc_four]
  push_cast; field_simp; ring

private lemma internalDegreeSum_torusGraph_two_eq {k : ℕ} (hk : 3 ≤ k)
    (S : Finset (Fin 2 → Fin k)) :
    (internalDegreeSum (torusGraph 2 k) S : ℝ) =
      (#(degreeClass (torusGraph 2 k) S 1) : ℝ) +
        2 * #(degreeClass (torusGraph 2 k) S 2) +
        3 * #(degreeClass (torusGraph 2 k) S 3) +
        4 * #(degreeClass (torusGraph 2 k) S 4) := by
  have hreg : (torusGraph 2 k).IsRegularOfDegree 4 := isRegularOfDegree_torusGraph (m := 2) hk
  rw [internalDegreeSum_eq_sum_degreeClass hreg S, sum_Icc_four]; push_cast; ring

/-- Upper linear combination bound `8 k^2 P_2(R) ≤ 4 I(R) - 2 (t₁ + t₂)` on `torusGraph 2 k`
(`3 ≤ k`). -/
theorem stayProb_two_internalDegreeSum_bound {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    8 * (k : ℝ) ^ 2 * stayProb (torusGraph 2 k) 2 R ≤
      4 * (internalDegreeSum (torusGraph 2 k) R : ℝ) -
        2 * ((#(typeOneSet R B) : ℝ) + #(typeTwoSet R B)) := by
  have hprob := eight_mul_sq_stayProb_two hk hbal
  have hI := internalDegreeSum_torusGraph_two_eq hk R
  have h23 : 2 * ((#(typeOneSet R B) : ℝ) + #(typeTwoSet R B)) ≤
      3 * ((#(degreeClass (torusGraph 2 k) R 1) : ℝ) +
        #(degreeClass (torusGraph 2 k) R 2) + #(degreeClass (torusGraph 2 k) R 3)) := by
    exact_mod_cast two_mul_types_le_three_mul_degreeClass hk hbal
  have hr2_nn : (0 : ℝ) ≤ #(degreeClass (torusGraph 2 k) R 2) := Nat.cast_nonneg _
  linarith

/-- Lower linear combination bound `2 I(R) - (t₁ + t₂) ≤ 8 k^2 P_2(B)` on `torusGraph 2 k`
(`3 ≤ k`). -/
theorem internalDegreeSum_le_stayProb_two_bound {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    2 * (internalDegreeSum (torusGraph 2 k) R : ℝ) -
        ((#(typeOneSet R B) : ℝ) + #(typeTwoSet R B)) ≤
      8 * (k : ℝ) ^ 2 * stayProb (torusGraph 2 k) 2 B := by
  have hreg : (torusGraph 2 k).IsRegularOfDegree 4 := isRegularOfDegree_torusGraph (m := 2) hk
  have hprobB := eight_mul_sq_stayProb_two hk hbal.symm
  have hIB := internalDegreeSum_torusGraph_two_eq hk B
  have hIR_eq : (internalDegreeSum (torusGraph 2 k) R : ℝ) =
      internalDegreeSum (torusGraph 2 k) B := by
    exact_mod_cast (internalDegreeSum_eq_of_isBalancedColoring hreg hbal).symm
  have hb₁ : (#(degreeClass (torusGraph 2 k) B 1) : ℝ) =
      (#(typeOneSet R B) : ℝ) + #(typeTwoSet R B) + #(typeThreeSet B) := by
    exact_mod_cast card_degreeClass_one_eq_add_types hk hbal.disjoint
  have ht₃ : (#(typeThreeSet B) : ℝ) ≤
      3 * #(degreeClass (torusGraph 2 k) B 3) + 4 * #(degreeClass (torusGraph 2 k) B 4) := by
    exact_mod_cast card_typeThreeSet_le B
  have hb₄_nn : (0 : ℝ) ≤ #(degreeClass (torusGraph 2 k) B 4) := Nat.cast_nonneg _
  linarith

/-- For `3 ≤ k` and any balanced $2$-colouring `(R, B)` of `torusGraph 2 k`,
`P_2(R) ≤ 2 * P_2(B)`. -/
theorem stayProb_two_le_two_mul_of_torusGraph_two {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    stayProb (torusGraph 2 k) 2 R ≤ 2 * stayProb (torusGraph 2 k) 2 B := by
  have h1 := stayProb_two_internalDegreeSum_bound hk hbal
  have h2 := internalDegreeSum_le_stayProb_two_bound hk hbal
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  nlinarith

/-- Perturbation formulation on `torusGraph 2 k` (`3 ≤ k`): if `P_2(R) = 1 / 4 + ε` for a balanced
$2$-colouring `(R, B)`, then `1 / 8 + ε / 2 ≤ P_2(B)`. -/
theorem stayProb_two_ge_of_eq_quarter_add {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) {ε : ℝ}
    (hR : stayProb (torusGraph 2 k) 2 R = 1 / 4 + ε) :
    1 / 8 + ε / 2 ≤ stayProb (torusGraph 2 k) 2 B := by
  linarith [stayProb_two_le_two_mul_of_torusGraph_two hk hbal]

private lemma combo3_mem_symConvexHull {S : Set (ℝ × ℝ)} {p₁ p₂ p₃ q : ℝ × ℝ}
    (hp₁ : p₁ ∈ symConvexHull S) (hp₂ : p₂ ∈ symConvexHull S) (hp₃ : p₃ ∈ symConvexHull S)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hq : q = w₁ • p₁ + w₂ • p₂ + w₃ • p₃) : q ∈ symConvexHull S := by
  subst hq; have hconv := convex_symConvexHull S
  by_cases h12 : w₁ + w₂ = 0
  · simpa [show w₁ = 0 by linarith, show w₂ = 0 by linarith, show w₃ = 1 by linarith] using hp₃
  · have hpos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm h12)
    have hsub := hconv hp₁ hp₂ (div_nonneg hw₁ hpos.le) (div_nonneg hw₂ hpos.le)
      (by rw [← add_div, div_self h12])
    have htot := hconv hsub hp₃ hpos.le hw₃ hsum
    rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12] at htot

/-- For `3 ≤ k` and every balanced $2$-colouring `(R, B)` of `torusGraph 2 k`, `stayProbPair` lies
in `symConvexHull {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)}`. -/
theorem stayProbPair_torusGraph_two_mem {k : ℕ} (hk : 3 ≤ k)
    {R B : Finset (Fin 2 → Fin k)} (hbal : IsBalancedColoring R B) :
    stayProbPair (torusGraph 2 k) 2 R B ∈
      symConvexHull {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)} := by
  have _ : Nonempty (Fin 2 → Fin k) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let S₂ : Set (ℝ × ℝ) := {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)}
  have h0 : (0, 0) ∈ symConvexHull S₂ := mem_symConvexHull_of_mem (by simp [S₂])
  have h12 : (1 / 2, 1 / 4) ∈ symConvexHull S₂ := mem_symConvexHull_of_mem (by simp [S₂])
  have h34 : (3 / 4, 9 / 16) ∈ symConvexHull S₂ := mem_symConvexHull_of_mem (by simp [S₂])
  have h1 : (1, 1) ∈ symConvexHull S₂ := mem_symConvexHull_of_mem (by simp [S₂])
  have hconv := convex_symConvexHull S₂
  set G := torusGraph 2 k
  have hreg : G.IsRegularOfDegree 4 := isRegularOfDegree_torusGraph (m := 2) hk
  set α := normalizedInternalDegree G 4 R with hα_def
  have hαB := normalizedInternalDegree_eq_of_isBalancedColoring hreg hbal
  have hα1 := normalizedInternalDegree_le_one (d := 4) (by decide) hreg hbal.nonempty_left
  have hx_hi := stayProb_two_le_normalizedInternalDegree (d := 4) (by decide) hreg
    hbal.nonempty_left
  have hy_hi := hαB ▸ stayProb_two_le_normalizedInternalDegree (d := 4) (by decide) hreg
    hbal.nonempty_right
  rw [stayProbPair_def]
  rcases le_total α (1 / 2) with hα_half | hhalf_α
  · have hhalf_diag : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ symConvexHull S₂ := by
      convert hconv h0 h1 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
        using 1
      ext <;> norm_num
    have hcone : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ 1 / 2 → u ≤ 2 * v →
        (u, v) ∈ symConvexHull S₂ := fun u v _ hvu hu_hi huv2 ↦
      combo3_mem_symConvexHull h0 h12 hhalf_diag (w₁ := 1 - 2 * u) (w₂ := 4 * u - 4 * v)
        (w₃ := 4 * v - 2 * u) (by linarith) (by linarith) (by linarith) (by ring)
        (by ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> ring)
    rcases le_total (stayProb G 2 B) (stayProb G 2 R) with hyx | hxy
    · exact hcone _ _ (stayProb_nonneg G 2 B) hyx (hx_hi.trans hα_half)
        (stayProb_two_le_two_mul_of_torusGraph_two hk hbal)
    · exact swap_mem_symConvexHull (hcone _ _ (stayProb_nonneg G 2 R) hxy (hy_hi.trans hα_half)
        (stayProb_two_le_two_mul_of_torusGraph_two hk hbal.symm))
  · rcases le_total α (3 / 4) with hα_34 | h34_α
    · let g : ℝ := (α * (4 : ℕ) * (2 * (2 : ℕ) + 1) - (2 : ℕ) * ((2 : ℕ) + 1)) / ((4 : ℕ) : ℝ) ^ 2
      have hag : (α, g) ∈ symConvexHull S₂ := by
        convert hconv h12 h34 (a := 3 - 4 * α) (b := 4 * α - 2) (by linarith) (by linarith)
          (by ring) using 1
        ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Nat.cast_ofNat, g] <;> ring
      have hx_lo := piecewiseLinear_le_stayProb_two (d := 4) (by decide) hreg hbal.nonempty_left 2
      have hy_lo := piecewiseLinear_le_stayProb_two (d := 4) (by decide) hreg hbal.nonempty_right 2
      rw [← hα_def] at hx_lo; rw [hαB, ← hα_def] at hy_lo
      exact mem_symConvexHull_of_alpha_bounds h0 h1 hag
        (by dsimp only [g]; push_cast; linarith) (by dsimp only [g]; push_cast; linarith)
        hα1 hx_lo hx_hi hy_lo hy_hi
    · let g : ℝ := (α * (4 : ℕ) * (2 * (3 : ℕ) + 1) - (3 : ℕ) * ((3 : ℕ) + 1)) / ((4 : ℕ) : ℝ) ^ 2
      have hag : (α, g) ∈ symConvexHull S₂ := by
        convert hconv h34 h1 (a := 4 - 4 * α) (b := 4 * α - 3) (by linarith) (by linarith)
          (by ring) using 1
        ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Nat.cast_ofNat, g] <;> ring
      have hx_lo := piecewiseLinear_le_stayProb_two (d := 4) (by decide) hreg hbal.nonempty_left 3
      have hy_lo := piecewiseLinear_le_stayProb_two (d := 4) (by decide) hreg hbal.nonempty_right 3
      rw [← hα_def] at hx_lo; rw [hαB, ← hα_def] at hy_lo
      exact mem_symConvexHull_of_alpha_bounds h0 h1 hag
        (by dsimp only [g]; push_cast; linarith) (by dsimp only [g]; push_cast; linarith)
        hα1 hx_lo hx_hi hy_lo hy_hi

/-- Every balanced $2$-colouring of `torusSeq 2 k` (`k : ℕ+`) has $2$-step transit pair in
`symConvexHull {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)}`. -/
theorem stayProbPair_torusSeq_two_mem (k : ℕ+) {R B : Finset (Fin 2 → Fin k)}
    (hbal : IsBalancedColoring R B) :
    stayProbPair (torusSeq 2 k) 2 R B ∈
      symConvexHull {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)} := by
  by_cases hk3 : 3 ≤ (k : ℕ)
  · exact stayProbPair_torusGraph_two_mem hk3 hbal
  · rcases (show (k : ℕ) = 1 ∨ (k : ℕ) = 2 by have := k.pos; omega) with hk1 | hk2
    · exfalso; have heven := hbal.even_card; simp [hk1] at heven
    · have hk_eq : k = (2 : ℕ+) := Subtype.ext hk2; subst hk_eq
      have hmem2 : stayProbPair (torusGraph 2 2) 2 R B ∈ transitBoundRegion 2 :=
        stayProbPair_mem_transitBoundRegion (d := 2) (by decide)
          (isRegularOfDegree_torusGraph_two 2) hbal
      rw [transitBoundRegion_two] at hmem2
      exact symConvexHull_mono (by intro p hp; simp at hp ⊢; tauto) hmem2

/-- Exact characterization of the $2$-step asymptotic transit set $\mathcal{P}(\mathcal{T}^2)$ of
the $2$-dimensional discrete torus sequence. -/
theorem asymptoticTransitSet_torusSeq_two :
    asymptoticTransitSet (torusSeq 2) =
      symConvexHull {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact asymptoticTransitSet_subset_of_forall (isClosed_symConvexHull (by simp))
      fun k _ _ hbal ↦ stayProbPair_torusSeq_two_mem k hbal
  · have hex (r : ℕ) (hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 2 ∨ r = 2 * 2) :
        ((2 * (2 : ℝ) - (r : ℝ)) / (2 * (2 : ℝ)),
          ((2 * (2 : ℝ) - (r : ℝ)) / (2 * (2 : ℝ))) ^ 2) ∈
          asymptoticTransitSet (torusSeq 2) := by
      rw [asymptoticTransitSet_def]
      exact swap_mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover (by decide) (by decide)
        (exists_isIndepExactCover_intLatticeGraph (le_refl 2) hr)
    have hgen : ({(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1)} : Set (ℝ × ℝ)) ⊆
        asymptoticTransitSet (torusSeq 2) := by
      rintro p (rfl | rfl | rfl | rfl)
      · convert hex 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) using 1; norm_num
      · convert hex 2 (Or.inr (Or.inr (Or.inl rfl))) using 1; norm_num
      · convert hex 1 (Or.inr (Or.inl rfl)) using 1; norm_num
      · convert hex 0 (Or.inl rfl) using 1; norm_num
    exact symConvexHull_minimal (convex_asymptoticTransitSet_torusSeq 2) hgen
      fun _ hp ↦ swap_mem_asymptoticTransitSet (hgen hp)

/-- Six-vertex planar convex-hull formulation of $\mathcal{P}(\mathcal{T}^2)$. -/
theorem asymptoticTransitSet_torusSeq_two_eq_convexHull :
    asymptoticTransitSet (torusSeq 2) =
      convexHull ℝ {(0, 0), (1 / 2, 1 / 4), (3 / 4, 9 / 16), (1, 1), (1 / 4, 1 / 2),
        (9 / 16, 3 / 4)} := by
  rw [asymptoticTransitSet_torusSeq_two, symConvexHull_def]; congr 1
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.exists, Prod.swap_prod_mk]
  refine ⟨?_, ?_⟩
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, rfl⟩) <;> tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr ⟨1 / 2, 1 / 4, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact Or.inr ⟨3 / 4, 9 / 16, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, rfl⟩

/-- Every point `(x, y)` in `asymptoticTransitSet (torusSeq 2)` satisfies `x ≤ 2 * y` and
`y ≤ 2 * x`. -/
theorem fst_le_two_mul_snd_of_mem_asymptoticTransitSet {p : ℝ × ℝ}
    (hp : p ∈ asymptoticTransitSet (torusSeq 2)) :
    p.1 ≤ 2 * p.2 ∧ p.2 ≤ 2 * p.1 := by
  rw [asymptoticTransitSet_torusSeq_two] at hp
  have hconv : Convex ℝ {q : ℝ × ℝ | q.1 ≤ 2 * q.2 ∧ q.2 ≤ 2 * q.1} := by
    intro u hu v hv a b ha hb _
    change (a • u + b • v).1 ≤ 2 * (a • u + b • v).2 ∧
      (a • u + b • v).2 ≤ 2 * (a • u + b • v).1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
  exact symConvexHull_minimal hconv
    (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num)
    (by rintro _ (rfl | rfl | rfl | rfl) <;> norm_num) hp

/-- If `(1 / 4, y)` belongs to `asymptoticTransitSet (torusSeq 2)`, then `1 / 8 ≤ y`. -/
theorem one_eighth_le_of_quarter_mem_asymptoticTransitSet {y : ℝ}
    (hy : (1 / 4, y) ∈ asymptoticTransitSet (torusSeq 2)) : 1 / 8 ≤ y := by
  linarith [(fst_le_two_mul_snd_of_mem_asymptoticTransitSet hy).1]

/-- Neither `(1 / 4, 1 / 16)` nor `(1 / 16, 1 / 4)` belongs to
`asymptoticTransitSet (torusSeq 2)`. -/
theorem quarter_sixteenth_notMem_asymptoticTransitSet_torusSeq_two :
    (1 / 4, 1 / 16) ∉ asymptoticTransitSet (torusSeq 2) ∧
      (1 / 16, 1 / 4) ∉ asymptoticTransitSet (torusSeq 2) :=
  ⟨fun h ↦ by linarith [one_eighth_le_of_quarter_mem_asymptoticTransitSet h],
    fun h ↦ by
      have hsw := swap_mem_asymptoticTransitSet h
      linarith [one_eighth_le_of_quarter_mem_asymptoticTransitSet hsw]⟩

end ExactRegion

end Papers.arxiv_2307_06054
