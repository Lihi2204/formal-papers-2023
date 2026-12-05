module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.BarileMacchia
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Combinatorial Setup for Bridge-Friendliness of Cycle Edge Ideals

For the cycle graph `SimpleGraph.cycleGraph n` on `Fin n` (`3 ≤ n`) and any nontrivial commutative
ring `k`, this module develops the foundational definitions and combinatorial bridge equivalence
for `SimpleGraph.edgeIdeal k (cycleGraph n)`:

1. **Minimal generators and exponent antichain (`n ≥ 3`)**: `cycleEdgeExp`, injectivity and
   coordinatewise antichain property, `edgeIdeal_cycleGraph_eq_span`, and the canonical bijection
   `cycleGenEquiv : Fin n ≃ MvPolynomial.minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)`.
2. **Vertex-set covers and combinatorial bridges (`n ≥ 3`)**: `cycleCover` characterizing
   `cellLcmExp` / `cellLcm` on Taylor cells, `cycleBridges`, and the exact bridge characterization
   `cycleGenEquiv k hn i ∈ cellBridges I (S.map ...) ↔ i - 1 ∈ S ∧ i + 1 ∈ S`.
3. **Combinatorial bridge-friendliness**: `cycleSmallestBridge`, `IsCycleBridgeFriendlyOrder`,
   `IsCycleBridgeFriendly`, and the ring-independent reduction `isBridgeFriendly_cycleGraph_iff`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial SimpleGraph

/-! ### 1. Minimal Monomial Generators of Cycle Edge Ideals -/

section MinimalGenerators

/-- Exponent vector `x_i x_{i+1}` of the `i`-th cycle edge `{i, i + 1}` in `Fin n`. -/
noncomputable def cycleEdgeExp (n : ℕ) (i : Fin n) : Fin n →₀ ℕ :=
  let _ : NeZero n := i.neZero
  Finsupp.single i 1 + Finsupp.single (i + 1) 1

/-- Definitional unfolding of `cycleEdgeExp`. -/
lemma cycleEdgeExp_def (n : ℕ) [NeZero n] (i : Fin n) :
    cycleEdgeExp n i = Finsupp.single i 1 + Finsupp.single (i + 1) 1 := by
  rw [cycleEdgeExp]

/-- In `Fin n` with `2 ≤ n`, `i + 1 ≠ i`. -/
lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    have hsub := congrArg (· - i) h
    simpa only [add_sub_cancel_left, sub_self] using hsub
  have hval := congrArg Fin.val h1
  rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n), Fin.val_zero] at hval
  omega

/-- In `Fin n` with `2 ≤ n`, `i - 1 ≠ i`. -/
lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i :=
  fun h ↦ fin_add_one_ne_self hn (i - 1) (by simpa only [sub_add_cancel] using h.symm)

/-- In `Fin n` with `3 ≤ n`, `i + 1 ≠ i - 1`. -/
lemma fin_add_one_ne_sub_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i - 1 := by
  intro h
  have h2 : (Fin.ofNat n 2 : Fin n) = 0 := by
    have hsub := congrArg (· - (i - 1)) h
    rw [sub_self] at hsub
    have hlhs : (i + 1) - (i - 1) = (1 : Fin n) + 1 := by abel
    have h11 : (1 : Fin n) + 1 = Fin.ofNat n 2 := Fin.ext (by simp [Fin.val_add])
    exact (hlhs.trans h11).symm.trans hsub
  have hval := congrArg Fin.val h2
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hval
  omega

/-- Coordinate evaluation of `cycleEdgeExp n i` for `2 ≤ n`. -/
@[simp] theorem cycleEdgeExp_apply {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i v : Fin n) :
    cycleEdgeExp n i v = if v = i ∨ v = i + 1 then 1 else 0 := by
  rw [cycleEdgeExp_def, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hne : i ≠ i + 1 := (fin_add_one_ne_self hn i).symm
  rcases eq_or_ne v i with rfl | h1
  · simp [hne.symm]
  · rcases eq_or_ne v (i + 1) with rfl | h2
    · simp [h1.symm]
    · simp [h1, h2, h1.symm, h2.symm]

/-- Support membership characterization for `cycleEdgeExp n i` (`2 ≤ n`). -/
theorem mem_support_cycleEdgeExp_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i v : Fin n} :
    v ∈ (cycleEdgeExp n i).support ↔ v = i ∨ v = i + 1 := by
  rw [Finsupp.mem_support_iff, cycleEdgeExp_apply hn]
  split_ifs with h <;> simp [h]

private lemma eq_of_pair_subset_pair_cycle {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n}
    (hsub : ({i, i + 1} : Finset (Fin n)) ⊆ {j, j + 1}) : i = j := by
  have hi : i = j ∨ i = j + 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hsub (Finset.mem_insert_self i _)
  have hi1 : i + 1 = j ∨ i + 1 = j + 1 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases hi with rfl | hij
  · rfl
  · rw [hij] at hi1
    rcases hi1 with h1 | h1
    · exfalso
      have h2 : (Fin.ofNat n 2 : Fin n) = 0 := by
        have hsub' := congrArg (· - j) h1
        rw [sub_self] at hsub'
        have hlhs : (j + 1 + 1) - j = (1 : Fin n) + 1 := by abel
        have h11 : (1 : Fin n) + 1 = Fin.ofNat n 2 := Fin.ext (by simp [Fin.val_add])
        exact (hlhs.trans h11).symm.trans hsub'
      have hval := congrArg Fin.val h2
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < n), Fin.val_zero] at hval
      omega
    · exact False.elim (fin_add_one_ne_self (by omega) j (add_right_cancel h1))

/-- For `3 ≤ n`, `cycleEdgeExp n` is injective. -/
theorem cycleEdgeExp_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (cycleEdgeExp n) := by
  let _ : NeZero n := ⟨by omega⟩
  intro i j hij
  refine eq_of_pair_subset_pair_cycle hn fun v hv ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  rw [← mem_support_cycleEdgeExp_iff (by omega), hij,
    mem_support_cycleEdgeExp_iff (by omega)] at hv
  exact hv

/-- For `3 ≤ n`, `cycleEdgeExp n` forms a coordinatewise antichain. -/
theorem cycleEdgeExp_pairwise_not_le {n : ℕ} (hn : 3 ≤ n) :
    Pairwise fun i j ↦ ¬ cycleEdgeExp n i ≤ cycleEdgeExp n j := by
  let _ : NeZero n := ⟨by omega⟩
  intro i j hij hle
  refine hij (eq_of_pair_subset_pair_cycle hn fun v hv ↦ ?_)
  rw [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  have hv1 : 1 ≤ cycleEdgeExp n j v := by
    have h1 := hle v
    rw [cycleEdgeExp_apply (by omega) i v,
      ite_eq_left_iff.mpr (fun hn' ↦ False.elim (hn' hv))] at h1
    exact h1
  rw [cycleEdgeExp_apply (by omega) j v] at hv1
  split_ifs at hv1 with hvj
  · exact hvj
  · omega

/-- Adjacency in `cycleGraph n` (`2 ≤ n`) holds iff one endpoint is `+ 1` of the other. -/
theorem cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj']
  have h1val : ∀ x : Fin n, x.val = 1 ↔ x = 1 := fun x ↦ by
    constructor
    · intro hx; apply Fin.ext; rw [hx, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
    · intro hx; rw [hx, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [h1val, h1val, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm 1 v, add_comm 1 u, or_comm]

/-- For `3 ≤ n`, `edgeIdeal k (cycleGraph n)` is spanned by `{monomial (cycleEdgeExp n i) 1}`. -/
theorem edgeIdeal_cycleGraph_eq_span (k : Type*) [CommRing k] {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).edgeIdeal k =
      Ideal.span (Set.range fun i : Fin n ↦ monomial (cycleEdgeExp n i) (1 : k)) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    rcases (cycleGraph_adj_iff_add_one (by omega) u v).mp hadj with rfl | rfl
    · refine ⟨u, ?_⟩
      rw [X, X, monomial_mul_monomial, mul_one, ← cycleEdgeExp_def]
    · refine ⟨v, ?_⟩
      rw [mul_comm, X, X, monomial_mul_monomial, mul_one, ← cycleEdgeExp_def]
  · rintro ⟨i, rfl⟩
    refine ⟨i, i + 1, (cycleGraph_adj_iff_add_one (by omega) i (i + 1)).mpr (Or.inl rfl), ?_⟩
    rw [X, X, monomial_mul_monomial, mul_one, ← cycleEdgeExp_def]

/-- Canonical bijection `Fin n ≃ minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)` for
`3 ≤ n` and `[CommRing k] [Nontrivial k]`. -/
noncomputable def cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k) :=
  minimalMonomialGenEquivOfAntichain (cycleEdgeExp_injective hn)
    (cycleEdgeExp_pairwise_not_le hn) (edgeIdeal_cycleGraph_eq_span k hn)

/-- Definitional unfolding of `cycleGenEquiv`. -/
lemma cycleGenEquiv_def (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ} (hn : 3 ≤ n) :
    cycleGenEquiv k hn = minimalMonomialGenEquivOfAntichain (cycleEdgeExp_injective hn)
      (cycleEdgeExp_pairwise_not_le hn) (edgeIdeal_cycleGraph_eq_span k hn) := by
  rw [cycleGenEquiv]

/-- Underlying monomial of `cycleGenEquiv k hn i`. -/
@[simp] theorem coe_cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    (hn : 3 ≤ n) (i : Fin n) :
    (cycleGenEquiv k hn i : MvPolynomial (Fin n) k) = monomial (cycleEdgeExp n i) (1 : k) := by
  rw [cycleGenEquiv_def, coe_minimalMonomialGenEquivOfAntichain]

/-- Exponent tuple `genExp (cycleGenEquiv k hn i)` equals `cycleEdgeExp n i`. -/
@[simp] theorem genExp_cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    (hn : 3 ≤ n) (i : Fin n) :
    genExp (cycleGenEquiv k hn i) = cycleEdgeExp n i := by
  rw [cycleGenEquiv_def, genExp_minimalMonomialGenEquivOfAntichain]

/-- For `3 ≤ n`, `edgeIdeal k (cycleGraph n)` has exactly `n` minimal monomial generators. -/
theorem card_minimalMonomialGenFinset_cycleGraph (k : Type*) [CommRing k] [Nontrivial k]
    {n : ℕ} (hn : 3 ≤ n) :
    (minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)).card = n := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_congr (cycleGenEquiv k hn).symm

end MinimalGenerators

/-! ### 2. Vertex Covers, Cell LCMs, and Bridges on `cycleGraph n` -/

section CoversAndBridges

/-- Vertex set covered by a subset `S : Finset (Fin n)` of edges `{i, i + 1}` of
`cycleGraph n`. -/
def cycleCover (n : ℕ) [NeZero n] (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.image (· + 1)

/-- Definitional unfolding of `cycleCover`. -/
lemma cycleCover_def (n : ℕ) [NeZero n] (S : Finset (Fin n)) :
    cycleCover n S = S ∪ S.image (· + 1) := by
  rw [cycleCover]

/-- Membership characterization for `cycleCover n S`. -/
@[simp] theorem mem_cycleCover_iff {n : ℕ} [NeZero n] {S : Finset (Fin n)} {v : Fin n} :
    v ∈ cycleCover n S ↔ v ∈ S ∨ v - 1 ∈ S := by
  rw [cycleCover_def, Finset.mem_union, Finset.mem_image]
  refine or_congr_right ⟨?_, fun hv ↦ ⟨v - 1, hv, sub_add_cancel v 1⟩⟩
  rintro ⟨i, hi, rfl⟩
  simpa only [add_sub_cancel_right] using hi

/-- Coordinate evaluation of `cellLcmExp` for a cell `S.map (cycleGenEquiv k hn).toEmbedding`. -/
theorem cellLcmExp_map_cycleGenEquiv_apply (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n)) (v : Fin n) :
    cellLcmExp (S.map (cycleGenEquiv k hn).toEmbedding) v =
      if v ∈ cycleCover n S then 1 else 0 := by
  let e := cycleGenEquiv k hn
  let α : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun w ↦ if w ∈ cycleCover n S then 1 else 0
  have hα_apply : ∀ w : Fin n, α w = if w ∈ cycleCover n S then 1 else 0 := fun w ↦ rfl
  have hle : cellLcmExp (S.map e.toEmbedding) ≤ α := by
    rw [cellLcmExp_def, Finset.sup_le_iff]
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
    intro w
    change (genExp (cycleGenEquiv k hn i)) w ≤ α w
    rw [genExp_cycleGenEquiv, cycleEdgeExp_apply (by omega), hα_apply]
    split_ifs with hw1 hw2
    · exact le_rfl
    · exfalso
      apply hw2
      rw [mem_cycleCover_iff]
      rcases hw1 with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (by simpa only [add_sub_cancel_right] using hi)
    · exact Nat.zero_le _
    · exact le_rfl
  have hge : α ≤ cellLcmExp (S.map e.toEmbedding) := by
    intro w
    rw [hα_apply]
    split_ifs with hw
    · rw [mem_cycleCover_iff] at hw
      rcases hw with hw | hw
      · have hmem : e w ∈ S.map e.toEmbedding := Finset.mem_map.mpr ⟨w, hw, rfl⟩
        have hsup := Finset.le_sup (f := genExp) hmem w
        rw [← cellLcmExp_def] at hsup
        change genExp (cycleGenEquiv k hn w) w ≤ _ at hsup
        rw [genExp_cycleGenEquiv, cycleEdgeExp_apply (by omega),
          ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inl rfl))] at hsup
        exact hsup
      · have hmem : e (w - 1) ∈ S.map e.toEmbedding := Finset.mem_map.mpr ⟨w - 1, hw, rfl⟩
        have hsup := Finset.le_sup (f := genExp) hmem w
        rw [← cellLcmExp_def] at hsup
        change genExp (cycleGenEquiv k hn (w - 1)) w ≤ _ at hsup
        rw [genExp_cycleGenEquiv, cycleEdgeExp_apply (by omega),
          ite_eq_left_iff.mpr
            fun h' ↦ False.elim (h' (Or.inr (sub_add_cancel w 1).symm))] at hsup
        exact hsup
    · exact Nat.zero_le _
  exact (le_antisymm (hle v) (hge v)).trans (hα_apply v)

/-- Two cells of `edgeIdeal k (cycleGraph n)` (`3 ≤ n`) have equal `cellLcmExp` iff their edge
subsets have the same `cycleCover`. -/
theorem cellLcmExp_map_cycleGenEquiv_eq_iff (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (S T : Finset (Fin n)) :
    cellLcmExp (S.map (cycleGenEquiv k hn).toEmbedding) =
        cellLcmExp (T.map (cycleGenEquiv k hn).toEmbedding) ↔
      cycleCover n S = cycleCover n T := by
  constructor
  · intro h
    ext v
    have hv := congrArg (fun f : Fin n →₀ ℕ ↦ f v) h
    rw [cellLcmExp_map_cycleGenEquiv_apply, cellLcmExp_map_cycleGenEquiv_apply] at hv
    by_cases hS : v ∈ cycleCover n S <;> by_cases hT : v ∈ cycleCover n T <;>
      simp [hS, hT] at hv ⊢
  · intro h
    ext v
    rw [cellLcmExp_map_cycleGenEquiv_apply, cellLcmExp_map_cycleGenEquiv_apply, h]

/-- Two cells of `edgeIdeal k (cycleGraph n)` (`3 ≤ n`) have equal `cellLcm` iff their edge
subsets have the same `cycleCover`. -/
theorem cellLcm_map_cycleGenEquiv_eq_iff (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (S T : Finset (Fin n)) :
    cellLcm (S.map (cycleGenEquiv k hn).toEmbedding) =
        cellLcm (T.map (cycleGenEquiv k hn).toEmbedding) ↔
      cycleCover n S = cycleCover n T := by
  rw [cellLcm_eq_cellLcm_iff, cellLcmExp_map_cycleGenEquiv_eq_iff]

/-- Combinatorial bridge set of an edge subset `S ⊆ Fin n`: edges `i ∈ S` whose predecessor
`i - 1` and successor `i + 1` both belong to `S`. -/
def cycleBridges (n : ℕ) [NeZero n] (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun i ↦ i - 1 ∈ S ∧ i + 1 ∈ S

/-- Definitional unfolding of `cycleBridges`. -/
lemma cycleBridges_def (n : ℕ) [NeZero n] (S : Finset (Fin n)) :
    cycleBridges n S = S.filter fun i ↦ i - 1 ∈ S ∧ i + 1 ∈ S := by
  rw [cycleBridges]

/-- Membership characterization for `cycleBridges n S`. -/
@[simp] theorem mem_cycleBridges_iff {n : ℕ} [NeZero n] {S : Finset (Fin n)} {i : Fin n} :
    i ∈ cycleBridges n S ↔ i ∈ S ∧ i - 1 ∈ S ∧ i + 1 ∈ S := by
  rw [cycleBridges_def, Finset.mem_filter]

/-- Every element of `cycleBridges n S` belongs to `S`. -/
theorem cycleBridges_subset (n : ℕ) [NeZero n] (S : Finset (Fin n)) : cycleBridges n S ⊆ S := by
  rw [cycleBridges_def]
  exact Finset.filter_subset _ S

private lemma map_erase_cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    (hn : 3 ≤ n)
    [inst : DecidableEq (minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k))]
    (S : Finset (Fin n)) (i : Fin n) :
    (S.map (cycleGenEquiv k hn).toEmbedding).erase (cycleGenEquiv k hn i) =
      (S.erase i).map (cycleGenEquiv k hn).toEmbedding := by
  ext m
  simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hm_ne, j, hj, rfl⟩
    exact ⟨j, ⟨fun hji ↦ hm_ne (hji ▸ rfl), hj⟩, rfl⟩
  · rintro ⟨j, ⟨hji, hj⟩, rfl⟩
    exact ⟨fun heq ↦ hji ((cycleGenEquiv k hn).injective heq), j, hj, rfl⟩

/-- **Combinatorial bridge characterization for `cycleGraph n` (`3 ≤ n`)**: for `i ∈ S`, the
edge `i` is a bridge of `S.map (cycleGenEquiv k hn).toEmbedding` iff `i - 1 ∈ S ∧ i + 1 ∈ S`. -/
theorem cycleGenEquiv_mem_cellBridges_iff (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    cycleGenEquiv k hn i ∈
        cellBridges ((cycleGraph n).edgeIdeal k) (S.map (cycleGenEquiv k hn).toEmbedding) ↔
      i - 1 ∈ S ∧ i + 1 ∈ S := by
  classical
  rw [mem_cellBridges_iff, isCellBridge_iff_dvd, map_erase_cycleGenEquiv, coe_dvd_cellLcm_iff,
    genExp_cycleGenEquiv]
  refine (and_iff_right (Finset.mem_map.mpr ⟨i, hi, rfl⟩)).trans ?_
  have hle_iff : cycleEdgeExp n i ≤
      cellLcmExp ((S.erase i).map (cycleGenEquiv k hn).toEmbedding) ↔
      i ∈ cycleCover n (S.erase i) ∧ i + 1 ∈ cycleCover n (S.erase i) := by
    constructor
    · intro hle
      have hi0 := hle i
      have hi1 := hle (i + 1)
      rw [cycleEdgeExp_apply (by omega) i i,
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inl rfl)),
        cellLcmExp_map_cycleGenEquiv_apply] at hi0
      rw [cycleEdgeExp_apply (by omega) i (i + 1),
        ite_eq_left_iff.mpr fun h' ↦ False.elim (h' (Or.inr rfl)),
        cellLcmExp_map_cycleGenEquiv_apply] at hi1
      split_ifs at hi0 with h0 <;> split_ifs at hi1 with h1 <;> first | exact ⟨h0, h1⟩ | omega
    · rintro ⟨h0, h1⟩ v
      rw [cycleEdgeExp_apply (by omega) i v, cellLcmExp_map_cycleGenEquiv_apply]
      split_ifs with hv hc
      · exact le_rfl
      · rcases hv with rfl | rfl
        · exact False.elim (hc h0)
        · exact False.elim (hc h1)
      · exact Nat.zero_le _
      · exact le_rfl
  rw [hle_iff, mem_cycleCover_iff, mem_cycleCover_iff, Finset.mem_erase, Finset.mem_erase,
    Finset.mem_erase, Finset.mem_erase]
  simp only [ne_self_iff_false, false_and, false_or, or_false, add_sub_cancel_right]
  refine and_congr ?_ ?_
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨fin_sub_one_ne_self (by omega) i, h⟩⟩
  · exact ⟨fun h ↦ h.2, fun h ↦ ⟨fin_add_one_ne_self (by omega) i, h⟩⟩

/-- Exact image formula relating `cellBridges` and `cycleBridges` (`3 ≤ n`). -/
theorem cellBridges_map_cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) (S : Finset (Fin n)) :
    cellBridges ((cycleGraph n).edgeIdeal k) (S.map (cycleGenEquiv k hn).toEmbedding) =
      (cycleBridges n S).map (cycleGenEquiv k hn).toEmbedding := by
  ext m
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hm
    have hsub := cellBridges_subset _ _ hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hsub
    exact ⟨i, mem_cycleBridges_iff.mpr
      ⟨hi, (cycleGenEquiv_mem_cellBridges_iff k hn hi).mp hm⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hiS, hbr⟩ := mem_cycleBridges_iff.mp hi
    exact (cycleGenEquiv_mem_cellBridges_iff k hn hiS).mpr hbr

/-- Any subset `S : Finset (Fin n)` (`3 ≤ n`) with a cycle bridge has cardinality at least `3`. -/
theorem three_le_card_of_cycleBridges_nonempty {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty) : 3 ≤ S.card := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨hbS, hbm, hbp⟩ := mem_cycleBridges_iff.mp hb
  have hsub : ({b - 1, b, b + 1} : Finset (Fin n)) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({b - 1, b, b + 1} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (fin_add_one_ne_self (by omega) b).symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fin_sub_one_ne_self (by omega) b, (fin_add_one_ne_sub_one hn b).symm⟩
  exact hcard3 ▸ Finset.card_le_card hsub

/-- Erasing a bridge `i ∈ cycleBridges n S` preserves `cycleCover n S`. -/
theorem cycleCover_erase_of_mem_cycleBridges {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ cycleBridges n S) :
    cycleCover n (S.erase i) = cycleCover n S := by
  obtain ⟨_, him, hip⟩ := mem_cycleBridges_iff.mp hi
  ext v
  rw [mem_cycleCover_iff, mem_cycleCover_iff, Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> [exact Or.inl hv; exact Or.inr hv]
  · rintro (hv | hv)
    · by_cases hvi : v = i
      · subst hvi; exact Or.inr ⟨fin_sub_one_ne_self (by omega) v, him⟩
      · exact Or.inl ⟨hvi, hv⟩
    · by_cases hv1 : v - 1 = i
      · have hveq : v = i + 1 := eq_add_of_sub_eq hv1
        subst hveq; exact Or.inl ⟨fin_add_one_ne_self (by omega) i, hip⟩
      · exact Or.inr ⟨hv1, hv⟩

end CoversAndBridges

/-! ### 3. Combinatorial Bridge-Friendliness and Equivalence with `IsBridgeFriendly` -/

section CombinatorialBridgeFriendliness

/-- Smallest combinatorial bridge of `S : Finset (Fin n)` with respect to `ord₀`. -/
def cycleSmallestBridge (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n)) (S : Finset (Fin n))
    (h : (cycleBridges n S).Nonempty) : Fin n :=
  @Finset.min' _ ord₀ (cycleBridges n S) h

/-- Definitional unfolding of `cycleSmallestBridge`. -/
lemma cycleSmallestBridge_def (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n))
    (S : Finset (Fin n)) (h : (cycleBridges n S).Nonempty) :
    cycleSmallestBridge n ord₀ S h = @Finset.min' _ ord₀ (cycleBridges n S) h := by
  rw [cycleSmallestBridge]

/-- `cycleSmallestBridge n ord₀ S h` belongs to `cycleBridges n S`. -/
theorem cycleSmallestBridge_mem_cycleBridges (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty) :
    cycleSmallestBridge n ord₀ S h ∈ cycleBridges n S := by
  rw [cycleSmallestBridge_def]
  exact @Finset.min'_mem _ ord₀ (cycleBridges n S) h

/-- `cycleSmallestBridge n ord₀ S h` belongs to `S`. -/
theorem cycleSmallestBridge_mem (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty) :
    cycleSmallestBridge n ord₀ S h ∈ S :=
  cycleBridges_subset n S (cycleSmallestBridge_mem_cycleBridges n ord₀ h)

/-- `cycleSmallestBridge n ord₀ S h` is `≤` every bridge of `S` under `ord₀`. -/
theorem cycleSmallestBridge_le (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty) {i : Fin n}
    (hi : i ∈ cycleBridges n S) :
    @LE.le _ ord₀.toLE (cycleSmallestBridge n ord₀ S h) i := by
  rw [cycleSmallestBridge_def]
  let _ := ord₀
  exact @Finset.min'_le _ ord₀ (cycleBridges n S) i hi

/-- Characterization of `cycleSmallestBridge n ord₀ S h = b`. -/
theorem cycleSmallestBridge_eq_iff (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty) {b : Fin n} :
    cycleSmallestBridge n ord₀ S h = b ↔
      b ∈ cycleBridges n S ∧ ∀ i ∈ cycleBridges n S, @LE.le _ ord₀.toLE b i := by
  rw [cycleSmallestBridge_def]
  let _ := ord₀
  exact @Finset.min'_eq_iff _ ord₀ (cycleBridges n S) h b

/-- Pure combinatorial bridge-friendliness of a linear order `ord₀` on the edges `Fin n` of
`cycleGraph n`. -/
def IsCycleBridgeFriendlyOrder (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n)) : Prop :=
  ∀ ⦃S S' T : Finset (Fin n)⦄
    (h : (cycleBridges n S).Nonempty) (h' : (cycleBridges n S').Nonempty),
    S.erase (cycleSmallestBridge n ord₀ S h) = T →
    S'.erase (cycleSmallestBridge n ord₀ S' h') = T →
    @LT.lt _ ord₀.toLT (cycleSmallestBridge n ord₀ S' h')
      (cycleSmallestBridge n ord₀ S h) →
    ∃ Stilde : Finset (Fin n), ∃ htilde : (cycleBridges n Stilde).Nonempty,
      Stilde.erase (cycleSmallestBridge n ord₀ Stilde htilde) = S

/-- Definitional unfolding of `IsCycleBridgeFriendlyOrder`. -/
lemma isCycleBridgeFriendlyOrder_def (n : ℕ) [NeZero n] (ord₀ : LinearOrder (Fin n)) :
    IsCycleBridgeFriendlyOrder n ord₀ = (∀ ⦃S S' T : Finset (Fin n)⦄
      (h : (cycleBridges n S).Nonempty) (h' : (cycleBridges n S').Nonempty),
      S.erase (cycleSmallestBridge n ord₀ S h) = T →
      S'.erase (cycleSmallestBridge n ord₀ S' h') = T →
      @LT.lt _ ord₀.toLT (cycleSmallestBridge n ord₀ S' h')
        (cycleSmallestBridge n ord₀ S h) →
      ∃ Stilde : Finset (Fin n), ∃ htilde : (cycleBridges n Stilde).Nonempty,
        Stilde.erase (cycleSmallestBridge n ord₀ Stilde htilde) = S) := by
  rw [IsCycleBridgeFriendlyOrder]

/-- Characterization of `IsCycleBridgeFriendlyOrder`. -/
theorem isCycleBridgeFriendlyOrder_iff {n : ℕ} [NeZero n] {ord₀ : LinearOrder (Fin n)} :
    IsCycleBridgeFriendlyOrder n ord₀ ↔ ∀ ⦃S S' T : Finset (Fin n)⦄
      (h : (cycleBridges n S).Nonempty) (h' : (cycleBridges n S').Nonempty),
      S.erase (cycleSmallestBridge n ord₀ S h) = T →
      S'.erase (cycleSmallestBridge n ord₀ S' h') = T →
      @LT.lt _ ord₀.toLT (cycleSmallestBridge n ord₀ S' h')
        (cycleSmallestBridge n ord₀ S h) →
      ∃ Stilde : Finset (Fin n), ∃ htilde : (cycleBridges n Stilde).Nonempty,
        Stilde.erase (cycleSmallestBridge n ord₀ Stilde htilde) = S := by
  rw [isCycleBridgeFriendlyOrder_def]

/-- Pure combinatorial bridge-friendliness of the cycle graph `cycleGraph n`. -/
def IsCycleBridgeFriendly (n : ℕ) [NeZero n] : Prop :=
  ∃ ord₀ : LinearOrder (Fin n), IsCycleBridgeFriendlyOrder n ord₀

/-- Definitional unfolding of `IsCycleBridgeFriendly`. -/
lemma isCycleBridgeFriendly_def (n : ℕ) [NeZero n] :
    IsCycleBridgeFriendly n =
      ∃ ord₀ : LinearOrder (Fin n), IsCycleBridgeFriendlyOrder n ord₀ := by
  rw [IsCycleBridgeFriendly]

/-- Characterization of `IsCycleBridgeFriendly`. -/
theorem isCycleBridgeFriendly_iff {n : ℕ} [NeZero n] :
    IsCycleBridgeFriendly n ↔
      ∃ ord₀ : LinearOrder (Fin n), IsCycleBridgeFriendlyOrder n ord₀ := by
  rw [isCycleBridgeFriendly_def]

private lemma smallestBridge_congr {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ₁ σ₂ : TaylorCell I} (heq : σ₁ = σ₂)
    (h₁ : (cellBridges I σ₁).Nonempty) (h₂ : (cellBridges I σ₂).Nonempty) :
    smallestBridge ord σ₁ h₁ = smallestBridge ord σ₂ h₂ := by
  subst heq; rfl

/-- Proof-irrelevance congruence for `cycleSmallestBridge` along set equality `S₁ = S₂`. -/
lemma cycleSmallestBridge_congr {n : ℕ} [NeZero n] (ord₀ : LinearOrder (Fin n))
    {S₁ S₂ : Finset (Fin n)} (heq : S₁ = S₂)
    (h₁ : (cycleBridges n S₁).Nonempty) (h₂ : (cycleBridges n S₂).Nonempty) :
    cycleSmallestBridge n ord₀ S₁ h₁ = cycleSmallestBridge n ord₀ S₂ h₂ := by
  subst heq; rfl

private lemma smallestBridge_map_cycleGenEquiv (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (ord₀ : LinearOrder (Fin n))
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)))
    (hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquiv k hn a) (cycleGenEquiv k hn b))
    {S : Finset (Fin n)} (h : (cycleBridges n S).Nonempty)
    (h' : (cellBridges ((cycleGraph n).edgeIdeal k)
      (S.map (cycleGenEquiv k hn).toEmbedding)).Nonempty) :
    smallestBridge ord (S.map (cycleGenEquiv k hn).toEmbedding) h' =
      cycleGenEquiv k hn (cycleSmallestBridge n ord₀ S h) := by
  let _ := ord₀
  rw [smallestBridge_eq_iff]
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rw [cellBridges_map_cycleGenEquiv]
    exact Finset.mem_map.mpr ⟨_, cycleSmallestBridge_mem_cycleBridges n ord₀ h, rfl⟩
  · rw [cellBridges_map_cycleGenEquiv] at hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    exact (hord _ _).mp (cycleSmallestBridge_le n ord₀ h hj)

private lemma mem_bmCandidateEdges_map_iff (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (ord₀ : LinearOrder (Fin n))
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)))
    (hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquiv k hn a) (cycleGenEquiv k hn b))
    (S T : Finset (Fin n)) :
    (S.map (cycleGenEquiv k hn).toEmbedding, T.map (cycleGenEquiv k hn).toEmbedding) ∈
        bmCandidateEdges ord Set.univ ↔
      ∃ h : (cycleBridges n S).Nonempty, S.erase (cycleSmallestBridge n ord₀ S h) = T := by
  classical
  rw [mem_bmCandidateEdges_pair_iff_erase]
  refine ⟨fun ⟨_, _, h', heq⟩ ↦ ?_, fun ⟨h, heq⟩ ↦ ?_⟩
  · have h : (cycleBridges n S).Nonempty := by
      obtain ⟨m, hm⟩ := h'
      rw [cellBridges_map_cycleGenEquiv] at hm
      obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hm
      exact ⟨i, hi⟩
    refine ⟨h, ?_⟩
    rw [smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord h h', map_erase_cycleGenEquiv] at heq
    exact (Finset.map_injective (cycleGenEquiv k hn).toEmbedding heq).symm
  · have h' : (cellBridges ((cycleGraph n).edgeIdeal k)
        (S.map (cycleGenEquiv k hn).toEmbedding)).Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨cycleGenEquiv k hn i, by
        rw [cellBridges_map_cycleGenEquiv]; exact Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
    refine ⟨trivial, trivial, h', ?_⟩
    rw [smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord h h', map_erase_cycleGenEquiv, heq]

private lemma isBridgeFriendlyOrder_iff_of_le_iff (k : Type*) [CommRing k] [Nontrivial k]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ord₀ : LinearOrder (Fin n))
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph n).edgeIdeal k)))
    (hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquiv k hn a) (cycleGenEquiv k hn b)) :
    IsBridgeFriendlyOrder ((cycleGraph n).edgeIdeal k) ord ↔
      IsCycleBridgeFriendlyOrder n ord₀ := by
  let e := cycleGenEquiv k hn
  have hlt_iff : ∀ a b : Fin n, @LT.lt _ ord₀.toLT a b ↔ @LT.lt _ ord.toLT (e a) (e b) := by
    intro a b
    have hlt1 : @LT.lt _ ord₀.toLT a b ↔
        @LE.le _ ord₀.toLE a b ∧ ¬ @LE.le _ ord₀.toLE b a :=
      @lt_iff_le_not_ge _ ord₀.toPreorder a b
    have hlt2 : @LT.lt _ ord.toLT (e a) (e b) ↔
        @LE.le _ ord.toLE (e a) (e b) ∧ ¬ @LE.le _ ord.toLE (e b) (e a) :=
      @lt_iff_le_not_ge _ ord.toPreorder (e a) (e b)
    rw [hlt1, hlt2, hord a b, hord b a]
  have hmap_symm : ∀ σ : TaylorCell ((cycleGraph n).edgeIdeal k),
      (σ.map e.symm.toEmbedding).map e.toEmbedding = σ := fun σ ↦ by
    rw [Finset.map_map]; ext m; simp
  rw [isCycleBridgeFriendlyOrder_iff]
  constructor
  · intro hBF S S' T h h' hST hS'T hlt
    have hσ : (cellBridges ((cycleGraph n).edgeIdeal k) (S.map e.toEmbedding)).Nonempty :=
      ⟨e h.choose, by
        rw [cellBridges_map_cycleGenEquiv]
        exact Finset.mem_map.mpr ⟨_, h.choose_spec, rfl⟩⟩
    have hσ' : (cellBridges ((cycleGraph n).edgeIdeal k) (S'.map e.toEmbedding)).Nonempty :=
      ⟨e h'.choose, by
        rw [cellBridges_map_cycleGenEquiv]
        exact Finset.mem_map.mpr ⟨_, h'.choose_spec, rfl⟩⟩
    have hc1 := (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord S T).mpr ⟨h, hST⟩
    have hc2 := (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord S' T).mpr ⟨h', hS'T⟩
    have hlt' : @LT.lt _ ord.toLT (smallestBridge ord (S'.map e.toEmbedding) hσ')
        (smallestBridge ord (S.map e.toEmbedding) hσ) := by
      rw [smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord h hσ,
        smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord h' hσ']
      exact (hlt_iff _ _).mp hlt
    obtain ⟨σtilde, htilde⟩ := hBF hσ hσ' hc1 hc2 hlt'
    rw [← hmap_symm σtilde] at htilde
    obtain ⟨ht, heq⟩ := (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord _ S).mp htilde
    exact ⟨σtilde.map e.symm.toEmbedding, ht, heq⟩
  · intro hBF σ σ' τ hσ hσ' hc1 hc2 hlt
    rw [← hmap_symm σ, ← hmap_symm τ] at hc1
    rw [← hmap_symm σ', ← hmap_symm τ] at hc2
    obtain ⟨hS, hST⟩ := (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord _ _).mp hc1
    obtain ⟨hS', hS'T⟩ := (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord _ _).mp hc2
    have hσ1 : (cellBridges ((cycleGraph n).edgeIdeal k)
        ((σ.map e.symm.toEmbedding).map e.toEmbedding)).Nonempty := by rwa [hmap_symm]
    have hσ'1 : (cellBridges ((cycleGraph n).edgeIdeal k)
        ((σ'.map e.symm.toEmbedding).map e.toEmbedding)).Nonempty := by rwa [hmap_symm]
    have hlt_eq1 := smallestBridge_congr ord (hmap_symm σ) hσ1 hσ
    have hlt_eq2 := smallestBridge_congr ord (hmap_symm σ') hσ'1 hσ'
    have hlt' : @LT.lt _ ord₀.toLT
        (cycleSmallestBridge n ord₀ (σ'.map e.symm.toEmbedding) hS')
        (cycleSmallestBridge n ord₀ (σ.map e.symm.toEmbedding) hS) := by
      rw [hlt_iff, ← smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord hS hσ1,
        ← smallestBridge_map_cycleGenEquiv k hn ord₀ ord hord hS' hσ'1, hlt_eq1, hlt_eq2]
      exact hlt
    obtain ⟨Stilde, htilde, heq⟩ := hBF hS hS' hST hS'T hlt'
    refine ⟨Stilde.map e.toEmbedding, ?_⟩
    rw [← hmap_symm σ]
    exact (mem_bmCandidateEdges_map_iff k hn ord₀ ord hord Stilde _).mpr ⟨htilde, heq⟩

/-- Order-level bridge-friendliness equivalence for `linearOrderOfEquiv (cycleGenEquiv k hn)`. -/
theorem isBridgeFriendlyOrder_linearOrderOfEquiv_cycleGenEquiv_iff (k : Type*) [CommRing k]
    [Nontrivial k] {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ord₀ : LinearOrder (Fin n)) :
    IsBridgeFriendlyOrder ((cycleGraph n).edgeIdeal k)
        (@linearOrderOfEquiv _ _ ord₀ (cycleGenEquiv k hn)) ↔
      IsCycleBridgeFriendlyOrder n ord₀ := by
  let _ := ord₀
  exact isBridgeFriendlyOrder_iff_of_le_iff k hn ord₀
    (@linearOrderOfEquiv _ _ ord₀ (cycleGenEquiv k hn))
    (fun a b ↦ (@linearOrderOfEquiv_apply_le_iff _ _ ord₀ (cycleGenEquiv k hn) a b).symm)

/-- **Ring-independent reduction of bridge-friendliness for cycle edge ideals**:
`IsBridgeFriendly ((cycleGraph n).edgeIdeal k) ↔ IsCycleBridgeFriendly n` for any `3 ≤ n` and any
`[CommRing k] [Nontrivial k]`. -/
theorem isBridgeFriendly_cycleGraph_iff (k : Type*) [CommRing k] [Nontrivial k] {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) :
    IsBridgeFriendly ((cycleGraph n).edgeIdeal k) ↔ IsCycleBridgeFriendly n := by
  rw [isCycleBridgeFriendly_iff]
  constructor
  · rintro ⟨ord, hBF⟩
    let _ := ord
    let ord₀ := @linearOrderOfEquiv _ _ ord (cycleGenEquiv k hn).symm
    refine ⟨ord₀, (isBridgeFriendlyOrder_iff_of_le_iff k hn ord₀ ord fun a b ↦ ?_).mp hBF⟩
    exact @linearOrderOfEquiv_le_iff _ _ ord (cycleGenEquiv k hn).symm a b
  · rintro ⟨ord₀, hBF⟩
    exact ⟨@linearOrderOfEquiv _ _ ord₀ (cycleGenEquiv k hn),
      (isBridgeFriendlyOrder_linearOrderOfEquiv_cycleGenEquiv_iff k hn ord₀).mpr hBF⟩

end CombinatorialBridgeFriendliness

end Papers.arxiv_2307_03633
