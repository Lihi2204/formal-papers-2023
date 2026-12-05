module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2310_02747.MaxIndepSets

/-!
# Vertex-Isoperimetric Inequalities in Discrete Tori of Odd Sidelength

This module formalizes the vertex-isoperimetric inequalities for subsets of vertex classes (and
unions of pairwise non-adjacent vertex classes) in $\mathbb{Z}_m^n$ for odd $m \ge 3$, together
with the complement counterexample in $\mathbb{Z}_3^n$, from Sections 1 and 5 of Patrick Arras and
Felix Joos, *Independent Sets in Discrete Tori of Odd Sidelength* (`arXiv:2310.02747`), proved
under standard Lean axioms.

## Main declarations

- **Slice neighborhood estimates**: `sliceFinset_relNeighborFinset_classSet_add_card_ge`,
  `sliceFinset_relNeighborFinset_classSet_sub_card_ge`.
- **Circular mean bounds**: `circular_mean_bounds_sub`, `circular_mean_bounds_add`.
- **Concave multiset minimization**: `extremalConcaveMultiset`, `extremalConcaveMultiset_def`,
  `card_extremalConcaveMultiset`, `mem_extremalConcaveMultiset`, `sum_extremalConcaveMultiset`,
  `map_sum_extremalConcaveMultiset`, `sum_concaveOn_ge_extremal`, `sum_concaveOn_fin_ge_extremal`.
- **Vertex-isoperimetric inequalities**: `card_relNeighborFinset_classSet_add_ge`,
  `card_relNeighborFinset_classSet_sub_ge`, `card_extNeighborFinset_biUnion_classSet_ge`.
- **Complement counterexample in $\mathbb{Z}_3^n$**: `isoperimetry_compl_counterexample`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Sections 1 and 5:
- `\label{lem: slice-est}` (`L780–787`): `sliceFinset_relNeighborFinset_classSet_add_card_ge`,
  `sliceFinset_relNeighborFinset_classSet_sub_card_ge`.
- `\label{lem: circular}` (`L799–801`): `circular_mean_bounds_sub`, `circular_mean_bounds_add`.
- `\label{lem: concavity}` (`L818–820`): `extremalConcaveMultiset`, `sum_concaveOn_ge_extremal`,
  `sum_concaveOn_fin_ge_extremal`.
- `\label{thm: isoperimetry}` (`L257–264`, proof `L828–895`):
  `card_relNeighborFinset_classSet_add_ge`, `card_relNeighborFinset_classSet_sub_ge`.
- `\label{cor: isoperimetry-more-classes}` (`L899–906`):
  `card_extNeighborFinset_biUnion_classSet_ge`.
- Section 5 counterexample (`L934–936`): `isoperimetry_compl_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Slice Neighborhood Estimates and Negation Symmetry -/

section SliceEstimates

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a (a + 1) := by
  rcases m with _ | _ | k <;> first | omega | (rw [SimpleGraph.cycleGraph_adj]; right; simp)

private lemma cycleGraph_adj_sub_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) :
    (SimpleGraph.cycleGraph m).Adj a (a - 1) := by
  rcases m with _ | _ | k <;> first | omega | (rw [SimpleGraph.cycleGraph_adj]; left; simp)

private lemma fin_add_one_ne {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) : a + 1 ≠ a := fun h ↦ by
  have hv := congrArg Fin.val (by rw [← add_sub_cancel_left a 1, h, sub_self] : (1 : Fin m) = 0)
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_sub_one_ne {m : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) : a - 1 ≠ a :=
  fun h ↦ fin_add_one_ne hm (a - 1) (by simpa using h.symm)

private lemma neg_fin_snoc {m n : ℕ} (u : Fin n → Fin m) (q : Fin m) :
    -(Fin.snoc u q : Fin (n + 1) → Fin m) = Fin.snoc (-u) (-q) := by
  ext i; cases i using Fin.lastCases <;> simp

private lemma adj_neg_discreteTorus_iff {m n : ℕ} {u v : Fin n → Fin m} :
    (discreteTorus m n).Adj (-u) (-v) ↔ (discreteTorus m n).Adj u v := by
  simp only [discreteTorus_adj]; refine exists_congr fun j ↦
    and_congr ?_ (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by simp)
  rcases m with _ | _ | k; · exact (u j).elim0
  · simp [SimpleGraph.cycleGraph_one_adj]
  · simp only [SimpleGraph.cycleGraph_adj, Pi.neg_apply]
    rw [show -u j - -v j = v j - u j by abel, show -v j - -u j = u j - v j by abel, or_comm]

private lemma map_neg_relNeighborFinset_classSet {m n : ℕ} [NeZero m] (r : Fin m)
    (A : Finset (Fin n → Fin m)) :
    (relNeighborFinset (discreteTorus m n) A (classSet m n r)).map
        (Equiv.neg (Fin n → Fin m)).toEmbedding =
      relNeighborFinset (discreteTorus m n)
        (A.map (Equiv.neg (Fin n → Fin m)).toEmbedding) (classSet m n (-r)) := by
  classical
  ext v; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.neg_apply,
    mem_relNeighborFinset, mem_classSet]
  refine ⟨fun ⟨w, ⟨⟨u, huA, hadj⟩, hwA, hwr⟩, hw⟩ ↦ ?_,
    fun ⟨⟨u', ⟨u, huA, hu'⟩, hadj⟩, hvA, hvr⟩ ↦ ?_⟩
  · subst hw; exact ⟨⟨-u, ⟨u, huA, rfl⟩, adj_neg_discreteTorus_iff.mpr hadj⟩,
      fun ⟨u', hu'A, hu'eq⟩ ↦ hwA (neg_inj.mp hu'eq ▸ hu'A), by simp [hwr]⟩
  · subst hu'; exact ⟨-v, ⟨⟨u, huA, (@adj_neg_discreteTorus_iff m n u (-v)).mp
      (by simpa using hadj)⟩, fun h ↦ hvA ⟨-v, h, neg_neg v⟩,
      by rw [vertexClass_neg, hvr, neg_neg]⟩, neg_neg v⟩

/-- Slice-wise lower bound on the relative neighborhood in the `+1` class. -/
lemma sliceFinset_relNeighborFinset_classSet_add_card_ge {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (p q : Fin m) {A : Finset (Fin (n + 1) → Fin m)}
    (hA : A ⊆ classSet m (n + 1) p) :
    max (relNeighborFinset (discreteTorus m n) (sliceFinset A q)
        (classSet m n (p - q + 1))).card (sliceFinset A (q - 1)).card ≤
      (sliceFinset (relNeighborFinset (discreteTorus m (n + 1)) A
        (classSet m (n + 1) (p + 1))) q).card := by
  refine max_le (Finset.card_le_card fun v hv ↦ ?_) (Finset.card_le_card fun v hv ↦ ?_)
  · obtain ⟨⟨u, huq, hadj⟩, hvq, hvc⟩ := (mem_relNeighborFinset _ _ _ v).mp hv
    rw [mem_sliceFinset] at huq hvq; rw [mem_sliceFinset, mem_relNeighborFinset, mem_classSet]
    exact ⟨⟨Fin.snoc u q, huq, ((torusSliceIso m n q).symm.map_adj_iff).mpr hadj⟩, hvq,
      by rw [vertexClass_snoc, mem_classSet.mp hvc]; abel⟩
  · rw [mem_sliceFinset] at hv
    have hsc : vertexClass (Fin.snoc v q) = p + 1 := by
      have hvc := mem_classSet.mp (hA hv); rw [vertexClass_snoc] at hvc ⊢; rw [← hvc]; abel
    rw [mem_sliceFinset, mem_relNeighborFinset, mem_classSet]
    refine ⟨⟨Fin.snoc v (q - 1), hv, discreteTorus_adj.mpr ⟨Fin.last n,
      by simpa [sub_add_cancel] using cycleGraph_adj_add_one hm (q - 1), fun i hi ↦ ?_⟩⟩,
      fun hm' ↦ fin_add_one_ne hm p (hsc.symm.trans (mem_classSet.mp (hA hm'))), hsc⟩
    cases i using Fin.lastCases with | last => exact (hi rfl).elim | cast _ => simp

/-- Slice-wise lower bound on the relative neighborhood in the `-1` class. -/
lemma sliceFinset_relNeighborFinset_classSet_sub_card_ge {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (p q : Fin m) {A : Finset (Fin (n + 1) → Fin m)}
    (hA : A ⊆ classSet m (n + 1) p) :
    max (relNeighborFinset (discreteTorus m n) (sliceFinset A q)
        (classSet m n (p - q - 1))).card (sliceFinset A (q + 1)).card ≤
      (sliceFinset (relNeighborFinset (discreteTorus m (n + 1)) A
        (classSet m (n + 1) (p - 1))) q).card := by
  let negE := (Equiv.neg (Fin (n + 1) → Fin m)).toEmbedding
  have hB : A.map negE ⊆ classSet m (n + 1) (-p) := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact mem_classSet.mpr (by simp [negE, mem_classSet.mp (hA hu)])
  have hslice : ∀ (S : Finset (Fin (n + 1) → Fin m)) (r : Fin m),
      sliceFinset (S.map negE) (-r) =
        (sliceFinset S r).map (Equiv.neg (Fin n → Fin m)).toEmbedding := fun S r ↦ by
    ext v; simp only [mem_sliceFinset, Finset.mem_map, negE, Equiv.coe_toEmbedding]
    simp only [Equiv.neg_apply]
    exact ⟨fun ⟨w, hw, hws⟩ ↦ ⟨-v, by rwa [show Fin.snoc (-v) r = w by
        rw [← neg_neg w, hws, neg_fin_snoc, neg_neg]], neg_neg v⟩,
      fun ⟨u, hu, huv⟩ ↦ ⟨Fin.snoc u r, hu, by rw [← huv, neg_fin_snoc u r]⟩⟩
  have hadd := sliceFinset_relNeighborFinset_classSet_add_card_ge hm (-p) (-q) hB
  rwa [show -p - -q + 1 = -(p - q - 1) by abel, show -q - 1 = -(q + 1) by abel,
    show -p + 1 = -(p - 1) by abel, hslice A q,
    ← map_neg_relNeighborFinset_classSet (p - q - 1) (sliceFinset A q), Finset.card_map,
    hslice A (q + 1), Finset.card_map, ← map_neg_relNeighborFinset_classSet (p - 1) A,
    hslice _ q, Finset.card_map] at hadd

end SliceEstimates

/-! ### 2. Circular Mean Bounds -/

section CircularBounds

private lemma sum_cast_fin_eq {m : ℕ} [NeZero m] :
    (∑ r : Fin m, (r.1 : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (show 2 * (∑ r : Fin m, r.1) = m * (m - 1) by
    rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ r) m, mul_comm, Finset.sum_range_id_mul_two])
  push_cast [Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)] at h; linarith

private lemma circular_mean_le {m : ℕ} [NeZero m] {δ : ℝ} {α : Fin m → ℝ}
    (hstep : ∀ q : Fin m, α (q - 1) ≤ α q + δ) (q : Fin m) :
    (∑ i : Fin m, α i) / (m : ℝ) - ((m : ℝ) - 1) / 2 * δ ≤ α q := by
  have hback : ∀ r : ℕ, α (q - Fin.ofNat m r) ≤ α q + (r : ℝ) * δ := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show q - Fin.ofNat m (r + 1) = (q - Fin.ofNat m r) - 1 by
        rw [show Fin.ofNat m (r + 1) = Fin.ofNat m r + 1 from
          Fin.ext (by simp [Fin.val_add, Nat.add_mod])]; abel]
      calc α ((q - Fin.ofNat m r) - 1) ≤ α (q - Fin.ofNat m r) + δ := hstep _
        _ ≤ α q + ((r + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
  have hsum : ∑ i : Fin m, α i ≤ (m : ℝ) * (α q + ((m : ℝ) - 1) / 2 * δ) := calc
    ∑ i : Fin m, α i = ∑ r : Fin m, α (q - r) :=
      (Fintype.sum_equiv (Equiv.subLeft q) _ _ fun _ ↦ rfl).symm
    _ ≤ ∑ r : Fin m, (α q + (r.1 : ℝ) * δ) :=
      Finset.sum_le_sum fun r _ ↦ by simpa [Fin.ofNat_val_eq_self] using hback r.1
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, sum_cast_fin_eq]; ring
  linarith [(div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos m) : (0 : ℝ) < m)).mpr
    (hsum.trans_eq (mul_comm _ _))]

/-- Circular mean deviation bounds under a backward difference hypothesis. -/
lemma circular_mean_bounds_sub {m : ℕ} [NeZero m] {δ : ℝ} {α : Fin m → ℝ}
    (hstep : ∀ q : Fin m, α (q - 1) ≤ α q + δ) (q : Fin m) :
    (∑ i : Fin m, α i) / (m : ℝ) - ((m : ℝ) - 1) / 2 * δ ≤ α q ∧
      α q ≤ (∑ i : Fin m, α i) / (m : ℝ) + ((m : ℝ) - 1) / 2 * δ := by
  let β : Fin m → ℝ := fun r ↦ -α (-r)
  have hstep' : ∀ r : Fin m, β (r - 1) ≤ β r + δ := fun r ↦ by
    have h := hstep (-r + 1); dsimp only [β]
    rw [show -(r - 1) = -r + 1 by abel]; rw [show -r + 1 - 1 = -r by abel] at h; linarith
  have hsumβ : ∑ i : Fin m, β i = -∑ i : Fin m, α i := by
    simp only [β, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun _ ↦ rfl)
  have hub := circular_mean_le hstep' (-q)
  rw [hsumβ, neg_div] at hub; dsimp only [β] at hub; rw [neg_neg] at hub
  exact ⟨circular_mean_le hstep q, by linarith⟩

/-- Circular mean deviation bounds under a forward difference hypothesis. -/
lemma circular_mean_bounds_add {m : ℕ} [NeZero m] {δ : ℝ} {α : Fin m → ℝ}
    (hstep : ∀ q : Fin m, α (q + 1) ≤ α q + δ) (q : Fin m) :
    (∑ i : Fin m, α i) / (m : ℝ) - ((m : ℝ) - 1) / 2 * δ ≤ α q ∧
      α q ≤ (∑ i : Fin m, α i) / (m : ℝ) + ((m : ℝ) - 1) / 2 * δ := by
  let α' : Fin m → ℝ := fun r ↦ α (-r)
  have hstep' : ∀ r : Fin m, α' (r - 1) ≤ α' r + δ := fun r ↦ by
    dsimp only [α']; rw [show -(r - 1) = -r + 1 by abel]; exact hstep (-r)
  have hsum : ∑ i : Fin m, α' i = ∑ i : Fin m, α i :=
    Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun _ ↦ rfl
  simpa [α', hsum] using circular_mean_bounds_sub hstep' (-q)

end CircularBounds

/-! ### 3. Concave Multiset Minimization -/

section ConcaveMinimization

/-- Extremal multiset on `[a, b]` of cardinality `m` achieving the minimum sum of a concave
function subject to sum `m * (a + b) / 2`. -/
noncomputable def extremalConcaveMultiset (a b : ℝ) (m : ℕ) : Multiset ℝ :=
  Multiset.replicate (m / 2) a + Multiset.replicate (m / 2) b +
    Multiset.replicate (m % 2) ((a + b) / 2)

/-- Definitional unfolding of `extremalConcaveMultiset`. -/
lemma extremalConcaveMultiset_def (a b : ℝ) (m : ℕ) :
    extremalConcaveMultiset a b m = Multiset.replicate (m / 2) a +
      Multiset.replicate (m / 2) b + Multiset.replicate (m % 2) ((a + b) / 2) := by
  rw [extremalConcaveMultiset]

lemma card_extremalConcaveMultiset (a b : ℝ) (m : ℕ) :
    (extremalConcaveMultiset a b m).card = m := by
  rw [extremalConcaveMultiset_def]; simp only [Multiset.card_add, Multiset.card_replicate]; omega

lemma mem_extremalConcaveMultiset {a b : ℝ} (hab : a ≤ b) (m : ℕ) {x : ℝ}
    (hx : x ∈ extremalConcaveMultiset a b m) : x ∈ Set.Icc a b := by
  rw [extremalConcaveMultiset_def, Multiset.mem_add, Multiset.mem_add] at hx
  rcases hx with (hx | hx) | hx <;> rw [Multiset.eq_of_mem_replicate hx]
  exacts [⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩, ⟨by linarith, by linarith⟩]

lemma sum_extremalConcaveMultiset (a b : ℝ) (m : ℕ) :
    (extremalConcaveMultiset a b m).sum = (m : ℝ) * ((a + b) / 2) := by
  rw [extremalConcaveMultiset_def]; simp only [Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, (by exact_mod_cast (Nat.div_add_mod m 2).symm :
      (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ))]; ring

lemma map_sum_extremalConcaveMultiset (a b : ℝ) (m : ℕ) (g : ℝ → ℝ) :
    ((extremalConcaveMultiset a b m).map g).sum = ((m / 2 : ℕ) : ℝ) * g a +
      ((m / 2 : ℕ) : ℝ) * g b + ((m % 2 : ℕ) : ℝ) * g ((a + b) / 2) := by
  rw [extremalConcaveMultiset_def]; simp [Multiset.map_add, Multiset.sum_add, nsmul_eq_mul]

private lemma concaveOn_push_apart {a b : ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    {x y ε : ℝ} (hxy : x ≤ y) (hε : 0 ≤ ε)
    (hxε : x - ε ∈ Set.Icc a b) (hyε : y + ε ∈ Set.Icc a b) :
    g (x - ε) + g (y + ε) ≤ g x + g y := by
  rcases eq_or_lt_of_le hε with rfl | _; · simp
  have hd : 0 < (y + ε) - (x - ε) := by linarith
  let t := ε / ((y + ε) - (x - ε))
  have ht0 : 0 ≤ t := div_nonneg hε hd.le
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) hd.le)
  have h1 := hg.2 hxε hyε h1t0 ht0 (by ring); have h2 := hg.2 hxε hyε ht0 h1t0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [show (1 - t) * (x - ε) + t * (y + ε) = x by dsimp only [t]; field_simp [hd.ne']; ring] at h1
  rw [show t * (x - ε) + (1 - t) * (y + ε) = y by dsimp only [t]; field_simp [hd.ne']; ring] at h2
  linarith

private lemma multiset_icc_decomp {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) (X : Multiset ℝ)
    (hmem : ∀ x ∈ X, x ∈ Set.Icc a b) :
    X.card = X.count a + X.count b + (X.filter fun x ↦ a < x ∧ x < b).card ∧
      X.sum = (X.count a : ℝ) * a + (X.count b : ℝ) * b +
        (X.filter fun x ↦ a < x ∧ x < b).sum ∧
      (X.map g).sum = (X.count a : ℝ) * g a + (X.count b : ℝ) * g b +
        ((X.filter fun x ↦ a < x ∧ x < b).map g).sum := by
  classical
  induction X using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hmem x (Multiset.mem_cons_self x s)
    obtain ⟨ihc, ihs, ihg⟩ := ih fun y hy ↦ hmem y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    rcases eq_or_lt_of_le hx.1 with hax_eq | hax
    · have hnot : ¬ (a < x ∧ x < b) := fun h ↦ lt_irrefl a (hax_eq ▸ h.1)
      rw [Multiset.filter_cons_of_neg (p := fun z ↦ a < z ∧ z < b) s hnot, ← hax_eq]
      simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hab.ne']
      push_cast; exact ⟨by omega, by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · have hnot : ¬ (a < x ∧ x < b) := fun h ↦ lt_irrefl b (hxb_eq ▸ h.2)
        rw [Multiset.filter_cons_of_neg (p := fun z ↦ a < z ∧ z < b) s hnot, hxb_eq]
        simp only [Multiset.count_cons_of_ne hab.ne, Multiset.count_cons_self]
        push_cast; exact ⟨by omega, by linarith, by linarith⟩
      · rw [Multiset.filter_cons_of_pos (p := fun z ↦ a < z ∧ z < b) s ⟨hax, hxb⟩]
        simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons,
          Multiset.count_cons_of_ne hax.ne, Multiset.count_cons_of_ne hxb.ne']
        exact ⟨by omega, by linarith, by linarith⟩

/-- Concave multiset minimization on $[a, b]$. -/
theorem sum_concaveOn_ge_extremal {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) {m : ℕ} (X : Multiset ℝ) (hcard : X.card = m)
    (hmem : ∀ x ∈ X, x ∈ Set.Icc a b) (hsum : X.sum = (m : ℝ) * ((a + b) / 2)) :
    ((m / 2 : ℕ) : ℝ) * g a + ((m / 2 : ℕ) : ℝ) * g b +
        ((m % 2 : ℕ) : ℝ) * g ((a + b) / 2) ≤ (X.map g).sum := by
  classical
  suffices H : ∀ (k : ℕ) (X : Multiset ℝ), (X.filter fun x ↦ a < x ∧ x < b).card = k →
      X.card = m → (∀ x ∈ X, x ∈ Set.Icc a b) → X.sum = (m : ℝ) * ((a + b) / 2) →
      ((m / 2 : ℕ) : ℝ) * g a + ((m / 2 : ℕ) : ℝ) * g b +
        ((m % 2 : ℕ) : ℝ) * g ((a + b) / 2) ≤ (X.map g).sum from H _ X rfl hcard hmem hsum
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X hk hcard hmem hsum
    by_cases hk2 : k < 2
    · obtain ⟨hc, hs, hgs⟩ := multiset_icc_decomp hab g X hmem
      set k₁ := X.count a; set k₂ := X.count b
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hI0 : (X.filter fun x ↦ a < x ∧ x < b) = 0 := Multiset.card_eq_zero.mp hk
        rw [hI0, Multiset.sum_zero, add_zero] at hs
        rw [hI0, Multiset.map_zero, Multiset.sum_zero, add_zero] at hgs
        have hsum0 : (k₁ : ℝ) * a + k₂ * b = ((k₁ + k₂ : ℕ) : ℝ) * ((a + b) / 2) := by
          rw [← hs, hsum, show m = k₁ + k₂ by omega]
        have hk_eq : k₁ = k₂ := Nat.cast_injective (R := ℝ) <| (mul_eq_zero.mp (by
          push_cast at hsum0; linarith : ((k₂ : ℝ) - k₁) * (b - a) = 0)).elim
          (fun h ↦ by linarith) (fun h ↦ by exfalso; linarith)
        rw [show m / 2 = k₁ by omega, show m % 2 = 0 by omega, hgs, hk_eq]; simp
      · obtain ⟨c, hIc⟩ := Multiset.card_eq_one.mp hk
        obtain ⟨_, hac, hcb⟩ := Multiset.mem_filter.mp (hIc ▸ Multiset.mem_singleton_self c)
        rw [hIc, Multiset.sum_singleton] at hs
        rw [hIc, Multiset.map_singleton, Multiset.sum_singleton] at hgs
        have hsum' : (k₁ : ℝ) * a + k₂ * b + c = ((k₁ + k₂ + 1 : ℕ) : ℝ) * ((a + b) / 2) := by
          rw [← hs, hsum, show m = k₁ + k₂ + 1 by omega]
        have hk_eq : k₁ = k₂ := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
            exact_mod_cast Int.one_le_abs (by omega : ((k₁ : ℤ) - k₂) ≠ 0)
          have hcdiff : c - (a + b) / 2 = ((k₁ : ℝ) - k₂) * ((b - a) / 2) := by
            push_cast at hsum'; linarith
          have hlt : |c - (a + b) / 2| < (b - a) / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          rw [hcdiff, abs_mul, abs_of_pos (by linarith : 0 < (b - a) / 2)] at hlt; nlinarith
        have hc_eq : c = (a + b) / 2 := by rw [hk_eq] at hsum'; push_cast at hsum'; linarith
        rw [show m / 2 = k₁ by omega, show m % 2 = 1 by omega, hgs, hk_eq, hc_eq]; simp
    · let I := X.filter fun x ↦ a < x ∧ x < b
      obtain ⟨x, hxI⟩ := Multiset.exists_mem_of_ne_zero
        (Multiset.card_pos.mp (by dsimp only [I]; rw [hk]; omega : 0 < I.card))
      have hI_er : (I.erase x).card = k - 1 := by
        rw [Multiset.card_erase_of_mem hxI, Nat.pred_eq_sub_one]; dsimp only [I]; rw [hk]
      obtain ⟨y, hyI_er⟩ := Multiset.exists_mem_of_ne_zero
        (Multiset.card_pos.mp (by omega : 0 < (I.erase x).card))
      obtain ⟨hxX, hax, hxb⟩ := Multiset.mem_filter.mp hxI
      obtain ⟨_, hay, hyb⟩ := Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hyI_er)
      let X' := (X.erase x).erase y
      have hX2 : x ::ₘ y ::ₘ X' = X := by
        rw [Multiset.cons_erase (Multiset.mem_of_le (Multiset.erase_le_erase x
          (Multiset.filter_le _ X)) hyI_er), Multiset.cons_erase hxX]
      obtain ⟨x₁, y₁, hx₁y₁, ⟨hax₁, hx₁b⟩, ⟨hay₁, hy₁b⟩, hXR⟩ : ∃ x₁ y₁, x₁ ≤ y₁ ∧
          (a < x₁ ∧ x₁ < b) ∧ (a < y₁ ∧ y₁ < b) ∧ x₁ ::ₘ y₁ ::ₘ X' = X :=
        (le_total x y).elim (fun h ↦ ⟨x, y, h, ⟨hax, hxb⟩, ⟨hay, hyb⟩, hX2⟩)
          (fun h ↦ ⟨y, x, h, ⟨hay, hyb⟩, ⟨hax, hxb⟩, by rw [Multiset.cons_swap, hX2]⟩)
      let ε := min (x₁ - a) (b - y₁); have hε : 0 < ε := lt_min (by linarith) (by linarith)
      let u := x₁ - ε; let v := y₁ + ε
      have hu : u ∈ Set.Icc a b := ⟨by linarith [min_le_left (x₁ - a) (b - y₁)], by linarith⟩
      have hv : v ∈ Set.Icc a b := ⟨by linarith, by linarith [min_le_right (x₁ - a) (b - y₁)]⟩
      have hY_lt : ((u ::ₘ v ::ₘ X').filter fun z ↦ a < z ∧ z < b).card < k := by
        have hI_sub : (X'.filter fun z ↦ a < z ∧ z < b).card = k - 2 := by
          have h := congrArg (fun S : Multiset ℝ ↦ (S.filter fun z ↦ a < z ∧ z < b).card) hXR
          rw [Multiset.filter_cons_of_pos _ ⟨hax₁, hx₁b⟩, Multiset.filter_cons_of_pos _
            ⟨hay₁, hy₁b⟩, Multiset.card_cons, Multiset.card_cons, hk] at h; omega
        rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.card_add, Multiset.card_add]
        have : (if a < u ∧ u < b then ({u} : Multiset ℝ) else 0).card +
            (if a < v ∧ v < b then ({v} : Multiset ℝ) else 0).card ≤ 1 := by
          rcases min_cases (x₁ - a) (b - y₁) with ⟨_, _⟩ | ⟨_, _⟩ <;>
            [rw [show u = a by dsimp [u, ε]; linarith];
             rw [show v = b by dsimp [v, ε]; linarith]] <;> (simp; split_ifs <;> simp)
        omega
      refine (ih _ hY_lt (u ::ₘ v ::ₘ X') rfl (by rw [← hcard, ← hXR]; simp) (fun z hz ↦ by
        simp only [Multiset.mem_cons] at hz; rcases hz with rfl | rfl | hzR
        exacts [hu, hv, hmem z (hXR ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hzR))])
        (by rw [← hsum, ← hXR]; simp only [Multiset.sum_cons, u, v]; ring)).trans ?_
      have := concaveOn_push_apart hg hx₁y₁ hε.le hu hv
      rw [← hXR]; simp only [Multiset.map_cons, Multiset.sum_cons]; linarith

/-- Concave minimization over `Fin m → ℝ`. -/
lemma sum_concaveOn_fin_ge_extremal {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) {m : ℕ} (f : Fin m → ℝ)
    (hmem : ∀ i : Fin m, f i ∈ Set.Icc a b)
    (hsum : ∑ i : Fin m, f i = (m : ℝ) * ((a + b) / 2)) :
    ((m / 2 : ℕ) : ℝ) * g a + ((m / 2 : ℕ) : ℝ) * g b +
        ((m % 2 : ℕ) : ℝ) * g ((a + b) / 2) ≤ ∑ i : Fin m, g (f i) := by
  let X : Multiset ℝ := Finset.univ.val.map f
  simpa [X, Multiset.map_map, Function.comp_def, Finset.sum] using
    sum_concaveOn_ge_extremal hab hg X (by simp [X])
      (fun x hx ↦ by rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩; exact hmem i)
      (by simpa [X, Finset.sum] using hsum)

end ConcaveMinimization

/-! ### 4. Isoperimetric Inequality -/

section IsoperimetricTheorem

private lemma card_le_card_relNeighborFinset_classSet_add {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (hn : 1 ≤ n) (p : Fin m) {A : Finset (Fin n → Fin m)}
    (hA : A ⊆ classSet m n p) :
    A.card ≤ (relNeighborFinset (discreteTorus m n) A (classSet m n (p + 1))).card := by
  let j₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → Fin m) → (Fin n → Fin m) := fun v ↦ Function.update v j₀ (v j₀ + 1)
  refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun u _ v _ huv ↦ funext fun j ↦ ?_)
  · have hfc : vertexClass (f v) = p + 1 := by
      dsimp only [f]; rw [vertexClass_update, mem_classSet.mp (hA hv)]; abel
    rw [Finset.mem_coe, mem_relNeighborFinset, mem_classSet]
    exact ⟨⟨v, hv, discreteTorus_adj.mpr ⟨j₀,
      by dsimp only [f]; rw [Function.update_self]; exact cycleGraph_adj_add_one hm (v j₀),
      fun i hi ↦ (Function.update_of_ne hi _ v).symm⟩⟩,
      fun hm' ↦ fin_add_one_ne hm p (hfc.symm.trans (mem_classSet.mp (hA hm'))), hfc⟩
  · by_cases hj : j = j₀
    · exact hj ▸ by simpa [f] using congrFun huv j₀
    · simpa [f, Function.update_of_ne hj] using congrFun huv j

private lemma concaveOn_mul_one_sub (a b : ℝ) :
    ConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ x * (1 - x)) :=
  ⟨convex_Icc a b, fun x _ y _ s t _ _ hst ↦ by
    simp only [smul_eq_mul]; rw [← sub_nonneg,
      show (s * x + t * y) * (1 - (s * x + t * y)) - (s * (x * (1 - x)) + t * (y * (1 - y))) =
        s * t * (x - y) ^ 2 + (1 - (s + t)) * (s * x ^ 2 + t * y ^ 2) by ring, hst, sub_self,
      zero_mul, add_zero]; positivity⟩

private lemma sqrt_div_succ_le (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  refine Real.sqrt_le_iff.mpr
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)), ?_⟩
  rw [← sub_nonneg, show (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 - (k : ℝ) / ((k : ℝ) + 1) =
    1 / (4 * ((k : ℝ) + 1) ^ 2) by field_simp [hn_pos.ne']; ring]; positivity

private lemma sqrt_div_succ_div_sqrt_eq (C : ℝ) (hC : 0 < C) (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) / Real.sqrt (C * (k : ℝ)) =
      1 / Real.sqrt (C * ((k : ℝ) + 1)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul hC.le, Real.sqrt_mul hC.le]
  field_simp [(Real.sqrt_pos.mpr hk_pos).ne']

/-- Vertex-isoperimetric inequality on a single vertex class $\mathcal{E}_m^n(p)$ toward
$\mathcal{E}_m^n(p + 1)$. -/
theorem card_relNeighborFinset_classSet_add_ge {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) (hn : 1 ≤ n) (p : Fin m) {A : Finset (Fin n → Fin m)}
    (hA : A ⊆ classSet m n p) :
    let ℓ := m / 2
    let α : ℝ := (A.card : ℝ) / (m : ℝ) ^ (n - 1)
    (A.card : ℝ) * (1 + (1 - α) / Real.sqrt ((ℓ : ℝ) ^ 3 * m * n)) ≤
      ((relNeighborFinset (discreteTorus m n) A (classSet m n (p + 1))).card : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; clear hn
  induction k generalizing p with
  | zero =>
    dsimp only; rw [Nat.add_sub_cancel]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (by simpa [card_classSet (le_refl 1)] using Finset.card_le_card hA) with h0 | h1
    · simp [h0]
    · have htriv : (1 : ℝ) ≤ ((relNeighborFinset (discreteTorus m 1) A
          (classSet m 1 (p + 1))).card : ℝ) := by
        exact_mod_cast h1 ▸ card_le_card_relNeighborFinset_classSet_add hm (le_refl 1) p hA
      rw [h1]; simpa using htriv
  | succ k ih =>
    intro ℓ α₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_eq : m = 2 * ℓ + 1 := by rcases hodd with ⟨r, rfl⟩; dsimp only [ℓ]; omega
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by dsimp only [ℓ]; omega : 1 ≤ ℓ)
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos k
    have hC_pos : (0 : ℝ) < (ℓ : ℝ) ^ 3 * m := by positivity
    by_cases hA0 : A.card = 0; · simp [hA0]
    by_cases hA_full : A.card = m ^ (k + 1)
    · have hα1 : α₀ = 1 := by
        dsimp only [α₀]; rw [Nat.add_sub_cancel, hA_full]; push_cast
        exact div_self (pow_pos hm_pos (k + 1)).ne'
      rw [hα1, sub_self, zero_div, add_zero, mul_one]
      exact_mod_cast card_le_card_relNeighborFinset_classSet_add hm (by omega) p hA
    have hα0_lt : α₀ < 1 := by
      have hle : A.card ≤ m ^ (k + 1) := by
        have h := Finset.card_le_card hA; rwa [card_classSet (by omega), Nat.add_sub_cancel] at h
      dsimp only [α₀]; rw [Nat.add_sub_cancel, div_lt_one (pow_pos hm_pos (k + 1))]
      exact_mod_cast lt_of_le_of_ne hle hA_full
    let δ : ℝ := (m : ℝ) * α₀ * (1 - α₀) / Real.sqrt ((ℓ : ℝ) ^ 3 * m * (k + 2))
    have hδ_pos : 0 < δ := by
      have hα0_pos : 0 < α₀ := by
        dsimp only [α₀]; rw [Nat.add_sub_cancel]
        have : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0); positivity
      dsimp only [δ]; have : 0 < 1 - α₀ := sub_pos.mpr hα0_lt; positivity
    let α : Fin m → ℝ := fun q ↦ ((sliceFinset A q).card : ℝ) / (m : ℝ) ^ k
    let N := relNeighborFinset (discreteTorus m (k + 2)) A (classSet m (k + 2) (p + 1))
    have hslice_sub : ∀ q : Fin m, sliceFinset A q ⊆ classSet m (k + 1) (p - q) := fun q u hu ↦ by
      rw [mem_sliceFinset] at hu; have hp := mem_classSet.mp (hA hu)
      rw [vertexClass_snoc] at hp; exact mem_classSet.mpr (eq_sub_of_add_eq hp)
    have hcard_sum : (∑ q : Fin m, ((sliceFinset A q).card : ℝ)) = (A.card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_sliceFinset A).symm
    have hα_sum : ∑ q : Fin m, α q = (m : ℝ) * α₀ := by
      dsimp only [α, α₀]; rw [← Finset.sum_div, hcard_sum, Nat.add_sub_cancel, pow_succ']
      field_simp [hm_pos.ne', hpow_pos.ne']
    have hN_sum : (N.card : ℝ) = ∑ q : Fin m, ((sliceFinset N q).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_sliceFinset N
    have hk2_cast : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    by_cases hcase : ∃ q₀ : Fin m, α q₀ + δ ≤ α (q₀ - 1)
    · obtain ⟨q₀, hq₀⟩ := hcase
      have hslice_q₀ : ((sliceFinset A q₀).card : ℝ) + δ * (m : ℝ) ^ k ≤
          ((sliceFinset N q₀).card : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hq₀ hpow_pos.le; dsimp only [α] at h
        rw [add_mul, div_mul_cancel₀ _ hpow_pos.ne', div_mul_cancel₀ _ hpow_pos.ne'] at h
        have hle : ((sliceFinset A (q₀ - 1)).card : ℝ) ≤ ((sliceFinset N q₀).card : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans
            (sliceFinset_relNeighborFinset_classSet_add_card_ge hm p q₀ hA)
        exact h.trans hle
      have hslice_other : ∀ q : Fin m, ((sliceFinset A q).card : ℝ) ≤
          ((sliceFinset N q).card : ℝ) := fun q ↦ by
        exact_mod_cast (card_le_card_relNeighborFinset_classSet_add hm (by omega) (p - q)
          (hslice_sub q)).trans ((le_max_left _ _).trans
            (sliceFinset_relNeighborFinset_classSet_add_card_ge hm p q hA))
      have htarget : (A.card : ℝ) * (1 + (1 - α₀) / Real.sqrt ((ℓ : ℝ) ^ 3 * m * (k + 2))) =
          (A.card : ℝ) + δ * (m : ℝ) ^ k := by
        dsimp only [δ, α₀]; rw [Nat.add_sub_cancel, pow_succ']
        field_simp [hm_pos.ne', hpow_pos.ne']
      change _ ≤ (N.card : ℝ); rw [hN_sum, hk2_cast, htarget,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀),
        show (A.card : ℝ) + δ * (m : ℝ) ^ k = (((sliceFinset A q₀).card : ℝ) + δ * (m : ℝ) ^ k) +
          ∑ q ∈ Finset.univ.erase q₀, ((sliceFinset A q).card : ℝ) by
        rw [← hcard_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q₀)]; ring]
      exact add_le_add hslice_q₀ (Finset.sum_le_sum fun q _ ↦ hslice_other q)
    · push Not at hcase
      let g : ℝ → ℝ := fun x ↦ x * (1 - x)
      let S1 := Real.sqrt ((ℓ : ℝ) ^ 3 * m * (k + 1))
      have hm_real : (m : ℝ) = 2 * (ℓ : ℝ) + 1 := by exact_mod_cast hm_eq
      have hconc := sum_concaveOn_fin_ge_extremal (by linarith [mul_pos hℓ_pos hδ_pos] :
        α₀ - ℓ * δ < α₀ + ℓ * δ) (concaveOn_mul_one_sub _ _) α (fun q ↦ by
          have hb := circular_mean_bounds_sub (fun r ↦ (hcase r).le) q
          rwa [show (∑ i : Fin m, α i) / (m : ℝ) = α₀ by
            rw [hα_sum, mul_div_cancel_left₀ _ hm_pos.ne'],
            show ((m : ℝ) - 1) / 2 = (ℓ : ℝ) by linarith] at hb) (by rw [hα_sum]; ring)
      rw [show m / 2 = ℓ by omega, show m % 2 = 1 by omega,
        show (α₀ - ℓ * δ + (α₀ + ℓ * δ)) / 2 = α₀ by ring, Nat.cast_one,
        show (ℓ : ℝ) * ((α₀ - ℓ * δ) * (1 - (α₀ - ℓ * δ))) + (ℓ : ℝ) *
          ((α₀ + ℓ * δ) * (1 - (α₀ + ℓ * δ))) + 1 * (α₀ * (1 - α₀)) =
          (m : ℝ) * g α₀ - 2 * (ℓ : ℝ) ^ 3 * δ ^ 2 by dsimp only [g]; rw [hm_real]; ring] at hconc
      have h_err : (m : ℝ) * g α₀ - 2 * (ℓ : ℝ) ^ 3 * δ ^ 2 =
          (m : ℝ) * g α₀ * (1 - 2 * g α₀ / ((k : ℝ) + 2)) := by
        rw [show δ ^ 2 = ((m : ℝ) * g α₀) ^ 2 / ((ℓ : ℝ) ^ 3 * m * ((k : ℝ) + 2)) by
          dsimp only [δ, g]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring]
        field_simp [hC_pos.ne', hm_pos.ne', (by positivity : (k : ℝ) + 2 ≠ 0)]
      have h_sqrt_bd : Real.sqrt (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) ≤
          1 - 2 * g α₀ / ((k : ℝ) + 2) := by
        have hg_le : g α₀ ≤ 1 / 4 := by dsimp only [g]; nlinarith [sq_nonneg (α₀ - 1 / 2)]
        have h1 := sqrt_div_succ_le (k + 1) (by omega)
        have hdiv : 2 * g α₀ / ((k : ℝ) + 2) ≤ 1 / (2 * ((k : ℝ) + 2)) :=
          (div_div (1 : ℝ) 2 ((k : ℝ) + 2)) ▸
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        rw [show (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 by push_cast; ring] at h1 ⊢; linarith
      have hg_nn : 0 ≤ (m : ℝ) * g α₀ := by
        have : 0 ≤ α₀ := by dsimp only [α₀]; positivity
        have : 0 ≤ 1 - α₀ := sub_nonneg.mpr hα0_lt.le; dsimp only [g]; positivity
      have h_ih_sum : ∑ q : Fin m, ((sliceFinset A q).card : ℝ) * (1 + (1 - α q) / S1) ≤
          (N.card : ℝ) := by
        rw [hN_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
        have hih := ih (p - q) (hslice_sub q); dsimp only at hih
        rw [Nat.add_sub_cancel] at hih; push_cast at hih
        have hle : ((relNeighborFinset (discreteTorus m (k + 1)) (sliceFinset A q)
            (classSet m (k + 1) (p - q + 1))).card : ℝ) ≤ ((sliceFinset N q).card : ℝ) := by
          exact_mod_cast (le_max_left _ _).trans
            (sliceFinset_relNeighborFinset_classSet_add_card_ge hm p q hA)
        exact hih.trans hle
      have h_lhs_sum : ∑ q : Fin m, ((sliceFinset A q).card : ℝ) * (1 + (1 - α q) / S1) =
          (A.card : ℝ) + ((m : ℝ) ^ k / S1) * ∑ q : Fin m, g (α q) := by
        have hterm : ∀ q : Fin m, ((sliceFinset A q).card : ℝ) * (1 + (1 - α q) / S1) =
            ((sliceFinset A q).card : ℝ) + ((m : ℝ) ^ k / S1) * g (α q) := fun q ↦ by
          rw [show ((sliceFinset A q).card : ℝ) = α q * (m : ℝ) ^ k by
            dsimp only [α]; rw [div_mul_cancel₀ _ hpow_pos.ne']]; dsimp only [g]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcard_sum]
      have h_final_alg : (A.card : ℝ) + ((m : ℝ) ^ k / S1) *
            ((m : ℝ) * g α₀ * Real.sqrt (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1))) =
          (A.card : ℝ) * (1 + (1 - α₀) / Real.sqrt ((ℓ : ℝ) ^ 3 * m * (k + 2))) := by
        have hsq := sqrt_div_succ_div_sqrt_eq ((ℓ : ℝ) ^ 3 * m) hC_pos (k + 1) (by omega)
        have hA_eq : (A.card : ℝ) = α₀ * ((m : ℝ) * (m : ℝ) ^ k) := by
          dsimp only [α₀]; rw [Nat.add_sub_cancel, pow_succ',
            div_mul_cancel₀ _ (mul_pos hm_pos hpow_pos).ne']
        dsimp only [S1]; push_cast at hsq ⊢
        rw [show (A.card : ℝ) + ((m : ℝ) ^ k / Real.sqrt ((ℓ : ℝ) ^ 3 * m * ((k : ℝ) + 1))) *
              ((m : ℝ) * g α₀ * Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 1 + 1))) =
            (A.card : ℝ) + ((m : ℝ) * (m : ℝ) ^ k * g α₀) *
              (Real.sqrt (((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) /
                Real.sqrt ((ℓ : ℝ) ^ 3 * m * ((k : ℝ) + 1))) by ring, hsq,
          show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        dsimp only [g]; rw [hA_eq]; ring
      change _ ≤ (N.card : ℝ); rw [hk2_cast, ← h_final_alg]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h_sqrt_bd
        hg_nn).trans (h_err ▸ hconc)) (div_nonneg hpow_pos.le (Real.sqrt_nonneg _))) _).trans
        (h_lhs_sum ▸ h_ih_sum)

/-- Vertex-isoperimetric inequality on a single vertex class $\mathcal{E}_m^n(p)$ toward
$\mathcal{E}_m^n(p - 1)$. -/
theorem card_relNeighborFinset_classSet_sub_ge {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) (hn : 1 ≤ n) (p : Fin m) {A : Finset (Fin n → Fin m)}
    (hA : A ⊆ classSet m n p) :
    let ℓ := m / 2
    let α : ℝ := (A.card : ℝ) / (m : ℝ) ^ (n - 1)
    (A.card : ℝ) * (1 + (1 - α) / Real.sqrt ((ℓ : ℝ) ^ 3 * m * n)) ≤
      ((relNeighborFinset (discreteTorus m n) A (classSet m n (p - 1))).card : ℝ) := by
  let B : Finset (Fin n → Fin m) := A.map (Equiv.neg _).toEmbedding
  have hB : B ⊆ classSet m n (-p) := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact mem_classSet.mpr (by simp [mem_classSet.mp (hA hu)])
  have hrelB : (relNeighborFinset (discreteTorus m n) B (classSet m n (-p + 1))).card =
      (relNeighborFinset (discreteTorus m n) A (classSet m n (p - 1))).card := by
    rw [show -p + 1 = -(p - 1) by abel]
    dsimp only [B]; rw [← map_neg_relNeighborFinset_classSet (p - 1) A, Finset.card_map]
  simpa only [B, Finset.card_map, hrelB] using
    card_relNeighborFinset_classSet_add_ge hm hodd hn (-p) hB

end IsoperimetricTheorem

/-! ### 5. Multiple Independent Classes -/

section MultipleClasses

private lemma cycleGraph_indepSet_exists_double_gap {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) {P : Finset (Fin m)}
    (hP : (SimpleGraph.cycleGraph m).IsIndepSet (P : Set (Fin m))) :
    ∃ r : Fin m, r ∉ P ∧ r + 1 ∉ P := by
  let e := (Equiv.subRight (1 : Fin m)).toEmbedding
  have hP_le : 2 * P.card ≤ m := by
    have hd : Disjoint P (P.map e) := Finset.disjoint_left.mpr fun v hv hv' ↦ by
      rcases Finset.mem_map.mp hv' with ⟨w, hw, hvw⟩
      exact hP hv (eq_add_of_sub_eq (show w - 1 = v from hvw) ▸ hw)
        (fin_add_one_ne hm v).symm (cycleGraph_adj_add_one hm v)
    have h := Finset.card_le_univ (P ∪ P.map e)
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Fintype.card_fin] at h; omega
  let C := Finset.univ \ P
  have hm_eq : m = 2 * (m / 2) + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  obtain ⟨r, hrC, hrC'⟩ := Finset.not_disjoint_iff.mp fun hd ↦ by
    have h := Finset.card_le_univ (C ∪ C.map e)
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_sdiff_of_subset
      (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h; omega
  rcases Finset.mem_map.mp hrC' with ⟨s, hsC, hrs⟩
  exact ⟨r, (Finset.mem_sdiff.mp hrC).2,
    (Finset.mem_sdiff.mp (eq_add_of_sub_eq (show s - 1 = r from hrs) ▸ hsC)).2⟩

private lemma cycleGraph_indep_shift_sub {m : ℕ} [NeZero m]
    {P : Finset (Fin m)} (hP : (SimpleGraph.cycleGraph m).IsIndepSet (P : Set (Fin m)))
    (p₀ : Fin m) :
    (SimpleGraph.cycleGraph m).IsIndepSet
      ((P.map (Equiv.subRight p₀).toEmbedding : Finset (Fin m)) : Set (Fin m)) := by
  intro a ha b hb hab hadj; rw [Finset.coe_map, Set.mem_image] at ha hb
  rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
  refine hP ha' hb' (fun h ↦ hab (congrArg (· - p₀) h)) ?_
  rcases m with _ | _ | k; · exact a'.elim0
  · exact (SimpleGraph.cycleGraph_one_adj hadj).elim
  · simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, SimpleGraph.cycleGraph_adj] at hadj ⊢
    simpa [sub_sub_sub_cancel_right] using hadj

/-- Isoperimetric lower bound for subsets of a union of non-adjacent vertex classes. -/
theorem card_extNeighborFinset_biUnion_classSet_ge {m n : ℕ} [NeZero m]
    (hm : 3 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) {P : Finset (Fin m)}
    (hP : (SimpleGraph.cycleGraph m).IsIndepSet (P : Set (Fin m)))
    {A : Finset (Fin n → Fin m)} (hA : A ⊆ P.biUnion (classSet m n)) :
    (A.card : ℝ) + ((P.sup fun p ↦ (A ∩ classSet m n p).card : ℕ) : ℝ) +
        ((m : ℝ) ^ (n - 1) / Real.sqrt (((m / 2 : ℕ) : ℝ) ^ 3 * m * n)) *
          ∑ p ∈ P, ((A ∩ classSet m n p).card : ℝ) / (m : ℝ) ^ (n - 1) *
            (1 - ((A ∩ classSet m n p).card : ℝ) / (m : ℝ) ^ (n - 1)) ≤
      ((extNeighborFinset (discreteTorus m n) A).card : ℝ) := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP_ne
  · simp [Finset.subset_empty.mp (by simpa using hA)]
  let E := extNeighborFinset (discreteTorus m n) A
  let Ap : Fin m → Finset (Fin n → Fin m) := fun p ↦ A ∩ classSet m n p
  obtain ⟨p₀, hp₀_mem, hp₀_sup⟩ := Finset.exists_mem_eq_sup P hP_ne fun p ↦ (Ap p).card
  let P' : Finset (Fin m) := P.map (Equiv.subRight p₀).toEmbedding
  have hP'_ind := cycleGraph_indep_shift_sub hP p₀
  obtain ⟨r, hr0, hr1⟩ := cycleGraph_indepSet_exists_double_gap hm hodd hP'_ind
  have h0P' : (0 : Fin m) ∈ P' := Finset.mem_map.mpr ⟨p₀, hp₀_mem, sub_self p₀⟩
  have h1_not : (1 : Fin m) ∉ P' := fun h ↦ hP'_ind h0P' h
    (by simpa using (fin_add_one_ne hm 0).symm) (by simpa using cycleGraph_adj_add_one hm 0)
  have hm1_not : (-1 : Fin m) ∉ P' := fun h ↦ hP'_ind h0P' h
    (by simpa using (fin_sub_one_ne hm 0).symm) (by simpa using cycleGraph_adj_sub_one hm 0)
  have h1_val : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hm1_val : (-1 : Fin m).val = m - 1 := by
    rw [Fin.val_neg]; split_ifs with h
    · exact (fin_add_one_ne hm 0 (by simpa using h)).elim
    · rw [h1_val]
  have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne fun h : r = 0 ↦ hr0 (h ▸ h0P'))
  have hr_lt : r.val + 1 < m := by
    have hlt := r.isLt; have hne : r.val + 1 ≠ m := fun h ↦ hr1 <| by
      convert h0P' using 1; ext; rw [Fin.val_add, h1_val, h, Nat.mod_self, Fin.val_zero]
    omega
  let φ : Fin m → Fin m := fun p ↦ if (p - p₀).val < r.val then p + 1 else p - 1
  have h_x_bounds : ∀ p ∈ P.erase p₀, 2 ≤ (p - p₀).val ∧ (p - p₀).val ≤ m - 2 ∧
      ((p - p₀).val < r.val ∨ r.val + 1 < (p - p₀).val) := fun p hp ↦ by
    obtain ⟨hp_ne, hp_P⟩ := Finset.mem_erase.mp hp
    have hxP' : p - p₀ ∈ P' := Finset.mem_map.mpr ⟨p, hp_P, rfl⟩
    have h0 : (p - p₀).val ≠ 0 := Fin.val_ne_of_ne (sub_ne_zero.mpr hp_ne)
    have h1 : (p - p₀).val ≠ 1 := fun h ↦ h1_not (Fin.ext (h.trans h1_val.symm) ▸ hxP')
    have hm1 : (p - p₀).val ≠ m - 1 := fun h ↦ hm1_not (Fin.ext (h.trans hm1_val.symm) ▸ hxP')
    have hr0' : (p - p₀).val ≠ r.val := Fin.val_ne_of_ne fun h ↦ hr0 (h ▸ hxP')
    have hr1' : (p - p₀).val ≠ r.val + 1 := fun h ↦ hr1 <|
      (Fin.ext (by rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hr_lt, h]) : p - p₀ = r + 1) ▸ hxP'
    have hx_lt := (p - p₀).isLt; omega
  have hφ_val : ∀ p ∈ P.erase p₀, (φ p - p₀).val =
      if (p - p₀).val < r.val then (p - p₀).val + 1 else (p - p₀).val - 1 := fun p hp ↦ by
    obtain ⟨h2, hm2, _⟩ := h_x_bounds p hp; dsimp only [φ]; split_ifs
    · rw [show p + 1 - p₀ = (p - p₀) + 1 by abel, Fin.val_add, h1_val,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show p - 1 - p₀ = (p - p₀) - 1 by abel,
        Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by rw [h1_val]; omega)), h1_val]
  have hφ_ne_plus : ∀ p ∈ P.erase p₀, φ p ≠ p₀ + 1 := fun p hp heq ↦ by
    obtain ⟨_, _, _⟩ := h_x_bounds p hp; have h := hφ_val p hp
    rw [show φ p - p₀ = 1 by rw [heq, add_sub_cancel_left], h1_val] at h; split_ifs at h <;> omega
  have hφ_ne_minus : ∀ p ∈ P.erase p₀, φ p ≠ p₀ - 1 := fun p hp heq ↦ by
    obtain ⟨_, _, _⟩ := h_x_bounds p hp; have h := hφ_val p hp
    rw [show φ p - p₀ = -1 by rw [heq]; abel, hm1_val] at h; split_ifs at h <;> omega
  have hφ_inj : Set.InjOn φ ↑(P.erase p₀) := fun p₁ hp₁ p₂ hp₂ hφ ↦ by
    rw [Finset.mem_coe] at hp₁ hp₂
    obtain ⟨_, _, _⟩ := h_x_bounds p₁ hp₁; obtain ⟨_, _, _⟩ := h_x_bounds p₂ hp₂
    have hv := congrArg (fun q ↦ (q - p₀).val) hφ; rw [hφ_val p₁ hp₁, hφ_val p₂ hp₂] at hv
    have hval : (p₁ - p₀).val = (p₂ - p₀).val := by split_ifs at hv <;> omega
    exact sub_left_inj.mp (Fin.ext hval)
  have hφ_not_P : ∀ p ∈ P, φ p ∉ P := fun p hp hm' ↦ by
    dsimp only [φ] at hm'; split_ifs at hm'
    · exact hP hp hm' (fin_add_one_ne hm p).symm (cycleGraph_adj_add_one hm p)
    · exact hP hp hm' (fin_sub_one_ne hm p).symm (cycleGraph_adj_sub_one hm p)
  have hp₀_pm_ne : p₀ + 1 ≠ p₀ - 1 := fun h ↦ by
    have hv := congrArg Fin.val (by calc (1 : Fin m) + 1 = (p₀ + 1) - (p₀ - 1) := by abel
      _ = 0 := by rw [h, sub_self])
    rw [Fin.val_add, h1_val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
  let Q : Finset (Fin m) := insert (p₀ + 1) (insert (p₀ - 1) ((P.erase p₀).image φ))
  have hcard_Q : ((E ∩ classSet m n (p₀ + 1)).card : ℝ) + ((E ∩ classSet m n (p₀ - 1)).card : ℝ) +
      ∑ p ∈ P.erase p₀, ((E ∩ classSet m n (φ p)).card : ℝ) ≤ (E.card : ℝ) := by
    have hdisj : (Q : Set (Fin m)).PairwiseDisjoint (fun q ↦ E ∩ classSet m n q) :=
      fun _ _ _ _ hne ↦ Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        (pairwiseDisjoint_classSet m n trivial trivial hne)
    have hle := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left :
        Q.biUnion (fun q ↦ E ∩ classSet m n q) ⊆ E)
    rw [Finset.card_biUnion hdisj, Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hp₀_pm_ne, hφ_ne_plus⟩),
      Finset.sum_insert (by simp only [Finset.mem_image, not_exists, not_and]; exact hφ_ne_minus),
      Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hφ_inj hp₁ hp₂ h, ← add_assoc] at hle
    exact_mod_cast hle
  let coeff : ℝ := (m : ℝ) ^ (n - 1) / Real.sqrt (((m / 2 : ℕ) : ℝ) ^ 3 * m * n)
  let αf : Fin m → ℝ := fun p ↦ ((Ap p).card : ℝ) / (m : ℝ) ^ (n - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_ne : (m : ℝ) ^ (n - 1) ≠ 0 := (pow_pos hm_pos (n - 1)).ne'
  have hiso : ∀ p q : Fin m, q = p + 1 ∨ q = p - 1 → q ∉ P →
      ((Ap p).card : ℝ) + coeff * (αf p * (1 - αf p)) ≤ ((E ∩ classSet m n q).card : ℝ) :=
    fun p q hq hqP ↦ by
      have hsub : relNeighborFinset (discreteTorus m n) (Ap p) (classSet m n q) ⊆
          E ∩ classSet m n q := fun v hv ↦ by
        obtain ⟨⟨u, hu, hadj⟩, _, hvq⟩ := (mem_relNeighborFinset _ _ _ v).mp hv
        refine Finset.mem_inter.mpr ⟨(mem_extNeighborFinset _ _ _).mpr
          ⟨⟨u, (Finset.mem_inter.mp hu).1, hadj⟩, fun hvA ↦ ?_⟩, hvq⟩
        obtain ⟨p', hp'P, hvp'⟩ := Finset.mem_biUnion.mp (hA hvA)
        exact hqP (((mem_classSet.mp hvp').symm.trans (mem_classSet.mp hvq)) ▸ hp'P)
      have halg : ((Ap p).card : ℝ) *
            (1 + (1 - αf p) / Real.sqrt (((m / 2 : ℕ) : ℝ) ^ 3 * m * n)) =
          ((Ap p).card : ℝ) + coeff * (αf p * (1 - αf p)) := by
        rw [show ((Ap p).card : ℝ) = αf p * (m : ℝ) ^ (n - 1) by
          dsimp only [αf]; rw [div_mul_cancel₀ _ hpow_ne]]; dsimp only [coeff]; ring
      have hbd : ((Ap p).card : ℝ) + coeff * (αf p * (1 - αf p)) ≤
          ((relNeighborFinset (discreteTorus m n) (Ap p) (classSet m n q)).card : ℝ) := by
        rw [← halg]; rcases hq with rfl | rfl
        · exact card_relNeighborFinset_classSet_add_ge hm hodd hn p Finset.inter_subset_right
        · exact card_relNeighborFinset_classSet_sub_ge hm hodd hn p Finset.inter_subset_right
      exact hbd.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hp₀_p := hiso p₀ (p₀ + 1) (Or.inl rfl) fun h ↦
    hP hp₀_mem h (fin_add_one_ne hm p₀).symm (cycleGraph_adj_add_one hm p₀)
  have hp₀_m : ((Ap p₀).card : ℝ) ≤ ((E ∩ classSet m n (p₀ - 1)).card : ℝ) := by
    have h := hiso p₀ (p₀ - 1) (Or.inr rfl) fun h ↦
      hP hp₀_mem h (fin_sub_one_ne hm p₀).symm (cycleGraph_adj_sub_one hm p₀)
    have hα0 : 0 ≤ αf p₀ := by dsimp only [αf]; positivity
    have hα1 : αf p₀ ≤ 1 := by
      dsimp only [αf]; rw [div_le_one (pow_pos hm_pos (n - 1))]
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
        (card_classSet hn p₀)
    nlinarith [mul_nonneg (show 0 ≤ coeff by dsimp only [coeff]; positivity)
      (mul_nonneg hα0 (sub_nonneg.mpr hα1))]
  have hφ_terms := Finset.sum_le_sum fun p (hp : p ∈ P.erase p₀) ↦ hiso p (φ p)
    (by dsimp only [φ]; split_ifs <;> [left; right] <;> rfl)
    (hφ_not_P p (Finset.mem_of_mem_erase hp))
  have hA_part : ∑ p ∈ P, ((Ap p).card : ℝ) = (A.card : ℝ) := by
    have hA_eq : A = P.biUnion Ap := by
      ext v; simp only [Ap, Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun hv ↦ let ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (hA hv); ⟨p, hp, hv, hvp⟩,
        fun ⟨_, _, hv, _⟩ ↦ hv⟩
    exact_mod_cast (by conv_rhs => rw [hA_eq, Finset.card_biUnion fun _ _ _ _ h ↦ Disjoint.mono
      Finset.inter_subset_right Finset.inter_subset_right
      (pairwiseDisjoint_classSet m n trivial trivial h)] : ∑ p ∈ P, (Ap p).card = A.card)
  have hsum_er_A := (Finset.add_sum_erase P (fun p ↦ ((Ap p).card : ℝ)) hp₀_mem).trans hA_part
  have hsum_er_α : coeff * (αf p₀ * (1 - αf p₀)) +
      ∑ p ∈ P.erase p₀, coeff * (αf p * (1 - αf p)) = coeff * ∑ p ∈ P, αf p * (1 - αf p) := by
    rw [← Finset.mul_sum, ← mul_add, Finset.add_sum_erase P (fun p ↦ αf p * (1 - αf p)) hp₀_mem]
  change _ ≤ (E.card : ℝ); dsimp only [Ap] at hp₀_sup; rw [hp₀_sup]
  calc (A.card : ℝ) + ((Ap p₀).card : ℝ) + coeff * ∑ p ∈ P, αf p * (1 - αf p)
      = (((Ap p₀).card : ℝ) + coeff * (αf p₀ * (1 - αf p₀))) + ((Ap p₀).card : ℝ) +
          ∑ p ∈ P.erase p₀, (((Ap p).card : ℝ) + coeff * (αf p * (1 - αf p))) := by
        rw [Finset.sum_add_distrib, ← hsum_er_α, ← hsum_er_A]; ring
    _ ≤ ((E ∩ classSet m n (p₀ + 1)).card : ℝ) + ((E ∩ classSet m n (p₀ - 1)).card : ℝ) +
          ∑ p ∈ P.erase p₀, ((E ∩ classSet m n (φ p)).card : ℝ) :=
        add_le_add (add_le_add hp₀_p hp₀_m) hφ_terms
    _ ≤ (E.card : ℝ) := hcard_Q

end MultipleClasses

/-! ### 6. Complement Counterexample in $\mathbb{Z}_3^n$ -/

section Counterexample

/-- Complement counterexample in $\mathbb{Z}_3^n$ ($n \ge 2$): for
$I_0 = \iota_n(0, 1, \dots, 1)$ and $I_1 = \iota_n(0, -1, 1, \dots, 1)$,
$A = \overline{I_0} \cap I_1$ is independent with $|A| = 2 \cdot 3^{n-2}$,
$|A|/|\overline{I_0}| = 1/3$, and $|N_{\mathbb{Z}_3^n}(A, I_0)| = |A|$. -/
theorem isoperimetry_compl_counterexample {n : ℕ} (hn : 2 ≤ n) :
    let hn1 : 1 ≤ n := by omega
    let I₀ := iotaFinset 3 n hn1 (0, fun _ ↦ 1)
    let I₁ := iotaFinset 3 n hn1 (0, Function.update (fun _ ↦ 1) ⟨0, by omega⟩ (-1))
    let A := (Finset.univ \ I₀) ∩ I₁
    A.card = 2 * 3 ^ (n - 2) ∧
      (relNeighborFinset (discreteTorus 3 n) A I₀).card = 2 * 3 ^ (n - 2) ∧
      (A.card : ℝ) / ((Finset.univ \ I₀).card : ℝ) = 1 / 3 ∧
      (discreteTorus 3 n).IsIndepSet (A : Set (Fin n → Fin 3)) := by
  intro hn1 I₀ I₁ A
  let j₀ : Fin n := ⟨0, hn1⟩; let j₁ : Fin n := ⟨1, by omega⟩
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  let restSum : (Fin n → Fin 3) → Fin 3 := fun v ↦ ∑ i : Fin (n - 2), v ⟨i.1 + 2, by omega⟩
  have hsum_split : ∀ f : Fin (n - 1) → Fin 3,
      (∑ i : Fin (n - 1), f i) = f i₀ + ∑ i : Fin (n - 2), f ⟨i.1 + 1, by omega⟩ := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]; congr 1
    exact (Finset.sum_bij (fun (i : Fin (n - 2)) _ ↦ (⟨i.1 + 1, by omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_erase.mpr
        ⟨Fin.ne_of_val_ne (by dsimp [i₀]; omega), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun j hj ↦ by
        have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _,
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0))⟩) (fun _ _ ↦ rfl)).symm
  have hgap3 : ∀ a : Fin 3, a ∈ gapSet 3 0 ↔ a = 0 := fun a ↦ by simp [mem_gapSet_iff, eq_comm]
  have hmem_I₀ : ∀ v : Fin n → Fin 3, v ∈ I₀ ↔ v j₀ + v j₁ + restSum v = 0 := fun v ↦ by
    dsimp only [I₀]; rw [mem_iotaFinset_iff, hgap3, iotaCoordSum_def]
    simp only [Units.val_one, one_smul, hsum_split]
    change v j₀ + (v j₁ + restSum v) = 0 ↔ _; rw [add_assoc]
  have hmem_I₁ : ∀ v : Fin n → Fin 3, v ∈ I₁ ↔ v j₀ - v j₁ + restSum v = 0 := fun v ↦ by
    let ε₁ : Fin (n - 1) → ℤˣ := Function.update (fun _ ↦ 1) i₀ (-1)
    dsimp only [I₁]; rw [mem_iotaFinset_iff, hgap3, iotaCoordSum_def, hsum_split]
    have h0 : (ε₁ i₀ : ℤ) • v ⟨i₀.1 + 1, by omega⟩ = -v j₁ := by
      rw [show ε₁ i₀ = -1 from Function.update_self _ _ _, Units.val_neg, Units.val_one,
        neg_smul, one_smul]
    have hr : (∑ i : Fin (n - 2), (ε₁ ⟨i.1 + 1, by omega⟩ : ℤ) • v ⟨i.1 + 1 + 1, by omega⟩) =
        restSum v := Finset.sum_congr rfl fun i _ ↦ by
      have hne : (⟨i.1 + 1, by omega⟩ : Fin (n - 1)) ≠ i₀ :=
        Fin.ne_of_val_ne (by dsimp [i₀]; omega)
      simp [ε₁, Function.update_of_ne hne]
    change v j₀ + ((ε₁ i₀ : ℤ) • v ⟨i₀.1 + 1, by omega⟩ + _) = 0 ↔ _
    rw [h0, hr, ← add_assoc, sub_eq_add_neg]
  have hinter_eq : ∀ v : Fin n → Fin 3, v ∈ I₀ ∩ I₁ ↔ v j₀ = -restSum v ∧ v j₁ = 0 := fun v ↦ by
    rw [Finset.mem_inter, hmem_I₀, hmem_I₁]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨by rw [h0, h1]; abel, by rw [h0, h1]; abel⟩⟩
    have hv1 : v j₁ = 0 := (by decide : ∀ a : Fin 3, a + a = 0 → a = 0) _
      (by calc v j₁ + v j₁ = (v j₀ + v j₁ + restSum v) - (v j₀ - v j₁ + restSum v) := by abel
        _ = 0 := by rw [h1, h2, sub_self])
    exact ⟨eq_neg_of_add_eq_zero_left (by simpa [hv1] using h1), hv1⟩
  have hinter_card : (I₀ ∩ I₁).card = 3 ^ (n - 2) := by
    have hbij : (I₀ ∩ I₁).card = (Finset.univ : Finset (Fin (n - 2) → Fin 3)).card := by
      refine Finset.card_bij (fun v _ i ↦ v ⟨i.1 + 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ hrest ↦ funext fun j ↦ ?_) (fun w _ ↦ ?_)
      · obtain ⟨hv1_0, hv1_1⟩ := (hinter_eq v₁).mp hv₁
        obtain ⟨hv2_0, hv2_1⟩ := (hinter_eq v₂).mp hv₂
        have hr_eq : restSum v₁ = restSum v₂ := Finset.sum_congr rfl fun i _ ↦ congrFun hrest i
        by_cases hj0 : j = j₀; · rw [hj0, hv1_0, hv2_0, hr_eq]
        · by_cases hj1 : j = j₁; · rw [hj1, hv1_1, hv2_1]
          · have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            simpa [show (⟨j.1 - 2 + 2, by omega⟩ : Fin n) = j from
              Fin.ext (Nat.sub_add_cancel (by omega))] using congrFun hrest ⟨j.1 - 2, by omega⟩
      · let S := ∑ i : Fin (n - 2), w i
        let v : Fin n → Fin 3 := fun j ↦ if j.1 = 0 then -S else if j.1 = 1 then 0
          else if h : 2 ≤ j.1 then w ⟨j.1 - 2, by omega⟩ else 0
        have hv_tail : ∀ i : Fin (n - 2), v ⟨i.1 + 2, by omega⟩ = w i := fun i ↦ by
          simp [v, show i.1 + 2 ≠ 1 by omega, show 2 ≤ i.1 + 2 by omega]
        have hvr : restSum v = S := Finset.sum_congr rfl fun i _ ↦ hv_tail i
        exact ⟨v, (hinter_eq v).mpr ⟨by rw [hvr]; simp [v, j₀], by simp [v, j₁]⟩, funext hv_tail⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hI₀_card : I₀.card = 3 ^ (n - 1) := by simpa [I₀] using card_iotaFinset (m := 3) hn1 _
  have hI₁_card : I₁.card = 3 ^ (n - 1) := by simpa [I₁] using card_iotaFinset (m := 3) hn1 _
  have hpow : 3 ^ (n - 1) = 3 * 3 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hA_card : A.card = 2 * 3 ^ (n - 2) := by
    rw [show A = I₁ \ (I₀ ∩ I₁) by ext v; simp [A]; tauto,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hI₁_card, hinter_card, hpow]; omega
  have hI₁_ind := isIndepSet_iotaFinset (le_refl 3) ⟨1, rfl⟩ hn1
    (0, Function.update (fun _ ↦ 1) i₀ (-1))
  have hN_le : (relNeighborFinset (discreteTorus 3 n) A I₀).card ≤ 2 * 3 ^ (n - 2) := by
    have hsub : relNeighborFinset (discreteTorus 3 n) A I₀ ⊆ I₀ \ (I₀ ∩ I₁) := fun w hw ↦ by
      obtain ⟨⟨u, huA, hadj⟩, _, hwI₀⟩ := (mem_relNeighborFinset _ _ _ w).mp hw
      exact Finset.mem_sdiff.mpr ⟨hwI₀, fun hw_int ↦ hI₁_ind (Finset.mem_inter.mp huA).2
        (Finset.mem_inter.mp hw_int).2 hadj.ne hadj⟩
    have h := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hI₀_card, hinter_card, hpow] at h
    omega
  have hN_ge : 2 * 3 ^ (n - 2) ≤ (relNeighborFinset (discreteTorus 3 n) A I₀).card := by
    let f : (Fin n → Fin 3) → (Fin n → Fin 3) := fun v ↦ Function.update v j₀ (v j₀ + v j₁)
    have hj1_ne : j₁ ≠ j₀ := Fin.ne_of_val_ne (by simp [j₀, j₁])
    suffices hle : A.card ≤ (relNeighborFinset (discreteTorus 3 n) A I₀).card by omega
    refine Finset.card_le_card_of_injOn f (fun v hv ↦ ?_) (fun u _ v _ huv ↦ ?_)
    · obtain ⟨hv0, hv1⟩ := Finset.mem_inter.mp hv; have hvI₁ := (hmem_I₁ v).mp hv1
      have hv1_ne0 : v j₁ ≠ 0 := fun hz ↦ (Finset.mem_sdiff.mp hv0).2 <|
        (hmem_I₀ v).mpr (by rw [hz, add_zero]; rwa [hz, sub_zero] at hvI₁)
      have hfI₀ : f v ∈ I₀ := (hmem_I₀ (f v)).mpr <| by
        have hr : restSum (f v) = restSum v := Finset.sum_congr rfl fun i _ ↦
          Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [j₀]; omega)) _ v
        have h3 : v j₁ + v j₁ + v j₁ = 0 := (by decide : ∀ a : Fin 3, a + a + a = 0) (v j₁)
        dsimp only [f]; rw [Function.update_self, Function.update_of_ne hj1_ne, hr,
          show (v j₀ + v j₁) + v j₁ + restSum v =
            (v j₀ - v j₁ + restSum v) + (v j₁ + v j₁ + v j₁) by abel, hvI₁, h3, add_zero]
      rw [Finset.mem_coe, mem_relNeighborFinset]
      refine ⟨⟨v, hv, discreteTorus_adj.mpr
          ⟨j₀, ?_, fun i hi ↦ (Function.update_of_ne hi _ v).symm⟩⟩,
        fun hfA ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hfA).1).2 hfI₀, hfI₀⟩
      rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]; intro h
      simp only [f, Function.update_self] at h
      exact hv1_ne0 (by rw [← add_sub_cancel_left (v j₀) (v j₁), ← h, sub_self])
    · have h0 := congrFun huv j₀; have h1 := congrFun huv j₁
      simp only [f, Function.update_self, Function.update_of_ne hj1_ne] at h0 h1
      funext j; by_cases hj : j = j₀
      · subst hj; rw [h1] at h0; exact add_right_cancel h0
      · simpa [f, Function.update_of_ne hj] using congrFun huv j
  have hcompl_card : (Finset.univ \ I₀).card = 6 * 3 ^ (n - 2) := by
    have hpow_n : 3 ^ n = 9 * 3 ^ (n - 2) := by
      conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
      ring
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, hI₀_card, hpow, hpow_n]; omega
  have hratio : (A.card : ℝ) / ((Finset.univ \ I₀).card : ℝ) = 1 / 3 := by
    rw [hA_card, hcompl_card]; have hpow_ne : ((3 : ℝ) ^ (n - 2)) ≠ 0 := by positivity
    push_cast; field_simp [hpow_ne]; ring
  exact ⟨hA_card, le_antisymm hN_le hN_ge, hratio,
    hI₁_ind.mono fun _ hv ↦ (Finset.mem_inter.mp hv).2⟩

end Counterexample

end Papers.arxiv_2310_02747
