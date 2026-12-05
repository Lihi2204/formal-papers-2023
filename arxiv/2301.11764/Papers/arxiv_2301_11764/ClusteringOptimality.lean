module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v1), https://arxiv.org/abs/2301.11764v1, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11764.ClusteringDecomposition

/-!
# Linear-Time Sign Recurrences and Global Optimality of Symmetry-Breaking Clustering

This module formalizes the closed-form forward/backward sign recurrences and global optimality
proof for the symmetry-breaking homolog-clustering stage of SNLC from Cifuentes, Draisma,
Henriksson, Korchmaros, and Kubjas, *3D genome reconstruction from partially phased Hi-C data*
(`arXiv:2301.11764v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_11764.IsUnitSignFn`, `Papers.arxiv_2301_11764.canonicalSign`,
  `Papers.arxiv_2301_11764.IsInteriorMinChoice`,
  `Papers.arxiv_2301_11764.canonicalInteriorMinChoice`: unit sign functions `sgn : ℝ → ℝ` and
  minimum-`|w_{k, k+1}|` edge selection on interior chunks `[i_{m+1}, i_{m+2})`.
* `Papers.arxiv_2301_11764.signEdgeProd`, `Papers.arxiv_2301_11764.optimalClusteringSigns`,
  `Papers.arxiv_2301_11764.canonicalOptimalSigns`, and the four chunk recurrence theorems:
  optimal sign vector construction and forward/backward recurrences on all chunk types.
* `Papers.arxiv_2301_11764.le_chunkWeightSum_optimal`,
  `Papers.arxiv_2301_11764.clusteringObjective_optimalClusteringSigns_le_signed`,
  `Papers.arxiv_2301_11764.clusteringObjective_optimal_le`,
  `Papers.arxiv_2301_11764.clusteringObjective_canonicalOptimalSigns_le`: chunk-wise maximization
  of `chunkWeightSum` and global minimization of `clusteringObjective` over all `2^{|A|}`
  homolog-swap assignments for arbitrary `U : Finset (Fin n)`.
* `Papers.arxiv_2301_11764.witnessU6`, `Papers.arxiv_2301_11764.witnessA6`,
  `Papers.arxiv_2301_11764.witnessXBar6`, `Papers.arxiv_2301_11764.witnessYBar6`,
  `Papers.arxiv_2301_11764.injective_diploidBeadSeq_witness6`,
  `Papers.arxiv_2301_11764.witness6_strict_clustering_improvement`: `6`-locus diploid witness in
  `ℝ³` exercising first, frustrated interior, and last chunks with strict objective improvement.

## Source correspondence

* Section 4.4 and the optimal
  clustering lemma in Section 4.4: `IsUnitSignFn`, `IsInteriorMinChoice`,
  `optimalClusteringSigns`, forward/backward chunk recurrences, `le_chunkWeightSum_optimal`,
  `clusteringObjective_optimal_le`, and `witness6_strict_clustering_improvement`.

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_11764

/-! ### Unit sign functions, interior minimizer selection, and optimal clustering signs -/

/-- Unit sign function `sgn : ℝ → ℝ` satisfying `sgn(r) = 1` for `r > 0`, `sgn(r) = -1` for
`r < 0`, and `sgn(0) ∈ {1, -1}`. -/
def IsUnitSignFn (sgn : ℝ → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → sgn r = 1) ∧ (∀ r : ℝ, r < 0 → sgn r = -1) ∧ (sgn 0 = 1 ∨ sgn 0 = -1)

/-- Definitional unfolding of `IsUnitSignFn`. -/
theorem isUnitSignFn_def (sgn : ℝ → ℝ) :
    IsUnitSignFn sgn ↔ (∀ r : ℝ, 0 < r → sgn r = 1) ∧ (∀ r : ℝ, r < 0 → sgn r = -1) ∧
      (sgn 0 = 1 ∨ sgn 0 = -1) := Iff.rfl

/-- Canonical unit sign function sending `[0, ∞)` to `1` and `(-∞, 0)` to `-1`. -/
noncomputable def canonicalSign (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1

/-- Definitional unfolding of `canonicalSign`. -/
theorem canonicalSign_def (r : ℝ) : canonicalSign r = if 0 ≤ r then 1 else -1 := by rfl

/-- `canonicalSign` satisfies `IsUnitSignFn`. -/
theorem isUnitSignFn_canonicalSign : IsUnitSignFn canonicalSign :=
  ⟨fun _ hr ↦ by simp [canonicalSign, hr.le],
   fun _ hr ↦ by simp [canonicalSign, not_le.mpr hr], Or.inl (by simp [canonicalSign])⟩

/-- Every `IsUnitSignFn` takes values in `{1, -1}`. -/
theorem IsUnitSignFn.eq_one_or_eq_neg_one {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (r : ℝ) :
    sgn r = 1 ∨ sgn r = -1 := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · exact Or.inr (hsgn.2.1 r hlt)
  · exact hsgn.2.2
  · exact Or.inl (hsgn.1 r hgt)

/-- Pointwise involutive square `sgn r * sgn r = 1` for any `IsUnitSignFn`. -/
theorem IsUnitSignFn.mul_self {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (r : ℝ) :
    sgn r * sgn r = 1 := by
  rcases hsgn.eq_one_or_eq_neg_one r with h | h <;> rw [h] <;> norm_num

/-- Identity `r * sgn r = |r|` for any `IsUnitSignFn`. -/
theorem IsUnitSignFn.mul_eq_abs {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (r : ℝ) :
    r * sgn r = |r| := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [hsgn.2.1 r hlt, abs_of_neg hlt]; ring
  · simp
  · rw [hsgn.1 r hgt, abs_of_pos hgt, mul_one]

/-- Polar decomposition `r = |r| * sgn r` for any `IsUnitSignFn`. -/
theorem IsUnitSignFn.eq_abs_mul {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (r : ℝ) :
    r = |r| * sgn r := by rw [← hsgn.mul_eq_abs r, mul_assoc, hsgn.mul_self r, mul_one]

/-- Predicate stating that `kChoice m` selects an edge `k ∈ [i_{m+1}, i_{m+2} - 1]` of minimal
`|w_{k, k+1}|` on each interior chunk `m : Fin (U.card - 1)`. -/
def IsInteriorMinChoice {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (kChoice : Fin (U.card - 1) → ℕ) : Prop :=
  ∀ m : Fin (U.card - 1),
    let a := (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1
    let b := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1
    ∃ hkb : kChoice m < b, a ≤ kChoice m ∧ ∀ e : Fin (n - 1), a ≤ e.1 → e.1 < b →
      |edgeWeight xBar yBar ⟨kChoice m, by
        have := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).2; omega⟩| ≤
        |edgeWeight xBar yBar e|

/-- Definitional unfolding of `IsInteriorMinChoice`. -/
theorem isInteriorMinChoice_def {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (kChoice : Fin (U.card - 1) → ℕ) :
    IsInteriorMinChoice U xBar yBar kChoice ↔ ∀ m : Fin (U.card - 1),
      let a := (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1
      let b := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1
      ∃ hkb : kChoice m < b, a ≤ kChoice m ∧ ∀ e : Fin (n - 1), a ≤ e.1 → e.1 < b →
        |edgeWeight xBar yBar ⟨kChoice m, by
          have := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).2; omega⟩| ≤
          |edgeWeight xBar yBar e| := Iff.rfl

/-- Canonical minimizer of `|w_{k, k+1}|` on each nonempty interior chunk `[i_{m+1}, i_{m+2})`. -/
noncomputable def canonicalInteriorMinChoice {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (m : Fin (U.card - 1)) : ℕ :=
  let a := (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1
  let b := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1
  have hab : a < b := Fin.lt_def.mp
    ((U.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hb_lt : b < n := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).2
  have hne : (chunkEdgeRange n a b).Nonempty :=
    ⟨⟨a, by omega⟩, mem_chunkEdgeRange.mpr ⟨le_rfl, hab⟩⟩
  (Finset.exists_min_image (chunkEdgeRange n a b) (fun e ↦ |edgeWeight xBar yBar e|) hne).choose.1

/-- `canonicalInteriorMinChoice U xBar yBar` satisfies `IsInteriorMinChoice`. -/
theorem isInteriorMinChoice_canonical {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) :
    IsInteriorMinChoice U xBar yBar (canonicalInteriorMinChoice U xBar yBar) := by
  intro m; dsimp only [canonicalInteriorMinChoice]
  set a := (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1
  set b := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1
  have hab : a < b := Fin.lt_def.mp
    ((U.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
  have hb_lt : b < n := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).2
  have hne : (chunkEdgeRange n a b).Nonempty :=
    ⟨⟨a, by omega⟩, mem_chunkEdgeRange.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨hmem, hmin⟩ := (Finset.exists_min_image (chunkEdgeRange n a b)
    (fun e ↦ |edgeWeight xBar yBar e|) hne).choose_spec
  obtain ⟨hle, hlt⟩ := mem_chunkEdgeRange.mp hmem
  exact ⟨hlt, hle, fun e hea heb ↦ hmin e (mem_chunkEdgeRange.mpr ⟨hea, heb⟩)⟩

/-- Product of `sgn(w_{e, e+1})` over edges `e ∈ [a, b)`. -/
noncomputable def signEdgeProd {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (sgn : ℝ → ℝ) (a b : ℕ) : ℝ := ∏ e ∈ chunkEdgeRange n a b, sgn (edgeWeight xBar yBar e)

/-- Definitional unfolding of `signEdgeProd`. -/
theorem signEdgeProd_def {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (sgn : ℝ → ℝ) (a b : ℕ) :
    signEdgeProd xBar yBar sgn a b = ∏ e ∈ chunkEdgeRange n a b, sgn (edgeWeight xBar yBar e) :=
  by rfl

private theorem signEdgeProd_self {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (sgn : ℝ → ℝ) (a : ℕ) : signEdgeProd xBar yBar sgn a a = 1 := by
  have hempty : chunkEdgeRange n a a = ∅ := by ext e; simp
  simp [signEdgeProd, hempty]

private theorem signEdgeProd_insert_right {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (sgn : ℝ → ℝ) {a : ℕ} {e : Fin (n - 1)} (hae : a ≤ e.1) :
    signEdgeProd xBar yBar sgn a (e.1 + 1) =
      sgn (edgeWeight xBar yBar e) * signEdgeProd xBar yBar sgn a e.1 := by
  have hins : chunkEdgeRange n a (e.1 + 1) = insert e (chunkEdgeRange n a e.1) := by
    ext x; simp only [mem_chunkEdgeRange, Finset.mem_insert, Fin.ext_iff]; omega
  rw [signEdgeProd, signEdgeProd, hins, Finset.prod_insert (by simp)]

private theorem signEdgeProd_insert_left {n : ℕ} (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    (sgn : ℝ → ℝ) {b : ℕ} {e : Fin (n - 1)} (heb : e.1 < b) :
    signEdgeProd xBar yBar sgn e.1 b =
      sgn (edgeWeight xBar yBar e) * signEdgeProd xBar yBar sgn (e.1 + 1) b := by
  have hins : chunkEdgeRange n e.1 b = insert e (chunkEdgeRange n (e.1 + 1) b) := by
    ext x; simp only [mem_chunkEdgeRange, Finset.mem_insert, Fin.ext_iff]; omega
  rw [signEdgeProd, signEdgeProd, hins, Finset.prod_insert (by simp)]

private theorem prod_eq_one_or_neg_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) : (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hf a (Finset.mem_insert_self a s) with h1 | hm1 <;>
      rcases ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) with g1 | gm1 <;>
      rw [‹f a = _›, ‹(∏ x ∈ s, f x) = _›] <;> norm_num

private theorem signEdgeProd_eq_one_or_neg_one {n : ℕ}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn)
    (a b : ℕ) : signEdgeProd xBar yBar sgn a b = 1 ∨ signEdgeProd xBar yBar sgn a b = -1 :=
  prod_eq_one_or_neg_one _ fun _ _ ↦ hsgn.eq_one_or_eq_neg_one _

/-- Optimal clustering sign vector `s* : Fin n → ℝ` implementing the linear-time forward/backward
recurrences across the first, interior, and last ambiguous chunks (and the global forward product
`∏_{e < j} sgn(w_{e, e+1})` when `U = ∅`). -/
noncomputable def optimalClusteringSigns {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) (j : Fin n) : ℝ :=
  if hjU : j ∈ U then 1
  else if hcard : 0 < U.card then
    let uEmb := U.orderEmbOfFin rfl
    let firstU := uEmb ⟨0, hcard⟩
    let lastU := uEmb ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
    if hj_first : j.1 < firstU.1 then signEdgeProd xBar yBar sgn j.1 firstU.1
    else if hj_last : lastU.1 < j.1 then signEdgeProd xBar yBar sgn lastU.1 j.1
    else
      have hmin_lt : firstU < j := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hj_first))
        (fun h ↦ hjU (h ▸ Finset.orderEmbOfFin_mem U rfl _))
      have hmax_gt : j < lastU := lt_of_le_of_ne (Fin.le_def.mpr (not_lt.mp hj_last))
        (fun h ↦ hjU (h.symm ▸ Finset.orderEmbOfFin_mem U rfl _))
      have hc_pos : 0 < (U.filter (· < j)).card := Finset.card_pos.mpr
        ⟨firstU, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem U rfl _, hmin_lt⟩⟩
      have hc_lt : (U.filter (· < j)).card < U.card := Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun hsub ↦ lt_asymm hmax_gt
          (Finset.mem_filter.mp (hsub (Finset.orderEmbOfFin_mem U rfl ⟨U.card - 1, _⟩))).2⟩
      let m : Fin (U.card - 1) := ⟨(U.filter (· < j)).card - 1, by omega⟩
      if j.1 ≤ kChoice m then signEdgeProd xBar yBar sgn (uEmb ⟨m.1, by omega⟩).1 j.1
      else signEdgeProd xBar yBar sgn j.1 (uEmb ⟨m.1 + 1, by omega⟩).1
  else signEdgeProd xBar yBar sgn 0 j.1

/-- Canonical optimal sign vector instantiated with `canonicalSign` and
`canonicalInteriorMinChoice`. -/
noncomputable def canonicalOptimalSigns {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) : Fin n → ℝ :=
  optimalClusteringSigns U xBar yBar canonicalSign (canonicalInteriorMinChoice U xBar yBar)

/-- Definitional unfolding of `canonicalOptimalSigns`. -/
theorem canonicalOptimalSigns_def {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) :
    canonicalOptimalSigns U xBar yBar =
      optimalClusteringSigns U xBar yBar canonicalSign (canonicalInteriorMinChoice U xBar yBar) :=
  by rfl

@[simp, grind =] theorem optimalClusteringSigns_of_mem {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) {j : Fin n} (hj : j ∈ U) :
    optimalClusteringSigns U xBar yBar sgn kChoice j = 1 := by simp [optimalClusteringSigns, hj]

/-- Evaluation of `optimalClusteringSigns` when `U` is empty: `s*_j = ∏_{e < j} sgn(w_{e, e+1})`. -/
theorem optimalClusteringSigns_of_not_nonempty {n : ℕ} {U : Finset (Fin n)} (hU : ¬ U.Nonempty)
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) (j : Fin n) :
    optimalClusteringSigns U xBar yBar sgn kChoice j = signEdgeProd xBar yBar sgn 0 j.1 := by
  have hjU : j ∉ U := fun hj ↦ hU ⟨j, hj⟩
  have hcard : ¬ 0 < U.card := fun hc ↦ hU (Finset.card_pos.mp hc)
  simp [optimalClusteringSigns, hjU, hcard]

/-- `optimalClusteringSigns U xBar yBar sgn kChoice` is a valid clustering sign vector on `U`. -/
theorem isClusteringSignVec_optimalClusteringSigns {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn)
    (kChoice : Fin (U.card - 1) → ℕ) :
    IsClusteringSignVec U (optimalClusteringSigns U xBar yBar sgn kChoice) := by
  rw [isClusteringSignVec_def]
  refine ⟨fun j ↦ ?_, fun j hj ↦ optimalClusteringSigns_of_mem xBar yBar sgn kChoice hj⟩
  dsimp only [optimalClusteringSigns]
  split_ifs <;> first | exact Or.inl rfl | exact signEdgeProd_eq_one_or_neg_one xBar yBar hsgn _ _

private theorem uEmb_val_le {n : ℕ} {U : Finset (Fin n)} {a b : Fin U.card} (hab : a.1 ≤ b.1) :
    (U.orderEmbOfFin rfl a).1 ≤ (U.orderEmbOfFin rfl b).1 :=
  Fin.le_def.mp ((U.orderEmbOfFin rfl).monotone (Fin.le_def.mpr hab))

private theorem not_mem_U_of_lt_first {n : ℕ} {U : Finset (Fin n)} (hcard : 0 < U.card)
    {j : Fin n} (hj : j.1 < (U.orderEmbOfFin rfl ⟨0, hcard⟩).1) : j ∉ U := by
  intro hjU
  obtain ⟨r, rfl⟩ : j ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hjU
  have hle := uEmb_val_le (U := U) (a := ⟨0, hcard⟩) (b := r) (Nat.zero_le r.1); omega

private theorem not_mem_U_of_gt_last {n : ℕ} {U : Finset (Fin n)} (hcard : 0 < U.card)
    {j : Fin n}
    (hj : (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1 < j.1) :
    j ∉ U := by
  intro hjU
  obtain ⟨r, rfl⟩ : j ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hjU
  have hr := r.2
  have hle := uEmb_val_le (U := U) (a := r)
    (b := ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩) (by dsimp; omega)
  omega

private theorem not_mem_U_of_between_consecutive {n : ℕ} {U : Finset (Fin n)}
    (m : Fin (U.card - 1)) {j : Fin n}
    (hja : (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 < j.1)
    (hjb : j.1 < (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1) : j ∉ U := by
  intro hjU; have hm_lt := m.2
  obtain ⟨r, rfl⟩ : j ∈ Set.range (U.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hjU
  have h1 : m.1 < r.1 := by
    by_contra hle; push Not at hle
    have h := uEmb_val_le (U := U) (a := r) (b := ⟨m.1, by omega⟩) hle; omega
  have h2 : r.1 < m.1 + 1 := by
    by_contra hge; push Not at hge
    have h := uEmb_val_le (U := U) (a := ⟨m.1 + 1, by omega⟩) (b := r) hge; omega
  omega

private theorem card_filter_lt_of_between_consecutive {n : ℕ} {U : Finset (Fin n)}
    (m : Fin (U.card - 1)) {j : Fin n}
    (hja : (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 < j.1)
    (hjb : j.1 < (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1) :
    (U.filter (· < j)).card = m.1 + 1 := by
  have hm_lt := m.2
  let uEmb := U.orderEmbOfFin rfl
  let initSet : Finset (Fin U.card) := Finset.univ.filter (fun r : Fin U.card ↦ r.1 ≤ m.1)
  have hEq : U.filter (· < j) = initSet.image uEmb := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, initSet, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxU, hxj⟩
      obtain ⟨r, rfl⟩ : x ∈ Set.range uEmb := by rw [Finset.range_orderEmbOfFin]; exact hxU
      refine ⟨r, ?_, rfl⟩; by_contra hgt; push Not at hgt
      have hge := uEmb_val_le (U := U) (a := ⟨m.1 + 1, by omega⟩) (b := r) hgt
      have hxj_val : (U.orderEmbOfFin rfl r).1 < j.1 := Fin.lt_def.mp hxj; omega
    · rintro ⟨r, hrm, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem U rfl r, Fin.lt_def.mpr ?_⟩
      have hle := uEmb_val_le (U := U) (a := r) (b := ⟨m.1, by omega⟩) hrm
      change (U.orderEmbOfFin rfl r).1 < j.1; omega
  have hcard_init : initSet.card = m.1 + 1 := by
    have hbij : initSet =
        Finset.image (fun r : Fin (m.1 + 1) ↦ (⟨r.1, by omega⟩ : Fin U.card)) Finset.univ := by
      ext r; simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr ↦ ⟨⟨r.1, by omega⟩, rfl⟩,
        fun ⟨k, hk⟩ ↦ by subst hk; exact Nat.lt_succ_iff.mp k.2⟩
    rw [hbij, Finset.card_image_of_injective _
        (fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)),
      Finset.card_univ, Fintype.card_fin]
  rw [hEq, Finset.card_image_of_injective _ uEmb.injective, hcard_init]

private theorem optimalClusteringSigns_first_eq {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) (hcard : 0 < U.card) {j : Fin n}
    (hj : j.1 < (U.orderEmbOfFin rfl ⟨0, hcard⟩).1) :
    optimalClusteringSigns U xBar yBar sgn kChoice j =
      signEdgeProd xBar yBar sgn j.1 (U.orderEmbOfFin rfl ⟨0, hcard⟩).1 := by
  have hjU := not_mem_U_of_lt_first hcard hj
  simp [optimalClusteringSigns, hjU, hcard, hj]

private theorem optimalClusteringSigns_last_eq {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) (hcard : 0 < U.card) {j : Fin n}
    (hj : (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1 < j.1) :
    optimalClusteringSigns U xBar yBar sgn kChoice j =
      signEdgeProd xBar yBar sgn
        (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1 j.1 := by
  have hjU := not_mem_U_of_gt_last hcard hj
  have hfirst : ¬ j.1 < (U.orderEmbOfFin rfl ⟨0, hcard⟩).1 := by
    have h := uEmb_val_le (U := U) (a := ⟨0, hcard⟩)
      (b := ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩) (Nat.zero_le _); omega
  simp [optimalClusteringSigns, hjU, hcard, hfirst, hj]

private theorem optimalClusteringSigns_interior_eq {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) (m : Fin (U.card - 1)) {j : Fin n}
    (hja : (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 < j.1)
    (hjb : j.1 < (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1) :
    optimalClusteringSigns U xBar yBar sgn kChoice j =
      if j.1 ≤ kChoice m then
        signEdgeProd xBar yBar sgn (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 j.1
      else
        signEdgeProd xBar yBar sgn j.1
          (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1 := by
  have hm_lt := m.2; have hcard : 0 < U.card := by omega
  have hjU := not_mem_U_of_between_consecutive m hja hjb
  have hfirst : ¬ j.1 < (U.orderEmbOfFin rfl ⟨0, hcard⟩).1 := by
    have h := uEmb_val_le (U := U) (a := ⟨0, hcard⟩) (b := ⟨m.1, by omega⟩) (Nat.zero_le _); omega
  have hlast : ¬ (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1 < j.1 := by
    have h := uEmb_val_le (U := U) (a := ⟨m.1 + 1, by omega⟩)
      (b := ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩) (by dsimp; omega); omega
  have hc := card_filter_lt_of_between_consecutive m hja hjb
  have hm_eq : (⟨(U.filter (· < j)).card - 1, by omega⟩ : Fin (U.card - 1)) = m :=
    Fin.ext (by simp [hc])
  have idx₁ : (⟨(U.filter (· < j)).card - 1, by omega⟩ : Fin U.card) = ⟨m.1, by omega⟩ :=
    Fin.ext (by simp [hc])
  have idx₂ : (⟨(U.filter (· < j)).card - 1 + 1, by omega⟩ : Fin U.card) = ⟨m.1 + 1, by omega⟩ :=
    Fin.ext (by simp [hc])
  simp only [optimalClusteringSigns, hjU, hcard, hfirst, hlast, ↓reduceDIte, hm_eq, idx₁, idx₂]

/-- Last-chunk forward recurrence: `s*_{e+1} = sgn(w_{e, e+1}) s*_e` for `i_L ≤ e < n - 1` when
`U` is nonempty. -/
theorem optimalClusteringSigns_lastChunk_succ {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty)
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) {e : Fin (n - 1)}
    (he : chunkBoundary U ⟨U.card, by omega⟩ ≤ e.1) :
    optimalClusteringSigns U xBar yBar sgn kChoice (rightAdjLocus e) =
      sgn (edgeWeight xBar yBar e) *
        optimalClusteringSigns U xBar yBar sgn kChoice (leftAdjLocus e) := by
  have hcard : 0 < U.card := Finset.card_pos.mpr hU
  have hlast_eq : chunkBoundary U ⟨U.card, by omega⟩ =
      (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1 := by
    have hidx : (⟨U.card, by omega⟩ : Fin (U.card + 2)) = ⟨(U.card - 1) + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hidx, chunkBoundary_succ_of_lt U (Nat.sub_lt hcard Nat.zero_lt_one)]
  rw [hlast_eq] at he
  rw [optimalClusteringSigns_last_eq xBar yBar sgn kChoice hcard (by dsimp; omega),
    signEdgeProd_insert_right xBar yBar sgn he]
  by_cases heq : e.1 = (U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩).1
  · have hl_eq : leftAdjLocus e =
        U.orderEmbOfFin rfl ⟨U.card - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ := Fin.ext heq
    rw [hl_eq, optimalClusteringSigns_of_mem _ _ _ _ (Finset.orderEmbOfFin_mem U rfl _),
      ← heq, signEdgeProd_self]
  · rw [optimalClusteringSigns_last_eq xBar yBar sgn kChoice hcard (by dsimp; omega)]

/-- First-chunk backward recurrence: `s*_e = sgn(w_{e, e+1}) s*_{e+1}` for `0 ≤ e < i_1` when `U`
is nonempty. -/
theorem optimalClusteringSigns_firstChunk_pred {n : ℕ} {U : Finset (Fin n)} (hU : U.Nonempty)
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    (kChoice : Fin (U.card - 1) → ℕ) {e : Fin (n - 1)}
    (he : e.1 < chunkBoundary U ⟨1, by omega⟩) :
    optimalClusteringSigns U xBar yBar sgn kChoice (leftAdjLocus e) =
      sgn (edgeWeight xBar yBar e) *
        optimalClusteringSigns U xBar yBar sgn kChoice (rightAdjLocus e) := by
  have hcard : 0 < U.card := Finset.card_pos.mpr hU
  rw [chunkBoundary_succ_of_lt U hcard] at he
  rw [optimalClusteringSigns_first_eq xBar yBar sgn kChoice hcard he,
    signEdgeProd_insert_left xBar yBar sgn he]
  by_cases heq : e.1 + 1 = (U.orderEmbOfFin rfl ⟨0, hcard⟩).1
  · have hr_eq : rightAdjLocus e = U.orderEmbOfFin rfl ⟨0, hcard⟩ := Fin.ext heq
    rw [hr_eq, optimalClusteringSigns_of_mem _ _ _ _ (Finset.orderEmbOfFin_mem U rfl _),
      ← heq, signEdgeProd_self]
  · rw [optimalClusteringSigns_first_eq xBar yBar sgn kChoice hcard (by dsimp; omega)]

/-- Interior-chunk forward recurrence (`i_{m+1} ≤ e < kChoice m`):
`s*_{e+1} = sgn(w_{e, e+1}) s*_e`. -/
theorem optimalClusteringSigns_interiorChunk_forward {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    {kChoice : Fin (U.card - 1) → ℕ} (m : Fin (U.card - 1))
    (hkb : kChoice m < (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1)
    {e : Fin (n - 1)} (hea : (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 ≤ e.1)
    (hek : e.1 < kChoice m) :
    optimalClusteringSigns U xBar yBar sgn kChoice (rightAdjLocus e) =
      sgn (edgeWeight xBar yBar e) *
        optimalClusteringSigns U xBar yBar sgn kChoice (leftAdjLocus e) := by
  have hm_lt := m.2
  have hr_eval := optimalClusteringSigns_interior_eq xBar yBar sgn kChoice m
    (j := rightAdjLocus e) (by dsimp; omega) (by dsimp; omega)
  have hr_le : (rightAdjLocus e).1 ≤ kChoice m := by dsimp; omega
  rw [hr_eval, ite_eq_left_iff.mpr fun h ↦ False.elim (h hr_le),
    signEdgeProd_insert_right xBar yBar sgn hea]
  by_cases heq : e.1 = (U.orderEmbOfFin rfl ⟨m.1, by omega⟩).1
  · have hl_eq : leftAdjLocus e = U.orderEmbOfFin rfl ⟨m.1, by omega⟩ := Fin.ext heq
    rw [hl_eq, optimalClusteringSigns_of_mem _ _ _ _ (Finset.orderEmbOfFin_mem U rfl _),
      ← heq, signEdgeProd_self]
  · have hl_eval := optimalClusteringSigns_interior_eq xBar yBar sgn kChoice m
      (j := leftAdjLocus e) (by dsimp; omega) (by dsimp; omega)
    have hl_le : (leftAdjLocus e).1 ≤ kChoice m := by dsimp; omega
    rw [hl_eval, ite_eq_left_iff.mpr fun h ↦ False.elim (h hl_le)]

/-- Interior-chunk backward recurrence (`kChoice m < e < i_{m+2}`):
`s*_e = sgn(w_{e, e+1}) s*_{e+1}`. -/
theorem optimalClusteringSigns_interiorChunk_backward {n : ℕ} {U : Finset (Fin n)}
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) (sgn : ℝ → ℝ)
    {kChoice : Fin (U.card - 1) → ℕ} (m : Fin (U.card - 1))
    (hak : (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 ≤ kChoice m)
    {e : Fin (n - 1)} (hek : kChoice m < e.1)
    (heb : e.1 < (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1) :
    optimalClusteringSigns U xBar yBar sgn kChoice (leftAdjLocus e) =
      sgn (edgeWeight xBar yBar e) *
        optimalClusteringSigns U xBar yBar sgn kChoice (rightAdjLocus e) := by
  have hm_lt := m.2
  have hl_eval := optimalClusteringSigns_interior_eq xBar yBar sgn kChoice m
    (j := leftAdjLocus e) (by dsimp; omega) heb
  have hl_nle : ¬ (leftAdjLocus e).1 ≤ kChoice m := by dsimp; omega
  rw [hl_eval, ite_eq_right_iff.mpr fun h ↦ False.elim (hl_nle h),
    signEdgeProd_insert_left xBar yBar sgn heb]
  by_cases heq : e.1 + 1 = (U.orderEmbOfFin rfl ⟨m.1 + 1, by omega⟩).1
  · have hr_eq : rightAdjLocus e = U.orderEmbOfFin rfl ⟨m.1 + 1, by omega⟩ := Fin.ext heq
    rw [hr_eq, optimalClusteringSigns_of_mem _ _ _ _ (Finset.orderEmbOfFin_mem U rfl _),
      ← heq, signEdgeProd_self]
  · have hr_eval := optimalClusteringSigns_interior_eq xBar yBar sgn kChoice m
      (j := rightAdjLocus e) (by dsimp; omega) (by dsimp; omega)
    have hr_nle : ¬ (rightAdjLocus e).1 ≤ kChoice m := by dsimp; omega
    rw [hr_eval, ite_eq_right_iff.mpr fun h ↦ False.elim (hr_nle h)]

/-! ### Chunk optimality and global optimality without `U.Nonempty` -/

private theorem telescope_sign_prod {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1) :
    ∀ (a d : ℕ) (had : a + d < n),
      (∏ e ∈ chunkEdgeRange n a (a + d), s (leftAdjLocus e) * s (rightAdjLocus e)) =
        s ⟨a, by omega⟩ * s ⟨a + d, had⟩
  | a, 0, had => by
      have hempty : chunkEdgeRange n a (a + 0) = ∅ := by ext e; simp
      rw [hempty, Finset.prod_empty]; rcases hs ⟨a, had⟩ with h | h <;> simp [h]
  | a, d + 1, had => by
      have hed : a + d < n - 1 := by omega
      have hins : chunkEdgeRange n a (a + (d + 1)) =
          insert ⟨a + d, hed⟩ (chunkEdgeRange n a (a + d)) := by
        ext e; simp only [mem_chunkEdgeRange, Finset.mem_insert, Fin.ext_iff]; omega
      rw [hins, Finset.prod_insert (by simp), telescope_sign_prod hs a d (by omega)]
      have hsq : s ⟨a + d, by omega⟩ * s ⟨a + d, by omega⟩ = 1 := by
        rcases hs ⟨a + d, by omega⟩ with h | h <;> rw [h] <;> norm_num
      change (s ⟨a + d, by omega⟩ * s ⟨a + (d + 1), had⟩) *
          (s ⟨a, by omega⟩ * s ⟨a + d, by omega⟩) = s ⟨a, by omega⟩ * s ⟨a + (d + 1), had⟩
      calc (s ⟨a + d, by omega⟩ * s ⟨a + (d + 1), had⟩) * (s ⟨a, by omega⟩ * s ⟨a + d, by omega⟩)
        _ = s ⟨a, by omega⟩ * (s ⟨a + d, by omega⟩ * s ⟨a + d, by omega⟩) *
              s ⟨a + (d + 1), had⟩ := by ring
        _ = s ⟨a, by omega⟩ * s ⟨a + (d + 1), had⟩ := by rw [hsq]; ring

private theorem weight_mul_sign_le_abs (w a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    w * a * b ≤ |w| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | simpa using le_abs_self w | simpa using neg_le_abs w

private theorem sign_step_left_one {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (w u v : ℝ)
    (hv : v = 1 ∨ v = -1) (hu : u = sgn w * v) : sgn w * u * v = 1 := by
  have hsq : v * v = 1 := by rcases hv with rfl | rfl <;> norm_num
  rw [hu]; calc sgn w * (sgn w * v) * v = (sgn w * sgn w) * (v * v) := by ring
    _ = 1 := by rw [hsgn.mul_self, hsq, mul_one]

private theorem sign_step_right_one {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) (w u v : ℝ)
    (hu : u = 1 ∨ u = -1) (hv : v = sgn w * u) : sgn w * u * v = 1 := by
  have hsq : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  rw [hv]; calc sgn w * u * (sgn w * u) = (sgn w * sgn w) * (u * u) := by ring
    _ = 1 := by rw [hsgn.mul_self, hsq, mul_one]

private theorem le_chunkWeightSum_optimal_interior {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn)
    {kChoice : Fin (U.card - 1) → ℕ} (hk : IsInteriorMinChoice U xBar yBar kChoice)
    (m : Fin (U.card - 1)) {s : Fin n → ℝ} (hs : IsClusteringSignVec U s) :
    let a := (U.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1
    let b := (U.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1
    let sStar := optimalClusteringSigns U xBar yBar sgn kChoice
    (∑ e ∈ chunkEdgeRange n a b, edgeWeight xBar yBar e * s (leftAdjLocus e) *
        s (rightAdjLocus e)) ≤
      ∑ e ∈ chunkEdgeRange n a b, edgeWeight xBar yBar e * sStar (leftAdjLocus e) *
        sStar (rightAdjLocus e) := by
  intro a b sStar
  have hm_lt := m.2
  have hsStar := isClusteringSignVec_optimalClusteringSigns U xBar yBar hsgn kChoice
  have hterm : ∀ (e : Fin (n - 1)) (u v : ℝ), edgeWeight xBar yBar e * u * v =
      |edgeWeight xBar yBar e| * (sgn (edgeWeight xBar yBar e) * u * v) := fun e u v ↦ by
    nth_rw 1 [hsgn.eq_abs_mul (edgeWeight xBar yBar e)]; ring
  obtain ⟨hkb, hak, hkmin⟩ := hk m
  have hab_le : a ≤ b := uEmb_val_le (by dsimp; omega)
  have hb_lt : b < n := (U.orderEmbOfFin rfl ⟨m.1 + 1, by omega⟩).2
  let ek : Fin (n - 1) := ⟨kChoice m, by omega⟩
  have hek_mem : ek ∈ chunkEdgeRange n a b := mem_chunkEdgeRange.mpr ⟨hak, hkb⟩
  have hnon_k : ∀ e ∈ chunkEdgeRange n a b, e ≠ ek →
      sgn (edgeWeight xBar yBar e) * sStar (leftAdjLocus e) * sStar (rightAdjLocus e) = 1 := by
    intro e he hne; obtain ⟨hea, heb⟩ := mem_chunkEdgeRange.mp he
    rcases lt_or_gt_of_ne (fun h : e.1 = kChoice m ↦ hne (Fin.ext h)) with hlt | hgt
    · exact sign_step_right_one hsgn _ _ _ (hsStar.eq_one_or_eq_neg_one _)
        (optimalClusteringSigns_interiorChunk_forward xBar yBar sgn m hkb hea hlt)
    · exact sign_step_left_one hsgn _ _ _ (hsStar.eq_one_or_eq_neg_one _)
        (optimalClusteringSigns_interiorChunk_backward xBar yBar sgn m hak hgt heb)
  have htele : ∀ {v : Fin n → ℝ}, IsClusteringSignVec U v →
      (∏ e ∈ chunkEdgeRange n a b, v (leftAdjLocus e) * v (rightAdjLocus e)) = 1 := by
    intro v hv; have hb_eq : a + (b - a) = b := by omega
    have ht := telescope_sign_prod hv.eq_one_or_eq_neg_one a (b - a) (by omega)
    simp only [hb_eq] at ht
    rw [ht, hv.eq_one_of_mem (Finset.orderEmbOfFin_mem U rfl ⟨m.1, by omega⟩),
      hv.eq_one_of_mem (Finset.orderEmbOfFin_mem U rfl ⟨m.1 + 1, by omega⟩), mul_one]
  have hprod_eq : (∏ e ∈ chunkEdgeRange n a b,
        sgn (edgeWeight xBar yBar e) * s (leftAdjLocus e) * s (rightAdjLocus e)) =
      sgn (edgeWeight xBar yBar ek) * sStar (leftAdjLocus ek) * sStar (rightAdjLocus ek) := by
    have hsplit : ∀ {v : Fin n → ℝ},
        (∏ e ∈ chunkEdgeRange n a b,
          sgn (edgeWeight xBar yBar e) * v (leftAdjLocus e) * v (rightAdjLocus e)) =
        (∏ e ∈ chunkEdgeRange n a b, sgn (edgeWeight xBar yBar e)) *
          (∏ e ∈ chunkEdgeRange n a b, v (leftAdjLocus e) * v (rightAdjLocus e)) := fun {v} ↦ by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hsingle := Finset.prod_eq_single ek (fun e he hne ↦ hnon_k e he hne)
      (fun hnot ↦ False.elim (hnot hek_mem))
    rw [hsplit, htele hs, mul_one, ← mul_one (∏ e ∈ _, _), ← htele hsStar, ← hsplit, hsingle]
  have hpm_triple : ∀ {v : Fin n → ℝ}, IsClusteringSignVec U v → ∀ e : Fin (n - 1),
      sgn (edgeWeight xBar yBar e) * v (leftAdjLocus e) * v (rightAdjLocus e) = 1 ∨
        sgn (edgeWeight xBar yBar e) * v (leftAdjLocus e) * v (rightAdjLocus e) = -1 := by
    intro v hv e
    rcases hsgn.eq_one_or_eq_neg_one (edgeWeight xBar yBar e) with h1 | h1 <;>
      rcases hv.eq_one_or_eq_neg_one (leftAdjLocus e) with h2 | h2 <;>
      rcases hv.eq_one_or_eq_neg_one (rightAdjLocus e) with h3 | h3 <;> rw [h1, h2, h3] <;> simp
  rcases hpm_triple hsStar ek with hk_pos | hk_neg
  · refine Finset.sum_le_sum fun e he ↦ ?_
    have halign : sgn (edgeWeight xBar yBar e) * sStar (leftAdjLocus e) *
        sStar (rightAdjLocus e) = 1 :=
      if hek : e = ek then hek ▸ hk_pos else hnon_k e he hek
    rw [hterm e (sStar _) (sStar _), halign, mul_one]
    exact weight_mul_sign_le_abs _ _ _ (hs.eq_one_or_eq_neg_one _) (hs.eq_one_or_eq_neg_one _)
  · rw [hk_neg] at hprod_eq
    have hex : ∃ e₀ ∈ chunkEdgeRange n a b,
        sgn (edgeWeight xBar yBar e₀) * s (leftAdjLocus e₀) * s (rightAdjLocus e₀) ≠ 1 := by
      by_contra hall; push Not at hall; linarith [Finset.prod_eq_one hall]
    obtain ⟨e₀, he₀_mem, he₀_ne⟩ := hex
    have he₀_neg := (hpm_triple hs e₀).resolve_left he₀_ne
    classical
    have hlhs_split := (Finset.add_sum_erase (chunkEdgeRange n a b)
      (fun e ↦ edgeWeight xBar yBar e * s (leftAdjLocus e) * s (rightAdjLocus e)) he₀_mem).symm
    have hlhs_abs_split := (Finset.add_sum_erase (chunkEdgeRange n a b)
      (fun e ↦ |edgeWeight xBar yBar e|) he₀_mem).symm
    have hlhs_e0 : edgeWeight xBar yBar e₀ * s (leftAdjLocus e₀) * s (rightAdjLocus e₀) =
        -|edgeWeight xBar yBar e₀| := by rw [hterm e₀, he₀_neg]; ring
    have hlhs_rest : (∑ e ∈ (chunkEdgeRange n a b).erase e₀,
          edgeWeight xBar yBar e * s (leftAdjLocus e) * s (rightAdjLocus e)) ≤
        ∑ e ∈ (chunkEdgeRange n a b).erase e₀, |edgeWeight xBar yBar e| :=
      Finset.sum_le_sum fun e _ ↦ weight_mul_sign_le_abs _ _ _
        (hs.eq_one_or_eq_neg_one _) (hs.eq_one_or_eq_neg_one _)
    have hrhs_split := (Finset.add_sum_erase (chunkEdgeRange n a b)
      (fun e ↦ edgeWeight xBar yBar e * sStar (leftAdjLocus e) * sStar (rightAdjLocus e))
      hek_mem).symm
    have hrhs_abs_split := (Finset.add_sum_erase (chunkEdgeRange n a b)
      (fun e ↦ |edgeWeight xBar yBar e|) hek_mem).symm
    have hrhs_ek : edgeWeight xBar yBar ek * sStar (leftAdjLocus ek) * sStar (rightAdjLocus ek) =
        -|edgeWeight xBar yBar ek| := by rw [hterm ek, hk_neg]; ring
    have hrhs_rest : (∑ e ∈ (chunkEdgeRange n a b).erase ek,
          edgeWeight xBar yBar e * sStar (leftAdjLocus e) * sStar (rightAdjLocus e)) =
        ∑ e ∈ (chunkEdgeRange n a b).erase ek, |edgeWeight xBar yBar e| :=
      Finset.sum_congr rfl fun e he ↦ by
        obtain ⟨he_ne, he_in⟩ := Finset.mem_erase.mp he
        rw [hterm e, hnon_k e he_in he_ne, mul_one]
    obtain ⟨he₀_a, he₀_b⟩ := mem_chunkEdgeRange.mp he₀_mem
    linarith [hkmin e₀ he₀_a he₀_b]

/-- Chunk-wise maximization of `∑_{i = i_ℓ}^{i_{ℓ+1} - 1} w_{i, i+1} s_i s_{i+1}` by
`optimalClusteringSigns` on every chunk `ℓ : Fin (U.card + 1)` for any `U : Finset (Fin n)`. -/
theorem le_chunkWeightSum_optimal {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn)
    {kChoice : Fin (U.card - 1) → ℕ} (hk : IsInteriorMinChoice U xBar yBar kChoice)
    (ℓ : Fin (U.card + 1)) {s : Fin n → ℝ} (hs : IsClusteringSignVec U s) :
    chunkWeightSum U ℓ xBar yBar s ≤
      chunkWeightSum U ℓ xBar yBar (optimalClusteringSigns U xBar yBar sgn kChoice) := by
  let sStar := optimalClusteringSigns U xBar yBar sgn kChoice
  have hsStar := isClusteringSignVec_optimalClusteringSigns U xBar yBar hsgn kChoice
  have hterm : ∀ (e : Fin (n - 1)) (u v : ℝ), edgeWeight xBar yBar e * u * v =
      |edgeWeight xBar yBar e| * (sgn (edgeWeight xBar yBar e) * u * v) := fun e u v ↦ by
    nth_rw 1 [hsgn.eq_abs_mul (edgeWeight xBar yBar e)]; ring
  by_cases hU : U.Nonempty
  · by_cases hℓ0 : ℓ.1 = 0
    · rw [chunkWeightSum_def, chunkWeightSum_def]
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hsucc : ℓ.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hℓ0])
      have he_lt : e.1 < chunkBoundary U ⟨1, by omega⟩ := by
        simpa [hsucc] using (mem_chunkEdges.mp he).2
      have h1 := sign_step_left_one hsgn (edgeWeight xBar yBar e) (sStar (leftAdjLocus e))
        (sStar (rightAdjLocus e)) (hsStar.eq_one_or_eq_neg_one _)
        (optimalClusteringSigns_firstChunk_pred hU xBar yBar sgn kChoice he_lt)
      rw [hterm e (sStar _) (sStar _), h1, mul_one]
      exact weight_mul_sign_le_abs _ _ _ (hs.eq_one_or_eq_neg_one _) (hs.eq_one_or_eq_neg_one _)
    · by_cases hℓL : ℓ.1 = U.card
      · rw [chunkWeightSum_def, chunkWeightSum_def]
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hcast : ℓ.castSucc = ⟨U.card, by omega⟩ := Fin.ext (by simp [hℓL])
        have he_ge : chunkBoundary U ⟨U.card, by omega⟩ ≤ e.1 := by
          simpa [hcast] using (mem_chunkEdges.mp he).1
        have h1 := sign_step_right_one hsgn (edgeWeight xBar yBar e) (sStar (leftAdjLocus e))
          (sStar (rightAdjLocus e)) (hsStar.eq_one_or_eq_neg_one _)
          (optimalClusteringSigns_lastChunk_succ hU xBar yBar sgn kChoice he_ge)
        rw [hterm e (sStar _) (sStar _), h1, mul_one]
        exact weight_mul_sign_le_abs _ _ _ (hs.eq_one_or_eq_neg_one _) (hs.eq_one_or_eq_neg_one _)
      · let m : Fin (U.card - 1) := ⟨ℓ.1 - 1, by omega⟩
        have hm_cast : chunkBoundary U ℓ.castSucc = (U.orderEmbOfFin rfl ⟨m.1, by omega⟩).1 := by
          have hidx : ℓ.castSucc = ⟨m.1 + 1, by omega⟩ := Fin.ext (by simp [m]; omega)
          rw [hidx, chunkBoundary_succ_of_lt U (by omega)]
        have hm_succ : chunkBoundary U ℓ.succ = (U.orderEmbOfFin rfl ⟨m.1 + 1, by omega⟩).1 := by
          have hidx : ℓ.succ = ⟨(m.1 + 1) + 1, by omega⟩ := Fin.ext (by simp [m]; omega)
          rw [hidx, chunkBoundary_succ_of_lt U (by omega)]
        rw [chunkWeightSum_def, chunkWeightSum_def, chunkEdges_def, hm_cast, hm_succ]
        exact le_chunkWeightSum_optimal_interior U xBar yBar hsgn hk m hs
  · rw [chunkWeightSum_def, chunkWeightSum_def]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hstep : sStar (rightAdjLocus e) =
        sgn (edgeWeight xBar yBar e) * sStar (leftAdjLocus e) := by
      dsimp only [sStar]
      rw [optimalClusteringSigns_of_not_nonempty hU xBar yBar sgn kChoice (rightAdjLocus e),
        optimalClusteringSigns_of_not_nonempty hU xBar yBar sgn kChoice (leftAdjLocus e),
        val_rightAdjLocus, val_leftAdjLocus,
        signEdgeProd_insert_right xBar yBar sgn (Nat.zero_le e.1)]
    have h1 := sign_step_right_one hsgn (edgeWeight xBar yBar e) (sStar (leftAdjLocus e))
      (sStar (rightAdjLocus e)) (hsStar.eq_one_or_eq_neg_one _) hstep
    rw [hterm e (sStar _) (sStar _), h1, mul_one]
    exact weight_mul_sign_le_abs _ _ _ (hs.eq_one_or_eq_neg_one _) (hs.eq_one_or_eq_neg_one _)

/-- Global optimality of `optimalClusteringSigns` over all valid sign vectors `s` for arbitrary
`U : Finset (Fin n)`. -/
theorem clusteringObjective_optimalClusteringSigns_le_signed {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn) {kChoice : Fin (U.card - 1) → ℕ}
    (hk : IsInteriorMinChoice U xBar yBar kChoice) {s : Fin n → ℝ}
    (hs : IsClusteringSignVec U s) :
    clusteringObjective (signedX xBar yBar (optimalClusteringSigns U xBar yBar sgn kChoice))
        (signedY xBar yBar (optimalClusteringSigns U xBar yBar sgn kChoice)) ≤
      clusteringObjective (signedX xBar yBar s) (signedY xBar yBar s) := by
  have hsStar := isClusteringSignVec_optimalClusteringSigns U xBar yBar hsgn kChoice
  rw [clusteringObjective_eq_sum_chunkCost U, clusteringObjective_eq_sum_chunkCost U]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  linarith [chunkCost_signed_sub_signed U ℓ xBar yBar
    hsStar.eq_one_or_eq_neg_one hs.eq_one_or_eq_neg_one,
    le_chunkWeightSum_optimal U xBar yBar hsgn hk ℓ hs]

/-- Global optimality of `optimalClusteringSigns` over all `2^{|A|}` homolog-swap assignments
`(x, y)` satisfying `IsHomologSwapAssignment U xBar yBar x y`, for any `U : Finset (Fin n)`. -/
theorem clusteringObjective_optimal_le {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3)) {sgn : ℝ → ℝ} (hsgn : IsUnitSignFn sgn)
    {kChoice : Fin (U.card - 1) → ℕ} (hk : IsInteriorMinChoice U xBar yBar kChoice)
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hCfg : IsHomologSwapAssignment U xBar yBar x y) :
    clusteringObjective (signedX xBar yBar (optimalClusteringSigns U xBar yBar sgn kChoice))
        (signedY xBar yBar (optimalClusteringSigns U xBar yBar sgn kChoice)) ≤
      clusteringObjective x y := by
  obtain ⟨s, hs, rfl, rfl⟩ := (isHomologSwapAssignment_iff_exists_signVec U xBar yBar x y).mp hCfg
  exact clusteringObjective_optimalClusteringSigns_le_signed U xBar yBar hsgn hk hs

/-- Specialization of global clustering optimality to `canonicalOptimalSigns U xBar yBar`. -/
theorem clusteringObjective_canonicalOptimalSigns_le {n : ℕ} (U : Finset (Fin n))
    (xBar yBar : Fin n → EuclideanSpace ℝ (Fin 3))
    {x y : Fin n → EuclideanSpace ℝ (Fin 3)} (hCfg : IsHomologSwapAssignment U xBar yBar x y) :
    clusteringObjective (signedX xBar yBar (canonicalOptimalSigns U xBar yBar))
        (signedY xBar yBar (canonicalOptimalSigns U xBar yBar)) ≤
      clusteringObjective x y :=
  clusteringObjective_optimal_le U xBar yBar isUnitSignFn_canonicalSign
    (isInteriorMinChoice_canonical U xBar yBar) hCfg

/-! ### Intended-domain `n = 6` non-vacuity witness across all three chunk regimes -/

/-- Explicit unambiguous locus set `U = {1, 4}` for `n = 6` diploid loci. -/
def witnessU6 : Finset (Fin 6) := {1, 4}

/-- Definitional unfolding of `witnessU6`. -/
theorem witnessU6_def : witnessU6 = ({1, 4} : Finset (Fin 6)) := by rfl

/-- Explicit ambiguous locus set `A = {0, 2, 3, 5}` exercising first, frustrated interior, and last
chunks simultaneously. -/
def witnessA6 : Finset (Fin 6) := {0, 2, 3, 5}

/-- Definitional unfolding of `witnessA6`. -/
theorem witnessA6_def : witnessA6 = ({0, 2, 3, 5} : Finset (Fin 6)) := by rfl

/-- `(witnessU6, witnessA6)` partitions `Fin 6`. -/
theorem isLocusPartition_witness6 : IsLocusPartition witnessU6 witnessA6 := by
  rw [isLocusPartition_iff]; refine ⟨by decide, fun i ↦ ?_⟩; fin_cases i <;> decide

private theorem witnessU6_card : witnessU6.card = 2 := by decide

private theorem witnessU6_emb0 :
    witnessU6.orderEmbOfFin rfl ⟨0, by rw [witnessU6_card]; omega⟩ = 1 := by
  rw [Finset.orderEmbOfFin_zero rfl (by rw [witnessU6_card]; omega)]; decide

private theorem witnessU6_emb1 :
    witnessU6.orderEmbOfFin rfl ⟨1, by rw [witnessU6_card]; omega⟩ = 4 := by
  have hidx : (⟨1, by rw [witnessU6_card]; omega⟩ : Fin witnessU6.card) =
      ⟨witnessU6.card - 1, Nat.sub_lt (by rw [witnessU6_card]; omega) Nat.zero_lt_one⟩ :=
    Fin.ext (by simp [witnessU6_card])
  rw [hidx, Finset.orderEmbOfFin_last rfl (by rw [witnessU6_card]; omega)]; decide

private def witnessOffsetY (i : Fin 6) : ℝ :=
  match i.1 with | 0 => -1 | 1 => 2 | 2 => -3 | 3 => 0 | 4 => 1 | _ => -1

private def witnessOffsetZ (i : Fin 6) : ℝ :=
  match i.1 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 3 | _ => -2

/-- Explicit `6`-locus first-homolog estimate `xBar` in `ℝ³`. -/
def witnessXBar6 (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![10 * (i.1 : ℝ), witnessOffsetY i, witnessOffsetZ i]

/-- Explicit `6`-locus second-homolog estimate `yBar` in `ℝ³`. -/
def witnessYBar6 (i : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![10 * (i.1 : ℝ), -witnessOffsetY i, -witnessOffsetZ i]

/-- All `12` homologous beads in `(witnessXBar6, witnessYBar6)` are pairwise distinct in `ℝ³`. -/
theorem injective_diploidBeadSeq_witness6 :
    Function.Injective (diploidBeadSeq witnessXBar6 witnessYBar6) := by
  rw [injective_diploidBeadSeq_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h0 := congr_fun (congr_arg WithLp.ofLp hij) 0
    simp only [witnessXBar6, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  · have h0 := congr_fun (congr_arg WithLp.ofLp hij) 0
    simp only [witnessYBar6, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
  · have h0 := congr_fun (congr_arg WithLp.ofLp hij) 0
    simp only [witnessXBar6, witnessYBar6, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
    obtain rfl : i = j := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
    have h1 := congr_fun (congr_arg WithLp.ofLp hij) 1
    have h2 := congr_fun (congr_arg WithLp.ofLp hij) 2
    simp only [witnessXBar6, witnessYBar6, WithLp.ofLp_toLp, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2
    fin_cases i <;> simp [witnessOffsetY, witnessOffsetZ] at h1 h2 <;> linarith

private theorem witness6_edgeWeights :
    edgeWeight witnessXBar6 witnessYBar6 0 = -8 ∧ edgeWeight witnessXBar6 witnessYBar6 1 = -24 ∧
      edgeWeight witnessXBar6 witnessYBar6 2 = -4 ∧ edgeWeight witnessXBar6 witnessYBar6 3 = -12 ∧
      edgeWeight witnessXBar6 witnessYBar6 4 = -28 := by
  have heval : ∀ e : Fin 5, edgeWeight witnessXBar6 witnessYBar6 e =
      4 * (witnessOffsetY (leftAdjLocus e) * witnessOffsetY (rightAdjLocus e) +
        witnessOffsetZ (leftAdjLocus e) * witnessOffsetZ (rightAdjLocus e)) := fun e ↦ by
    rw [edgeWeight_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      witnessXBar6, witnessYBar6, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  simp only [heval, witnessOffsetY, witnessOffsetZ]; norm_num

/-- Intended-domain `n = 6` non-vacuity and strict symmetry-breaking improvement across all three
chunk regimes (`{0}`, frustrated `{2, 3}`, and `{5}`). -/
theorem witness6_strict_clustering_improvement :
    let CP := partiallyAmbiguousCountMatrix
      (powerLawUnambiguous 1 (-2) (diploidBeadSeq witnessXBar6 witnessYBar6))
    let kChoice : Fin (witnessU6.card - 1) → ℕ := fun _ ↦ 2
    let sOpt := optimalClusteringSigns witnessU6 witnessXBar6 witnessYBar6 canonicalSign kChoice
    let xOpt := signedX witnessXBar6 witnessYBar6 sOpt
    let yOpt := signedY witnessXBar6 witnessYBar6 sOpt
    IsInteriorMinChoice witnessU6 witnessXBar6 witnessYBar6 kChoice ∧
      IsHomologSwapAssignment witnessU6 witnessXBar6 witnessYBar6 xOpt yOpt ∧
      localOptimizationObjective witnessU6 witnessA6 CP witnessXBar6 witnessYBar6 = 0 ∧
      localOptimizationObjective witnessU6 witnessA6 CP xOpt yOpt = 0 ∧
      clusteringObjective xOpt yOpt + 144 = clusteringObjective witnessXBar6 witnessYBar6 ∧
      ∀ x y : Fin 6 → EuclideanSpace ℝ (Fin 3),
        IsHomologSwapAssignment witnessU6 witnessXBar6 witnessYBar6 x y →
          clusteringObjective xOpt yOpt ≤ clusteringObjective x y := by
  intro CP kChoice sOpt xOpt yOpt
  have hcard := witnessU6_card
  obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := witness6_edgeWeights
  have hk : IsInteriorMinChoice witnessU6 witnessXBar6 witnessYBar6 kChoice := by
    intro m; have hm0 : m.1 = 0 := by have := m.2; omega
    have ha : (witnessU6.orderEmbOfFin rfl ⟨m.1, by have := m.2; omega⟩).1 = 1 := by
      have hidx : (⟨m.1, by have := m.2; omega⟩ : Fin witnessU6.card) =
          ⟨0, by rw [hcard]; omega⟩ := Fin.ext hm0
      simpa [hidx] using congr_arg Fin.val witnessU6_emb0
    have hb : (witnessU6.orderEmbOfFin rfl ⟨m.1 + 1, by have := m.2; omega⟩).1 = 4 := by
      have hidx : (⟨m.1 + 1, by have := m.2; omega⟩ : Fin witnessU6.card) =
          ⟨1, by rw [hcard]; omega⟩ := Fin.ext (by simp [hm0])
      simpa [hidx] using congr_arg Fin.val witnessU6_emb1
    refine ⟨by dsimp [kChoice]; omega, by dsimp [kChoice]; omega, fun e hea heb ↦ ?_⟩
    have hek_eq : (⟨kChoice m, by dsimp [kChoice]; omega⟩ : Fin 5) = 2 :=
      Fin.ext (by dsimp [kChoice])
    rw [hek_eq, hw2]
    fin_cases e
    · dsimp at hea; omega
    · change |-4| ≤ |edgeWeight witnessXBar6 witnessYBar6 1|; rw [hw1]; norm_num
    · change |-4| ≤ |edgeWeight witnessXBar6 witnessYBar6 2|; rw [hw2]
    · change |-4| ≤ |edgeWeight witnessXBar6 witnessYBar6 3|; rw [hw3]; norm_num
    · dsimp at heb; omega
  have hsOpt_vec := isClusteringSignVec_optimalClusteringSigns witnessU6 witnessXBar6 witnessYBar6
    isUnitSignFn_canonicalSign kChoice
  have hCfgOpt := isHomologSwapAssignment_signed witnessXBar6 witnessYBar6 hsOpt_vec
  have hUA : Disjoint witnessU6 witnessA6 := (isLocusPartition_iff.mp isLocusPartition_witness6).1
  have hLocBar := localOptimizationObjective_eq_zero_of_noiseless hUA witnessXBar6 witnessYBar6
  have hLocOpt : localOptimizationObjective witnessU6 witnessA6 CP xOpt yOpt = 0 := by
    rw [localOptimizationObjective_eq_of_isHomologSwapAssignment witnessU6 witnessA6 CP hCfgOpt,
      hLocBar]
  have hs1 : sOpt 1 = 1 := optimalClusteringSigns_of_mem _ _ _ _ (by decide)
  have hs4 : sOpt 4 = 1 := optimalClusteringSigns_of_mem _ _ _ _ (by decide)
  have hb1 : chunkBoundary witnessU6 ⟨1, by omega⟩ = 1 := by
    rw [chunkBoundary_succ_of_lt witnessU6 (by rw [hcard]; omega), witnessU6_emb0]; rfl
  have hbL : chunkBoundary witnessU6 ⟨witnessU6.card, by omega⟩ = 4 := by
    have hidx : (⟨witnessU6.card, by omega⟩ : Fin (witnessU6.card + 2)) = ⟨1 + 1, by omega⟩ :=
      Fin.ext (by simp [hcard])
    rw [hidx, chunkBoundary_succ_of_lt witnessU6 (by rw [hcard]; omega), witnessU6_emb1]; rfl
  have hs0 : sOpt 0 = -1 := by
    have h := optimalClusteringSigns_firstChunk_pred (U := witnessU6) ⟨1, by decide⟩
      witnessXBar6 witnessYBar6 canonicalSign kChoice (e := (0 : Fin 5)) (by change 0 < _; omega)
    change sOpt 0 = canonicalSign (edgeWeight witnessXBar6 witnessYBar6 0) * sOpt 1 at h
    rw [h, hw0, hs1]; norm_num [canonicalSign]
  have hs5 : sOpt 5 = -1 := by
    have h := optimalClusteringSigns_lastChunk_succ (U := witnessU6) ⟨1, by decide⟩
      witnessXBar6 witnessYBar6 canonicalSign kChoice (e := (4 : Fin 5)) (by change _ ≤ 4; omega)
    change sOpt 5 = canonicalSign (edgeWeight witnessXBar6 witnessYBar6 4) * sOpt 4 at h
    rw [h, hw4, hs4]; norm_num [canonicalSign]
  let m₀ : Fin (witnessU6.card - 1) := ⟨0, by rw [hcard]; omega⟩
  have ha0 : (witnessU6.orderEmbOfFin rfl ⟨m₀.1, by have := m₀.2; omega⟩).1 = 1 := by
    simpa using congr_arg Fin.val witnessU6_emb0
  have hb0 : (witnessU6.orderEmbOfFin rfl ⟨m₀.1 + 1, by have := m₀.2; omega⟩).1 = 4 := by
    simpa using congr_arg Fin.val witnessU6_emb1
  have hs2 : sOpt 2 = -1 := by
    have h := optimalClusteringSigns_interiorChunk_forward witnessXBar6 witnessYBar6 canonicalSign
      (kChoice := kChoice) m₀ (by dsimp [kChoice]; omega) (e := (1 : Fin 5))
      (by change _ ≤ 1; omega) (by dsimp [kChoice]; omega)
    change sOpt 2 = canonicalSign (edgeWeight witnessXBar6 witnessYBar6 1) * sOpt 1 at h
    rw [h, hw1, hs1]; norm_num [canonicalSign]
  have hs3 : sOpt 3 = -1 := by
    have h := optimalClusteringSigns_interiorChunk_backward witnessXBar6 witnessYBar6 canonicalSign
      (kChoice := kChoice) m₀ (by dsimp [kChoice]; omega) (e := (3 : Fin 5))
      (by dsimp [kChoice]; omega) (by change 3 < _; omega)
    change sOpt 3 = canonicalSign (edgeWeight witnessXBar6 witnessYBar6 3) * sOpt 4 at h
    rw [h, hw3, hs4]; norm_num [canonicalSign]
  have hObjDiff : clusteringObjective xOpt yOpt -
      clusteringObjective witnessXBar6 witnessYBar6 = -144 := by
    let ones : Fin 6 → ℝ := fun _ ↦ 1
    have hBar_eq : clusteringObjective witnessXBar6 witnessYBar6 =
        clusteringObjective (signedX witnessXBar6 witnessYBar6 ones)
          (signedY witnessXBar6 witnessYBar6 ones) := by simp [ones]
    rw [hBar_eq, clusteringObjective_def, clusteringObjective_def, ← Finset.sum_sub_distrib]
    have hsum : (∑ e : Fin 5,
        (adjacentBeadCost xOpt yOpt (leftAdjLocus e) (rightAdjLocus e) -
          adjacentBeadCost (signedX witnessXBar6 witnessYBar6 ones)
            (signedY witnessXBar6 witnessYBar6 ones) (leftAdjLocus e) (rightAdjLocus e))) =
        ∑ e : Fin 5, (edgeWeight witnessXBar6 witnessYBar6 e * 1 * 1 -
          edgeWeight witnessXBar6 witnessYBar6 e * sOpt (leftAdjLocus e) *
            sOpt (rightAdjLocus e)) :=
      Finset.sum_congr rfl fun e _ ↦ adjacentBeadCost_signed_sub_signed witnessXBar6 witnessYBar6
        (hsOpt_vec.eq_one_or_eq_neg_one _) (hsOpt_vec.eq_one_or_eq_neg_one _)
        (Or.inl rfl) (Or.inl rfl)
    rw [hsum, Fin.sum_univ_five]
    change (edgeWeight witnessXBar6 witnessYBar6 0 * 1 * 1 -
        edgeWeight witnessXBar6 witnessYBar6 0 * sOpt 0 * sOpt 1) +
      (edgeWeight witnessXBar6 witnessYBar6 1 * 1 * 1 -
        edgeWeight witnessXBar6 witnessYBar6 1 * sOpt 1 * sOpt 2) +
      (edgeWeight witnessXBar6 witnessYBar6 2 * 1 * 1 -
        edgeWeight witnessXBar6 witnessYBar6 2 * sOpt 2 * sOpt 3) +
      (edgeWeight witnessXBar6 witnessYBar6 3 * 1 * 1 -
        edgeWeight witnessXBar6 witnessYBar6 3 * sOpt 3 * sOpt 4) +
      (edgeWeight witnessXBar6 witnessYBar6 4 * 1 * 1 -
        edgeWeight witnessXBar6 witnessYBar6 4 * sOpt 4 * sOpt 5) = -144
    rw [hw0, hw1, hw2, hw3, hw4, hs0, hs1, hs2, hs3, hs4, hs5]; norm_num
  exact ⟨hk, hCfgOpt, hLocBar, hLocOpt, by linarith, fun x y hCfg ↦
    clusteringObjective_optimal_le witnessU6 witnessXBar6 witnessYBar6
      isUnitSignFn_canonicalSign hk hCfg⟩

end Papers.arxiv_2301_11764
