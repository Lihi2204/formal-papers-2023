module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Definitions, Lee Metric Properties, and Rectangle Packing Equivalence

Core definitions and foundational properties for `arXiv:2306.03685` (Blackburn and Etzion,
"Permutations that Separate Close Elements, and Rectangle Packings in the Torus").

## Main declarations

- `Papers.arxiv_2306_03685.IsClashFree`: `(s, k)`-clash-free permutations of `ZMod n` using the
  canonical Lee weight `ZMod.leeWeight` on `ZMod n`.
- `Papers.arxiv_2306_03685.sigma`: extremal separation parameter `σ(n, k)` as `sSup` over all
  `s` admitting an `(s, k)`-clash-free permutation.
- `Papers.arxiv_2306_03685.rectCells`,
  `Papers.arxiv_2306_03685.isClashFree_iff_pairwiseDisjoint_rectCells`: equivalence between
  `(s, k)`-clash-free permutations and non-overlapping `s × k` rectangle packings in the discrete
  torus `ZMod n × ZMod n`.
- `Papers.arxiv_2306_03685.counterexample_k_eq_one`: counterexample demonstrating that when
  `k = 1` (`1 ≤ k < n`), every permutation is `(s, 1)`-clash-free for all `s : ℕ`, so `σ(n, 1)`
  does not admit a maximum (requiring the sharp repair `2 ≤ k < n`).

## Source correspondence

- `main.tex` (`sec:introduction`, lines 58–82, 151–159):
  Lee metric `||i, j||_n`, `(s, k)`-clash-free permutations, `σ(n, k)`, and the toroidal `s × k`
  rectangle packing reformulation.

## Formalization Notes

- For `k = 1` (`1 ≤ k < n` in `main.tex:65,74,77,153`), `k ≤ ZMod.leeWeight (π i - π j)` holds
  for all distinct `i, j : ZMod n`, so `{s | ∃ π, IsClashFree n s 1 π}` is all of `ℕ` and has no
  maximum (`counterexample_k_eq_one`). All main results on `σ(n, k)` are formalized under the
  sharp repaired hypothesis `2 ≤ k` and `k < n`.
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### Lee Distance Lemmas on `ZMod n` -/

/-- Exact minimum formula for the Lee distance `ZMod.leeWeight (i - j)` on `ZMod n`. -/
theorem leeWeight_sub_eq_min {n : ℕ} [NeZero n] (i j : ZMod n) :
    ZMod.leeWeight (i - j) = min (i - j).val (j - i).val := by
  by_cases h : i = j
  · subst h; simp
  · have hne : i - j ≠ 0 := sub_ne_zero.mpr h
    have hneg : (j - i).val = n - (i - j).val := by
      rw [← neg_sub i j, ZMod.neg_val, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne)]
    rw [ZMod.leeWeight_def, hneg]

/-- Symmetry of the Lee distance `ZMod.leeWeight (i - j)`. -/
theorem leeWeight_sub_comm {n : ℕ} [NeZero n] (i j : ZMod n) :
    ZMod.leeWeight (i - j) = ZMod.leeWeight (j - i) := by
  rw [← ZMod.leeWeight_neg (i - j), neg_sub]

/-- Reflexivity of the Lee distance on `ZMod n`. -/
@[grind =]
theorem leeWeight_sub_self {n : ℕ} (i : ZMod n) : ZMod.leeWeight (i - i) = 0 := by
  simp

/-- The Lee distance vanishes iff the two residues coincide (`n ≠ 0`). -/
@[grind =]
theorem leeWeight_sub_eq_zero_iff {n : ℕ} [NeZero n] (i j : ZMod n) :
    ZMod.leeWeight (i - j) = 0 ↔ i = j := by
  rw [ZMod.leeWeight_eq_zero_iff, sub_eq_zero]

/-- The Lee distance is positive iff the two residues are distinct (`n ≠ 0`). -/
@[grind =]
theorem leeWeight_sub_pos_iff {n : ℕ} [NeZero n] (i j : ZMod n) :
    0 < ZMod.leeWeight (i - j) ↔ i ≠ j := by
  rw [ZMod.leeWeight_pos_iff, sub_ne_zero]

/-- Upper bound `ZMod.leeWeight (i - j) ≤ n / 2` on `ZMod n`. -/
theorem leeWeight_sub_le_half {n : ℕ} (i j : ZMod n) : ZMod.leeWeight (i - j) ≤ n / 2 :=
  ZMod.leeWeight_le_maxElemLeeWeight (i - j)

/-- Upper bound `ZMod.leeWeight (z : ZMod n) ≤ z.natAbs` for integer casts. -/
theorem leeWeight_intCast_le {n : ℕ} [NeZero n] (z : ℤ) :
    ZMod.leeWeight (z : ZMod n) ≤ z.natAbs := by
  have hle : ∀ m : ℕ, ZMod.leeWeight (m : ZMod n) ≤ m := fun m ↦ by
    rw [ZMod.leeWeight_def, ZMod.val_natCast]
    exact min_le_of_left_le (Nat.mod_le m n)
  rcases Int.natAbs_eq z with hz | hz
  · conv_lhs => rw [hz, Int.cast_natCast]
    exact hle z.natAbs
  · rw [← ZMod.leeWeight_neg, ← Int.cast_neg]
    conv_lhs => rw [show -z = (z.natAbs : ℤ) by omega, Int.cast_natCast]
    exact hle z.natAbs

/-- Characterization of `ZMod.leeWeight (i - j) < s` in terms of small forward offsets. -/
theorem leeWeight_sub_lt_iff {n : ℕ} [NeZero n] {s : ℕ} (i j : ZMod n) :
    ZMod.leeWeight (i - j) < s ↔
      (∃ x < s, i = j + (x : ZMod n)) ∨ (∃ x < s, j = i + (x : ZMod n)) := by
  rw [leeWeight_sub_eq_min, min_lt_iff]
  constructor
  · rintro (h | h)
    · left
      refine ⟨(i - j).val, h, ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    · right
      refine ⟨(j - i).val, h, ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · left
      rw [add_sub_cancel_left, ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le x n) hx
    · right
      rw [add_sub_cancel_left, ZMod.val_natCast]
      exact lt_of_le_of_lt (Nat.mod_le x n) hx

/-! ### `(s, k)`-Clash-Free Permutations and `σ(n, k)` -/

/-- A permutation `π : Equiv.Perm (ZMod n)` is `(s, k)`-clash-free if whenever distinct
`i, j : ZMod n` satisfy `ZMod.leeWeight (i - j) < s`, their images satisfy
`k ≤ ZMod.leeWeight (π i - π j)`. -/
@[expose] def IsClashFree (n s k : ℕ) (π : Equiv.Perm (ZMod n)) : Prop :=
  ∀ i j : ZMod n, i ≠ j → ZMod.leeWeight (i - j) < s → k ≤ ZMod.leeWeight (π i - π j)

/-- Definitional unfolding of `IsClashFree`. -/
theorem isClashFree_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsClashFree n s k π =
      (∀ i j : ZMod n, i ≠ j → ZMod.leeWeight (i - j) < s → k ≤ ZMod.leeWeight (π i - π j)) :=
  rfl

/-- Characterization of `IsClashFree`. -/
@[simp, grind =]
theorem isClashFree_iff (n s k : ℕ) (π : Equiv.Perm (ZMod n)) :
    IsClashFree n s k π ↔
      ∀ i j : ZMod n, i ≠ j → ZMod.leeWeight (i - j) < s → k ≤ ZMod.leeWeight (π i - π j) :=
  Iff.rfl

/-- Monotonicity of `(s, k)`-clash-freeness in `s` and `k`. -/
theorem IsClashFree.mono {n s s' k k' : ℕ} {π : Equiv.Perm (ZMod n)}
    (hs : s' ≤ s) (hk : k' ≤ k) (h : IsClashFree n s k π) :
    IsClashFree n s' k' π := fun i j hij hlt ↦
  hk.trans (h i j hij (lt_of_lt_of_le hlt hs))

/-- Symmetry under permutation inversion: if `π` is `(s, k)`-clash-free, then `π.symm` is
`(k, s)`-clash-free. -/
theorem IsClashFree.symm {n s k : ℕ} {π : Equiv.Perm (ZMod n)} (h : IsClashFree n s k π) :
    IsClashFree n k s π.symm := by
  intro i j hij hlt
  by_contra hlt'
  push Not at hlt'
  have h1 := h (π.symm i) (π.symm j) (fun heq ↦ hij (π.symm.injective heq)) hlt'
  simp only [Equiv.apply_symm_apply] at h1
  omega

/-- Equivalence between `(s, k)`-clash-freeness of `π` and `(k, s)`-clash-freeness of `π.symm`. -/
theorem isClashFree_iff_symm {n s k : ℕ} (π : Equiv.Perm (ZMod n)) :
    IsClashFree n s k π ↔ IsClashFree n k s π.symm :=
  ⟨fun h ↦ h.symm, fun h ↦ by simpa using h.symm⟩

/-- Vertical reflection `x ↦ -π x` of a permutation on `ZMod n`. -/
@[expose] def negPerm {n : ℕ} (π : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  π.trans (Equiv.neg (ZMod n))

/-- Evaluation of `negPerm`. -/
@[simp, grind =]
theorem negPerm_apply {n : ℕ} (π : Equiv.Perm (ZMod n)) (x : ZMod n) :
    negPerm π x = -(π x) := rfl

/-- Vertical reflection preserves `(s, k)`-clash-freeness (`n ≠ 0`). -/
theorem IsClashFree.negPerm {n s k : ℕ} [NeZero n] {π : Equiv.Perm (ZMod n)}
    (h : IsClashFree n s k π) : IsClashFree n s k (negPerm π) := by
  intro i j hij hlt
  rw [negPerm_apply, negPerm_apply, neg_sub_neg, leeWeight_sub_comm]
  exact h i j hij hlt

/-- Vertical translation `x ↦ π x + c` of a permutation on `ZMod n`. -/
@[expose] def addConstPerm {n : ℕ} (π : Equiv.Perm (ZMod n)) (c : ZMod n) : Equiv.Perm (ZMod n) :=
  π.trans (Equiv.addRight c)

/-- Evaluation of `addConstPerm`. -/
@[simp, grind =]
theorem addConstPerm_apply {n : ℕ} (π : Equiv.Perm (ZMod n)) (c x : ZMod n) :
    addConstPerm π c x = π x + c := rfl

/-- Vertical translation preserves `(s, k)`-clash-freeness. -/
theorem IsClashFree.addConstPerm {n s k : ℕ} {π : Equiv.Perm (ZMod n)} (c : ZMod n)
    (h : IsClashFree n s k π) : IsClashFree n s k (addConstPerm π c) := by
  intro i j hij hlt
  simpa [addConstPerm, add_sub_add_right_eq_sub] using h i j hij hlt

/-- Every permutation is `(0, k)`-clash-free. -/
theorem isClashFree_zero_left {n k : ℕ} (π : Equiv.Perm (ZMod n)) : IsClashFree n 0 k π :=
  fun _ _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)

/-- Every permutation is `(1, k)`-clash-free (`n ≠ 0`). -/
theorem isClashFree_one_left {n k : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    IsClashFree n 1 k π := by
  intro i j hij hlt
  have hpos : 0 < ZMod.leeWeight (i - j) := (leeWeight_sub_pos_iff i j).mpr hij
  omega

/-- Every permutation is `(s, 0)`-clash-free. -/
theorem isClashFree_zero_right {n s : ℕ} (π : Equiv.Perm (ZMod n)) : IsClashFree n s 0 π :=
  fun _ _ _ _ ↦ Nat.zero_le _

/-- Every permutation is `(s, 1)`-clash-free (`n ≠ 0`). -/
theorem isClashFree_one_right {n s : ℕ} [NeZero n] (π : Equiv.Perm (ZMod n)) :
    IsClashFree n s 1 π := by
  intro i j hij _
  exact (leeWeight_sub_pos_iff (π i) (π j)).mpr (fun heq ↦ hij (π.injective heq))

/-- Case 1 counterexample (`main.tex:65,74,77,153`): when `k = 1` and `n ≥ 2` (so `1 ≤ k < n`),
every permutation of `ZMod n` is `(s, 1)`-clash-free for every `s : ℕ`. Thus no largest `s`
exists, and in particular `(n, 1)`-clash-free permutations exist with `n > (n - 1) / 1`. -/
theorem counterexample_k_eq_one (n : ℕ) (hn : 2 ≤ n) :
    (∀ s : ℕ, ∃ π : Equiv.Perm (ZMod n), IsClashFree n s 1 π) ∧
      ¬ BddAbove {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s 1 π} ∧
      (∃ π : Equiv.Perm (ZMod n), IsClashFree n n 1 π ∧ (n - 1) / 1 < n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun s ↦ ⟨Equiv.refl (ZMod n), isClashFree_one_right _⟩, ?_, ?_⟩
  · intro hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hmem : M + 1 ∈ {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s 1 π} :=
      ⟨Equiv.refl (ZMod n), isClashFree_one_right _⟩
    have hle := hM hmem
    omega
  · exact ⟨Equiv.refl (ZMod n), isClashFree_one_right _, by omega⟩

/-- The extremal clash-free parameter `σ(n, k)`: largest `s` such that an `(s, k)`-clash-free
permutation of `ZMod n` exists. -/
@[expose] noncomputable def sigma (n k : ℕ) : ℕ :=
  sSup {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π}

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (n k : ℕ) :
    sigma n k = sSup {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π} := rfl

/-- When `2 ≤ k < n`, no permutation is `(n, k)`-clash-free. -/
theorem not_isClashFree_of_two_le {n k s : ℕ} (hk : 2 ≤ k) (hkn : k < n) (hs : n ≤ s)
    (π : Equiv.Perm (ZMod n)) : ¬ IsClashFree n s k π := by
  have hn : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  intro hcf
  let i : ZMod n := π.symm 0
  let j : ZMod n := π.symm 1
  have h01 : (0 : ZMod n) ≠ 1 := by
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.zero_ne_one hv
  have hij : i ≠ j := fun heq ↦ h01 (by simpa [i, j] using congrArg π heq)
  have hlee_ij : ZMod.leeWeight (i - j) < s :=
    lt_of_le_of_lt (leeWeight_sub_le_half i j) (by omega)
  have hlee_pi : k ≤ ZMod.leeWeight (π i - π j) := hcf i j hij hlee_ij
  have hpi : π i = 0 := Equiv.apply_symm_apply π 0
  have hpj : π j = 1 := Equiv.apply_symm_apply π 1
  rw [hpi, hpj, zero_sub, ZMod.leeWeight_neg, ZMod.leeWeight_one hn] at hlee_pi
  omega

/-- Boundedness of achievable `s` when `2 ≤ k < n`. -/
theorem bddAbove_clashFree {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    BddAbove {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π} := by
  refine ⟨n, fun s ⟨π, hπ⟩ ↦ ?_⟩
  by_contra hlt
  exact not_isClashFree_of_two_le hk hkn (Nat.le_of_not_ge hlt) π hπ

/-- If `π` is `(s, k)`-clash-free and `2 ≤ k < n`, then `s ≤ sigma n k`. -/
theorem le_sigma_of_isClashFree {n s k : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π) : s ≤ sigma n k :=
  le_csSup (bddAbove_clashFree hk hkn) ⟨π, hπ⟩

/-- When `2 ≤ k < n`, `1 ≤ sigma n k`. -/
theorem one_le_sigma {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) : 1 ≤ sigma n k := by
  have : NeZero n := ⟨by omega⟩
  exact le_sigma_of_isClashFree hk hkn (isClashFree_one_left (Equiv.refl (ZMod n)))

/-- Attainment of `sigma n k`: when `2 ≤ k < n`, a `(sigma n k, k)`-clash-free permutation
exists. -/
theorem exists_isClashFree_sigma {n k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ∃ π : Equiv.Perm (ZMod n), IsClashFree n (sigma n k) k π := by
  have hne : {s : ℕ | ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π}.Nonempty := by
    have : NeZero n := ⟨by omega⟩
    exact ⟨1, Equiv.refl (ZMod n), isClashFree_one_left _⟩
  exact Nat.sSup_mem hne (bddAbove_clashFree hk hkn)

/-- Upper bound characterization of `sigma n k` when `2 ≤ k < n`. -/
theorem sigma_le_iff {n k m : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    sigma n k ≤ m ↔ ∀ s, (∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π) → s ≤ m := by
  refine ⟨fun h s hs ↦ (le_sigma_of_isClashFree hk hkn hs.choose_spec).trans h, fun h ↦ ?_⟩
  exact csSup_le ⟨0, Equiv.refl (ZMod n), isClashFree_zero_left _⟩ h

/-- Exact value characterization of `sigma n k = m` when `2 ≤ k < n`. -/
theorem sigma_eq_iff {n k m : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    sigma n k = m ↔
      (∃ π : Equiv.Perm (ZMod n), IsClashFree n m k π) ∧
        ¬ ∃ π : Equiv.Perm (ZMod n), IsClashFree n (m + 1) k π := by
  constructor
  · rintro rfl
    refine ⟨exists_isClashFree_sigma hk hkn, fun ⟨π, hπ⟩ ↦ ?_⟩
    have hle := le_sigma_of_isClashFree hk hkn hπ
    omega
  · rintro ⟨⟨π, hπ⟩, hno⟩
    refine le_antisymm ?_ (le_sigma_of_isClashFree hk hkn hπ)
    rw [sigma_le_iff hk hkn]
    intro s ⟨π', hπ'⟩
    by_contra hgt
    exact hno ⟨π', hπ'.mono (by omega) le_rfl⟩

/-! ### Toroidal Rectangle Packing Reformulation -/

/-- The `s × k` rectangle `R_i` in the discrete torus `ZMod n × ZMod n` associated with vertex
`i : ZMod n` of a permutation `π : Equiv.Perm (ZMod n)`, having lower-left corner `(i, π i)`
and covering cells `(i + x, π i + y)` for `0 ≤ x < s` and `0 ≤ y < k`. -/
@[expose] def rectCells (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  (Finset.range s).biUnion fun (x : ℕ) ↦
    (Finset.range k).image fun (y : ℕ) ↦ (i + (x : ZMod n), π i + (y : ZMod n))

/-- Definitional unfolding of `rectCells`. -/
theorem rectCells_def (n s k : ℕ) (π : Equiv.Perm (ZMod n)) (i : ZMod n) :
    rectCells n s k π i = (Finset.range s).biUnion fun (x : ℕ) ↦
      (Finset.range k).image fun (y : ℕ) ↦ (i + (x : ZMod n), π i + (y : ZMod n)) := rfl

/-- Membership characterization for `rectCells`. -/
@[simp, grind =]
theorem mem_rectCells_iff {n s k : ℕ} {π : Equiv.Perm (ZMod n)} {i : ZMod n}
    {c : ZMod n × ZMod n} :
    c ∈ rectCells n s k π i ↔
      ∃ x < s, ∃ y < k, c = (i + (x : ZMod n), π i + (y : ZMod n)) := by
  simp only [rectCells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

/-- When `s ≤ n` and `k ≤ n`, each rectangle `rectCells n s k π i` has cardinality `s * k`. -/
theorem card_rectCells {n s k : ℕ} (hs : s ≤ n) (hk : k ≤ n) (π : Equiv.Perm (ZMod n))
    (i : ZMod n) : (rectCells n s k π i).card = s * k := by
  have heq : rectCells n s k π i =
      ((Finset.range s) ×ˢ (Finset.range k)).image
        fun p : ℕ × ℕ ↦ (i + (p.1 : ZMod n), π i + (p.2 : ZMod n)) := by
    ext c
    simp only [mem_rectCells_iff, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    aesop
  rw [heq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro p₁ hp₁ p₂ hp₂ hpair
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp₁ hp₂
  have h1 := congrArg Prod.fst hpair
  have h2 := congrArg Prod.snd hpair
  rw [add_left_cancel_iff] at h1 h2
  have h1' := congrArg ZMod.val h1
  have h2' := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hp₁.1 hs),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hp₂.1 hs)] at h1'
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le hp₁.2 hk),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hp₂.2 hk)] at h2'
  exact Prod.ext h1' h2'

/-- Equivalence (`main.tex:81`) between `(s, k)`-clash-freeness of `π` and pairwise disjointness
of the `s × k` rectangles `rectCells n s k π i` in `ZMod n × ZMod n` (`n ≠ 0`). -/
theorem isClashFree_iff_pairwiseDisjoint_rectCells {n s k : ℕ} [NeZero n]
    (π : Equiv.Perm (ZMod n)) :
    IsClashFree n s k π ↔
      Pairwise (fun i j ↦ Disjoint (rectCells n s k π i) (rectCells n s k π j)) := by
  have aux_lt : ∀ (u v : ZMod n) (t : ℕ),
      ZMod.leeWeight (u - v) < t ↔
        ∃ a < t, ∃ b < t, u + (a : ZMod n) = v + (b : ZMod n) := by
    intro u v t
    rw [leeWeight_sub_lt_iff]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨0, by omega, x, hx, by simp⟩
      · exact ⟨x, hx, 0, by omega, by simp⟩
    · rintro ⟨a, ha, b, hb, hab⟩
      rcases le_total a b with h | h
      · left
        refine ⟨b - a, by omega, ?_⟩
        rw [Nat.cast_sub h]
        calc u = u + (a : ZMod n) - (a : ZMod n) := (add_sub_cancel_right _ _).symm
          _ = v + (b : ZMod n) - (a : ZMod n) := by rw [hab]
          _ = v + ((b : ZMod n) - (a : ZMod n)) := add_sub_assoc _ _ _
      · right
        refine ⟨a - b, by omega, ?_⟩
        rw [Nat.cast_sub h]
        calc v = v + (b : ZMod n) - (b : ZMod n) := (add_sub_cancel_right _ _).symm
          _ = u + (a : ZMod n) - (b : ZMod n) := by rw [hab]
          _ = u + ((a : ZMod n) - (b : ZMod n)) := add_sub_assoc _ _ _
  constructor
  · intro hcf i j hij
    rw [Finset.disjoint_left]
    intro c hci hcj
    rcases mem_rectCells_iff.mp hci with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases mem_rectCells_iff.mp hcj with ⟨x₂, hx₂, y₂, hy₂, heq⟩
    have hx : ZMod.leeWeight (i - j) < s :=
      (aux_lt i j s).mpr ⟨x₁, hx₁, x₂, hx₂, congrArg Prod.fst heq⟩
    have hy : ZMod.leeWeight (π i - π j) < k :=
      (aux_lt (π i) (π j) k).mpr ⟨y₁, hy₁, y₂, hy₂, congrArg Prod.snd heq⟩
    have hk := hcf i j hij hx
    omega
  · intro hdisj i j hij hx
    by_contra hlt
    push Not at hlt
    obtain ⟨x₁, hx₁, x₂, hx₂, hxeq⟩ := (aux_lt i j s).mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, hyeq⟩ := (aux_lt (π i) (π j) k).mp hlt
    have hmem1 : (i + (x₁ : ZMod n), π i + (y₁ : ZMod n)) ∈ rectCells n s k π i :=
      mem_rectCells_iff.mpr ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    have hmem2 : (i + (x₁ : ZMod n), π i + (y₁ : ZMod n)) ∈ rectCells n s k π j :=
      mem_rectCells_iff.mpr ⟨x₂, hx₂, y₂, hy₂, Prod.ext hxeq hyeq⟩
    exact Finset.disjoint_left.mp (hdisj hij) hmem1 hmem2

/-- Unconditional non-vacuity witness showing that the standing parameter hypotheses
(`2 ≤ k < n`, `s = (n - 1) / k`, `n = s * k + r`, `1 ≤ r`, `r < s`, `r < k`,
`Nat.gcd n s * Nat.gcd n k ∣ n`) and `(s, k)`-clash-freeness are jointly inhabited
on `(n, k) = (20, 6)` (`s = 3, r = 2`). -/
theorem nonvacuity_standing_hypotheses :
    let n := 20
    let k := 6
    let s := (n - 1) / k
    let r := n - s * k
    2 ≤ k ∧ k < n ∧ n = s * k + r ∧ 1 ≤ r ∧ r < s ∧ r < k ∧
      Nat.gcd n s * Nat.gcd n k ∣ n ∧
      ∃ π : Equiv.Perm (ZMod n), IsClashFree n s k π := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨MulAction.toPerm (ZMod.unitOfCoprime (n := 20) 7 (by decide)), ?_⟩
  intro i j hij hlt
  have hcast : ∀ a : ZMod 20,
      MulAction.toPerm (ZMod.unitOfCoprime (n := 20) 7 (by decide)) a = (7 : ZMod 20) * a :=
    fun _ ↦ rfl
  simp only [hcast, ← mul_sub]
  rcases (leeWeight_sub_lt_iff i j).mp hlt with ⟨x, hx, hEq⟩ | ⟨x, hx, hEq⟩
  · have hsub : i - j = (x : ZMod 20) := (eq_sub_of_add_eq' hEq.symm).symm
    have hx0 : x ≠ 0 := by rintro rfl; exact hij (by simpa using hEq)
    rw [hsub]
    have hx12 : x = 1 ∨ x = 2 := by omega
    rcases hx12 with rfl | rfl <;> decide
  · have hsub : j - i = (x : ZMod 20) := (eq_sub_of_add_eq' hEq.symm).symm
    have hx0 : x ≠ 0 := by rintro rfl; exact hij (by simpa using hEq.symm)
    rw [← ZMod.leeWeight_neg, ← mul_neg, neg_sub, hsub]
    have hx12 : x = 1 ∨ x = 2 := by omega
    rcases hx12 with rfl | rfl <;> decide

end Papers.arxiv_2306_03685
