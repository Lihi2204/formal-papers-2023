module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Valjakas Djaljapayan, Yen-chi
   Roger Lin, Wei-Hsuan Yu, "Stability for hyperplane covers", arXiv:2306.07574,
   https://arxiv.org/abs/2306.07574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Segments and Cyclic Prefix Rotations of Permutations

Helper module supporting Sections 2 and 3 of *Stability for hyperplane covers*
(Das, Djaljapayan, Lin, Yu, `arXiv:2306.07574`):

* Initial segments `prefixFinset π t` and partial sums `prefixSum c π t`.
* Cyclic rotation `rotatePrefix π t r` of the first `t` entries of a permutation `π ∈ S_n`
  and its partial-sum formulas (`prefixSum_rotatePrefix_le`, `prefixSum_rotatePrefix_gt`).
* Representative set `basePerms n hn` of the `(n - 1)!` cyclic permutations of `Fin n` and the
  full-cycle counting decomposition `card_filter_perm_eq_sum_basePerms`.
-/

namespace Papers.arxiv_2306_07574

public section

open scoped BigOperators Nat

/-! ### Prefix Finsets and Prefix Sums -/

/-- The initial segment `{π(0), …, π(t - 1)}` of a permutation `π ∈ S_n`. -/
def prefixFinset {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t)).image π

lemma prefixFinset_def {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    prefixFinset π t =
      ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t)).image π := by rfl

lemma mem_prefixFinset_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {t : ℕ} {x : Fin n} :
    x ∈ prefixFinset π t ↔ (π.symm x).1 < t := by
  rw [prefixFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    simpa using hj.2
  · intro h
    refine ⟨π.symm x, ?_, by simp⟩
    simp [h]

lemma card_prefixFinset {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (prefixFinset π t).card = t := by
  rw [prefixFinset_def, Finset.card_image_of_injective _ π.injective]
  have hbij : ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t)).card =
      (Finset.range t).card := by
    refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, lt_of_lt_of_le hk ht⟩, by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

/-- The partial sum `∑_{j < t} c (π j)` of the first `t` entries of `c` along `π`. -/
def prefixSum {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t), c (π j)

lemma prefixSum_def {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    prefixSum c π t =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t), c (π j) := by rfl

@[simp]
lemma prefixSum_zero {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefixSum c π 0 = 0 := by
  simp [prefixSum_def]

lemma prefixSum_eq_sum_prefixFinset {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    prefixSum c π t = ∑ x ∈ prefixFinset π t, c x := by
  rw [prefixSum_def, prefixFinset_def, Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]

lemma prefixSum_full {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    prefixSum c π n = ∑ i : Fin n, c i := by
  rw [prefixSum_def]
  have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  exact Equiv.sum_comp π c

lemma prefixSum_succ {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < n) :
    prefixSum c π (t + 1) = prefixSum c π t + c (π ⟨t, ht⟩) := by
  rw [prefixSum_def, prefixSum_def]
  have hset : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t + 1) =
      insert ⟨t, ht⟩ ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < t)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert]
  · ring
  · simp

lemma prefixSum_one {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (hn : 0 < n) :
    prefixSum c π 1 = c (π ⟨0, hn⟩) := by
  rw [prefixSum_succ c π hn, prefixSum_zero, zero_add]

lemma prefixSum_eq_sum_range {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t : ℕ}
    (ht : t ≤ n) :
    prefixSum c π t = ∑ j : Fin t, c (π ⟨j.1, lt_of_lt_of_le j.2 ht⟩) := by
  rw [prefixSum_def]
  refine Finset.sum_bij (fun (j : Fin n) hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := t)) h)
  · intro k _
    exact ⟨⟨k.1, lt_of_lt_of_le k.2 ht⟩, by simp [k.2], rfl⟩
  · intro _ _; rfl

/-! ### Cyclic Prefix Rotations -/

private lemma add_mod_sub_mod_cancel {a r t : ℕ} (ha : a < t) (ht : 0 < t) :
    ((a + r) % t + (t - r % t)) % t = a := by
  have hr : r % t < t := Nat.mod_lt r ht
  calc ((a + r) % t + (t - r % t)) % t
      = ((a + r) + (t - r % t)) % t := Nat.mod_add_mod _ _ _
    _ = ((a + r % t + t * (r / t)) + (t - r % t)) % t := by
        have hdiv : r % t + t * (r / t) = r := Nat.mod_add_div r t
        congr 1; omega
    _ = (a + t * (r / t + 1)) % t := by congr 1; rw [mul_add, mul_one]; omega
    _ = a % t := Nat.add_mul_mod_self_left a t (r / t + 1)
    _ = a := Nat.mod_eq_of_lt ha

private lemma sub_mod_add_cancel {a r t : ℕ} (ha : a < t) (ht : 0 < t) :
    ((a + (t - r % t)) % t + r) % t = a := by
  have hr : r % t < t := Nat.mod_lt r ht
  calc ((a + (t - r % t)) % t + r) % t
      = (a + (t - r % t) + r) % t := Nat.mod_add_mod _ _ _
    _ = (a + (t - r % t) + (r % t + t * (r / t))) % t := by
        rw [Nat.mod_add_div r t]
    _ = (a + t * (r / t + 1)) % t := by congr 1; rw [mul_add, mul_one]; omega
    _ = a % t := Nat.add_mul_mod_self_left a t (r / t + 1)
    _ = a := Nat.mod_eq_of_lt ha

/-- Cyclic shift by `r` on the first `t` indices of `Fin n`, fixing indices `≥ t`. -/
def finRotatePrefix (n t r : ℕ) : Equiv.Perm (Fin n) :=
  if h : 0 < t ∧ t ≤ n then
    { toFun := fun j ↦
        if _ : j.1 < t then ⟨(j.1 + r) % t, lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2⟩ else j
      invFun := fun j ↦
        if _ : j.1 < t then
          ⟨(j.1 + (t - r % t)) % t, lt_of_lt_of_le (Nat.mod_lt _ h.1) h.2⟩
        else j
      left_inv := by
        intro j
        by_cases hj : j.1 < t
        · have hmod : (j.1 + r) % t < t := Nat.mod_lt _ h.1
          simp only [hj, ↓reduceDIte, hmod]
          exact Fin.ext (add_mod_sub_mod_cancel hj h.1)
        · simp [hj]
      right_inv := by
        intro j
        by_cases hj : j.1 < t
        · have hmod : (j.1 + (t - r % t)) % t < t := Nat.mod_lt _ h.1
          simp only [hj, ↓reduceDIte, hmod]
          exact Fin.ext (sub_mod_add_cancel hj h.1)
        · simp [hj] }
  else 1

/-- Rotate the first `t` positions of a permutation `π ∈ S_n` cyclically by `r`, so that
`(rotatePrefix π t r) j = π ((j + r) % t)` for `j < t` and `π j` for `j ≥ t`. -/
def rotatePrefix {n : ℕ} (π : Equiv.Perm (Fin n)) (t r : ℕ) : Equiv.Perm (Fin n) :=
  (finRotatePrefix n t r).trans π

lemma rotatePrefix_def {n : ℕ} (π : Equiv.Perm (Fin n)) (t r : ℕ) :
    rotatePrefix π t r = (finRotatePrefix n t r).trans π := by rfl

lemma rotatePrefix_apply_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t) (htn : t ≤ n)
    (r : ℕ) {j : Fin n} (hj : j.1 < t) :
    rotatePrefix π t r j = π ⟨(j.1 + r) % t, lt_of_lt_of_le (Nat.mod_lt _ ht0) htn⟩ := by
  have h : 0 < t ∧ t ≤ n := ⟨ht0, htn⟩
  simp [rotatePrefix_def, finRotatePrefix, h, hj]

lemma rotatePrefix_apply_ge {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t) (htn : t ≤ n)
    (r : ℕ) {j : Fin n} (hj : t ≤ j.1) :
    rotatePrefix π t r j = π j := by
  have h : 0 < t ∧ t ≤ n := ⟨ht0, htn⟩
  have hnot : ¬ j.1 < t := not_lt.mpr hj
  simp [rotatePrefix_def, finRotatePrefix, h, hnot]

@[simp]
lemma rotatePrefix_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    rotatePrefix π t 0 = π := by
  ext j
  by_cases h : 0 < t ∧ t ≤ n
  · by_cases hj : j.1 < t
    · rw [rotatePrefix_apply_lt π h.1 h.2 0 hj]
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hj])
    · rw [rotatePrefix_apply_ge π h.1 h.2 0 (not_lt.mp hj)]
  · simp [rotatePrefix_def, finRotatePrefix, h]

lemma rotatePrefix_mod {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t) (htn : t ≤ n)
    (r : ℕ) :
    rotatePrefix π t (r % t) = rotatePrefix π t r := by
  ext j
  by_cases hj : j.1 < t
  · rw [rotatePrefix_apply_lt π ht0 htn (r % t) hj, rotatePrefix_apply_lt π ht0 htn r hj]
    exact congrArg (fun k ↦ (π k).1) (Fin.ext (Nat.add_mod_mod j.1 r t))
  · rw [rotatePrefix_apply_ge π ht0 htn (r % t) (not_lt.mp hj),
      rotatePrefix_apply_ge π ht0 htn r (not_lt.mp hj)]

lemma rotatePrefix_rotatePrefix {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t)
    (htn : t ≤ n) (r₁ r₂ : ℕ) :
    rotatePrefix (rotatePrefix π t r₁) t r₂ = rotatePrefix π t (r₁ + r₂) := by
  ext j
  by_cases hj : j.1 < t
  · have hmod : (j.1 + r₂) % t < t := Nat.mod_lt _ ht0
    rw [rotatePrefix_apply_lt _ ht0 htn r₂ hj,
      rotatePrefix_apply_lt π ht0 htn r₁ hmod,
      rotatePrefix_apply_lt π ht0 htn (r₁ + r₂) hj]
    refine congrArg (fun k ↦ (π k).1) (Fin.ext ?_)
    dsimp
    rw [Nat.mod_add_mod]
    congr 1; ring
  · rw [rotatePrefix_apply_ge _ ht0 htn r₂ (not_lt.mp hj),
      rotatePrefix_apply_ge π ht0 htn r₁ (not_lt.mp hj),
      rotatePrefix_apply_ge π ht0 htn (r₁ + r₂) (not_lt.mp hj)]

lemma rotatePrefix_self {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t) (htn : t ≤ n) :
    rotatePrefix π t t = π := by
  rw [← rotatePrefix_mod π ht0 htn t, Nat.mod_self, rotatePrefix_zero]

lemma prefixFinset_rotatePrefix {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht0 : 0 < t)
    (htn : t ≤ n) (r : ℕ) :
    prefixFinset (rotatePrefix π t r) t = prefixFinset π t := by
  ext x
  simp only [prefixFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [rotatePrefix_apply_lt π ht0 htn r hj]
    exact ⟨⟨(j.1 + r) % t, lt_of_lt_of_le (Nat.mod_lt _ ht0) htn⟩, Nat.mod_lt _ ht0, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    let j : Fin n := ⟨(k.1 + (t - r % t)) % t, lt_of_lt_of_le (Nat.mod_lt _ ht0) htn⟩
    refine ⟨j, Nat.mod_lt _ ht0, ?_⟩
    rw [rotatePrefix_apply_lt π ht0 htn r (Nat.mod_lt _ ht0)]
    exact congrArg π (Fin.ext (sub_mod_add_cancel hk ht0))

/-- Prefix sum of a cyclically rotated prefix `rotatePrefix π t r` when `r + ℓ ≤ t`. -/
lemma prefixSum_rotatePrefix_le {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t r ℓ : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n) (hrℓ : r + ℓ ≤ t) :
    prefixSum c (rotatePrefix π t r) ℓ = prefixSum c π (r + ℓ) - prefixSum c π r := by
  have hℓt : ℓ ≤ t := by omega
  have hℓn : ℓ ≤ n := le_trans hℓt htn
  rw [prefixSum_eq_sum_range c _ hℓn, prefixSum_eq_sum_range c π (le_trans hrℓ htn),
    prefixSum_eq_sum_range c π (by omega : r ≤ n)]
  have hsplit : ∑ j : Fin (r + ℓ), c (π ⟨j.1, lt_of_lt_of_le j.2 (le_trans hrℓ htn)⟩) =
      ∑ j : Fin r, c (π ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩) +
      ∑ j : Fin ℓ, c (π ⟨r + j.1, lt_of_lt_of_le (by omega) htn⟩) := by
    rw [Fin.sum_univ_add]
    congr 1
  rw [hsplit, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 < t := lt_of_lt_of_le j.2 hℓt
  rw [rotatePrefix_apply_lt π ht0 htn r hj]
  refine congrArg (fun k ↦ c (π k)) (Fin.ext ?_)
  dsimp
  rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]

/-- Prefix sum of a cyclically rotated prefix `rotatePrefix π t r` when `r + ℓ > t`. -/
lemma prefixSum_rotatePrefix_gt {n : ℕ} (c : Fin n → ℝ) (π : Equiv.Perm (Fin n)) {t r ℓ : ℕ}
    (ht0 : 0 < t) (htn : t ≤ n) (hr : r < t) (hℓ : ℓ ≤ t) (hgt : t < r + ℓ) :
    prefixSum c (rotatePrefix π t r) ℓ =
      prefixSum c π t - prefixSum c π r + prefixSum c π (r + ℓ - t) := by
  have h1 : prefixSum c (rotatePrefix π t r) ℓ =
      ∑ j : Fin (t - r), c (rotatePrefix π t r ⟨j.1, by omega⟩) +
      ∑ j : Fin (r + ℓ - t), c (rotatePrefix π t r ⟨(t - r) + j.1, by omega⟩) := by
    rw [prefixSum_eq_sum_range c _ (le_trans hℓ htn)]
    have heq := Fin.sum_univ_add (a := t - r) (b := r + ℓ - t)
      (fun k : Fin ((t - r) + (r + ℓ - t)) ↦
        c (rotatePrefix π t r ⟨k.1, by omega⟩))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at heq
    rw [← heq]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := (t - r) + (r + ℓ - t))) h)
    · intro k _; exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hfirst : ∑ j : Fin (t - r), c (rotatePrefix π t r ⟨j.1, by omega⟩) =
      prefixSum c π t - prefixSum c π r := by
    have htr : r + (t - r) = t := by omega
    have hle := prefixSum_rotatePrefix_le c π ht0 htn (r := r) (ℓ := t - r) (by omega)
    rw [htr] at hle
    rw [← hle, prefixSum_eq_sum_range c _ (by omega)]
  have hsecond : ∑ j : Fin (r + ℓ - t), c (rotatePrefix π t r ⟨(t - r) + j.1, by omega⟩) =
      prefixSum c π (r + ℓ - t) := by
    rw [prefixSum_eq_sum_range c π (by omega)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (t - r) + j.1 < t := by omega
    rw [rotatePrefix_apply_lt π ht0 htn r hj]
    refine congrArg (fun k ↦ c (π k)) (Fin.ext ?_)
    dsimp
    have hsum : (t - r) + j.1 + r = j.1 + t := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, hfirst, hsecond]

/-! ### Representative Set of Cyclic Permutations of `Fin n` -/

/-- The set of permutations fixing `0` at position `0`, representing the `(n - 1)!` cyclic
permutations of `Fin n` (for `0 < n`). -/
def basePerms (n : ℕ) (hn : 0 < n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π ⟨0, hn⟩ = ⟨0, hn⟩)

lemma mem_basePerms_iff {n : ℕ} {hn : 0 < n} {π : Equiv.Perm (Fin n)} :
    π ∈ basePerms n hn ↔ π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  simp [basePerms]

lemma card_basePerms (n : ℕ) (hn : 0 < n) :
    (basePerms n hn).card = (n - 1) ! := by
  classical
  have hbij : (basePerms n hn ×ˢ (Finset.univ : Finset (Fin n))).card =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine Finset.card_bij (fun p _ ↦ rotatePrefix p.1 n p.2.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨π₁, r₁⟩ hp₁ ⟨π₂, r₂⟩ hp₂ heq
      have h1 : π₁ ⟨0, hn⟩ = ⟨0, hn⟩ := mem_basePerms_iff.mp (Finset.mem_product.mp hp₁).1
      have h2 : π₂ ⟨0, hn⟩ = ⟨0, hn⟩ := mem_basePerms_iff.mp (Finset.mem_product.mp hp₂).1
      have hpos : ∀ (π : Equiv.Perm (Fin n)) (r : Fin n), π ⟨0, hn⟩ = ⟨0, hn⟩ →
          rotatePrefix π n r.1 ⟨(n - r.1) % n, Nat.mod_lt _ hn⟩ = ⟨0, hn⟩ := by
        intro π r hπ
        rw [rotatePrefix_apply_lt π hn le_rfl r.1 (Nat.mod_lt _ hn)]
        have hidx : (⟨((n - r.1) % n + r.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ :
            Fin n) = ⟨0, hn⟩ := by
          apply Fin.ext
          dsimp
          rw [Nat.mod_add_mod]
          have hsum : n - r.1 + r.1 = n := by omega
          rw [hsum, Nat.mod_self]
        rw [hidx, hπ]
      have hpos1 := hpos π₁ r₁ h1
      have hpos2 := hpos π₂ r₂ h2
      rw [heq] at hpos1
      have hinj := congrArg Fin.val ((rotatePrefix π₂ n r₂.1).injective (hpos1.trans hpos2.symm))
      dsimp at hinj
      have hreq : r₁ = r₂ := by
        ext
        by_cases hr1 : r₁.1 = 0 <;> by_cases hr2 : r₂.1 = 0
        · omega
        · rw [hr1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hinj; omega
        · rw [hr2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hinj; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hinj; omega
      subst hreq
      have hπeq : π₁ = π₂ := by
        have hback := congrArg (fun σ ↦ rotatePrefix σ n (n - r₁.1)) heq
        rw [rotatePrefix_rotatePrefix π₁ hn le_rfl, rotatePrefix_rotatePrefix π₂ hn le_rfl] at hback
        have hsum : r₁.1 + (n - r₁.1) = n := by omega
        rwa [hsum, rotatePrefix_self π₁ hn le_rfl, rotatePrefix_self π₂ hn le_rfl] at hback
      exact Prod.ext hπeq rfl
    · intro σ _
      let j : Fin n := σ.symm ⟨0, hn⟩
      let π : Equiv.Perm (Fin n) := rotatePrefix σ n j.1
      have hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
        dsimp [π]
        rw [rotatePrefix_apply_lt σ hn le_rfl j.1 hn]
        have hfin : (⟨(0 + j.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ : Fin n) = j :=
          Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt j.2])
        rw [hfin]
        exact σ.apply_symm_apply ⟨0, hn⟩
      let r : Fin n := ⟨(n - j.1) % n, Nat.mod_lt _ hn⟩
      refine ⟨(π, r), Finset.mem_product.mpr ⟨mem_basePerms_iff.mpr hπ0, Finset.mem_univ _⟩, ?_⟩
      dsimp [π, r]
      rw [rotatePrefix_rotatePrefix σ hn le_rfl, ← rotatePrefix_mod σ hn le_rfl, Nat.add_mod_mod]
      have hsum : j.1 + (n - j.1) = n := by omega
      rw [hsum, Nat.mod_self, rotatePrefix_zero]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at hbij
  have hfac : n ! = (n - 1) ! * n := by
    cases h : n with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_one, Nat.factorial_succ, mul_comm]
  rw [hfac] at hbij
  exact Nat.eq_of_mul_eq_mul_right hn hbij

/-- Full-cycle decomposition of a permutation count: for `0 < n` and any predicate `P` on `S_n`,
`|{σ ∈ S_n | P σ}| = ∑_{π ∈ basePerms n} |{r ∈ Fin n | P (rotatePrefix π n r)}|`. -/
theorem card_filter_perm_eq_sum_basePerms {n : ℕ} (hn : 0 < n)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter P).card =
      ∑ π ∈ basePerms n hn,
        ((Finset.univ : Finset (Fin n)).filter (fun r ↦ P (rotatePrefix π n r.1))).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun σ _ ↦
    let j : Fin n := σ.symm ⟨0, hn⟩
    ⟨rotatePrefix σ n j.1, ⟨(n - j.1) % n, Nat.mod_lt _ hn⟩⟩) ?_ ?_ ?_
  · intro σ hσ
    have hP : P σ := (Finset.mem_filter.mp hσ).2
    let j : Fin n := σ.symm ⟨0, hn⟩
    have hπ0 : rotatePrefix σ n j.1 ⟨0, hn⟩ = ⟨0, hn⟩ := by
      rw [rotatePrefix_apply_lt σ hn le_rfl j.1 hn]
      have hfin : (⟨(0 + j.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ : Fin n) = j :=
        Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt j.2])
      rw [hfin]
      exact σ.apply_symm_apply ⟨0, hn⟩
    have hback : rotatePrefix (rotatePrefix σ n j.1) n ((n - j.1) % n) = σ := by
      rw [rotatePrefix_rotatePrefix σ hn le_rfl, ← rotatePrefix_mod σ hn le_rfl, Nat.add_mod_mod]
      have hsum : j.1 + (n - j.1) = n := by omega
      rw [hsum, Nat.mod_self, rotatePrefix_zero]
    rw [Finset.mem_sigma]
    refine ⟨mem_basePerms_iff.mpr hπ0, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change P (rotatePrefix (rotatePrefix σ n j.1) n ((n - j.1) % n))
    rwa [hback]
  · intro σ₁ _ σ₂ _ heq
    have hback : ∀ σ : Equiv.Perm (Fin n),
        rotatePrefix (rotatePrefix σ n (σ.symm ⟨0, hn⟩).1) n
          ((n - (σ.symm ⟨0, hn⟩).1) % n) = σ := by
      intro σ
      rw [rotatePrefix_rotatePrefix σ hn le_rfl, ← rotatePrefix_mod σ hn le_rfl, Nat.add_mod_mod]
      have hsum : (σ.symm ⟨0, hn⟩).1 + (n - (σ.symm ⟨0, hn⟩).1) = n := by omega
      rw [hsum, Nat.mod_self, rotatePrefix_zero]
    have hrot := congrArg (fun p : (Σ _ : Equiv.Perm (Fin n), Fin n) ↦ rotatePrefix p.1 n p.2.1)
      heq
    dsimp at hrot
    rw [hback σ₁, hback σ₂] at hrot
    exact hrot
  · intro ⟨π, r⟩ hpr
    rw [Finset.mem_sigma] at hpr
    have hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩ := mem_basePerms_iff.mp hpr.1
    have hP : P (rotatePrefix π n r.1) := (Finset.mem_filter.mp hpr.2).2
    let σ := rotatePrefix π n r.1
    have hj : σ.symm ⟨0, hn⟩ = ⟨(n - r.1) % n, Nat.mod_lt _ hn⟩ := by
      apply σ.injective
      rw [σ.apply_symm_apply]
      dsimp [σ]
      rw [rotatePrefix_apply_lt π hn le_rfl r.1 (Nat.mod_lt _ hn)]
      have hidx : (⟨((n - r.1) % n + r.1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) le_rfl⟩ :
          Fin n) = ⟨0, hn⟩ := by
        apply Fin.ext
        dsimp
        rw [Nat.mod_add_mod]
        have hsum : n - r.1 + r.1 = n := by omega
        rw [hsum, Nat.mod_self]
      rw [hidx, hπ0]
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, ?_⟩
    have hrot_back : rotatePrefix σ n (σ.symm ⟨0, hn⟩).1 = π := by
      rw [hj]
      dsimp [σ]
      rw [rotatePrefix_rotatePrefix π hn le_rfl, ← rotatePrefix_mod π hn le_rfl, Nat.add_mod_mod]
      have hsum : r.1 + (n - r.1) = n := by omega
      rw [hsum, Nat.mod_self, rotatePrefix_zero]
    have hr_back : (n - (σ.symm ⟨0, hn⟩).1) % n = r.1 := by
      rw [hj]
      dsimp
      by_cases hr0 : r.1 = 0
      · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · have hmod : (n - r.1) % n = n - r.1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hsub : n - (n - r.1) = r.1 := by omega
        rw [hsub, Nat.mod_eq_of_lt r.2]
    refine Sigma.ext hrot_back ?_
    refine heq_of_eq ?_
    exact Fin.ext hr_back

end

end Papers.arxiv_2306_07574
