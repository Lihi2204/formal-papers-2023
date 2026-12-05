module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Commutator nilpotency for
   somewhere-to-below shuffles", arXiv:2309.05340v2, https://arxiv.org/abs/2309.05340v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05340/README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.List.Intervals
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Order.Interval.Finset.Nat

import TauCeti.Data.List.Rotate

/-!
# Basic notations, cycle computations, and somewhere-to-below shuffles

This module formalizes Sections 2–4 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We work with the symmetric group `S_n := Equiv.Perm (Fin n)` (with 1-based paper indices
`1, ..., n` mapped to `0, ..., n - 1 : Fin n`) and its group algebra `MonoidAlgebra k S_n` over
a commutative ring `k`, equipped with the ring commutator `⁅a, b⁆ = a * b - b * a`.

## Main declarations

* `simpleTransposition`: the simple transposition `s_i ∈ S_n` swapping `i` and `i + 1`.
* `cycIcc`: the cycle `(v ⟹ w) ∈ S_n` sending `v ↦ v + 1 ↦ ⋯ ↦ w ↦ v`.
* `somewhereToBelow`: the `ℓ`-th somewhere-to-below shuffle `t_ℓ ∈ k[S_n]`.
* Rewriting rules for products and conjugates of `(v ⟹ w)` and `s_i`.
* Recursion and commutation properties of `t_ℓ`.

## Source correspondence

* Section 2.1 (`eq.si.invol`, reflection locality): `simpleTransposition_mul_self`,
  `simpleTransposition_sq`, `commute_simpleTransposition`.
* Section 2.2 (`eq.def.tl.deftl`): `somewhereToBelow`, `somewhereToBelow_last`.
* Section 3.1 (`eq.p-cyc-p=1`, `prop.cycpq.sss`, `prop.cycpq.rec`): `cycIcc_self`,
  `cycIcc_eq_prod_simpleTransposition`, `cycIcc_eq_simpleTransposition_mul`,
  `cycIcc_eq_mul_simpleTransposition`.
* Section 3.2 (`prop.cyc-conj`, `lem.jpiq1`, `lem.jpiq2`, `lem.suip`, `lem.cyc-ijk`):
  `conj_formPerm`, `cycIcc_eq_formPerm`, `cycIcc_comm_lem1`, `cycIcc_comm_lem2`,
  `simpleTransposition_mul_cycIcc`, `cycIcc_mul_cycIcc`.
* Section 4 (`prop.tl-as-sum`, `cor.tl-via-tl+1`, `lem.commute-with-tj`,
  `lem.commute-with-tj-specific`): `somewhereToBelow_eq_sum`, `somewhereToBelow_eq_one_add_mul`,
  `commute_perm_somewhereToBelow`, `cycIcc_mul_somewhereToBelow`, `lie_cycIcc_somewhereToBelow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05340

section SimpleTransposition

/-- The simple transposition `s_i` in `S_n` swapping `i` and `i + 1` (in 1-based indexing, i.e.,
`⟨i - 1, _⟩` and `⟨i, _⟩` in `Fin n`) when `1 ≤ i` and `i < n`, and `1` otherwise. -/
def simpleTransposition (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : 1 ≤ i ∧ i < n then Equiv.swap ⟨i - 1, by omega⟩ ⟨i, h.2⟩ else 1

/-- Definitional unfolding of `simpleTransposition`. -/
theorem simpleTransposition_def (n i : ℕ) :
    simpleTransposition n i =
      if h : 1 ≤ i ∧ i < n then
        Equiv.swap ⟨i - 1, by omega⟩ ⟨i, h.2⟩
      else (1 : Equiv.Perm (Fin n)) := by
  rfl

/-- Outside the range `1 ≤ i < n`, `simpleTransposition n i` defaults to `1`. -/
theorem simpleTransposition_of_not {n i : ℕ} (h : ¬(1 ≤ i ∧ i < n)) :
    simpleTransposition n i = 1 := by
  simp only [simpleTransposition_def, h, ↓reduceDIte]

/-- For `1 ≤ i < n`, `s_i` maps index `i - 1` to `i`. -/
@[simp]
theorem simpleTransposition_apply_left {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    simpleTransposition n i ⟨i - 1, by omega⟩ = ⟨i, h2⟩ := by
  simp only [simpleTransposition_def, h1, h2, and_self, ↓reduceDIte, Equiv.swap_apply_left]

/-- For `1 ≤ i < n`, `s_i` maps index `i` to `i - 1`. -/
@[simp]
theorem simpleTransposition_apply_right {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) :
    simpleTransposition n i ⟨i, h2⟩ = ⟨i - 1, by omega⟩ := by
  simp only [simpleTransposition_def, h1, h2, and_self, ↓reduceDIte, Equiv.swap_apply_right]

/-- For `1 ≤ i < n`, `s_i` fixes every index distinct from `i - 1` and `i`. -/
theorem simpleTransposition_apply_of_ne {n i : ℕ} (h1 : 1 ≤ i) (h2 : i < n) {x : Fin n}
    (hx1 : x.val ≠ i - 1) (hx2 : x.val ≠ i) : simpleTransposition n i x = x := by
  simp only [simpleTransposition_def, h1, h2, and_self, ↓reduceDIte]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx1 (congrArg Fin.val h))
    (fun h ↦ hx2 (congrArg Fin.val h))

/-- Every simple transposition is an involution: `s_i * s_i = 1`. -/
@[simp]
theorem simpleTransposition_mul_self (n i : ℕ) :
    simpleTransposition n i * simpleTransposition n i = 1 := by
  by_cases h : 1 ≤ i ∧ i < n
  · simp only [simpleTransposition_def, h.1, h.2, and_self, ↓reduceDIte, Equiv.swap_mul_self]
  · rw [simpleTransposition_of_not h, mul_one]

/-- Every simple transposition squares to the identity: `s_i ^ 2 = 1`. -/
@[simp]
theorem simpleTransposition_sq (n i : ℕ) : simpleTransposition n i ^ 2 = 1 := by
  rw [sq, simpleTransposition_mul_self]

/-- Reflection locality: `s_i` and `s_j` commute whenever `|i - j| > 1`. -/
theorem commute_simpleTransposition {n i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) :
    Commute (simpleTransposition n i) (simpleTransposition n j) := by
  by_cases hi : 1 ≤ i ∧ i < n
  · by_cases hj : 1 ≤ j ∧ j < n
    · simp only [simpleTransposition_def, hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceDIte]
      refine Equiv.Perm.Disjoint.commute fun x ↦ ?_
      by_cases hxi : x.val = i - 1 ∨ x.val = i
      · right
        apply Equiv.swap_apply_of_ne_of_ne <;> intro hxj <;>
          have := congrArg Fin.val hxj <;> dsimp only at this <;> omega
      · left
        apply Equiv.swap_apply_of_ne_of_ne <;> intro hxj <;>
          have := congrArg Fin.val hxj <;> dsimp only at this <;> omega
    · rw [simpleTransposition_of_not hj]
      exact Commute.one_right _
  · rw [simpleTransposition_of_not hi]
    exact Commute.one_left _

end SimpleTransposition

section CycIcc

/-- The cycle `(v ⟹ w)` in `S_n` sending `v ↦ v + 1 ↦ ⋯ ↦ w ↦ v` (in 1-based indexing on `[n]`)
when `1 ≤ v ≤ w ≤ n`, and `1` otherwise. -/
def cycIcc (n v w : ℕ) : Equiv.Perm (Fin n) :=
  if h : 1 ≤ v ∧ v ≤ w ∧ w ≤ n then
    Fin.cycleIcc ⟨v - 1, by omega⟩ ⟨w - 1, by omega⟩
  else 1

/-- Definitional unfolding of `cycIcc`. -/
theorem cycIcc_def (n v w : ℕ) :
    cycIcc n v w =
      if h : 1 ≤ v ∧ v ≤ w ∧ w ≤ n then
        Fin.cycleIcc ⟨v - 1, by omega⟩ ⟨w - 1, by omega⟩
      else (1 : Equiv.Perm (Fin n)) := by
  rfl

/-- Outside the range `1 ≤ v ≤ w ≤ n`, `cycIcc n v w` defaults to `1`. -/
theorem cycIcc_of_not {n v w : ℕ} (h : ¬(1 ≤ v ∧ v ≤ w ∧ w ≤ n)) : cycIcc n v w = 1 := by
  simp only [cycIcc_def, h, ↓reduceDIte]

/-- Outside the range `1 ≤ v ≤ w ≤ n`, `cycIcc n v w` fixes every element. -/
theorem cycIcc_apply_of_not {n v w : ℕ} (h : ¬(1 ≤ v ∧ v ≤ w ∧ w ≤ n)) (x : Fin n) :
    cycIcc n v w x = x := by
  rw [cycIcc_of_not h, Equiv.Perm.one_apply]

/-- Every degenerate cycle `(v ⟹ v)` equals the identity permutation. -/
@[simp]
theorem cycIcc_self (n v : ℕ) : cycIcc n v v = 1 := by
  by_cases h : 1 ≤ v ∧ v ≤ n
  · have : NeZero n := ⟨by omega⟩
    simp only [cycIcc_def, h.1, le_rfl, h.2, and_self, ↓reduceDIte, Fin.cycleIcc_eq]
  · exact cycIcc_of_not (by omega)

/-- For `1 ≤ v ≤ w ≤ n`, `(v ⟹ w)` fixes every index strictly below `v - 1`. -/
theorem cycIcc_apply_lt {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n) {x : Fin n}
    (hx : x.val < v - 1) : cycIcc n v w x = x := by
  simp only [cycIcc_def, hv, hvw, hw, and_self, ↓reduceDIte]
  exact Fin.cycleIcc_of_lt (Fin.lt_def.mpr hx)

/-- For `1 ≤ v ≤ w ≤ n`, `(v ⟹ w)` fixes every index strictly above `w - 1`. -/
theorem cycIcc_apply_gt {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n) {x : Fin n}
    (hx : w - 1 < x.val) : cycIcc n v w x = x := by
  simp only [cycIcc_def, hv, hvw, hw, and_self, ↓reduceDIte]
  exact Fin.cycleIcc_of_gt (Fin.lt_def.mpr hx)

/-- For `1 ≤ v ≤ w ≤ n`, `(v ⟹ w)` increments every index `x` with `v - 1 ≤ x < w - 1`. -/
theorem cycIcc_apply_of_le_of_lt {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n)
    {x : Fin n} (hx1 : v - 1 ≤ x.val) (hx2 : x.val < w - 1) :
    cycIcc n v w x = ⟨x.val + 1, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  simp only [cycIcc_def, hv, hvw, hw, and_self, ↓reduceDIte]
  have hlt : x < ⟨w - 1, by omega⟩ := Fin.lt_def.mpr hx2
  rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.mpr hx1) hlt]
  ext
  simp [Fin.val_add_one_of_lt' (by omega : x.val + 1 < n)]

/-- For `1 ≤ v ≤ w ≤ n`, `(v ⟹ w)` sends the right endpoint `w - 1` back to `v - 1`. -/
@[simp]
theorem cycIcc_apply_right {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n) :
    cycIcc n v w ⟨w - 1, by omega⟩ = ⟨v - 1, by omega⟩ := by
  have : NeZero n := ⟨by omega⟩
  simp only [cycIcc_def, hv, hvw, hw, and_self, ↓reduceDIte]
  exact Fin.cycleIcc_of_last (Fin.mk_le_mk.mpr (by omega))

/-- Identification of the simple transposition `s_i` with the two-element cycle `(i ⟹ i + 1)`. -/
theorem simpleTransposition_eq_cycIcc {n i : ℕ} (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) :
    simpleTransposition n i = cycIcc n i (i + 1) := by
  refine Equiv.ext fun x ↦ ?_
  by_cases hxl : x.val < i - 1
  · rw [simpleTransposition_apply_of_ne h1 (by omega) (by omega) (by omega),
      cycIcc_apply_lt h1 (by omega) h2 hxl]
  · by_cases hxe1 : x.val = i - 1
    · rw [(Fin.ext hxe1 : x = ⟨i - 1, by omega⟩),
        simpleTransposition_apply_left h1 (by omega),
        cycIcc_apply_of_le_of_lt h1 (by omega) h2 le_rfl (by dsimp only; omega)]
      ext
      dsimp only
      omega
    · by_cases hxe2 : x.val = i
      · rw [(Fin.ext hxe2 : x = ⟨i, by omega⟩),
          simpleTransposition_apply_right h1 (by omega)]
        have hr : (⟨i, by omega⟩ : Fin n) = ⟨(i + 1) - 1, by omega⟩ := by simp
        rw [hr, cycIcc_apply_right h1 (by omega) h2]
      · rw [simpleTransposition_apply_of_ne h1 (by omega) hxe1 hxe2,
          cycIcc_apply_gt h1 (by omega) h2 (by omega)]

/-- Composition of contiguous cycles: `(i ⟹ j) * (j ⟹ k) = (i ⟹ k)` for `1 ≤ i ≤ j ≤ k ≤ n`. -/
theorem cycIcc_mul_cycIcc {n i j k : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    cycIcc n i j * cycIcc n j k = cycIcc n i k := by
  have : NeZero n := ⟨by omega⟩
  have hj_le : j ≤ n := hjk.trans hk
  have hj1 : 1 ≤ j := hi.trans hij
  have hik : i ≤ k := hij.trans hjk
  simp only [cycIcc_def, hi, hij, hj_le, hj1, hjk, hk, hik, and_self, ↓reduceDIte]
  exact Equiv.coe_inj.mp
    (Fin.cycleIcc.trans (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)))

/-- Left recursion `(v ⟹ w) = s_v * (v + 1 ⟹ w)` for `1 ≤ v < w ≤ n`. -/
theorem cycIcc_eq_simpleTransposition_mul {n v w : ℕ} (hv : 1 ≤ v) (hvw : v < w) (hw : w ≤ n) :
    cycIcc n v w = simpleTransposition n v * cycIcc n (v + 1) w := by
  rw [simpleTransposition_eq_cycIcc hv (by omega),
    cycIcc_mul_cycIcc hv (Nat.le_succ v) hvw hw]

/-- Right recursion `(v ⟹ w) = (v ⟹ w - 1) * s_{w-1}` for `1 ≤ v < w ≤ n`. -/
theorem cycIcc_eq_mul_simpleTransposition {n v w : ℕ} (hv : 1 ≤ v) (hvw : v < w) (hw : w ≤ n) :
    cycIcc n v w = cycIcc n v (w - 1) * simpleTransposition n (w - 1) := by
  have h1 : 1 ≤ w - 1 := by omega
  have h2 : (w - 1) + 1 ≤ n := by omega
  rw [simpleTransposition_eq_cycIcc h1 h2]
  have hw_eq : (w - 1) + 1 = w := by omega
  rw [hw_eq, cycIcc_mul_cycIcc hv (by omega) (by omega) hw]

/-- Factorization `(v ⟹ w) = s_v * s_{v+1} * ⋯ * s_{w-1}` for `1 ≤ v ≤ w ≤ n`. -/
theorem cycIcc_eq_prod_simpleTransposition {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n) :
    cycIcc n v w = ((List.Ico v w).map (simpleTransposition n)).prod := by
  induction w, hvw using Nat.le_induction with
  | base => simp
  | succ m hvm ih =>
    rw [cycIcc_eq_mul_simpleTransposition hv (Nat.lt_succ_of_le hvm) hw,
      Nat.succ_sub_one, ih (Nat.le_of_succ_le hw), List.Ico.succ_top hvm, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

/-- Conjugation of a cycle (or arbitrary `List.formPerm`) by a permutation `σ`:
`σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm`. -/
theorem conj_formPerm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (l : List α) :
    σ * l.formPerm * σ⁻¹ = (l.map σ).formPerm := by
  rw [List.formPerm_map_equiv]
  ext x
  simp

/-- Representation of `(v ⟹ w)` as the cycle `List.formPerm` of the slice `[v - 1, ..., w - 1]`
of `List.finRange n`. -/
theorem cycIcc_eq_formPerm {n v w : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (hw : w ≤ n) :
    cycIcc n v w = (((List.finRange n).take w).drop (v - 1)).formPerm := by
  let l := ((List.finRange n).take w).drop (v - 1)
  have hnodup : l.Nodup := ((List.nodup_finRange n).take).drop
  have hlen : l.length = w - (v - 1) := by
    simp [l, Nat.min_eq_left hw]
  have hget : ∀ (k : ℕ) (hk : k < l.length),
      l[k] = ⟨(v - 1) + k, by omega⟩ := by
    intro k hk
    simp [l]
  refine Equiv.ext fun x ↦ ?_
  by_cases hx : x ∈ l
  · obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [← hkx, List.formPerm_apply_getElem l hnodup k hk, hget k hk]
    by_cases hk1 : k + 1 < l.length
    · have hmod : l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[k + 1] := by
        congr 1
        exact Nat.mod_eq_of_lt hk1
      rw [hmod, hget (k + 1) hk1,
        cycIcc_apply_of_le_of_lt hv hvw hw (by dsimp only; omega) (by dsimp only; omega)]
      ext
      dsimp only
      omega
    · have hkl : k + 1 = l.length := by omega
      have h0 : (k + 1) % l.length = 0 := by rw [hkl, Nat.mod_self]
      have h0lt : 0 < l.length := by omega
      have hmod : l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[0] := by
        congr 1
      rw [hmod, hget 0 h0lt]
      have hxv : (⟨(v - 1) + k, by omega⟩ : Fin n) = ⟨w - 1, by omega⟩ := by
        ext
        dsimp only
        simp only [hlen] at hkl
        omega
      rw [hxv, cycIcc_apply_right hv hvw hw]
      simp
  · rw [List.formPerm_apply_of_notMem hx]
    have hnot : ¬(v - 1 ≤ x.val ∧ x.val < w) := by
      intro ⟨h1, h2⟩
      apply hx
      refine List.mem_iff_getElem.mpr ⟨x.val - (v - 1), ?_, ?_⟩
      · omega
      · rw [hget _ (by omega)]
        ext
        dsimp only
        omega
    rcases Nat.lt_or_ge x.val (v - 1) with hlt | hge
    · exact cycIcc_apply_lt hv hvw hw hlt
    · exact cycIcc_apply_gt hv hvw hw (by omega)

/-- Rewriting rule `(j + 1 ⟹ v) * (i ⟹ w) = (i ⟹ w) * (j ⟹ v - 1)` for
`1 ≤ i ≤ j < v ≤ w ≤ n`. -/
theorem cycIcc_comm_lem1 {n i j v w : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjv : j < v)
    (hvw : v ≤ w) (hw : w ≤ n) :
    cycIcc n (j + 1) v * cycIcc n i w = cycIcc n i w * cycIcc n j (v - 1) := by
  symm
  rw [← mul_inv_eq_iff_eq_mul]
  rw [cycIcc_eq_formPerm (n := n) (v := j) (w := v - 1) (by omega) (by omega) (by omega),
    conj_formPerm,
    cycIcc_eq_formPerm (n := n) (v := j + 1) (w := v) (by omega) (by omega) (by omega)]
  rw [Nat.add_sub_cancel]
  congr 1
  have hlen1 : (((List.finRange n).take (v - 1)).drop (j - 1)).length = v - j := by
    simp [Nat.min_eq_left (by omega : v - 1 ≤ n)]
    omega
  have hlen2 : (((List.finRange n).take v).drop j).length = v - j := by
    simp [Nat.min_eq_left (by omega : v ≤ n)]
  apply List.ext_getElem
  · rw [List.length_map, hlen1, hlen2]
  · intro k hk1 hk2
    simp only [List.length_map, hlen1] at hk1
    simp only [List.getElem_map, List.getElem_drop, List.getElem_take, List.getElem_finRange]
    rw [cycIcc_apply_of_le_of_lt hi (by omega) hw (by simp only [Fin.val_cast]; omega)
      (by simp only [Fin.val_cast]; omega)]
    ext
    simp only [Fin.val_cast]
    omega

/-- Rewriting rule `(i + 1 ⟹ v) * (i ⟹ w) = (i ⟹ w + 1) * (i ⟹ v)` for
`1 ≤ i ≤ w < v ≤ n`. -/
theorem cycIcc_comm_lem2 {n i v w : ℕ} (hi : 1 ≤ i) (hiw : i ≤ w) (hwv : w < v) (hv : v ≤ n) :
    cycIcc n (i + 1) v * cycIcc n i w = cycIcc n i (w + 1) * cycIcc n i v := by
  have h1 := cycIcc_comm_lem1 (n := n) (i := i) (j := i) (v := w + 1) (w := v)
    hi le_rfl (by omega) (by omega) hv
  rw [Nat.add_sub_cancel] at h1
  have h2 : cycIcc n i (w + 1) = simpleTransposition n i * cycIcc n (i + 1) (w + 1) :=
    cycIcc_eq_simpleTransposition_mul hi (by omega) (by omega)
  have h3 : cycIcc n i v = simpleTransposition n i * cycIcc n (i + 1) v :=
    cycIcc_eq_simpleTransposition_mul hi (by omega) hv
  calc
    cycIcc n (i + 1) v * cycIcc n i w
        = (simpleTransposition n i * simpleTransposition n i) *
            cycIcc n (i + 1) v * cycIcc n i w := by
          rw [simpleTransposition_mul_self, one_mul]
    _ = simpleTransposition n i *
          (simpleTransposition n i * cycIcc n (i + 1) v) * cycIcc n i w := by
          simp only [mul_assoc]
    _ = simpleTransposition n i * (cycIcc n i v * cycIcc n i w) := by
          rw [← h3, mul_assoc]
    _ = simpleTransposition n i * (cycIcc n (i + 1) (w + 1) * cycIcc n i v) := by
          rw [← h1]
    _ = (simpleTransposition n i * cycIcc n (i + 1) (w + 1)) * cycIcc n i v := by
          rw [mul_assoc]
    _ = cycIcc n i (w + 1) * cycIcc n i v := by
          rw [← h2]

/-- Rewriting rule `s_u * (i ⟹ v) = (i ⟹ v) * s_{u-1}` for `1 ≤ i < u < v ≤ n`. -/
theorem simpleTransposition_mul_cycIcc {n i u v : ℕ} (hi : 1 ≤ i) (hiu : i < u) (huv : u < v)
    (hv : v ≤ n) :
    simpleTransposition n u * cycIcc n i v = cycIcc n i v * simpleTransposition n (u - 1) := by
  have h1 : simpleTransposition n u = cycIcc n u (u + 1) :=
    simpleTransposition_eq_cycIcc (by omega) (by omega)
  have h2 : simpleTransposition n (u - 1) = cycIcc n (u - 1) u := by
    have := simpleTransposition_eq_cycIcc (n := n) (i := u - 1) (by omega) (by omega)
    rwa [show u - 1 + 1 = u by omega] at this
  have h3 := cycIcc_comm_lem1 (n := n) (i := i) (j := u - 1) (v := u + 1) (w := v)
    hi (by omega) (by omega) (by omega) hv
  rw [show u - 1 + 1 = u by omega, Nat.add_sub_cancel] at h3
  rw [h1, h2, h3]

end CycIcc

section SomewhereToBelow

/-- The `ℓ`-th somewhere-to-below shuffle `t_ℓ` in the group algebra `k[S_n]`, defined as the
sum of cycles `(ℓ ⟹ w)` for `w` from `ℓ` to `n` when `1 ≤ ℓ ≤ n`, and `0` otherwise. -/
noncomputable def somewhereToBelow (k : Type*) [CommRing k] (n ℓ : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  if 1 ≤ ℓ ∧ ℓ ≤ n then
    ∑ w ∈ Finset.Icc ℓ n, MonoidAlgebra.single (cycIcc n ℓ w) (1 : k)
  else 0

/-- Definitional unfolding of `somewhereToBelow`. -/
theorem somewhereToBelow_def (k : Type*) [CommRing k] (n ℓ : ℕ) :
    somewhereToBelow k n ℓ =
      if 1 ≤ ℓ ∧ ℓ ≤ n then
        ∑ w ∈ Finset.Icc ℓ n, MonoidAlgebra.single (cycIcc n ℓ w) (1 : k)
      else 0 := by
  rfl

/-- Outside the range `1 ≤ ℓ ≤ n`, `somewhereToBelow k n ℓ` defaults to `0`. -/
theorem somewhereToBelow_of_not (k : Type*) [CommRing k] {n ℓ : ℕ} (h : ¬(1 ≤ ℓ ∧ ℓ ≤ n)) :
    somewhereToBelow k n ℓ = 0 := by
  simp only [somewhereToBelow_def, h, ↓reduceIte]

/-- Sum formula `t_ℓ = ∑_{w = ℓ}^n (ℓ ⟹ w)` for `1 ≤ ℓ ≤ n`. -/
theorem somewhereToBelow_eq_sum (k : Type*) [CommRing k] {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n) :
    somewhereToBelow k n ℓ =
      ∑ w ∈ Finset.Icc ℓ n, MonoidAlgebra.single (cycIcc n ℓ w) (1 : k) := by
  simp only [somewhereToBelow_def, h1, h2, and_self, ↓reduceIte]

/-- The last somewhere-to-below shuffle equals the identity: `t_n = 1` for `1 ≤ n`. -/
@[simp]
theorem somewhereToBelow_last (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n) :
    somewhereToBelow k n n = 1 := by
  rw [somewhereToBelow_eq_sum k hn le_rfl, Finset.Icc_self, Finset.sum_singleton, cycIcc_self,
    MonoidAlgebra.one_def]

/-- Recursion `t_ℓ = 1 + s_ℓ * t_{ℓ+1}` for `1 ≤ ℓ` and `ℓ + 1 ≤ n`. -/
theorem somewhereToBelow_eq_one_add_mul (k : Type*) [CommRing k] {n ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (h2 : ℓ + 1 ≤ n) :
    somewhereToBelow k n ℓ =
      1 + MonoidAlgebra.single (simpleTransposition n ℓ) 1 * somewhereToBelow k n (ℓ + 1) := by
  have hIcc : Finset.Icc ℓ n = insert ℓ (Finset.Icc (ℓ + 1) n) := by
    ext w
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : ℓ ∉ Finset.Icc (ℓ + 1) n := by
    simp
  rw [somewhereToBelow_eq_sum k h1 (by omega),
    somewhereToBelow_eq_sum k (by omega) h2,
    hIcc, Finset.sum_insert hnot, cycIcc_self, ← MonoidAlgebra.one_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mem_Icc] at hw
  rw [MonoidAlgebra.single_mul_single, one_mul,
    ← cycIcc_eq_simpleTransposition_mul h1 (by omega) hw.2]

/-- Explicit formula `t_{n-1} = 1 + s_{n-1}` for `2 ≤ n`. -/
theorem somewhereToBelow_sub_one_last (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n) :
    somewhereToBelow k n (n - 1) =
      1 + MonoidAlgebra.single (simpleTransposition n (n - 1)) 1 := by
  have h := somewhereToBelow_eq_one_add_mul k (n := n) (ℓ := n - 1) (by omega) (by omega)
  rwa [show n - 1 + 1 = n by omega, somewhereToBelow_last k (by omega), mul_one] at h

/-- Any permutation `σ ∈ S_n` fixing all elements `ℓ, ℓ + 1, ..., n` commutes with `t_ℓ` in
`k[S_n]`. -/
theorem commute_perm_somewhereToBelow (k : Type*) [CommRing k] {n ℓ : ℕ}
    {σ : Equiv.Perm (Fin n)} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ n)
    (hσ : ∀ x : Fin n, ℓ - 1 ≤ x.val → σ x = x) :
    Commute (MonoidAlgebra.single σ (1 : k)) (somewhereToBelow k n ℓ) := by
  rw [somewhereToBelow_eq_sum k h1 h2]
  refine Commute.sum_right _ _ _ fun w hw ↦ ?_
  rw [Finset.mem_Icc] at hw
  refine MonoidAlgebra.single_commute_single ?_ (Commute.one_left 1)
  refine Equiv.Perm.Disjoint.commute fun x ↦ ?_
  rcases Nat.lt_or_ge x.val (ℓ - 1) with hlt | hge
  · exact Or.inr (cycIcc_apply_lt h1 hw.1 hw.2 hlt)
  · exact Or.inl (hσ x hge)

/-- Commutation `(i ⟹ m) * t_j = t_j * (i ⟹ m)` for `1 ≤ i ≤ m < j ≤ n`. -/
theorem cycIcc_mul_somewhereToBelow (R : Type*) [CommRing R] {n i m j : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) (hmj : m < j) (hj : j ≤ n) :
    MonoidAlgebra.single (cycIcc n i m) (1 : R) * somewhereToBelow R n j =
      somewhereToBelow R n j * MonoidAlgebra.single (cycIcc n i m) 1 := by
  refine (commute_perm_somewhereToBelow R (by omega) hj fun x hx ↦ ?_).eq
  exact cycIcc_apply_gt hi him (by omega) (by omega)

/-- Vanishing commutator `[(i ⟹ m), t_j] = 0` for `1 ≤ i ≤ m < j ≤ n`. -/
theorem lie_cycIcc_somewhereToBelow (R : Type*) [CommRing R] {n i m j : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) (hmj : m < j) (hj : j ≤ n) :
    ⁅MonoidAlgebra.single (cycIcc n i m) (1 : R), somewhereToBelow R n j⁆ = 0 := by
  rw [Ring.lie_def, cycIcc_mul_somewhereToBelow R hi him hmj hj, sub_self]

end SomewhereToBelow

end Papers.arxiv_2309_05340
