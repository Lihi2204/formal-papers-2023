module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.BinaryRank
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Orbit Decomposition and MRRR'12 Shortcut Data (Lemma 9)

This module supplies the combinatorial orbit decomposition, MRRR'12 shortcut construction, space
bounds, and bit-slice lemmas for Lemma 9 (`lem:perm`, `main.tex:348-355`, Munro–Raman–Raman–Rao
2012). The `Cslib.WordRAM` memory layout and `O(1)` forward / `O(t)` inverse programs live in
`Papers.arxiv_2311_02427.PermDS`.

## Main definitions

* `Papers.arxiv_2311_02427.permOrbitLen`, `permOrbitSet`, `permLeader`, `permPos`: canonical
  cycle decomposition of `π : Equiv.Perm (Fin n)`.
* `Papers.arxiv_2311_02427.isPermShortcut`, `permShortcutBits`, `permBackTarget`: MRRR'12
  shortcut markers at spacing `t ≥ 1` on cycles of length `L ≥ 2 * t`.
* `Papers.arxiv_2311_02427.PermData`, `buildPermData`, `permOffBack`: bit-packed MRRR'12 tables.

## Main results

* `Papers.arxiv_2311_02427.count_permShortcutBits_le`: at most `n / t` shortcut vertices.
* `Papers.arxiv_2311_02427.permDataBits_le`, `lem_perm_space_isLittleO`: exact and asymptotic
  `n log₂ n + o(n log₂ n)` space bounds for any unbounded `t(n) → ∞`.
* `Papers.arxiv_2311_02427.mrrr_orbit_plan`: at most `2 * t` forward steps and one backward
  shortcut jump suffice to recover `π⁻¹(j)`.
-/

public section

namespace Papers.arxiv_2311_02427

open Filter Asymptotics

/-! ### Finite-Orbit Decomposition on `Fin n` -/

section OrbitDecomp

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- Every `u : Fin n` returns to itself under `π^[k]` for some `1 ≤ k ≤ n`. -/
private lemma exists_pos_iterate_eq (u : Fin n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ π^[k] u = u := by
  have hlt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hne, hab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ π^[i.val] u) hlt
  wlog hlt_ab : a.val < b.val generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  refine ⟨b.val - a.val, by omega, by omega, ?_⟩
  have hiter : π^[a.val] (π^[b.val - a.val] u) = π^[a.val] u := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt_ab.le]
    exact hab.symm
  exact (π.injective.iterate a.val) hiter

/-- Cycle length of `u` under `π`: smallest `k ≥ 1` with `π^[k] u = u`. -/
noncomputable def permOrbitLen (u : Fin n) : ℕ :=
  Nat.find (exists_pos_iterate_eq π u)

/-- `1 ≤ permOrbitLen π u`, `permOrbitLen π u ≤ n`, and `π^[permOrbitLen π u] u = u`. -/
theorem permOrbitLen_spec (u : Fin n) :
    1 ≤ permOrbitLen π u ∧ permOrbitLen π u ≤ n ∧ π^[permOrbitLen π u] u = u :=
  Nat.find_spec (exists_pos_iterate_eq π u)

/-- Minimality of `permOrbitLen π u`: no `1 ≤ k < permOrbitLen π u` satisfies `π^[k] u = u`. -/
theorem permOrbitLen_min {u : Fin n} {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < permOrbitLen π u) :
    π^[k] u ≠ u := by
  intro h
  have hmin := Nat.find_min (exists_pos_iterate_eq π u) hklt
  have hle : k ≤ n := le_trans hklt.le (permOrbitLen_spec π u).2.1
  exact hmin ⟨hk1, hle, h⟩

/-- Iterates of `π` are periodic with period `permOrbitLen π u`. -/
theorem iterate_mod_permOrbitLen (u : Fin n) (k : ℕ) :
    π^[k] u = π^[k % permOrbitLen π u] u := by
  set L := permOrbitLen π u
  have hL : π^[L] u = u := (permOrbitLen_spec π u).2.2
  have hmul : ∀ q : ℕ, π^[q * L] u = u := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hL, ih]
  have hdiv : k = k % L + (k / L) * L := by
    linarith [Nat.div_add_mod k L, Nat.mul_comm L (k / L)]
  conv_lhs => rw [hdiv, Function.iterate_add_apply, hmul (k / L)]

/-- `π^[a] u = π^[b] u` iff `a % L = b % L`. -/
theorem iterate_eq_iff_mod_permOrbitLen (u : Fin n) (a b : ℕ) :
    π^[a] u = π^[b] u ↔ a % permOrbitLen π u = b % permOrbitLen π u := by
  set L := permOrbitLen π u
  have hL_pos : 0 < L := (permOrbitLen_spec π u).1
  constructor
  · intro h
    rw [iterate_mod_permOrbitLen π u a, iterate_mod_permOrbitLen π u b] at h
    set ra := a % L
    set rb := b % L
    have hra : ra < L := Nat.mod_lt a hL_pos
    have hrb : rb < L := Nat.mod_lt b hL_pos
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : π^[ra] (π^[rb - ra] u) = π^[ra] u := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact h.symm
      exact permOrbitLen_min π (by omega) (by omega) ((π.injective.iterate ra) h1)
    · have h1 : π^[rb] (π^[ra - rb] u) = π^[rb] u := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le]; exact h
      exact permOrbitLen_min π (by omega) (by omega) ((π.injective.iterate rb) h1)
  · intro h
    rw [iterate_mod_permOrbitLen π u a, iterate_mod_permOrbitLen π u b, h]

/-- Orbit set of `u` under `π`. -/
noncomputable def permOrbitSet (u : Fin n) : Finset (Fin n) :=
  (Finset.range (permOrbitLen π u)).image fun r ↦ π^[r] u

/-- `u ∈ permOrbitSet π u`. -/
theorem mem_permOrbitSet_self (u : Fin n) : u ∈ permOrbitSet π u := by
  dsimp only [permOrbitSet]
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (permOrbitLen_spec π u).1, rfl⟩

/-- `permOrbitLen` is invariant along an orbit. -/
theorem permOrbitLen_iterate (u : Fin n) (k : ℕ) :
    permOrbitLen π (π^[k] u) = permOrbitLen π u := by
  have hcomm : ∀ m, π^[m] (π^[k] u) = π^[k] (π^[m] u) := by
    intro m; rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
  have hiff : ∀ m, π^[m] (π^[k] u) = π^[k] u ↔ π^[m] u = u := by
    intro m
    rw [hcomm]
    exact (π.injective.iterate k).eq_iff
  apply le_antisymm
  · exact Nat.find_min' _ ⟨(permOrbitLen_spec π u).1, (permOrbitLen_spec π u).2.1,
      (hiff _).mpr (permOrbitLen_spec π u).2.2⟩
  · exact Nat.find_min' _ ⟨(permOrbitLen_spec π (π^[k] u)).1,
      (permOrbitLen_spec π (π^[k] u)).2.1, (hiff _).mp (permOrbitLen_spec π (π^[k] u)).2.2⟩

/-- `permOrbitSet` is invariant along an orbit. -/
theorem permOrbitSet_iterate (u : Fin n) (k : ℕ) :
    permOrbitSet π (π^[k] u) = permOrbitSet π u := by
  set L := permOrbitLen π u
  have hL_pos : 0 < L := (permOrbitLen_spec π u).1
  ext v
  simp only [permOrbitSet, permOrbitLen_iterate, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, _, rfl⟩
    refine ⟨(r + k) % L, Nat.mod_lt _ hL_pos, ?_⟩
    rw [← Function.iterate_add_apply, iterate_mod_permOrbitLen π u (r + k)]
  · rintro ⟨r, _, rfl⟩
    refine ⟨(r + L - k % L) % L, Nat.mod_lt _ hL_pos, ?_⟩
    rw [← Function.iterate_add_apply]
    apply (iterate_eq_iff_mod_permOrbitLen π u _ _).mpr
    have hk : k % L < L := Nat.mod_lt k hL_pos
    have hkm : k % L ≤ k := Nat.mod_le k L
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show r + L - k % L + k = r + L + (k - k % L) by omega]
    have hdiv : k - k % L = (k / L) * L := by
      have := Nat.div_add_mod k L
      rw [Nat.mul_comm] at this
      omega
    rw [hdiv, Nat.add_mul_mod_self_right, Nat.add_mod_right]

/-- Cardinality of `permOrbitSet π u` equals `permOrbitLen π u`. -/
theorem card_permOrbitSet (u : Fin n) : (permOrbitSet π u).card = permOrbitLen π u := by
  dsimp only [permOrbitSet]
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have ha' : a < permOrbitLen π u := Finset.mem_range.mp ha
  have hb' : b < permOrbitLen π u := Finset.mem_range.mp hb
  have hmod := (iterate_eq_iff_mod_permOrbitLen π u a b).mp hab
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
  exact hmod

/-- Canonical leader of `u`'s cycle: minimum element of `permOrbitSet π u`. -/
noncomputable def permLeader (u : Fin n) : Fin n :=
  (permOrbitSet π u).min' ⟨u, mem_permOrbitSet_self π u⟩

/-- `permLeader π u` lies in `permOrbitSet π u`. -/
theorem permLeader_mem (u : Fin n) : permLeader π u ∈ permOrbitSet π u :=
  Finset.min'_mem _ _

/-- `permLeader` is invariant under `π^[k]`. -/
theorem permLeader_iterate (u : Fin n) (k : ℕ) : permLeader π (π^[k] u) = permLeader π u := by
  dsimp only [permLeader]
  congr 1
  exact permOrbitSet_iterate π u k

/-- Every `u` lies in the orbit of `permLeader π u`. -/
private lemma exists_permPos (u : Fin n) :
    ∃ r, r < permOrbitLen π u ∧ π^[r] (permLeader π u) = u := by
  have hmem := permLeader_mem π u
  simp only [permOrbitSet, Finset.mem_image, Finset.mem_range] at hmem
  rcases hmem with ⟨k, hk, hkeq⟩
  have hL_pos : 0 < permOrbitLen π u := (permOrbitLen_spec π u).1
  refine ⟨(permOrbitLen π u - k) % permOrbitLen π u, Nat.mod_lt _ hL_pos, ?_⟩
  rw [← hkeq, ← Function.iterate_add_apply]
  have hmod : ((permOrbitLen π u - k) % permOrbitLen π u + k) % permOrbitLen π u = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hk.le, Nat.mod_self]
  exact (iterate_eq_iff_mod_permOrbitLen π u _ 0).mpr (by simpa using hmod)

/-- Unique offset `r < permOrbitLen π u` with `π^[r] (permLeader π u) = u`. -/
noncomputable def permPos (u : Fin n) : ℕ :=
  Nat.find (exists_permPos π u)

/-- Specification of `permPos`: `permPos π u < permOrbitLen π u` and
`π^[permPos π u] (permLeader π u) = u`. -/
theorem permPos_spec (u : Fin n) :
    permPos π u < permOrbitLen π u ∧ π^[permPos π u] (permLeader π u) = u :=
  Nat.find_spec (exists_permPos π u)

/-- `permOrbitLen` of `permLeader π u` equals `permOrbitLen π u`. -/
theorem permOrbitLen_leader (u : Fin n) :
    permOrbitLen π (permLeader π u) = permOrbitLen π u := by
  have h := (permPos_spec π u).2
  have h1 := permOrbitLen_iterate π (permLeader π u) (permPos π u)
  rw [h] at h1
  exact h1.symm

/-- Uniqueness of `permPos`: if `r < permOrbitLen π u` and `π^[r] (permLeader π u) = u`, then
`r = permPos π u`. -/
theorem permPos_eq_of_iterate {u : Fin n} {r : ℕ} (hr : r < permOrbitLen π u)
    (heq : π^[r] (permLeader π u) = u) : permPos π u = r := by
  have hspec := permPos_spec π u
  have hmod := (iterate_eq_iff_mod_permOrbitLen π (permLeader π u) (permPos π u) r).mp
    (hspec.2.trans heq.symm)
  rw [permOrbitLen_leader, Nat.mod_eq_of_lt hspec.1, Nat.mod_eq_of_lt hr] at hmod
  exact hmod

/-- `permPos` of `π^[r] (permLeader π u)` is `r % permOrbitLen π u`. -/
theorem permPos_iterate_leader (u : Fin n) (r : ℕ) :
    permPos π (π^[r] (permLeader π u)) = r % permOrbitLen π u := by
  have hlead_len : permOrbitLen π (permLeader π u) = permOrbitLen π u := permOrbitLen_leader π u
  have hlen : permOrbitLen π (π^[r] (permLeader π u)) = permOrbitLen π u := by
    rw [permOrbitLen_iterate, hlead_len]
  have hlead : permLeader π (π^[r] (permLeader π u)) = permLeader π u := by
    have h1 := permLeader_iterate π (permLeader π u) r
    have h2 : permLeader π (permLeader π u) = permLeader π u := by
      have := permLeader_iterate π (permLeader π u) (permPos π u)
      rw [(permPos_spec π u).2] at this
      exact this.symm
    exact h1.trans h2
  have hL_pos : 0 < permOrbitLen π u := (permOrbitLen_spec π u).1
  apply permPos_eq_of_iterate π (by rw [hlen]; exact Nat.mod_lt _ hL_pos)
  rw [hlead]
  have := iterate_mod_permOrbitLen π (permLeader π u) r
  rw [hlead_len] at this
  exact this.symm

end OrbitDecomp

/-! ### MRRR'12 Shortcut Structure and Space Bounds -/

/-- Whether vertex `u : Fin n` is a shortcut vertex for `(π, t)` (`1 ≤ t`):
its cycle has length `L ≥ 2 * t`, `t ∣ permPos π u`, and `permPos π u < (L / t) * t`. -/
noncomputable def isPermShortcut {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (u : Fin n) : Bool :=
  let L := permOrbitLen π u
  let r := permPos π u
  decide (2 * t ≤ L ∧ r % t = 0 ∧ r < (L / t) * t)

/-- Shortcut bitvector `B` of length `n` for `(π, t)`. -/
noncomputable def permShortcutBits {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : List Bool :=
  List.ofFn (isPermShortcut π t)

/-- Length of `permShortcutBits π t` is `n`. -/
@[simp]
theorem length_permShortcutBits {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    (permShortcutBits π t).length = n := by
  simp [permShortcutBits]

/-- Total number of shortcut vertices is at most `n / t` for every `1 ≤ t`. -/
theorem count_permShortcutBits_le {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    (permShortcutBits π t).count true ≤ n / t := by
  classical
  have hcount_eq : (permShortcutBits π t).count true =
      (Finset.univ.filter fun u : Fin n ↦ isPermShortcut π t u = true).card := by
    dsimp only [permShortcutBits]
    rw [List.count_eq_length_filter]
    have h1 : ((List.ofFn (isPermShortcut π t)).filter (· == true)).length =
        ((List.finRange n).filter fun u : Fin n ↦ isPermShortcut π t u == true).length := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      rfl
    rw [h1]
    have h2 : (Finset.univ.filter fun u : Fin n ↦ isPermShortcut π t u = true).val =
        ((List.finRange n).filter fun u : Fin n ↦ isPermShortcut π t u == true : List (Fin n)) := by
      change Multiset.filter _ (List.finRange n : Multiset (Fin n)) = _
      have hf : (Multiset.filter (fun u : Fin n ↦ isPermShortcut π t u = true)
            (List.finRange n : Multiset (Fin n))) =
          ((List.finRange n).filter fun u : Fin n ↦ decide (isPermShortcut π t u = true) :
            List (Fin n)) :=
        (Multiset.filter_coe (fun u : Fin n ↦ isPermShortcut π t u = true) (List.finRange n)).symm
      rw [hf]
      congr 1
    rw [Finset.card, h2, Multiset.coe_card]
  rw [hcount_eq]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
  let S := Finset.univ.filter fun u : Fin n ↦ isPermShortcut π t u = true
  let leaders := Finset.univ.image (permLeader π)
  have hpart_all : (Finset.univ : Finset (Fin n)).card =
      ∑ c ∈ leaders, (Finset.univ.filter fun u : Fin n ↦ permLeader π u = c).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := permLeader π) (t := leaders)
      (fun u _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u))]
  have hpart_S : S.card =
      ∑ c ∈ leaders, (S.filter fun u : Fin n ↦ permLeader π u = c).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := permLeader π) (t := leaders)
      (fun u _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u))]
  rw [hpart_S, Finset.sum_mul]
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  suffices hsum : ∑ i ∈ leaders, (S.filter fun u : Fin n ↦ permLeader π u = i).card * t ≤
      ∑ c ∈ leaders, (Finset.univ.filter fun u : Fin n ↦ permLeader π u = c).card by
    omega
  apply Finset.sum_le_sum
  intro c hc
  rcases Finset.mem_image.mp hc with ⟨u0, _, rfl⟩
  set c := permLeader π u0
  set L := permOrbitLen π u0
  have hfib_eq :
      (Finset.univ.filter fun u : Fin n ↦ permLeader π u = c) = permOrbitSet π u0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hspec := permPos_spec π v
      rw [hv] at hspec
      rw [← hspec.2]
      have hset := permOrbitSet_iterate π c (permPos π v)
      have hc_orbit : permOrbitSet π c = permOrbitSet π u0 := by
        have := permOrbitSet_iterate π c (permPos π u0)
        rw [(permPos_spec π u0).2] at this
        exact this.symm
      rw [← hc_orbit, ← hset]
      exact mem_permOrbitSet_self π _
    · intro hv
      simp only [permOrbitSet, Finset.mem_image, Finset.mem_range] at hv
      rcases hv with ⟨r, _, rfl⟩
      exact permLeader_iterate π u0 r
  rw [hfib_eq, card_permOrbitSet]
  by_cases hL : 2 * t ≤ L
  · have hcard_le : (S.filter fun u : Fin n ↦ permLeader π u = c).card ≤ L / t := by
      let f : Fin n → ℕ := fun u ↦ permPos π u / t
      have hmaps : Set.MapsTo f (S.filter fun u : Fin n ↦ permLeader π u = c : Set (Fin n))
          (Finset.range (L / t) : Set ℕ) := by
        intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and,
          isPermShortcut, decide_eq_true_eq] at hu
        have hu_len : permOrbitLen π u = L := by
          rw [← permOrbitLen_leader π u, hu.2]; exact permOrbitLen_leader π u0
        rw [hu_len] at hu
        simp only [Finset.mem_coe, Finset.mem_range, f]
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [Nat.mul_comm (L / t) t])
      have hinj : Set.InjOn f (S.filter fun u : Fin n ↦ permLeader π u = c : Set (Fin n)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and,
          isPermShortcut, decide_eq_true_eq] at hu₁ hu₂
        have hpos_eq : permPos π u₁ = permPos π u₂ := by
          have h1 := Nat.div_add_mod (permPos π u₁) t
          have h2 := Nat.div_add_mod (permPos π u₂) t
          dsimp only [f] at heq
          rw [heq] at h1
          omega
        rw [← (permPos_spec π u₁).2, ← (permPos_spec π u₂).2, hu₁.2, hu₂.2, hpos_eq]
      have h := Finset.card_le_card_of_injOn f hmaps hinj
      simpa using h
    exact (Nat.mul_le_mul_right t hcard_le).trans (Nat.div_mul_le_self L t)
  · have hempty : S.filter (fun u : Fin n ↦ permLeader π u = c) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, isPermShortcut,
        decide_eq_true_eq] at hu
      have hu_len : permOrbitLen π u = L := by
        rw [← permOrbitLen_leader π u, hu.2]; exact permOrbitLen_leader π u0
      omega
    rw [hempty, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _

/-- Backward shortcut pointer for a marked vertex `u : Fin n`. -/
noncomputable def permBackTarget {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (u : Fin n) : Fin n :=
  let L := permOrbitLen π u
  let m := L / t
  let q := permPos π u / t
  π^[((q + m - 1) % m) * t] (permLeader π u)

/-- Bit offset of `backArr` inside `(buildPermData π t).arrBits`. -/
def permOffBack (n : ℕ) : ℕ := n * bitWidth n

/-- Bit-packed MRRR'12 permutation data structure. -/
structure PermData {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) where
  /-- Forward table `[π(0), ..., π(n-1)]`. -/
  fwdArr : List ℕ
  /-- Shortcut bitvector `B` of length `n`. -/
  shortcutBits : List Bool
  /-- Back-pointer table of length `B.count true`. -/
  backArr : List ℕ
  /-- Bit-packed forward + back arrays (with uniform field width `bitWidth n`). -/
  arrBits : List Bool
  /-- Total bits including `buildBinRankData shortcutBits`. -/
  totalBits : ℕ

/-- Build the concrete bit-packed MRRR'12 `PermData π t`. -/
noncomputable def buildPermData {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : PermData π t :=
  let wN := bitWidth n
  let fwdArr := List.ofFn fun i : Fin n ↦ (π i).val
  let B := permShortcutBits π t
  let backArr := (List.range (B.count true)).map fun k ↦
    let idx := bitSelect1 B k
    if h : idx < n then (permBackTarget π t ⟨idx, h⟩).val else 0
  let arrBits := encodeArray wN fwdArr ++ encodeArray wN backArr
  let totalBits := arrBits.length + (buildBinRankData B).bits.length
  ⟨fwdArr, B, backArr, arrBits, totalBits⟩

/-- Lower bound on `(buildPermData π t).arrBits.length` from the packed forward table. -/
theorem permData_arrBits_length_ge {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    n * bitWidth n ≤ (buildPermData π t).arrBits.length := by
  dsimp only [buildPermData]
  simp only [List.length_append, length_encodeArray, List.length_ofFn]
  omega

/-- Decomposition of `(buildPermData π t).totalBits` into `arrBits` and binary `rank` bits. -/
theorem permData_totalBits_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    (buildPermData π t).totalBits =
      (buildPermData π t).arrBits.length +
        (buildBinRankData (permShortcutBits π t)).bits.length := by
  rfl

/-- Explicit bit-length upper bound for `buildPermData π t` valid for all `n ≥ 16`, `t ≥ 1`. -/
theorem permDataBits_le {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t) (hn : 16 ≤ n) :
    let L := Nat.log 2 n
    (buildPermData π t).totalBits ≤
      n * (L + 2) + (n / t) * (L + 1) +
        16 * n * (Nat.log 2 L + 2) / L + Nat.sqrt n * (L + 2) ^ 2 + 4 * L + 8 := by
  dsimp only [buildPermData]
  have hBlen : (permShortcutBits π t).length = n := length_permShortcutBits π t
  have hrank := binRankBits_le (permShortcutBits π t) (by omega)
  rw [hBlen] at hrank
  have hcnt : (permShortcutBits π t).count true ≤ n / t := count_permShortcutBits_le π ht
  have hwN : bitWidth n = Nat.log 2 n + 1 := bitWidth_eq n
  simp only [List.length_append, length_encodeArray, List.length_ofFn, List.length_map,
    List.length_range, hwN]
  have hmul : (permShortcutBits π t).count true * (Nat.log 2 n + 1) ≤ (n / t) * (Nat.log 2 n + 1) :=
    Nat.mul_le_mul_right _ hcnt
  have hn_eq : n * (Nat.log 2 n + 1) + n = n * (Nat.log 2 n + 2) := by ring
  omega

/-- Universal bit-length upper bound for `buildPermData π t` valid for all `n : ℕ` (including
partial chunks with `n < 16`) and `1 ≤ t`. -/
theorem permDataBits_le_all {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t) :
    let L := max 1 (Nat.log 2 n)
    (buildPermData π t).totalBits ≤
      n * (L + 2) + (n / t) * (L + 1) +
        16 * n * (Nat.log 2 L + 2) / L + Nat.sqrt n * (L + 2) ^ 2 + 4 * L + 600 := by
  dsimp only
  by_cases hn : 16 ≤ n
  · have hlog : 4 ≤ Nat.log 2 n := by
      have h1 : Nat.log 2 16 ≤ Nat.log 2 n := Nat.log_mono_right hn
      have h2 : Nat.log 2 16 = 4 := by decide
      omega
    have hL : max 1 (Nat.log 2 n) = Nat.log 2 n := by omega
    rw [hL]
    have h := permDataBits_le π ht hn
    dsimp only at h; omega
  · dsimp only [buildPermData]
    have hBlen : (permShortcutBits π t).length = n := length_permShortcutBits π t
    have hr := binRankBits_le_small (B := permShortcutBits π t) (by omega)
    have hcnt : (permShortcutBits π t).count true ≤ n := by
      simpa [hBlen] using List.count_le_length (a := true) (l := permShortcutBits π t)
    have hlog : Nat.log 2 n ≤ 3 := by
      by_cases h0 : n = 0
      · simp [h0]
      · have h1 : Nat.log 2 n < 4 := Nat.log_lt_of_lt_pow h0 (by omega : n < 2 ^ 4); omega
    have hwN : bitWidth n ≤ 4 := by rw [bitWidth_eq]; omega
    simp only [List.length_append, length_encodeArray, List.length_ofFn, List.length_map,
      List.length_range]
    have h1 : n * bitWidth n ≤ 16 * 4 := Nat.mul_le_mul (by omega) hwN
    have h2 : (permShortcutBits π t).count true * bitWidth n ≤ 16 * 4 :=
      Nat.mul_le_mul (by omega) hwN
    have htot : n * bitWidth n + (permShortcutBits π t).count true * bitWidth n +
        (buildBinRankData (permShortcutBits π t)).bits.length ≤ 600 := by omega
    exact htot.trans (Nat.le_add_left 600 _)

/-- Asymptotic Lemma 9 space bound: for any unbounded `t : ℕ → ℕ` (`Tendsto t atTop atTop`),
the overhead `(buildPermData (π n) (t n)).totalBits - n log₂ n` is `o(n log₂ n)`. -/
theorem lem_perm_space_isLittleO {t : ℕ → ℕ} (ht1 : ∀ n, 1 ≤ t n)
    (ht_top : Tendsto t atTop atTop)
    (π : ∀ n, Equiv.Perm (Fin n)) :
    (fun n : ℕ ↦ ((buildPermData (π n) (t n)).totalBits : ℝ) - (n : ℝ) * Real.logb 2 (n : ℝ))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  have hε_pos : 0 < ε := hε
  obtain ⟨T0, hT0⟩ := exists_nat_gt (8 / ε)
  have ht_ev : ∀ᶠ n in atTop, T0 + 1 ≤ t n := ht_top.eventually_ge_atTop (T0 + 1)
  have hln_top : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hln_ev : ∀ᶠ n : ℕ in atTop, max 16 (64 / ε) ≤ Real.logb 2 (n : ℝ) :=
    hln_top.eventually_ge_atTop _
  have hn_big : ∀ᶠ n : ℕ in atTop, 256 ≤ n := eventually_ge_atTop 256
  filter_upwards [ht_ev, hln_ev, hn_big] with n htn hln hnb
  have hn16 : 16 ≤ n := by omega
  have hbound := permDataBits_le (π n) (ht1 n) hn16
  set L := Nat.log 2 n with hL_eq
  have hL_le : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ L ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hL_ge : Real.logb 2 (n : ℝ) - 1 ≤ (L : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt.le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    push_cast at h1; linarith
  have hln_pos : 0 < Real.logb 2 (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hln)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_ge15 : (15 : ℝ) ≤ (L : ℝ) := by
    have : 16 ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_left _ _) hln
    linarith
  have hL15 : 15 ≤ L := by exact_mod_cast hL_ge15
  have htot_ge : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ ((buildPermData (π n) (t n)).totalBits : ℝ) := by
    have h1 : n * (L + 1) ≤ (buildPermData (π n) (t n)).totalBits := by
      dsimp only [buildPermData]
      simp only [List.length_append, length_encodeArray, List.length_ofFn, bitWidth_eq, ← hL_eq]
      omega
    have h2 : ((n * (L + 1) : ℕ) : ℝ) ≤ ((buildPermData (π n) (t n)).totalBits : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    nlinarith
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  have hboundR : ((buildPermData (π n) (t n)).totalBits : ℝ) ≤
      (n : ℝ) * ((L : ℝ) + 2) + ((n / t n : ℕ) : ℝ) * ((L : ℝ) + 1) +
        ((16 * n * (Nat.log 2 L + 2) / L : ℕ) : ℝ) +
        ((Nat.sqrt n : ℕ) : ℝ) * ((L : ℝ) + 2) ^ 2 + 4 * (L : ℝ) + 8 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hbound
    push_cast at h
    exact h
  have h64 : 64 / ε ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_right _ _) hln
  have h64' : 64 ≤ ε * Real.logb 2 (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h64 hε_pos.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hε_pos)] at this
  have hterm1 : 2 * (n : ℝ) ≤ (ε / 4) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by nlinarith
  have hterm2 :
      ((n / t n : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (ε / 4) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hdiv : ((n / t n : ℕ) : ℝ) * (t n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n (t n)
    have htR : (8 / ε) ≤ (t n : ℝ) := by
      have : (T0 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast (by omega : T0 ≤ t n)
      linarith
    have hdiv_le : ((n / t n : ℕ) : ℝ) ≤ (ε / 8) * (n : ℝ) := by
      have h1 : ((n / t n : ℕ) : ℝ) * (8 / ε) ≤ (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left htR (by positivity)) hdiv
      have h2 := mul_le_mul_of_nonneg_right h1 hε_pos.le
      have h3 : ((n / t n : ℕ) : ℝ) * (8 / ε) * ε = 8 * ((n / t n : ℕ) : ℝ) := by field_simp
      linarith
    nlinarith
  have hterm3 : ((16 * n * (Nat.log 2 L + 2) / L : ℕ) : ℝ) ≤
      (ε / 4) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hlogL : Nat.log 2 L + 2 ≤ L := by
      have h1 : 2 ^ (Nat.log 2 L) ≤ L := Nat.pow_log_le_self 2 (by omega)
      have h2 : ∀ k, k + 2 ≤ 2 ^ k ∨ k ≤ 2 := by
        intro k
        induction k with
        | zero => right; omega
        | succ k ih =>
          rcases ih with h | h
          · left; rw [pow_succ]; omega
          · by_cases hk : k = 2
            · subst hk; left; norm_num
            · right; omega
      rcases h2 (Nat.log 2 L) with h | h <;> omega
    have hnat : 16 * n * (Nat.log 2 L + 2) / L ≤ 16 * n := by
      have h1 : 16 * n * (Nat.log 2 L + 2) ≤ 16 * n * L := Nat.mul_le_mul_left _ hlogL
      have h2 := Nat.div_le_div_right (c := L) h1
      rwa [Nat.mul_div_cancel _ (by omega : 0 < L)] at h2
    have hR : ((16 * n * (Nat.log 2 L + 2) / L : ℕ) : ℝ) ≤ 16 * (n : ℝ) := by
      exact_mod_cast hnat
    nlinarith
  have hterm45 : ((Nat.sqrt n : ℕ) : ℝ) * ((L : ℝ) + 2) ^ 2 + 4 * (L : ℝ) + 8 ≤
      (ε / 4) * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h2b : 2 ^ (L / 2) ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      calc 2 ^ (L / 2) * 2 ^ (L / 2) = 2 ^ (L / 2 + L / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsq_le : (L + 2) ^ 2 ≤ 12 * 2 ^ (L / 2) := by
      have hpow_gen : ∀ k, 7 ≤ k → (2 * k + 3) ^ 2 ≤ 12 * 2 ^ k := by
        intro k hk7
        induction k, hk7 using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ 2 m]
          nlinarith
      have hL_le_k : L + 2 ≤ 2 * (L / 2) + 3 := by omega
      exact (Nat.pow_le_pow_left hL_le_k 2).trans (hpow_gen (L / 2) (by omega))
    have hnat1 : Nat.sqrt n * (L + 2) ^ 2 ≤ 12 * n := by
      calc Nat.sqrt n * (L + 2) ^ 2 ≤ Nat.sqrt n * (12 * 2 ^ (L / 2)) :=
            Nat.mul_le_mul_left _ hsq_le
        _ = 12 * (Nat.sqrt n * 2 ^ (L / 2)) := by ring
        _ ≤ 12 * (Nat.sqrt n * Nat.sqrt n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2b)
        _ ≤ 12 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
    have hnat2 : 4 * L + 8 ≤ 4 * n := by
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h4_gen : ∀ k, 15 ≤ k → 2 * k + 8 ≤ 2 ^ k := by
        intro k hk15
        induction k, hk15 using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ]; omega
      have h4 := h4_gen L hL15
      omega
    have hR : ((Nat.sqrt n : ℕ) : ℝ) * ((L : ℝ) + 2) ^ 2 + 4 * (L : ℝ) + 8 ≤ 16 * (n : ℝ) := by
      have h := Nat.add_le_add hnat1 hnat2
      have h' : ((Nat.sqrt n * (L + 2) ^ 2 + (4 * L + 8) : ℕ) : ℝ) ≤
          ((12 * n + 4 * n : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    nlinarith
  nlinarith

/-! ### Orbit Plan and Bit-Slice Lemmas -/

/-- Pure MRRR'12 orbit plan for `j : Fin n` (`1 ≤ t`):
1. If `isPermShortcut π t j = true`, then `u₁ = permBackTarget π t j` reaches `j` in `K + 1 ≤ 2 * t`
   steps with no earlier hit.
2. If `isPermShortcut π t j = false`, then either walking forward hits `j` in `< 2 * t` unmarked
   steps (short cycle), or hits a marked vertex `vHit = π^[K₁ + 1] j ≠ j` and jumping to
   `permBackTarget π t vHit` reaches `j` in `K₂ + 1` further steps with `K₁ + K₂ < 2 * t`. -/
theorem mrrr_orbit_plan {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ} (ht : 1 ≤ t) (j : Fin n) :
    (isPermShortcut π t j = true →
      ∃ K < 2 * t, π^[K + 1] (permBackTarget π t j) = j ∧
        ∀ k < K, π^[k + 1] (permBackTarget π t j) ≠ j) ∧
    (isPermShortcut π t j = false →
      (∃ K₁ < 2 * t, π^[K₁ + 1] j = j ∧
        ∀ k < K₁, π^[k + 1] j ≠ j ∧ isPermShortcut π t (π^[k + 1] j) = false) ∨
      (∃ K₁ K₂, K₁ + K₂ < 2 * t ∧
        (∀ k < K₁, π^[k + 1] j ≠ j ∧ isPermShortcut π t (π^[k + 1] j) = false) ∧
        π^[K₁ + 1] j ≠ j ∧
        isPermShortcut π t (π^[K₁ + 1] j) = true ∧
        π^[K₂ + 1] (permBackTarget π t (π^[K₁ + 1] j)) = j ∧
        ∀ k < K₂, π^[k + 1] (permBackTarget π t (π^[K₁ + 1] j)) ≠ j)) := by
  set L := permOrbitLen π j with hL_def
  set r0 := permPos π j with hr0_def
  set c := permLeader π j with hc_def
  have hL_pos : 1 ≤ L := (permOrbitLen_spec π j).1
  have hr0_lt : r0 < L := (permPos_spec π j).1
  have hcj : π^[r0] c = j := (permPos_spec π j).2
  have hLc : permOrbitLen π c = L := permOrbitLen_leader π j
  have hiter_j : ∀ s : ℕ, π^[s] j = π^[r0 + s] c := by
    intro s; rw [← hcj, ← Function.iterate_add_apply, Nat.add_comm]
  constructor
  · intro hmark
    dsimp only [isPermShortcut] at hmark
    simp only [decide_eq_true_eq, ← hL_def, ← hr0_def] at hmark
    rcases hmark with ⟨h2tL, hr0_mod, hr0_lt_mt⟩
    set m := L / t with hm_def
    set q := r0 / t with hq_def
    have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hr0_eq : r0 = q * t := by
      have := Nat.div_add_mod r0 t
      rw [← hq_def, hr0_mod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
    have hq_lt : q < m := by
      have : q * t < m * t := by rw [← hr0_eq]; exact hr0_lt_mt
      exact lt_of_mul_lt_mul_right this (by omega)
    have hback_eq : permBackTarget π t j = π^[((q + m - 1) % m) * t] c := rfl
    rw [hback_eq]
    by_cases hq0 : q = 0
    · have hprev : (q + m - 1) % m = m - 1 := by
        rw [hq0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      have hmt_le : m * t ≤ L := Nat.div_mul_le_self L t
      have hL_lt : L < (m + 1) * t := by
        have hlt := Nat.lt_div_mul_add (by omega : 0 < t) (a := L)
        rw [← hm_def] at hlt
        linarith [Nat.add_mul m 1 t]
      have hm1_t : (m - 1) * t + t = m * t := by
        have : m - 1 + 1 = m := by omega
        calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
          _ = m * t := by rw [this]
      set K := L - (m - 1) * t - 1
      have hK_lt : K < 2 * t := by
        have : (m + 1) * t = m * t + t := by ring
        omega
      refine ⟨K, hK_lt, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show K + 1 + (m - 1) * t = L by omega]
        rw [iterate_mod_permOrbitLen, hLc, Nat.mod_self]
        have hr0_0 : r0 = 0 := by rw [hr0_eq, hq0, Nat.zero_mul]
        simpa [hr0_0] using hcj
      · intro k hk hEq
        rw [← Function.iterate_add_apply] at hEq
        have hr0_0 : r0 = 0 := by rw [hr0_eq, hq0, Nat.zero_mul]
        rw [← hcj, hr0_0] at hEq
        have hmod := (iterate_eq_iff_mod_permOrbitLen π c _ 0).mp hEq
        rw [hLc, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hprev : (q + m - 1) % m = q - 1 := by
        have : q + m - 1 = (q - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev]
      have hqm1 : (q - 1) * t + t = q * t := by
        have : q - 1 + 1 = q := by omega
        calc (q - 1) * t + t = (q - 1 + 1) * t := by ring
          _ = q * t := by rw [this]
      refine ⟨t - 1, by omega, ?_, ?_⟩
      · rw [← Function.iterate_add_apply, show t - 1 + 1 + (q - 1) * t = r0 by omega]
        exact hcj
      · intro k hk hEq
        rw [← Function.iterate_add_apply, ← hcj] at hEq
        have hmod := (iterate_eq_iff_mod_permOrbitLen π c _ r0).mp hEq
        rw [hLc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr0_lt] at hmod
        omega
  · intro hunmark
    by_cases hshort : L < 2 * t
    · left
      refine ⟨L - 1, by omega, ?_, ?_⟩
      · rw [show L - 1 + 1 = L by omega]
        exact (permOrbitLen_spec π j).2.2
      · intro k hk
        refine ⟨fun hEq ↦ permOrbitLen_min π (by omega) (by omega) hEq, ?_⟩
        dsimp only [isPermShortcut]
        rw [permOrbitLen_iterate, ← hL_def]
        simp only [decide_eq_false_iff_not, not_and]
        intro hge; omega
    · right
      have h2tL : 2 * t ≤ L := by omega
      set m := L / t with hm_def
      have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hmt_le : m * t ≤ L := Nat.div_mul_le_self L t
      have hL_lt : L < (m + 1) * t := by
        have hlt := Nat.lt_div_mul_add (by omega : 0 < t) (a := L)
        rw [← hm_def] at hlt
        linarith [Nat.add_mul m 1 t]
      have hunm_prop : ¬ (r0 % t = 0 ∧ r0 < m * t) := by
        dsimp only [isPermShortcut] at hunmark
        simp only [decide_eq_false_iff_not, not_and, ← hL_def, ← hr0_def, ← hm_def] at hunmark
        intro ⟨h1, h2⟩; exact hunmark h2tL h1 h2
      by_cases hlt_last : r0 < (m - 1) * t
      · set q := r0 / t with hq_def
        have hq_lt : q < m - 1 := by
          have : q * t ≤ r0 := Nat.div_mul_le_self r0 t
          have : q * t < (m - 1) * t := by omega
          exact lt_of_mul_lt_mul_right this (by omega)
        have hqt_lt_r0 : q * t < r0 := by
          have hle : q * t ≤ r0 := Nat.div_mul_le_self r0 t
          have hne : r0 % t ≠ 0 := by
            intro h0
            have hmt : r0 < m * t := by
              have : (m - 1) * t ≤ m * t := Nat.mul_le_mul_right t (by omega)
              omega
            exact hunm_prop ⟨h0, hmt⟩
          have hdiv := Nat.div_add_mod r0 t
          rw [← hq_def, Nat.mul_comm t q] at hdiv
          omega
        have hr0_lt_q1 : r0 < (q + 1) * t := by
          have hlt := Nat.lt_div_mul_add (by omega : 0 < t) (a := r0)
          rw [← hq_def] at hlt
          linarith [Nat.add_mul q 1 t]
        have hq1_le_m : q + 1 < m := by omega
        have hq1_t_lt_L : (q + 1) * t < L := by
          have : (q + 1) * t < m * t := Nat.mul_lt_mul_of_pos_right hq1_le_m (by omega)
          omega
        set K1 := (q + 1) * t - r0 - 1
        set K2 := r0 - q * t - 1
        have hK12 : K1 + K2 < 2 * t := by
          have : (q + 1) * t = q * t + t := by ring
          omega
        have hhit_eq : π^[K1 + 1] j = π^[(q + 1) * t] c := by
          rw [hiter_j, show r0 + (K1 + 1) = (q + 1) * t by omega]
        have hhit_pos : permPos π (π^[K1 + 1] j) = (q + 1) * t := by
          rw [hhit_eq, permPos_iterate_leader, ← hL_def, Nat.mod_eq_of_lt hq1_t_lt_L]
        have hhit_len : permOrbitLen π (π^[K1 + 1] j) = L := permOrbitLen_iterate π j (K1 + 1)
        have hhit_lead : permLeader π (π^[K1 + 1] j) = c := permLeader_iterate π j (K1 + 1)
        have hback_eq : permBackTarget π t (π^[K1 + 1] j) = π^[q * t] c := by
          dsimp only [permBackTarget]
          rw [hhit_len, hhit_pos, hhit_lead, ← hm_def, Nat.mul_div_cancel _ (by omega : 0 < t)]
          have hqm_lt : q < m := by omega
          have hmod : (q + 1 + m - 1) % m = q := by
            have hq1m : q + 1 + m - 1 = q + m := by
              rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc, Nat.add_sub_cancel]
            rw [hq1m, Nat.add_mod_right, Nat.mod_eq_of_lt hqm_lt]
          rw [hmod]
        refine ⟨K1, K2, hK12, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hpos_k : permPos π (π^[k + 1] j) = r0 + (k + 1) := by
            rw [hiter_j, permPos_iterate_leader, ← hL_def, Nat.mod_eq_of_lt (by omega)]
          refine ⟨fun hEq ↦ permOrbitLen_min π (by omega) (by omega) hEq, ?_⟩
          dsimp only [isPermShortcut]
          rw [permOrbitLen_iterate, ← hL_def, hpos_k]
          simp only [decide_eq_false_iff_not, not_and]
          intro _ hmod0 _
          have hdiv := Nat.div_add_mod (r0 + (k + 1)) t
          rw [hmod0, Nat.add_zero] at hdiv
          have hmul : (r0 + (k + 1)) / t * t = r0 + (k + 1) := by
            linarith [Nat.mul_comm t ((r0 + (k + 1)) / t)]
          have hq_lt_d : q < (r0 + (k + 1)) / t := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right t hle; omega
          have hd_lt_q1 : (r0 + (k + 1)) / t < q + 1 := by
            by_contra hge; push Not at hge
            have := Nat.mul_le_mul_right t hge; omega
          omega
        · exact permOrbitLen_min π (by omega) (by omega)
        · dsimp only [isPermShortcut]
          rw [hhit_len, hhit_pos, ← hm_def]
          simp only [decide_eq_true_eq]
          exact ⟨h2tL, Nat.mul_mod_left (q + 1) t, Nat.mul_lt_mul_of_pos_right hq1_le_m (by omega)⟩
        · rw [hback_eq, ← Function.iterate_add_apply, show K2 + 1 + q * t = r0 by omega]
          exact hcj
        · intro k hk hEq
          rw [hback_eq, ← Function.iterate_add_apply, ← hcj] at hEq
          have hmod := (iterate_eq_iff_mod_permOrbitLen π c _ r0).mp hEq
          rw [hLc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr0_lt] at hmod
          omega
      · have hm1_lt_r0 : (m - 1) * t < r0 := by
          have hne : r0 ≠ (m - 1) * t := by
            intro heq
            apply hunm_prop
            refine ⟨by rw [heq]; exact Nat.mul_mod_left (m - 1) t, ?_⟩
            rw [heq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        set K1 := L - r0 - 1
        set K2 := r0 - (m - 1) * t - 1
        have hm1_t_eq : (m - 1) * t + t = m * t := by
          have : m - 1 + 1 = m := by omega
          calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
            _ = m * t := by rw [this]
        have hK12 : K1 + K2 < 2 * t := by
          have : (m + 1) * t = m * t + t := by ring
          omega
        have hhit_eq : π^[K1 + 1] j = π^[0] c := by
          rw [hiter_j, show r0 + (K1 + 1) = L by omega, iterate_mod_permOrbitLen, hLc, Nat.mod_self]
        have hhit_pos : permPos π (π^[K1 + 1] j) = 0 := by
          rw [hhit_eq, permPos_iterate_leader, Nat.zero_mod]
        have hhit_len : permOrbitLen π (π^[K1 + 1] j) = L := permOrbitLen_iterate π j (K1 + 1)
        have hhit_lead : permLeader π (π^[K1 + 1] j) = c := permLeader_iterate π j (K1 + 1)
        have hback_eq : permBackTarget π t (π^[K1 + 1] j) = π^[(m - 1) * t] c := by
          dsimp only [permBackTarget]
          rw [hhit_len, hhit_pos, hhit_lead, ← hm_def, Nat.zero_div, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega)]
        refine ⟨K1, K2, hK12, ?_, ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hpos_k : permPos π (π^[k + 1] j) = r0 + (k + 1) := by
            rw [hiter_j, permPos_iterate_leader, ← hL_def, Nat.mod_eq_of_lt (by omega)]
          refine ⟨fun hEq ↦ permOrbitLen_min π (by omega) (by omega) hEq, ?_⟩
          dsimp only [isPermShortcut]
          rw [permOrbitLen_iterate, ← hL_def, hpos_k]
          simp only [decide_eq_false_iff_not, not_and]
          intro _ hmod0 hlt_mt
          have hdiv := Nat.div_add_mod (r0 + (k + 1)) t
          rw [hmod0, Nat.add_zero] at hdiv
          have hmul : (r0 + (k + 1)) / t * t = r0 + (k + 1) := by
            linarith [Nat.mul_comm t ((r0 + (k + 1)) / t)]
          have hgt : m - 1 < (r0 + (k + 1)) / t := by
            by_contra hle; push Not at hle
            have := Nat.mul_le_mul_right t hle; omega
          have hlt : (r0 + (k + 1)) / t < m := by
            by_contra hge; push Not at hge
            have h1 := Nat.mul_le_mul_right t hge
            rw [← hm_def] at hlt_mt
            omega
          omega
        · exact permOrbitLen_min π (by omega) (by omega)
        · dsimp only [isPermShortcut]
          rw [hhit_len, hhit_pos, ← hm_def]
          simp only [decide_eq_true_eq]
          exact ⟨h2tL, Nat.zero_mod t, Nat.mul_pos (by omega) (by omega)⟩
        · rw [hback_eq, ← Function.iterate_add_apply, show K2 + 1 + (m - 1) * t = r0 by omega]
          exact hcj
        · intro k hk hEq
          rw [hback_eq, ← Function.iterate_add_apply, ← hcj] at hEq
          have hmod := (iterate_eq_iff_mod_permOrbitLen π c _ r0).mp hEq
          rw [hLc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr0_lt] at hmod
          omega

/-- Reading `fwdArr[i]` from `(buildPermData π t).arrBits` returns `(π ⟨i, hi⟩).val`. -/
theorem perm_readFwd_val {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) {i : ℕ} (hi : i < n) :
    i * bitWidth n + bitWidth n ≤ (buildPermData π t).arrBits.length ∧
    bitsToNat (((buildPermData π t).arrBits.drop (i * bitWidth n)).take (bitWidth n)) =
      (π ⟨i, hi⟩).val := by
  set D := buildPermData π t
  set wN := bitWidth n
  have hfwd_len : D.fwdArr.length = n := by simp [D, buildPermData]
  have hle : i * wN + wN ≤ (encodeArray wN D.fwdArr).length := by
    rw [length_encodeArray, hfwd_len]
    have h1 : (i + 1) * wN ≤ n * wN := Nat.mul_le_mul_right wN hi
    have h2 : (i + 1) * wN = i * wN + wN := by ring
    omega
  have hpos_le : i * wN + wN ≤ D.arrBits.length := by
    have : (encodeArray wN D.fwdArr).length ≤ D.arrBits.length := by
      dsimp only [D, buildPermData, wN]; rw [List.length_append]; omega
    omega
  refine ⟨hpos_le, ?_⟩
  have hsplit : D.arrBits = [] ++ encodeArray wN D.fwdArr ++ encodeArray wN D.backArr := by
    dsimp only [D, buildPermData, wN]; rw [List.nil_append]
  have hsl := slice_append_middle [] (encodeArray wN D.fwdArr) (encodeArray wN D.backArr) hle
  simp only [List.length_nil, Nat.zero_add] at hsl
  rw [hsplit, hsl, bitsToNat_slice_encodeArray wN D.fwdArr i (by rw [hfwd_len]; exact hi)]
  have hget : D.fwdArr[i]'(by rw [hfwd_len]; exact hi) = (π ⟨i, hi⟩).val := by
    simp [D, buildPermData]
  rw [hget]
  exact Nat.mod_eq_of_lt (lt_two_pow_bitWidth (π ⟨i, hi⟩).isLt.le)

/-- Reading bit `v < n` of `permShortcutBits π t` from `buildBinRankData` returns
`if isPermShortcut π t ⟨v, hv⟩ then 1 else 0`. -/
theorem perm_readBit_val {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) {v : ℕ} (hv : v < n) :
    v + 1 ≤ (buildBinRankData (permShortcutBits π t)).bits.length ∧
    bitsToNat (((buildBinRankData (permShortcutBits π t)).bits.drop v).take 1) =
      if isPermShortcut π t ⟨v, hv⟩ then 1 else 0 := by
  have hvB : v < (permShortcutBits π t).length := by rw [length_permShortcutBits]; exact hv
  have h := buildBinRankData_bit_eq (permShortcutBits π t) hvB
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp [permShortcutBits]

/-- Reading `backArr[bitRank1 B v]` for a marked vertex `v` returns
`(permBackTarget π t ⟨v, hv⟩).val`. -/
theorem perm_readBack_val {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) {v : ℕ} (hv : v < n)
    (hmark : isPermShortcut π t ⟨v, hv⟩ = true) :
    let B := permShortcutBits π t
    let rk := bitRank1 B v
    let wN := bitWidth n
    permOffBack n + rk * wN + wN ≤ (buildPermData π t).arrBits.length ∧
    bitsToNat (((buildPermData π t).arrBits.drop (permOffBack n + rk * wN)).take wN) =
      (permBackTarget π t ⟨v, hv⟩).val := by
  dsimp only
  set B := permShortcutBits π t
  set rk := bitRank1 B v
  set wN := bitWidth n
  have hBlen : B.length = n := length_permShortcutBits π t
  have hBget : B.getD v false = true := by
    rw [List.getD_eq_getElem?_getD]
    have hv' : v < B.length := by rw [hBlen]; exact hv
    simp only [hv', List.getElem?_eq_getElem, Option.getD_some]
    simpa [B, permShortcutBits] using hmark
  have hrk_lt : rk < B.count true := by
    have hstep : bitRank1 B (v + 1) = rk + 1 := by
      rw [bitRank1_add]
      have htake : (B.drop v).take 1 = [true] := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_drop, List.length_singleton]; omega
        · intro i _ h2
          simp only [List.length_singleton] at h2
          have hi0 : i = 0 := by omega
          subst hi0
          simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
          simpa [B, permShortcutBits] using hmark
      rw [htake]; rfl
    have hle : bitRank1 B (v + 1) ≤ B.count true := by
      have hfull : bitRank1 B B.length = B.count true := by rw [bitRank1_eq]; simp
      rw [← hfull]; exact bitRank1_mono B (by omega)
    omega
  have hsel_eq : bitSelect1 B rk = v :=
    bitSelect1_eq_of_rank (by rw [hBlen]; exact hv) hBget rfl
  set D := buildPermData π t
  have hfwd_len : (encodeArray wN D.fwdArr).length = permOffBack n := by
    simp [D, buildPermData, permOffBack, wN]
  have hback_len : D.backArr.length = B.count true := by simp [D, buildPermData, B]
  have hbd : rk * wN + wN ≤ (encodeArray wN D.backArr).length := by
    rw [length_encodeArray, hback_len]
    have h1 : (rk + 1) * wN ≤ B.count true * wN := Nat.mul_le_mul_right wN hrk_lt
    have h2 : (rk + 1) * wN = rk * wN + wN := by ring
    omega
  have htot : permOffBack n + rk * wN + wN ≤ D.arrBits.length := by
    have : D.arrBits.length = permOffBack n + (encodeArray wN D.backArr).length := by
      simp [D, buildPermData, List.length_append, permOffBack, wN]
    omega
  refine ⟨htot, ?_⟩
  have hsplit : D.arrBits = encodeArray wN D.fwdArr ++ encodeArray wN D.backArr ++ [] := by
    dsimp only [D, buildPermData, wN]; rw [List.append_nil]
  rw [hsplit, ← hfwd_len, slice_append_middle _ _ _ hbd,
    bitsToNat_slice_encodeArray wN D.backArr rk (by rw [hback_len]; exact hrk_lt)]
  have hget : D.backArr[rk]'(by rw [hback_len]; exact hrk_lt) =
      (permBackTarget π t ⟨v, hv⟩).val := by
    simp only [D, buildPermData, List.getElem_map, List.getElem_range]
    simp only [show bitSelect1 (permShortcutBits π t) rk = v from hsel_eq, hv, ↓reduceDIte]
  rw [hget]
  exact Nat.mod_eq_of_lt (lt_two_pow_bitWidth (permBackTarget π t ⟨v, hv⟩).isLt.le)

end Papers.arxiv_2311_02427
