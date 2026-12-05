module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalEvenMult
public import Papers.arxiv_2304_11021.MaximalOdd

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Edge-Maximal Doubly Eulerian Graphs of Order `2 (mod 4)` (`thm:max2mod4`) for arXiv:2304.11021

This module completes the formalization of Section 2 (`sec:maximal`) of G. Erskine, T. Griggs,
R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits* (`arXiv:2304.11021`, lines 345–404):

1. **Structural and circulant API for `doubledCycleComplement m`**: regularity (`4 * m - 2`),
   connectivity, Eulerianity, edge count `(4 * m + 2) * (2 * m - 1)`, vertex-transitivity, and
   explicit graph isomorphism `doubledCycleComplement_iso_circulant` via CRT.
2. **Proof 2 of `thm:max2mod4` (`thm_max2mod4_proof2`)**: explicit avoiding Eulerian circuits for
   `m = 2` (`4m + 2 = 10`, length 30) and `m = 3` (`4m + 2 = 14`, length 70), and for `m ≥ 4` the
   doubling construction (`doubledPairOfSplit`) applied to `cycleComplementGraph_isDoublyEulerian`
   from `MaximalOdd.lean`.
3. **Example `m = 4` (`example_max2mod4_m4`)**: verification of the explicit order-9 avoiding pair
   on `cycleComplementGraph 9` and the resulting doubled order-18 avoiding pair on
   `doubledCycleComplement 4` (`Eulerian.tex`, lines 392–404).
4. **Headline theorem `thm_max2mod4`**: existence of an `(n - 4)`-regular edge-maximal doubly
   Eulerian circulant graph for every `n ≡ 2 [MOD 4]` with `n ≥ 10`.

## Main declarations

- `Papers.arxiv_2304_11021.doubledCycleComplement_isRegularOfDegree`
- `Papers.arxiv_2304_11021.doubledCycleComplementCirculantSet`
- `Papers.arxiv_2304_11021.doubledCycleComplement_iso_circulant`
- `Papers.arxiv_2304_11021.thm_max2mod4_proof2`
- `Papers.arxiv_2304_11021.example_max2mod4_m4`
- `Papers.arxiv_2304_11021.thm_max2mod4`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 345–404):
- `\label{thm:max2mod4}` (Proof 2, Example `m = 4`, and headline theorem).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Structural properties of `doubledCycleComplement m` -/

section DoubledStructure

private lemma isAvoidingPair_copy_2mod4 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

private lemma zmod_val_nat_2mod4 {n : ℕ} {k : ℕ} (hk : k < n) :
    ((k : ℕ) : ZMod n).val = k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_nat_ne_of_lt_2mod4 {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (hab : a ≠ b) : ((a : ℕ) : ZMod n) ≠ ((b : ℕ) : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_val_nat_2mod4 ha, zmod_val_nat_2mod4 hb] at hv
  exact hab hv

/-- `Fin 2 × ZMod (2 * m + 1)` has `4 * m + 2` vertices. -/
theorem card_doubledCycleComplement_vertex (m : ℕ) :
    Fintype.card (Fin 2 × ZMod (2 * m + 1)) = 4 * m + 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- `doubledCycleComplement m` is `(4 * m - 2)`-regular for `1 ≤ m`. -/
theorem doubledCycleComplement_isRegularOfDegree {m : ℕ} (hm : 1 ≤ m) :
    (doubledCycleComplement m).IsRegularOfDegree (4 * m - 2) := by
  intro ⟨a, x⟩
  have hnb : (doubledCycleComplement m).neighborFinset (a, x) =
      ({(a, x), (a, x + 1), (a, x - 1), (1 - a, x)} :
        Finset (Fin 2 × ZMod (2 * m + 1)))ᶜ := by
    ext ⟨b, y⟩
    simp only [mem_neighborFinset, doubledCycleComplement_adj, cycleComplementGraph_adj,
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    constructor
    · rintro (⟨rfl, hxy, h1, h2⟩ | ⟨hne, hxy⟩)
      · refine ⟨fun _ ↦ hxy.symm, fun _ heq ↦ h2 ?_, fun _ heq ↦ h1 ?_, fun h1a _ ↦ ?_⟩
        · rw [heq]; ring
        · rw [heq]; ring
        · fin_cases a <;> simp at h1a
      · have hb1 : b = 1 - a := by fin_cases a <;> fin_cases b <;> simp_all
        exact ⟨fun ha ↦ absurd ha.symm hne, fun ha _ ↦ absurd ha.symm hne,
          fun ha _ ↦ absurd ha.symm hne, fun _ hy ↦ hxy hy.symm⟩
    · rintro ⟨h0, h1, h2, h3⟩
      by_cases hba : a = b
      · subst hba
        left
        refine ⟨rfl, fun heq ↦ h0 rfl heq.symm, fun heq ↦ h2 rfl ?_, fun heq ↦ h1 rfl ?_⟩
        · linear_combination -heq
        · linear_combination -heq
      · right
        have hb1 : b = 1 - a := by fin_cases a <;> fin_cases b <;> simp_all
        exact ⟨hba, fun heq ↦ h3 hb1 heq.symm⟩
  have h10 : (1 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt_2mod4 (n := 2 * m + 1) (a := 1) (b := 0)
      (by omega) (by omega) (by omega)
  have h20 : (2 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt_2mod4 (n := 2 * m + 1) (a := 2) (b := 0)
      (by omega) (by omega) (by omega)
  have h01 : x ≠ x + 1 := fun h ↦ h10 (by linear_combination -h)
  have h02 : x ≠ x - 1 := fun h ↦ h10 (by linear_combination h)
  have h12 : x + 1 ≠ x - 1 := fun h ↦ h20 (by
    have hs : (x + 1) - (x - 1) = (2 : ZMod (2 * m + 1)) := by ring
    have hz : (x + 1) - (x - 1) = 0 := sub_eq_zero.mpr h
    exact hs.symm.trans hz)
  have ha1 : a ≠ 1 - a := by fin_cases a <;> decide
  have hcard4 : ({(a, x), (a, x + 1), (a, x - 1), (1 - a, x)} :
      Finset (Fin 2 × ZMod (2 * m + 1))).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [ha1]
    · simp [h12, ha1]
    · simp [h01, h02, ha1]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_compl, hcard4,
    card_doubledCycleComplement_vertex]
  omega

/-- `doubledCycleComplement m` is connected for `1 ≤ m`. -/
theorem doubledCycleComplement_connected {m : ℕ} (hm : 1 ≤ m) :
    (doubledCycleComplement m).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨(0, 0)⟩ }
  suffices h0 : ∀ w : Fin 2 × ZMod (2 * m + 1),
      (doubledCycleComplement m).Reachable (0, 0) w from
    (h0 u).symm.trans (h0 v)
  have h10 : (1 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt_2mod4 (n := 2 * m + 1) (a := 1) (b := 0)
      (by omega) (by omega) (by omega)
  have h20 : (2 : ZMod (2 * m + 1)) ≠ 0 := by
    simpa using zmod_nat_ne_of_lt_2mod4 (n := 2 * m + 1) (a := 2) (b := 0)
      (by omega) (by omega) (by omega)
  have h21 : (2 : ZMod (2 * m + 1)) ≠ 1 := fun h ↦ h10 (by linear_combination h)
  have ha01 : (doubledCycleComplement m).Adj (0, 0) (1, 1) := by
    simp [doubledCycleComplement_adj, h10.symm]
  have ha12 : (doubledCycleComplement m).Adj (1, 1) (0, 2) := by
    simp [doubledCycleComplement_adj, h21.symm]
  have ha20 : (doubledCycleComplement m).Adj (0, 2) (1, 0) := by
    simp [doubledCycleComplement_adj, h20]
  have ha02 : (doubledCycleComplement m).Adj (0, 0) (1, 2) := by
    simp [doubledCycleComplement_adj, h20.symm]
  intro ⟨b, y⟩
  fin_cases b
  · by_cases hy0 : y = 0
    · subst hy0; exact .rfl
    · by_cases hy1 : y = 1
      · subst hy1
        exact ha02.reachable.trans (show (doubledCycleComplement m).Adj (1, 2) (0, 1) by
          simp [doubledCycleComplement_adj, h21]).reachable
      · exact ha01.reachable.trans (show (doubledCycleComplement m).Adj (1, 1) (0, y) by
          simp [doubledCycleComplement_adj, Ne.symm hy1]).reachable
  · by_cases hy0 : y = 0
    · subst hy0
      exact ha01.reachable.trans (ha12.reachable.trans ha20.reachable)
    · exact (show (doubledCycleComplement m).Adj (0, 0) (1, y) by
        simp [doubledCycleComplement_adj, Ne.symm hy0]).reachable

/-- `doubledCycleComplement m` is an Eulerian graph for `2 ≤ m`. -/
theorem doubledCycleComplement_isEulerianGraph {m : ℕ} (hm : 2 ≤ m) :
    (doubledCycleComplement m).IsEulerianGraph := by
  rw [isEulerianGraph_iff]
  refine ⟨doubledCycleComplement_connected (by omega), fun v ↦ ?_⟩
  rw [doubledCycleComplement_isRegularOfDegree (by omega) v]
  exact ⟨2 * m - 1, by omega⟩

/-- Edge count of `doubledCycleComplement m` for `2 ≤ m`. -/
theorem doubledCycleComplement_edgeFinset_card {m : ℕ} (hm : 2 ≤ m) :
    (doubledCycleComplement m).edgeFinset.card = (4 * m + 2) * (2 * m - 1) := by
  have hsum := (doubledCycleComplement m).sum_degrees_eq_twice_card_edges
  have hreg := doubledCycleComplement_isRegularOfDegree (m := m) (by omega)
  simp_rw [hreg _] at hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_doubledCycleComplement_vertex] at hsum
  have hmul : (4 * m + 2) * (4 * m - 2) = 2 * ((4 * m + 2) * (2 * m - 1)) := by
    have h42 : 2 ≤ 4 * m := by omega
    have h21 : 1 ≤ 2 * m := by omega
    zify [h42, h21]
    ring
  rw [hmul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum.symm

private lemma doubledCycleComplement_doubly_of_zero {m : ℕ} (hm : 2 ≤ m)
    (h0 : ∃ C₁ C₂ : (doubledCycleComplement m).Walk (0, 0) (0, 0),
      (doubledCycleComplement m).IsAvoidingPair C₁ C₂) :
    (doubledCycleComplement m).IsDoublyEulerian := by
  refine ⟨doubledCycleComplement_isEulerianGraph hm, fun ⟨a, x⟩ ↦ ?_⟩
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := h0
  let φ : doubledCycleComplement m ≃g doubledCycleComplement m :=
    { toFun := fun p ↦ (p.1 + a, p.2 + x)
      invFun := fun p ↦ (p.1 - a, p.2 - x)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      map_rel_iff' := by
        intro u v
        change (doubledCycleComplement m).Adj (u.1 + a, u.2 + x) (v.1 + a, v.2 + x) ↔
          (doubledCycleComplement m).Adj u v
        simp [doubledCycleComplement_adj, cycleComplementGraph_adj, add_sub_add_right_eq_sub] }
  have hφ0 : φ (0, 0) = (a, x) := by ext <;> simp [φ]
  refine ⟨(C₁.map φ.toHom).copy hφ0 hφ0, (C₂.map φ.toHom).copy hφ0 hφ0, ?_⟩
  exact isAvoidingPair_copy_2mod4 ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ0

end DoubledStructure

/-! ### Circulant isomorphism for `doubledCycleComplement m` -/

section DoubledCirculantIso

/-- Connection set on `ZMod (4 * m + 2)` defining the circulant graph isomorphic to
`doubledCycleComplement m`: all nonzero steps except `2 * m`, `2 * m + 1`, and `2 * m + 2`. -/
def doubledCycleComplementCirculantSet (m : ℕ) : Set (ZMod (4 * m + 2)) :=
  {x | x ≠ 0 ∧ x ≠ ((2 * m : ℕ) : ZMod (4 * m + 2)) ∧
    x ≠ ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) ∧
    x ≠ ((2 * m + 2 : ℕ) : ZMod (4 * m + 2))}

private lemma dbl_dvd_two (m : ℕ) : 2 ∣ 4 * m + 2 := ⟨2 * m + 1, by ring⟩

private lemma dbl_dvd_odd (m : ℕ) : 2 * m + 1 ∣ 4 * m + 2 := ⟨2, by ring⟩

private def dblCast2 (m : ℕ) : ZMod (4 * m + 2) →+* ZMod 2 :=
  ZMod.castHom (dbl_dvd_two m) (ZMod 2)

private def dblCastN (m : ℕ) : ZMod (4 * m + 2) →+* ZMod (2 * m + 1) :=
  ZMod.castHom (dbl_dvd_odd m) (ZMod (2 * m + 1))

private def dblToProd (m : ℕ) (x : ZMod (4 * m + 2)) : Fin 2 × ZMod (2 * m + 1) :=
  (⟨(dblCast2 m x).val, (dblCast2 m x).val_lt⟩, dblCastN m x)

private def dblFromProd (m : ℕ) (p : Fin 2 × ZMod (2 * m + 1)) : ZMod (4 * m + 2) :=
  (p.1.1 : ZMod (4 * m + 2)) * ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) +
    (p.2.val : ZMod (4 * m + 2)) * ((2 * m + 2 : ℕ) : ZMod (4 * m + 2))

private lemma dblCast2_2m1 (m : ℕ) :
    dblCast2 m ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) = 1 := by
  rw [dblCast2, map_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]; ring

private lemma dblCast2_2m2 (m : ℕ) :
    dblCast2 m ((2 * m + 2 : ℕ) : ZMod (4 * m + 2)) = 0 := by
  rw [dblCast2, map_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]; ring

private lemma dblCast2_2m (m : ℕ) :
    dblCast2 m ((2 * m : ℕ) : ZMod (4 * m + 2)) = 0 := by
  rw [dblCast2, map_natCast]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]; ring

private lemma dblCastN_2m1 (m : ℕ) :
    dblCastN m ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) = 0 := by
  rw [dblCastN, map_natCast, ZMod.natCast_self]

private lemma dblCastN_2m2 (m : ℕ) :
    dblCastN m ((2 * m + 2 : ℕ) : ZMod (4 * m + 2)) = 1 := by
  rw [dblCastN, map_natCast, show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.cast_add,
    ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma dblCastN_2m (m : ℕ) :
    dblCastN m ((2 * m : ℕ) : ZMod (4 * m + 2)) = -1 := by
  rw [dblCastN, map_natCast]
  have hadd : ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1 = 0 := by
    calc ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1
        = ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) := by rw [Nat.cast_add, Nat.cast_one]
      _ = 0 := ZMod.natCast_self _
  exact eq_neg_of_add_eq_zero_left hadd

private lemma dblToProd_fromProd (m : ℕ) (p : Fin 2 × ZMod (2 * m + 1)) :
    dblToProd m (dblFromProd m p) = p := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  rcases p with ⟨a, b⟩
  have hc2 : dblCast2 m (dblFromProd m (a, b)) = (a.1 : ZMod 2) := by
    dsimp only [dblFromProd]
    rw [map_add, map_mul, map_mul, dblCast2_2m1, dblCast2_2m2, map_natCast]
    ring
  have hcN : dblCastN m (dblFromProd m (a, b)) = b := by
    dsimp only [dblFromProd]
    rw [map_add, map_mul, map_mul, dblCastN_2m1, dblCastN_2m2, mul_zero, zero_add, mul_one,
      map_natCast, ZMod.natCast_zmod_val]
  ext
  · change (dblCast2 m (dblFromProd m (a, b))).val = a.1
    rw [hc2, ZMod.val_natCast, Nat.mod_eq_of_lt a.2]
  · exact hcN

private lemma dblToProd_inj (m : ℕ) : Function.Injective (dblToProd m) := fun x y hxy ↦ by
  have : NeZero (4 * m + 2) := ⟨by omega⟩
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hc2 : dblCast2 m (x - y) = 0 := by
    have hv : (dblCast2 m x).val = (dblCast2 m y).val := congrArg (fun p ↦ p.1.1) hxy
    have h2 : dblCast2 m x = dblCast2 m y := ZMod.val_injective 2 hv
    rw [map_sub, h2, sub_self]
  have hcN : dblCastN m (x - y) = 0 := by
    have hN : dblCastN m x = dblCastN m y := congrArg Prod.snd hxy
    rw [map_sub, hN, sub_self]
  have hdvd2 : 2 ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    calc (((x - y).val : ℕ) : ZMod 2)
        = dblCast2 m ((x - y).val : ZMod (4 * m + 2)) := (map_natCast (dblCast2 m) _).symm
      _ = dblCast2 m (x - y) := by rw [ZMod.natCast_zmod_val]
      _ = 0 := hc2
  have hdvdN : 2 * m + 1 ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    calc (((x - y).val : ℕ) : ZMod (2 * m + 1))
        = dblCastN m ((x - y).val : ZMod (4 * m + 2)) := (map_natCast (dblCastN m) _).symm
      _ = dblCastN m (x - y) := by rw [ZMod.natCast_zmod_val]
      _ = 0 := hcN
  have hcop : Nat.Coprime 2 (2 * m + 1) := Nat.coprime_two_left.mpr ⟨m, rfl⟩
  have hdvd : 4 * m + 2 ∣ (x - y).val := by
    have hdvd' : 2 * (2 * m + 1) ∣ (x - y).val := hcop.mul_dvd_of_dvd_of_dvd hdvd2 hdvdN
    rw [show 2 * (2 * m + 1) = 4 * m + 2 by ring] at hdvd'
    exact hdvd'
  have hval0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  have hxy0 : x - y = 0 := ZMod.val_injective _ (by simpa using hval0)
  exact sub_eq_zero.mp hxy0

private lemma dblFromProd_toProd (m : ℕ) (x : ZMod (4 * m + 2)) :
    dblFromProd m (dblToProd m x) = x :=
  dblToProd_inj m (dblToProd_fromProd m (dblToProd m x))

private lemma dbl_mem_neg (m : ℕ) (d : ZMod (4 * m + 2)) :
    -d ∈ doubledCycleComplementCirculantSet m ↔ d ∈ doubledCycleComplementCirculantSet m := by
  have hneg_2m : -((2 * m : ℕ) : ZMod (4 * m + 2)) = ((2 * m + 2 : ℕ) : ZMod (4 * m + 2)) := by
    have h0 : ((4 * m + 2 : ℕ) : ZMod (4 * m + 2)) = 0 := ZMod.natCast_self _
    have hadd : ((2 * m : ℕ) : ZMod (4 * m + 2)) + ((2 * m + 2 : ℕ) : ZMod (4 * m + 2)) = 0 := by
      rw [← Nat.cast_add, show 2 * m + (2 * m + 2) = 4 * m + 2 by ring, h0]
    exact eq_neg_of_add_eq_zero_right hadd |>.symm
  have hneg_2m1 : -((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) =
      ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) := by
    have h0 : ((4 * m + 2 : ℕ) : ZMod (4 * m + 2)) = 0 := ZMod.natCast_self _
    have hadd : ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) +
        ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)) = 0 := by
      rw [← Nat.cast_add, show (2 * m + 1) + (2 * m + 1) = 4 * m + 2 by ring, h0]
    exact eq_neg_of_add_eq_zero_right hadd |>.symm
  have hneg_2m2 : -((2 * m + 2 : ℕ) : ZMod (4 * m + 2)) =
      ((2 * m : ℕ) : ZMod (4 * m + 2)) := by
    rw [← hneg_2m, neg_neg]
  simp only [doubledCycleComplementCirculantSet, Set.mem_ofPred_eq, ne_eq]
  rw [neg_eq_zero, neg_eq_iff_eq_neg, hneg_2m, neg_eq_iff_eq_neg, hneg_2m1,
    neg_eq_iff_eq_neg, hneg_2m2]
  exact ⟨fun ⟨a, b, c, e⟩ ↦ ⟨a, e, c, b⟩, fun ⟨a, b, c, e⟩ ↦ ⟨a, e, c, b⟩⟩

private lemma dbl_mem_iff (m : ℕ) (d : ZMod (4 * m + 2)) :
    d ∈ doubledCycleComplementCirculantSet m ↔
      (dblCast2 m d = 0 ∧ dblCastN m d ≠ 0 ∧ dblCastN m d ≠ 1 ∧ dblCastN m d ≠ -1) ∨
        (dblCast2 m d ≠ 0 ∧ dblCastN m d ≠ 0) := by
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h01_Z2 : (0 : ZMod 2) ≠ 1 := by decide
  have hprod_eq : ∀ a c : ZMod (4 * m + 2),
      a = c ↔ (dblCast2 m a = dblCast2 m c ∧ dblCastN m a = dblCastN m c) := fun a c ↦ by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hc2, hcN⟩
      exact dblToProd_inj m (by ext <;> simp [dblToProd, hc2, hcN])
  simp only [doubledCycleComplementCirculantSet, Set.mem_ofPred_eq, ne_eq,
    hprod_eq d 0, hprod_eq d ((2 * m : ℕ) : ZMod (4 * m + 2)),
    hprod_eq d ((2 * m + 1 : ℕ) : ZMod (4 * m + 2)),
    hprod_eq d ((2 * m + 2 : ℕ) : ZMod (4 * m + 2)),
    map_zero, dblCast2_2m, dblCastN_2m, dblCast2_2m1, dblCastN_2m1, dblCast2_2m2, dblCastN_2m2]
  rcases hZ2 (dblCast2 m d) with h2 | h2
  · simp only [h2, h01_Z2, true_and, false_and, not_false_eq_true, not_true_eq_false]
    tauto
  · simp only [h2, h01_Z2.symm, false_and, true_and, not_false_eq_true]
    tauto

/-- Explicit graph isomorphism between `doubledCycleComplement m` and the circulant graph
`circulantGraph (doubledCycleComplementCirculantSet m)` on `ZMod (4 * m + 2)` via CRT (`1 ≤ m`). -/
def doubledCycleComplement_iso_circulant {m : ℕ} (_hm : 1 ≤ m) :
    doubledCycleComplement m ≃g circulantGraph (doubledCycleComplementCirculantSet m) where
  toFun := dblFromProd m
  invFun := dblToProd m
  left_inv := dblToProd_fromProd m
  right_inv := dblFromProd_toProd m
  map_rel_iff' := by
    intro p q
    let u := dblFromProd m p
    let v := dblFromProd m q
    have hp : dblToProd m u = p := dblToProd_fromProd m p
    have hq : dblToProd m v = q := dblToProd_fromProd m q
    have hcirc : (circulantGraph (doubledCycleComplementCirculantSet m)).Adj u v ↔
        v - u ∈ doubledCycleComplementCirculantSet m := by
      rw [circulantGraph_adj]
      constructor
      · rintro ⟨-, h | h⟩
        · rw [show v - u = -(u - v) by ring, dbl_mem_neg]; exact h
        · exact h
      · intro hv
        exact ⟨fun huv ↦ hv.1 (by rw [huv, sub_self]), Or.inr hv⟩
    change (circulantGraph (doubledCycleComplementCirculantSet m)).Adj u v ↔
      (doubledCycleComplement m).Adj p q
    rw [hcirc, dbl_mem_iff m (v - u)]
    have h1_eq : p.1 = q.1 ↔ dblCast2 m (v - u) = 0 := by
      have hp1 : p.1.1 = (dblCast2 m u).val := congrArg (fun r ↦ r.1.1) hp.symm
      have hq1 : q.1.1 = (dblCast2 m v).val := congrArg (fun r ↦ r.1.1) hq.symm
      rw [Fin.ext_iff, hp1, hq1, ZMod.val_injective 2 |>.eq_iff, map_sub, eq_comm, sub_eq_zero]
    have h1_ne : p.1 ≠ q.1 ↔ dblCast2 m (v - u) ≠ 0 := not_congr h1_eq
    have h2_eq : p.2 - q.2 = -(dblCastN m (v - u)) := by
      have hp2 : p.2 = dblCastN m u := congrArg Prod.snd hp.symm
      have hq2 : q.2 = dblCastN m v := congrArg Prod.snd hq.symm
      rw [hp2, hq2, map_sub]
      ring
    have hp2_ne : p.2 ≠ q.2 ↔ dblCastN m (v - u) ≠ 0 := by
      rw [← sub_ne_zero, h2_eq, neg_ne_zero]
    have hp2_adj : (cycleComplementGraph (2 * m + 1)).Adj p.2 q.2 ↔
        dblCastN m (v - u) ≠ 0 ∧ dblCastN m (v - u) ≠ 1 ∧ dblCastN m (v - u) ≠ -1 := by
      rw [cycleComplementGraph_adj, ← sub_ne_zero, h2_eq, neg_ne_zero]
      have h1 : (-dblCastN m (v - u) ≠ 1) ↔ dblCastN m (v - u) ≠ -1 :=
        not_congr neg_eq_iff_eq_neg
      have h2 : (-dblCastN m (v - u) ≠ -1) ↔ dblCastN m (v - u) ≠ 1 :=
        not_congr (by rw [neg_eq_iff_eq_neg, neg_neg])
      rw [h1, h2]
      exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩, fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩⟩
    rw [doubledCycleComplement_adj, h1_eq, h1_ne, hp2_adj, hp2_ne]

end DoubledCirculantIso

/-! ### Small cases `m = 2` (`4m + 2 = 10`) and `m = 3` (`4m + 2 = 14`) -/

section DoubledSmall

private def eqDoubledBool (n : ℕ) (u v : Fin 2 × ZMod n) : Bool :=
  (u.1 == v.1) && (u.2 == v.2)

private def adjDoubledBool (n : ℕ) (u v : Fin 2 × ZMod n) : Bool :=
  if u.1 == v.1 then (u.2 != v.2) && (u.2 - v.2 != 1) && (u.2 - v.2 != -1)
  else u.2 != v.2

private def avoidDoubledBool (n : ℕ) (u v : Fin 2 × ZMod n) : Bool :=
  if u.1 == v.1 then (u.2 != v.2) && ((u.2 - v.2 == 1) || (u.2 - v.2 == -1))
  else u.2 == v.2

private lemma doubled_isDoublyEulerian_of_lists {m : ℕ} (hm : 2 ≤ m)
    (vs₁ vs₂ : List (Fin 2 × ZMod (2 * m + 1)))
    (hc₁ : adjChain (adjDoubledBool (2 * m + 1)) (0, 0) vs₁ = true)
    (hc₂ : adjChain (adjDoubledBool (2 * m + 1)) (0, 0) vs₂ = true)
    (hl₁ : vs₁.getLastD (0, 0) = (0, 0)) (hl₂ : vs₂.getLastD (0, 0) = (0, 0))
    (hlen₁ : vs₁.length = (4 * m + 2) * (2 * m - 1))
    (hlen₂ : vs₂.length = (4 * m + 2) * (2 * m - 1))
    (hnd₁ : walkEdgesNodup (eqDoubledBool (2 * m + 1)) (0, 0) vs₁ = true)
    (hnd₂ : walkEdgesNodup (eqDoubledBool (2 * m + 1)) (0, 0) vs₂ = true)
    (hav : listAvoiding (avoidDoubledBool (2 * m + 1)) vs₁ vs₂ = true) :
    (doubledCycleComplement m).IsDoublyEulerian := by
  have heqb : ∀ x : Fin 2 × ZMod (2 * m + 1), eqDoubledBool (2 * m + 1) x x = true := fun x ↦ by
    simp [eqDoubledBool]
  have hadj_of : ∀ u v : Fin 2 × ZMod (2 * m + 1),
      adjDoubledBool (2 * m + 1) u v = true → (doubledCycleComplement m).Adj u v := fun u v h ↦ by
    rw [doubledCycleComplement_adj, cycleComplementGraph_adj]
    by_cases h1 : u.1 = v.1
    · simp only [adjDoubledBool, h1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
        bne_iff_ne, ne_eq] at h
      exact Or.inl ⟨h1, h.1.1, h.1.2, h.2⟩
    · simp only [adjDoubledBool, beq_iff_eq, h1, ↓reduceIte, bne_iff_ne, ne_eq] at h
      exact Or.inr ⟨h1, h⟩
  have hadj₁ := adjChain_to_hadj _ hadj_of (0, 0) vs₁ hc₁
  have hadj₂ := adjChain_to_hadj _ hadj_of (0, 0) vs₂ hc₂
  have hcard := doubledCycleComplement_edgeFinset_card hm
  have heul₁ := isEulerian_walkFromList_of_checks (eqDoubledBool (2 * m + 1)) heqb
    (0, 0) vs₁ hadj₁ hl₁ (hlen₁.trans hcard.symm) hnd₁
  have heul₂ := isEulerian_walkFromList_of_checks (eqDoubledBool (2 * m + 1)) heqb
    (0, 0) vs₂ hadj₂ hl₂ (hlen₂.trans hcard.symm) hnd₂
  have hav_of : ∀ u v : Fin 2 × ZMod (2 * m + 1),
      avoidDoubledBool (2 * m + 1) u v = true →
      u ≠ v ∧ ¬ (doubledCycleComplement m).Adj u v := fun u v h ↦ by
    by_cases h1 : u.1 = v.1
    · simp only [avoidDoubledBool, h1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
      refine ⟨fun heq ↦ h.1 (congrArg Prod.snd heq), fun hadj ↦ ?_⟩
      rw [doubledCycleComplement_adj, cycleComplementGraph_adj] at hadj
      rcases hadj with ⟨_, _, hsub1, hsub2⟩ | ⟨hne, _⟩
      · rcases h.2 with hs | hs
        · exact hsub1 hs
        · exact hsub2 hs
      · exact hne h1
    · simp only [avoidDoubledBool, beq_iff_eq, h1, ↓reduceIte] at h
      refine ⟨fun heq ↦ h1 (congrArg Prod.fst heq), fun hadj ↦ ?_⟩
      rw [doubledCycleComplement_adj] at hadj
      rcases hadj with ⟨h1', _⟩ | ⟨_, h2⟩
      · exact h1 h1'
      · exact h2 h
  have hav_walks := areAvoidingWalks_walkFromList_of_checks (avoidDoubledBool (2 * m + 1))
    hav_of (0, 0) vs₁ vs₂ hadj₁ hadj₂ hl₁ hl₂ hav
  exact doubledCycleComplement_doubly_of_zero hm ⟨_, _, heul₁, heul₂, hav_walks⟩

private def m2C₁ : List (Fin 2 × ZMod 5) :=
  [(1,4),(0,3),(1,2),(0,1),(1,0),(0,4),(1,3),(0,2),(1,1),(0,0),
   (0,3),(1,1),(1,3),(1,0),(0,3),(0,1),(1,4),(0,2),(0,4),(1,2),
   (1,4),(1,1),(0,4),(0,1),(1,3),(0,0),(0,2),(1,0),(1,2),(0,0)]

private def m2C₂ : List (Fin 2 × ZMod 5) :=
  [(1,3),(0,2),(1,1),(0,0),(1,4),(0,3),(1,2),(0,1),(1,0),(0,4),
   (1,3),(1,0),(0,3),(1,1),(0,4),(0,2),(1,0),(1,2),(1,4),(1,1),
   (1,3),(0,1),(0,3),(0,0),(1,2),(0,4),(0,1),(1,4),(0,2),(0,0)]

private lemma doubledCycleComplement_isDoublyEulerian_m2 :
    (doubledCycleComplement 2).IsDoublyEulerian :=
  doubled_isDoublyEulerian_of_lists (m := 2) (by omega) m2C₁ m2C₂
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)

private def m3C₁ : List (Fin 2 × ZMod 7) :=
  [(1,6),(0,5),(1,4),(0,3),(1,2),(0,1),(1,0),(0,6),(1,5),(0,4),(1,3),(0,2),(1,1),(0,0),
   (0,5),(0,3),(0,1),(0,6),(0,4),(0,2),(0,0),
   (1,4),(1,2),(1,0),(1,5),(1,3),(1,1),(1,6),(1,4),
   (0,1),(1,5),(0,2),(1,6),(0,3),(1,0),(0,4),(1,1),(0,5),(1,2),(0,6),(1,3),(0,0),
   (1,2),(1,5),(1,1),(1,4),(1,0),(0,5),(0,1),(1,6),(1,2),(0,4),(0,0),(1,5),
   (0,3),(0,6),(0,2),(0,5),(1,3),(1,6),(0,4),(0,1),(1,3),(1,0),
   (0,2),(1,4),(0,6),(1,1),(0,3),(0,0)]

private def m3C₂ : List (Fin 2 × ZMod 7) :=
  [(1,5),(0,4),(1,3),(0,2),(1,1),(0,0),(1,6),(0,5),(1,4),(0,3),(1,2),(0,1),(1,0),(0,6),
   (1,5),(1,3),(1,1),(1,6),(1,4),(1,2),(1,0),
   (1,5),(0,2),(0,0),(0,5),(0,3),(0,1),(0,6),(0,4),(0,2),
   (1,6),(0,3),(1,0),(0,4),(1,1),(0,5),(1,2),(0,6),(1,3),(0,0),(1,4),(0,1),
   (1,3),(1,6),(1,2),(1,5),(1,1),(0,6),(0,2),(1,0),(1,3),(0,5),(1,0),(1,4),
   (0,2),(0,5),(0,1),(1,5),(0,3),(0,6),(1,4),(1,1),(0,3),(0,0),
   (1,2),(0,4),(1,6),(0,1),(0,4),(0,0)]

private lemma doubledCycleComplement_isDoublyEulerian_m3 :
    (doubledCycleComplement 3).IsDoublyEulerian :=
  doubled_isDoublyEulerian_of_lists (m := 3) (by omega) m3C₁ m3C₂
    (by decide) (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide)

end DoubledSmall

/-! ### General `m ≥ 4` doubling construction (`thm:max2mod4`, Proof 2) -/

section DoubledGeneral

private def walkTake {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), G.Walk u (w.getVert k)
  | _, _, .nil, _ => .nil
  | _, _, .cons h w, 0 => .copy .nil rfl (Walk.getVert_zero (.cons h w)).symm
  | _, _, .cons h w, k + 1 =>
    .copy (.cons h (walkTake w k)) rfl (Walk.getVert_cons_succ w h).symm

private def walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), G.Walk (w.getVert k) v
  | _, _, .nil, _ => .nil
  | _, _, .cons h w, 0 => .copy (.cons h w) (Walk.getVert_zero (.cons h w)).symm rfl
  | _, _, .cons h w, k + 1 =>
    .copy (walkDrop w k) (Walk.getVert_cons_succ w h).symm rfl

private lemma walkTake_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), (walkTake w k).length = min k w.length
  | _, _, .nil, k => by simp [walkTake]
  | _, _, .cons _ _, 0 => by dsimp only [walkTake]; rw [Walk.length_copy]; simp
  | _, _, .cons _ w, k + 1 => by
    dsimp only [walkTake]
    rw [Walk.length_copy, Walk.length_cons, Walk.length_cons, walkTake_length w k]
    omega

private lemma walkDrop_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ), (walkDrop w k).length = w.length - k
  | _, _, .nil, k => by simp [walkDrop]
  | _, _, .cons _ _, 0 => by dsimp only [walkDrop]; rw [Walk.length_copy]; simp
  | _, _, .cons _ w, k + 1 => by
    dsimp only [walkDrop]
    rw [Walk.length_copy, Walk.length_cons, walkDrop_length w k]
    omega

private lemma walkTake_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k i : ℕ), i ≤ k → (walkTake w k).getVert i = w.getVert i
  | _, _, .nil, _, _, _ => by simp [walkTake]
  | _, _, .cons _ _, 0, i, hi => by
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    subst this
    dsimp only [walkTake]
    rw [Walk.getVert_copy]; rfl
  | _, _, .cons _ _, k + 1, 0, _ => by
    dsimp only [walkTake]
    rw [Walk.getVert_copy, Walk.getVert_zero, Walk.getVert_zero]
  | _, _, .cons _ w, k + 1, i + 1, hi => by
    dsimp only [walkTake]
    rw [Walk.getVert_copy, Walk.getVert_cons_succ, Walk.getVert_cons_succ]
    exact walkTake_getVert w k i (Nat.le_of_succ_le_succ hi)

private lemma walkDrop_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k i : ℕ), (walkDrop w k).getVert i = w.getVert (k + i)
  | _, _, .nil, k, i => by simp [walkDrop]
  | _, _, .cons _ w, 0, i => by dsimp only [walkDrop]; rw [Walk.getVert_copy, Nat.zero_add]
  | _, _, .cons _ w, k + 1, i => by
    dsimp only [walkDrop]
    rw [Walk.getVert_copy, show k + 1 + i = (k + i) + 1 by omega, Walk.getVert_cons_succ]
    exact walkDrop_getVert w k i

private lemma walkTake_edges_append_walkDrop {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ),
      (walkTake w k).edges ++ (walkDrop w k).edges = w.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _, 0 => by
    dsimp only [walkTake, walkDrop]
    rw [Walk.edges_copy, Walk.edges_copy]; rfl
  | _, _, .cons h w, k + 1 => by
    dsimp only [walkTake, walkDrop]
    rw [Walk.edges_copy, Walk.edges_copy, Walk.edges_cons, Walk.edges_cons, List.cons_append,
      walkTake_edges_append_walkDrop w k]

private def toDG0 (m : ℕ) : cycleComplementGraph (2 * m + 1) →g doubledCycleComplement m where
  toFun x := (0, x)
  map_rel' h := (doubledCycleComplement_adj).mpr (Or.inl ⟨rfl, h⟩)

private def shiftDG (m : ℕ) (s : ZMod (2 * m + 1)) :
    doubledCycleComplement m ≃g doubledCycleComplement m where
  toFun p := (p.1, p.2 + s)
  invFun p := (p.1, p.2 - s)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_rel_iff' := by
    intro u v
    simp [doubledCycleComplement_adj, cycleComplementGraph_adj, add_sub_add_right_eq_sub]

private def hatWalk {m : ℕ} :
    ∀ {u v : ZMod (2 * m + 1)}, (cycleComplementGraph (2 * m + 1)).Walk u v →
      (doubledCycleComplement m).Walk (0, u) (0, v)
  | _, _, .nil => .nil
  | u, _, .cons (v := v) huv rest =>
    have hne : u ≠ v := huv.1
    have h01_fin : (0 : Fin 2) ≠ 1 := by decide
    have h10_fin : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (doubledCycleComplement m).Adj (0, u) (1, v) :=
      (doubledCycleComplement_adj).mpr (Or.inr ⟨h01_fin, hne⟩)
    have h12 : (doubledCycleComplement m).Adj (1, v) (1, u) :=
      (doubledCycleComplement_adj).mpr (Or.inl ⟨rfl, huv.symm⟩)
    have h23 : (doubledCycleComplement m).Adj (1, u) (0, v) :=
      (doubledCycleComplement_adj).mpr (Or.inr ⟨h10_fin, hne⟩)
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (hatWalk rest)))

private lemma hatWalk_length {m : ℕ} :
    ∀ {u v : ZMod (2 * m + 1)} (w : (cycleComplementGraph (2 * m + 1)).Walk u v),
      (hatWalk w).length = 3 * w.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by
    simp only [hatWalk, Walk.length_cons, hatWalk_length rest]
    omega

private lemma hatWalk_mem_one {m : ℕ} :
    ∀ {u v : ZMod (2 * m + 1)} (w : (cycleComplementGraph (2 * m + 1)).Walk u v)
      {p q : ZMod (2 * m + 1)}, s(p, q) ∈ w.edges →
      s((1, p), (1, q)) ∈ (hatWalk w).edges
  | _, _, .nil, _, _, hp => by simp at hp
  | a, _, .cons (v := b) _ rest, p, q, hp => by
    simp only [Walk.edges_cons, List.mem_cons] at hp
    simp only [hatWalk, Walk.edges_cons, List.mem_cons]
    rcases hp with hp | hp
    · rw [Sym2.eq_iff] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; left; exact Sym2.eq_swap
      · right; left; rfl
    · right; right; right; exact hatWalk_mem_one rest hp

private lemma hatWalk_mem_cross {m : ℕ} :
    ∀ {u v : ZMod (2 * m + 1)} (w : (cycleComplementGraph (2 * m + 1)).Walk u v)
      {p q : ZMod (2 * m + 1)}, s(p, q) ∈ w.edges →
      s((0, p), (1, q)) ∈ (hatWalk w).edges ∧ s((0, q), (1, p)) ∈ (hatWalk w).edges
  | _, _, .nil, _, _, hp => by simp at hp
  | a, _, .cons (v := b) _ rest, p, q, hp => by
    simp only [Walk.edges_cons, List.mem_cons] at hp
    simp only [hatWalk, Walk.edges_cons, List.mem_cons]
    rcases hp with hp | hp
    · rw [Sym2.eq_iff] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inr (Or.inl Sym2.eq_swap))⟩
      · exact ⟨Or.inr (Or.inr (Or.inl Sym2.eq_swap)), Or.inl rfl⟩
    · have ih := hatWalk_mem_cross rest hp
      exact ⟨Or.inr (Or.inr (Or.inr ih.1)), Or.inr (Or.inr (Or.inr ih.2))⟩

private def ringVert (m t : ℕ) : Fin 2 × ZMod (2 * m + 1) :=
  (⟨t % 2, Nat.mod_lt _ (by decide)⟩, (t : ZMod (2 * m + 1)))

private def ringWalkList (m : ℕ) : List (Fin 2 × ZMod (2 * m + 1)) :=
  (List.range (4 * m + 2)).map (fun t ↦ ringVert m (t + 1))

private lemma list_getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l generalizing d with
  | nil => rfl
  | cons _ l ih =>
    cases l with
    | nil => rfl
    | cons _ _ => exact ih x

private lemma ringWalk_adj {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (hi : i < (ringWalkList m).length) :
    (doubledCycleComplement m).Adj (((0, 0) :: ringWalkList m)[i]'(by simp; omega))
      ((ringWalkList m)[i]'hi) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hlen : (ringWalkList m).length = 4 * m + 2 := by simp [ringWalkList]
  have hi' : i < 4 * m + 2 := by simpa [hlen] using hi
  have hfst : (((0, 0) :: ringWalkList m)[i]'(by simp; omega)) = ringVert m i := by
    cases i with
    | zero => rfl
    | succ j => simp [ringWalkList, List.getElem_range]
  have hsnd : (ringWalkList m)[i]'hi = ringVert m (i + 1) := by
    simp [ringWalkList, List.getElem_range]
  rw [hfst, hsnd, doubledCycleComplement_adj]
  right
  refine ⟨?_, ?_⟩
  · simp only [ringVert, ne_eq, Fin.ext_iff]
    omega
  · simp only [ringVert, ne_eq, Nat.cast_succ]
    intro heq
    have h10 : (1 : ZMod (2 * m + 1)) = 0 := by linear_combination -heq
    have hne : ((1 : ℕ) : ZMod (2 * m + 1)) ≠ ((0 : ℕ) : ZMod (2 * m + 1)) :=
      zmod_nat_ne_of_lt_2mod4 (n := 2 * m + 1) (a := 1) (b := 0)
        (by omega) (by omega) (by omega)
    exact hne (by simpa using h10)

private lemma ringWalk_last (m : ℕ) :
    (ringWalkList m).getLastD (0, 0) = (0, 0) := by
  rw [ringWalkList, show 4 * m + 2 = (4 * m + 1) + 1 by omega, List.range_succ,
    List.map_append, List.map_singleton, list_getLastD_append_singleton]
  ext
  · change (4 * m + 1 + 1) % 2 = 0; omega
  · dsimp only [ringVert]
    rw [show 4 * m + 1 + 1 = 2 * (2 * m + 1) by ring, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private def ringWalk {m : ℕ} (hm : 1 ≤ m) :
    (doubledCycleComplement m).Walk (0, 0) (0, 0) :=
  (walkFromList (ringWalkList m) (0, 0) (ringWalk_adj hm)).copy rfl (ringWalk_last m)

private lemma ringWalk_length {m : ℕ} (hm : 1 ≤ m) :
    (ringWalk hm).length = 4 * m + 2 := by
  rw [ringWalk, Walk.length_copy, walkFromList_length]
  simp [ringWalkList]

private lemma ringWalk_mem_step {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (ht : t < 4 * m + 2) :
    s(ringVert m t, ringVert m (t + 1)) ∈ (ringWalk hm).edges := by
  simp only [ringWalk, Walk.edges_copy, walkFromList_edges, List.mem_map]
  have hlen : (ringWalkList m).length = 4 * m + 2 := by simp [ringWalkList]
  have hzip_len : (((0, 0) :: ringWalkList m).zip (ringWalkList m)).length = 4 * m + 2 := by
    simp [hlen]
  refine ⟨(((0, 0) :: ringWalkList m).zip (ringWalkList m))[t]'(by rw [hzip_len]; exact ht),
    List.getElem_mem _, ?_⟩
  rw [List.getElem_zip]
  have h1 : (((0, 0) :: ringWalkList m)[t]'(by simp [hlen]; omega)) = ringVert m t := by
    cases t with
    | zero => rfl
    | succ j => simp [ringWalkList, List.getElem_range]
  have h2 : (ringWalkList m)[t]'(by rw [hlen]; exact ht) = ringVert m (t + 1) := by
    simp [ringWalkList, List.getElem_range]
  rw [h1, h2]

private lemma ringWalk_mem_one_steps {m : ℕ} (hm : 1 ≤ m) (u : ZMod (2 * m + 1)) :
    s((0, u), (1, u + 1)) ∈ (ringWalk hm).edges ∧
      s((1, u), (0, u + 1)) ∈ (ringWalk hm).edges := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hu_lt : u.val < 2 * m + 1 := ZMod.val_lt u
  have hcast_u : ((u.val : ℕ) : ZMod (2 * m + 1)) = u := ZMod.natCast_zmod_val u
  have hcast_un : (((u.val + (2 * m + 1) : ℕ)) : ZMod (2 * m + 1)) = u := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, hcast_u]
  rcases Nat.mod_two_eq_zero_or_one u.val with hev | hodd
  · refine ⟨?_, ?_⟩
    · have hmem := ringWalk_mem_step hm u.val (by omega)
      have h0 : ringVert m u.val = (0, u) := by
        ext
        · change u.val % 2 = 0; exact hev
        · exact hcast_u
      have h1 : ringVert m (u.val + 1) = (1, u + 1) := by
        ext
        · change (u.val + 1) % 2 = 1; omega
        · dsimp only [ringVert]; rw [Nat.cast_add, Nat.cast_one, hcast_u]
      rwa [h0, h1] at hmem
    · have hmem := ringWalk_mem_step hm (u.val + (2 * m + 1)) (by omega)
      have h0 : ringVert m (u.val + (2 * m + 1)) = (1, u) := by
        ext
        · change (u.val + (2 * m + 1)) % 2 = 1; omega
        · exact hcast_un
      have h1 : ringVert m (u.val + (2 * m + 1) + 1) = (0, u + 1) := by
        ext
        · change (u.val + (2 * m + 1) + 1) % 2 = 0; omega
        · dsimp only [ringVert]; rw [Nat.cast_add, Nat.cast_one, hcast_un]
      rwa [h0, h1] at hmem
  · refine ⟨?_, ?_⟩
    · have hmem := ringWalk_mem_step hm (u.val + (2 * m + 1)) (by omega)
      have h0 : ringVert m (u.val + (2 * m + 1)) = (0, u) := by
        ext
        · change (u.val + (2 * m + 1)) % 2 = 0; omega
        · exact hcast_un
      have h1 : ringVert m (u.val + (2 * m + 1) + 1) = (1, u + 1) := by
        ext
        · change (u.val + (2 * m + 1) + 1) % 2 = 1; omega
        · dsimp only [ringVert]; rw [Nat.cast_add, Nat.cast_one, hcast_un]
      rwa [h0, h1] at hmem
    · have hmem := ringWalk_mem_step hm u.val (by omega)
      have h0 : ringVert m u.val = (1, u) := by
        ext
        · change u.val % 2 = 1; exact hodd
        · exact hcast_u
      have h1 : ringVert m (u.val + 1) = (0, u + 1) := by
        ext
        · change (u.val + 1) % 2 = 0; omega
        · dsimp only [ringVert]; rw [Nat.cast_add, Nat.cast_one, hcast_u]
      rwa [h0, h1] at hmem

private lemma toDG0_apply (m : ℕ) (x : ZMod (2 * m + 1)) :
    toDG0 m x = (0, x) := rfl

private lemma shiftDG_zero (m : ℕ) (s : ZMod (2 * m + 1)) :
    shiftDG m s (0, 0) = (0, s) := by ext <;> simp [shiftDG]

private lemma walk_map_toDG0_getVert {m : ℕ}
    {u v : ZMod (2 * m + 1)} (w : (cycleComplementGraph (2 * m + 1)).Walk u v) (i : ℕ) :
    (w.map (toDG0 m)).getVert i = (0, w.getVert i) := by
  rw [Walk.getVert_map]; rfl

private lemma walk_map_shiftDG_getVert {m : ℕ} (s : ZMod (2 * m + 1))
    {u v : Fin 2 × ZMod (2 * m + 1)} (w : (doubledCycleComplement m).Walk u v) (i : ℕ) :
    (w.map (shiftDG m s).toHom).getVert i = shiftDG m s (w.getVert i) := by
  rw [Walk.getVert_map]; rfl

private lemma shiftDG_zero_id (m : ℕ) (p : Fin 2 × ZMod (2 * m + 1)) :
    shiftDG m 0 p = p := by
  ext <;> simp [shiftDG]

private def assembledDoubledWalk {m : ℕ} (hm : 2 ≤ m)
    (E C_base : (cycleComplementGraph (2 * m + 1)).Walk 0 0)
    (k : ℕ) (s : ZMod (2 * m + 1)) (hEk : E.getVert k = s) :
    (doubledCycleComplement m).Walk (0, 0) (0, 0) :=
  let h0s : toDG0 m (E.getVert k) = (0, s) := by simp [toDG0, hEk]
  let seg1 : (doubledCycleComplement m).Walk (0, 0) (0, s) :=
    ((walkTake E k).map (toDG0 m)).copy (toDG0_apply m 0) h0s
  let seg2 : (doubledCycleComplement m).Walk (0, s) (0, s) :=
    ((hatWalk C_base).map (shiftDG m s).toHom).copy (shiftDG_zero m s) (shiftDG_zero m s)
  let seg3 : (doubledCycleComplement m).Walk (0, s) (0, s) :=
    ((ringWalk (by omega : 1 ≤ m)).map (shiftDG m s).toHom).copy
      (shiftDG_zero m s) (shiftDG_zero m s)
  let seg4 : (doubledCycleComplement m).Walk (0, s) (0, 0) :=
    ((walkDrop E k).map (toDG0 m)).copy h0s (toDG0_apply m 0)
  seg1.append (seg2.append (seg3.append seg4))

private lemma assembledDoubledWalk_length {m : ℕ} (hm : 2 ≤ m)
    (E C_base : (cycleComplementGraph (2 * m + 1)).Walk 0 0)
    (k : ℕ) (s : ZMod (2 * m + 1)) (hEk : E.getVert k = s) :
    (assembledDoubledWalk hm E C_base k s hEk).length =
      min k E.length + 3 * C_base.length + (4 * m + 2) + (E.length - k) := by
  dsimp only [assembledDoubledWalk]
  rw [Walk.length_append, Walk.length_append, Walk.length_append,
    Walk.length_copy, Walk.length_copy, Walk.length_copy, Walk.length_copy,
    Walk.length_map, Walk.length_map, Walk.length_map, Walk.length_map,
    walkTake_length, hatWalk_length, ringWalk_length, walkDrop_length]
  omega

private lemma assembledDoubledWalk_edges {m : ℕ} (hm : 2 ≤ m)
    (E C_base : (cycleComplementGraph (2 * m + 1)).Walk 0 0)
    (k : ℕ) (s : ZMod (2 * m + 1)) (hEk : E.getVert k = s) :
    (assembledDoubledWalk hm E C_base k s hEk).edges =
      ((walkTake E k).map (toDG0 m)).edges ++
        (((hatWalk C_base).map (shiftDG m s).toHom).edges ++
          (((ringWalk (by omega : 1 ≤ m)).map (shiftDG m s).toHom).edges ++
            ((walkDrop E k).map (toDG0 m)).edges)) := by
  dsimp only [assembledDoubledWalk]
  rw [Walk.edges_append, Walk.edges_append, Walk.edges_append,
    Walk.edges_copy, Walk.edges_copy, Walk.edges_copy, Walk.edges_copy]

private lemma cycleComplementGraph_edgeFinset_card_odd {m : ℕ} (hm : 2 ≤ m) :
    (cycleComplementGraph (2 * m + 1)).edgeFinset.card = (2 * m + 1) * (m - 1) := by
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  have hgen : ∀ (n : ℕ) [NeZero n], n = 2 * (m - 1) + 3 →
      (cycleComplementGraph n).edgeFinset.card = n * (m - 1) := by
    intro n _ hn
    subst hn
    convert cycleComplementGraph_edgeFinset_card (f := m - 1) (by omega)
  exact hgen (2 * m + 1) (by omega)

private lemma assembledDoubledWalk_isEulerian {m : ℕ} (hm : 2 ≤ m)
    {E C_base : (cycleComplementGraph (2 * m + 1)).Walk 0 0}
    (hE : E.IsEulerian) (hC : C_base.IsEulerian)
    {k : ℕ} (hk_le : k ≤ E.length) (s : ZMod (2 * m + 1)) (hEk : E.getVert k = s) :
    (assembledDoubledWalk hm E C_base k s hEk).IsEulerian := by
  let DG := doubledCycleComplement m
  let G := cycleComplementGraph (2 * m + 1)
  let W := assembledDoubledWalk hm E C_base k s hEk
  have hE_len : E.length = (2 * m + 1) * (m - 1) :=
    hE.length_eq_card_edgeFinset.trans (cycleComplementGraph_edgeFinset_card_odd hm)
  have hC_len : C_base.length = (2 * m + 1) * (m - 1) :=
    hC.length_eq_card_edgeFinset.trans (cycleComplementGraph_edgeFinset_card_odd hm)
  have hW_len : W.edges.length = DG.edgeFinset.card := by
    rw [Walk.length_edges, assembledDoubledWalk_length, min_eq_left hk_le,
      hE_len, hC_len, doubledCycleComplement_edgeFinset_card hm]
    have h1m : 1 ≤ m := by omega
    have h21 : 1 ≤ 2 * m := by omega
    have hk_bound : k ≤ (2 * m + 1) * (m - 1) := hE_len ▸ hk_le
    zify [h1m, h21, hk_bound]
    ring
  have hsub_G : DG.edgeFinset ⊆ W.edges.toFinset := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    rcases u with ⟨a, x⟩
    rcases v with ⟨b, y⟩
    rw [mem_edgeSet, doubledCycleComplement_adj] at he
    have hsplit : ∀ e₀, e₀ ∈ W.edges ↔
        e₀ ∈ ((walkTake E k).map (toDG0 m)).edges ∨
        e₀ ∈ ((hatWalk C_base).map (shiftDG m s).toHom).edges ∨
        e₀ ∈ ((ringWalk (by omega : 1 ≤ m)).map (shiftDG m s).toHom).edges ∨
        e₀ ∈ ((walkDrop E k).map (toDG0 m)).edges := fun e₀ ↦ by
      dsimp only [W]
      rw [assembledDoubledWalk_edges]
      simp only [List.mem_append]
    rw [List.mem_toFinset, hsplit]
    rcases he with ⟨hab, hGxy⟩ | ⟨hab, hxy⟩
    · fin_cases a
      · have hb0 : b = 0 := hab.symm
        subst hb0
        have heE : s(x, y) ∈ E.edges := hE.mem_edges_iff.mpr (G.mem_edgeSet.mpr hGxy)
        rw [← walkTake_edges_append_walkDrop E k, List.mem_append] at heE
        rcases heE with h1 | h2
        · left
          rw [Walk.edges_map, List.mem_map]
          exact ⟨s(x, y), h1, rfl⟩
        · right; right; right
          rw [Walk.edges_map, List.mem_map]
          exact ⟨s(x, y), h2, rfl⟩
      · have hb1 : b = 1 := hab.symm
        subst hb1
        have hGshift : G.Adj (x - s) (y - s) := by
          simpa [G, cycleComplementGraph_adj, sub_sub_sub_cancel_right] using hGxy
        have heC : s(x - s, y - s) ∈ C_base.edges :=
          hC.mem_edges_iff.mpr (G.mem_edgeSet.mpr hGshift)
        have hmem := hatWalk_mem_one C_base heC
        right; left
        rw [Walk.edges_map, List.mem_map]
        refine ⟨s((1, x - s), (1, y - s)), hmem, ?_⟩
        simp [shiftDG]
    · have hcross_mem : ∀ p q : ZMod (2 * m + 1), p ≠ q →
          s((0, p), (1, q)) ∈ ((hatWalk C_base).map (shiftDG m s).toHom).edges ∨
            s((0, p), (1, q)) ∈
              ((ringWalk (by omega : 1 ≤ m)).map (shiftDG m s).toHom).edges := by
        intro p q hpq
        by_cases hGpq : G.Adj p q
        · have hGs : G.Adj (p - s) (q - s) := by
            simpa [G, cycleComplementGraph_adj, sub_sub_sub_cancel_right] using hGpq
          have heC : s(p - s, q - s) ∈ C_base.edges :=
            hC.mem_edges_iff.mpr (G.mem_edgeSet.mpr hGs)
          left
          rw [Walk.edges_map, List.mem_map]
          refine ⟨s((0, p - s), (1, q - s)), (hatWalk_mem_cross C_base heC).1, ?_⟩
          simp [shiftDG]
        · right
          rw [cycleComplementGraph_adj] at hGpq
          have hdiff : p - q = 1 ∨ p - q = -1 := by tauto
          rw [Walk.edges_map, List.mem_map]
          rcases hdiff with hd | hd
          · have hq_eq : p - s = (q - s) + 1 := by linear_combination hd
            refine ⟨s((0, (q - s) + 1), (1, q - s)), ?_, ?_⟩
            · rw [Sym2.eq_swap]
              exact (ringWalk_mem_one_steps (by omega) (q - s)).2
            · simp [shiftDG, ← hq_eq]
          · have hq_eq : q - s = (p - s) + 1 := by linear_combination -hd
            refine ⟨s((0, p - s), (1, (p - s) + 1)), ?_, ?_⟩
            · exact (ringWalk_mem_one_steps (by omega) (p - s)).1
            · simp [shiftDG, ← hq_eq]
      fin_cases a
      · have hb1 : b = 1 := by fin_cases b <;> simp_all
        subst hb1
        rcases hcross_mem x y hxy with hc | hr
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl hr))
      · have hb0 : b = 0 := by fin_cases b <;> simp_all
        subst hb0
        rw [Sym2.eq_swap]
        rcases hcross_mem y x hxy.symm with hc | hr
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr (Or.inl hr))
  have hnd : W.edges.Nodup := by
    have hcard_le : W.edges.length ≤ W.edges.dedup.length := by
      rw [hW_len]
      refine (Finset.card_le_card hsub_G).trans ?_
      rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    have hdedup := (List.dedup_sublist W.edges).eq_of_length (le_antisymm
      ((List.dedup_sublist W.edges).length_le) hcard_le)
    rw [← hdedup]
    exact List.nodup_dedup _
  exact (⟨hnd⟩ : W.IsTrail).isEulerian_of_forall_mem fun e he ↦
    List.mem_toFinset.mp (hsub_G (mem_edgeFinset.mpr he))

/-- Given an avoiding pair `(C₁, C₂)` of Eulerian circuits at `0` in `cycleComplementGraph (2m+1)`
and an interior return `C₁.getVert k = 0` (`1 ≤ k < C₁.length`), the doubling construction yields
an explicit avoiding pair of Eulerian circuits `(D₁, D₂)` at `(0, 0)` in
`doubledCycleComplement m` (`2 ≤ m`). -/
theorem doubledPairOfSplit {m : ℕ} (hm : 2 ≤ m)
    {C₁ C₂ : (cycleComplementGraph (2 * m + 1)).Walk 0 0}
    (hp : (cycleComplementGraph (2 * m + 1)).IsAvoidingPair C₁ C₂)
    {k : ℕ} (hk1 : 1 ≤ k) (hklt : k < C₁.length) (hret : C₁.getVert k = 0) :
    ∃ D₁ D₂ : (doubledCycleComplement m).Walk (0, 0) (0, 0),
      (doubledCycleComplement m).IsAvoidingPair D₁ D₂ := by
  let DG := doubledCycleComplement m
  let z := C₂.getVert k
  have hk_av := hp.2.2.2 k hk1 hklt
  rw [hret] at hk_av
  have hz_avoid : ∀ p : Fin 2 × ZMod (2 * m + 1),
      p ≠ shiftDG m z p ∧ ¬ DG.Adj p (shiftDG m z p) := fun ⟨a, x⟩ ↦ by
    refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
    · have hx : x = x + z := congrArg Prod.snd heq
      exact hk_av.1 (by linear_combination hx)
    · change DG.Adj (a, x) (a, x + z) at hadj
      rw [doubledCycleComplement_adj] at hadj
      rcases hadj with ⟨_, hG⟩ | ⟨hne, _⟩
      · apply hk_av.2
        rw [cycleComplementGraph_adj] at hG ⊢
        refine ⟨hk_av.1, fun h ↦ hG.2.1 ?_, fun h ↦ hG.2.2 ?_⟩
        · linear_combination h
        · linear_combination h
      · exact hne rfl
  let D₁ := assembledDoubledWalk hm C₁ C₁ k 0 hret
  let D₂ := assembledDoubledWalk hm C₂ C₁ k z rfl
  have hD1_eul := assembledDoubledWalk_isEulerian hm hp.1 hp.1 (le_of_lt hklt) 0 hret
  have hklt2 : k < C₂.length := hp.2.2.1 ▸ hklt
  have hD2_eul := assembledDoubledWalk_isEulerian hm hp.2.1 hp.1 (le_of_lt hklt2) z rfl
  have hlen12 : D₁.length = D₂.length := by
    dsimp only [D₁, D₂]
    rw [assembledDoubledWalk_length, assembledDoubledWalk_length, hp.2.2.1]
  have hav : DG.AreAvoidingWalks D₁ D₂ := by
    refine ⟨hlen12, fun i hi1 hilt ↦ ?_⟩
    let L := C₁.length
    have h0_1 : toDG0 m (C₁.getVert k) = (0, 0) := by simp [toDG0, hret]
    have h0_2 : toDG0 m (C₂.getVert k) = (0, z) := by simp [toDG0, z]
    let seg1_1 := ((walkTake C₁ k).map (toDG0 m)).copy (toDG0_apply m 0) h0_1
    let seg2_1 := ((hatWalk C₁).map (shiftDG m 0).toHom).copy
      (shiftDG_zero m 0) (shiftDG_zero m 0)
    let seg3_1 := ((ringWalk (by omega : 1 ≤ m)).map (shiftDG m 0).toHom).copy
      (shiftDG_zero m 0) (shiftDG_zero m 0)
    let seg4_1 := ((walkDrop C₁ k).map (toDG0 m)).copy h0_1 (toDG0_apply m 0)
    let seg1_2 := ((walkTake C₂ k).map (toDG0 m)).copy (toDG0_apply m 0) h0_2
    let seg2_2 := ((hatWalk C₁).map (shiftDG m z).toHom).copy
      (shiftDG_zero m z) (shiftDG_zero m z)
    let seg3_2 := ((ringWalk (by omega : 1 ≤ m)).map (shiftDG m z).toHom).copy
      (shiftDG_zero m z) (shiftDG_zero m z)
    let seg4_2 := ((walkDrop C₂ k).map (toDG0 m)).copy h0_2 (toDG0_apply m 0)
    have hlen_s1_1 : seg1_1.length = k := by
      simp [seg1_1, Walk.length_copy, walkTake_length, le_of_lt hklt]
    have hlen_s1_2 : seg1_2.length = k := by
      simp [seg1_2, Walk.length_copy, walkTake_length, le_of_lt hklt2]
    have hlen_s2_1 : seg2_1.length = 3 * L := by
      simp [seg2_1, Walk.length_copy, hatWalk_length, L]
    have hlen_s2_2 : seg2_2.length = 3 * L := by
      simp [seg2_2, Walk.length_copy, hatWalk_length, L]
    have hlen_s3_1 : seg3_1.length = 4 * m + 2 := by
      simp [seg3_1, Walk.length_copy, ringWalk_length]
    have hlen_s3_2 : seg3_2.length = 4 * m + 2 := by
      simp [seg3_2, Walk.length_copy, ringWalk_length]
    have hlen_s4_1 : seg4_1.length = L - k := by
      simp [seg4_1, Walk.length_copy, walkDrop_length, L]
    have hilt' : i < k + (3 * L + (4 * m + 2 + (L - k))) := by
      dsimp only [D₁] at hilt
      rw [assembledDoubledWalk_length, min_eq_left (le_of_lt hklt)] at hilt
      change i < k + 3 * L + (4 * m + 2) + (L - k) at hilt
      omega
    by_cases hik : i < k
    · have h1v : D₁.getVert i = (0, C₁.getVert i) := by
        change (seg1_1.append (seg2_1.append (seg3_1.append seg4_1))).getVert i = _
        rw [Walk.getVert_append]
        simp only [hlen_s1_1, hik, ↓reduceIte]
        dsimp only [seg1_1]
        rw [Walk.getVert_copy, walk_map_toDG0_getVert, walkTake_getVert C₁ k i (le_of_lt hik)]
      have h2v : D₂.getVert i = (0, C₂.getVert i) := by
        change (seg1_2.append (seg2_2.append (seg3_2.append seg4_2))).getVert i = _
        rw [Walk.getVert_append]
        simp only [hlen_s1_2, hik, ↓reduceIte]
        dsimp only [seg1_2]
        rw [Walk.getVert_copy, walk_map_toDG0_getVert, walkTake_getVert C₂ k i (le_of_lt hik)]
      rw [h1v, h2v]
      have hc := hp.2.2.2 i hi1 (by omega)
      refine ⟨fun heq ↦ hc.1 (congrArg Prod.snd heq), fun hadj ↦ hc.2 ?_⟩
      simpa [DG, doubledCycleComplement_adj] using hadj
    · have hk_le_i : k ≤ i := Nat.le_of_not_lt hik
      let j := i - k
      have h1a : D₁.getVert i = (seg2_1.append (seg3_1.append seg4_1)).getVert j := by
        change (seg1_1.append (seg2_1.append (seg3_1.append seg4_1))).getVert i = _
        rw [Walk.getVert_append]
        simp only [hlen_s1_1, hik, ↓reduceIte]
        rfl
      have h2a : D₂.getVert i = (seg2_2.append (seg3_2.append seg4_2)).getVert j := by
        change (seg1_2.append (seg2_2.append (seg3_2.append seg4_2))).getVert i = _
        rw [Walk.getVert_append]
        simp only [hlen_s1_2, hik, ↓reduceIte]
        rfl
      by_cases hj3 : j < 3 * L
      · have h1b : D₁.getVert i = (hatWalk C₁).getVert j := by
          rw [h1a, Walk.getVert_append]
          simp only [hlen_s2_1, hj3, ↓reduceIte]
          dsimp only [seg2_1]
          rw [Walk.getVert_copy, walk_map_shiftDG_getVert, shiftDG_zero_id]
        have h2b : D₂.getVert i = shiftDG m z ((hatWalk C₁).getVert j) := by
          rw [h2a, Walk.getVert_append]
          simp only [hlen_s2_2, hj3, ↓reduceIte]
          dsimp only [seg2_2]
          rw [Walk.getVert_copy, walk_map_shiftDG_getVert]
        rw [h1b, h2b]
        exact hz_avoid _
      · let t := j - 3 * L
        have h1b : D₁.getVert i = (seg3_1.append seg4_1).getVert t := by
          rw [h1a, Walk.getVert_append]
          simp only [hlen_s2_1, hj3, ↓reduceIte]
          rfl
        have h2b : D₂.getVert i = (seg3_2.append seg4_2).getVert t := by
          rw [h2a, Walk.getVert_append]
          simp only [hlen_s2_2, hj3, ↓reduceIte]
          rfl
        by_cases ht_ring : t < 4 * m + 2
        · have h1c : D₁.getVert i = (ringWalk (by omega : 1 ≤ m)).getVert t := by
            rw [h1b, Walk.getVert_append]
            simp only [hlen_s3_1, ht_ring, ↓reduceIte]
            dsimp only [seg3_1]
            rw [Walk.getVert_copy, walk_map_shiftDG_getVert, shiftDG_zero_id]
          have h2c : D₂.getVert i = shiftDG m z ((ringWalk (by omega : 1 ≤ m)).getVert t) := by
            rw [h2b, Walk.getVert_append]
            simp only [hlen_s3_2, ht_ring, ↓reduceIte]
            dsimp only [seg3_2]
            rw [Walk.getVert_copy, walk_map_shiftDG_getVert]
          rw [h1c, h2c]
          exact hz_avoid _
        · let r := t - (4 * m + 2)
          have hkr_lt : k + r < L := by dsimp [r, t, j] at *; omega
          have h1c : D₁.getVert i = (0, C₁.getVert (k + r)) := by
            rw [h1b, Walk.getVert_append]
            simp only [hlen_s3_1, ht_ring, ↓reduceIte]
            dsimp only [seg4_1]
            rw [Walk.getVert_copy, walk_map_toDG0_getVert, walkDrop_getVert]
          have h2c : D₂.getVert i = (0, C₂.getVert (k + r)) := by
            rw [h2b, Walk.getVert_append]
            simp only [hlen_s3_2, ht_ring, ↓reduceIte]
            dsimp only [seg4_2]
            rw [Walk.getVert_copy, walk_map_toDG0_getVert, walkDrop_getVert]
          rw [h1c, h2c]
          have hc := hp.2.2.2 (k + r) (by omega) hkr_lt
          refine ⟨fun heq ↦ hc.1 (congrArg Prod.snd heq), fun hadj ↦ hc.2 ?_⟩
          simpa [DG, doubledCycleComplement_adj] using hadj
  exact ⟨D₁, D₂, hD1_eul, hD2_eul, hav⟩

/-- **Theorem `thm:max2mod4`, Proof 2** (`arXiv:2304.11021`, lines 367–390):
for every `m ≥ 2`, `doubledCycleComplement m` (of order `4m + 2`) is doubly Eulerian. -/
theorem thm_max2mod4_proof2 {m : ℕ} (hm : 2 ≤ m) :
    (doubledCycleComplement m).IsDoublyEulerian := by
  by_cases hm2 : m = 2
  · subst hm2; exact doubledCycleComplement_isDoublyEulerian_m2
  by_cases hm3 : m = 3
  · subst hm3; exact doubledCycleComplement_isDoublyEulerian_m3
  have hm4 : 4 ≤ m := by omega
  let f := m - 1
  have hf3 : 3 ≤ f := by dsimp [f]; omega
  have hG_doub : (cycleComplementGraph (2 * m + 1)).IsDoublyEulerian := by
    have : NeZero (2 * m + 1) := ⟨by omega⟩
    have hgen : ∀ (n : ℕ) [NeZero n], n = 2 * f + 3 →
        (cycleComplementGraph n).IsDoublyEulerian := by
      intro n _ hn
      subst hn
      convert cycleComplementGraph_isDoublyEulerian hf3
    exact hgen (2 * m + 1) (by dsimp [f]; omega)
  obtain ⟨C₁, C₂, h1, h2, hav⟩ := (isDoublyEulerian_iff.mp hG_doub).2 0
  have hdeg0 : 4 ≤ (cycleComplementGraph (2 * m + 1)).degree 0 := by
    have : NeZero (2 * m + 1) := ⟨by omega⟩
    rw [cycleComplementGraph_isRegularOfDegree (by omega) 0]
    omega
  obtain ⟨k, hk1, hklt, hret⟩ := exists_interior_getVert_eq_self h1 hdeg0
  exact doubledCycleComplement_doubly_of_zero hm
    (doubledPairOfSplit hm ⟨h1, h2, hav⟩ hk1 hklt hret)

end DoubledGeneral

/-! ### Example `m = 4` and headline Theorem `thm:max2mod4` -/

section ExampleAndHeadline

private def adjC9Bool (a b : ZMod 9) : Bool :=
  (a != b) && (a - b != 1) && (a - b != -1)

private def avoidC9Bool (a b : ZMod 9) : Bool :=
  (a != b) && ((a - b == 1) || (a - b == -1))

private def exampleM4BaseList1 : List (ZMod 9) :=
  [7,5,3,1,8,6,4,2,0,4,8,3,6,2,5,8,2,7,4,1,6,0,5,1,7,3,0]

private def exampleM4BaseList2 : List (ZMod 9) :=
  [6,4,2,0,7,5,3,1,8,3,7,2,5,1,4,7,1,6,3,0,5,8,6,2,8,4,0]

/-- **Example (`m = 4`)** (`arXiv:2304.11021`, lines 392–404): explicit avoiding Eulerian pair
`(B₁, B₂)` on `cycleComplementGraph 9` (with first interior return to `0` at step `9`, where
`B₂.getVert 9 = 8 = -1`) and its doubled avoiding Eulerian pair `(D₁, D₂)` of length `126` on the
`14`-regular order-`18` graph `doubledCycleComplement 4`. -/
theorem example_max2mod4_m4 :
    (∃ B₁ B₂ : (cycleComplementGraph 9).Walk 0 0,
      (cycleComplementGraph 9).IsAvoidingPair B₁ B₂ ∧
        B₁.getVert 9 = 0 ∧ B₂.getVert 9 = -1) ∧
    (doubledCycleComplement 4).IsRegularOfDegree 14 ∧
    (doubledCycleComplement 4).IsDoublyEulerian := by
  have hadj_of : ∀ a b : ZMod 9, adjC9Bool a b = true →
      (cycleComplementGraph 9).Adj a b := fun a b h ↦ by
    simp only [adjC9Bool, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rw [cycleComplementGraph_adj]
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hav_of : ∀ a b : ZMod 9, avoidC9Bool a b = true →
      a ≠ b ∧ ¬ (cycleComplementGraph 9).Adj a b := fun a b h ↦ by
    simp only [avoidC9Bool, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
    refine ⟨h.1, fun hadj ↦ ?_⟩
    rw [cycleComplementGraph_adj] at hadj
    rcases h.2 with h2 | h2
    · exact hadj.2.1 h2
    · exact hadj.2.2 h2
  have ha1 := adjChain_to_hadj _ hadj_of 0 exampleM4BaseList1 (by decide)
  have ha2 := adjChain_to_hadj _ hadj_of 0 exampleM4BaseList2 (by decide)
  have hcard : (cycleComplementGraph 9).edgeFinset.card = 27 := by
    simpa using cycleComplementGraph_edgeFinset_card (f := 3) (by omega)
  have hlast1 : exampleM4BaseList1.getLastD 0 = 0 := rfl
  have hlast2 : exampleM4BaseList2.getLastD 0 = 0 := rfl
  have heul1 := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _)
    0 exampleM4BaseList1 ha1 hlast1 (by rw [hcard]; rfl) (by decide)
  have heul2 := isEulerian_walkFromList_of_checks (· == ·) (fun _ ↦ beq_self_eq_true _)
    0 exampleM4BaseList2 ha2 hlast2 (by rw [hcard]; rfl) (by decide)
  have hav := areAvoidingWalks_walkFromList_of_checks avoidC9Bool hav_of
    0 exampleM4BaseList1 exampleM4BaseList2 ha1 ha2 hlast1 hlast2 (by decide)
  let B₁ : (cycleComplementGraph 9).Walk 0 0 :=
    (walkFromList exampleM4BaseList1 0 ha1).copy rfl hlast1
  let B₂ : (cycleComplementGraph 9).Walk 0 0 :=
    (walkFromList exampleM4BaseList2 0 ha2).copy rfl hlast2
  have hB1_ret : B₁.getVert 9 = 0 := by
    simp only [B₁, Walk.getVert_copy]
    rw [walkFromList_getVert _ _ _ 9 (by decide)]
    decide
  have hB2_z : B₂.getVert 9 = -1 := by
    simp only [B₂, Walk.getVert_copy]
    rw [walkFromList_getVert _ _ _ 9 (by decide)]
    decide
  have hlen1 : B₁.length = 27 := by
    dsimp only [B₁]
    rw [Walk.length_copy, walkFromList_length]
    rfl
  have hdoub4 : (doubledCycleComplement 4).IsDoublyEulerian :=
    doubledCycleComplement_doubly_of_zero (m := 4) (by omega)
      (doubledPairOfSplit (m := 4) (by omega) ⟨heul1, heul2, hav⟩ (k := 9)
        (by omega) (by change 9 < B₁.length; omega) hB1_ret)
  exact ⟨⟨B₁, B₂, ⟨heul1, heul2, hav⟩, hB1_ret, hB2_z⟩,
    doubledCycleComplement_isRegularOfDegree (m := 4) (by omega), hdoub4⟩

/-- **Theorem `thm:max2mod4`** (`arXiv:2304.11021`, Section 2): for every `n ≡ 2 [MOD 4]` with
`10 ≤ n`, there exists an `(n - 4)`-regular doubly Eulerian circulant graph of order `n`, and it
is edge-maximal among all doubly Eulerian graphs of order `n`. -/
theorem thm_max2mod4 (n : ℕ) (hn10 : 10 ≤ n) (hn4 : n % 4 = 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsRegularOfDegree (n - 4) ∧ G.IsDoublyEulerian ∧
        (∃ s : Set (ZMod n), Nonempty (G ≃g circulantGraph s)) ∧
        ∀ {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
          Fintype.card W = n → H.IsDoublyEulerian → H.edgeFinset.card ≤ G.edgeFinset.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨(n - 2) / 4, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have : NeZero (4 * m + 2) := ⟨by omega⟩
  let Gc := circulantGraph (doubledCycleComplementCirculantSet m)
  let _instGc : DecidableRel Gc.Adj := Classical.decRel Gc.Adj
  let φ := doubledCycleComplement_iso_circulant (m := m) (by omega)
  have hG_doub : (doubledCycleComplement m).IsDoublyEulerian := thm_max2mod4_proof2 hm2
  have hGc_doub : Gc.IsDoublyEulerian := φ.isDoublyEulerian_iff.mp hG_doub
  have hGc_reg : Gc.IsRegularOfDegree (4 * m + 2 - 4) := by
    intro v
    obtain ⟨u, rfl⟩ := φ.surjective v
    have hdeg_eq : Gc.degree (φ u) = (doubledCycleComplement m).degree u := by
      rw [← (doubledCycleComplement m).ncard_neighborSet, ← Gc.ncard_neighborSet,
        ← φ.image_neighborSet]
      exact Set.ncard_image_of_injective _ φ.injective
    rw [hdeg_eq, doubledCycleComplement_isRegularOfDegree (by omega)]
    omega
  have hGc_card : Gc.edgeFinset.card = (4 * m + 2) * (2 * m - 1) := by
    have hcard_eq : Gc.edgeFinset.card = (doubledCycleComplement m).edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map φ.symm.toHom e)
        (fun e he ↦ by
          induction e using Sym2.ind with | _ x y =>
            simpa [mem_edgeFinset] using φ.symm.map_rel_iff.mpr (mem_edgeFinset.mp he))
        (fun _ _ _ _ h ↦ Sym2.map.injective φ.symm.injective h)
        (fun e he ↦ by
          refine ⟨Sym2.map φ.toHom e, ?_, ?_⟩
          · induction e using Sym2.ind with | _ x y =>
              rw [mem_edgeFinset]
              change Gc.Adj (φ x) (φ y)
              exact φ.map_rel_iff.mpr (mem_edgeFinset.mp he)
          · induction e using Sym2.ind with | _ x y => simp)
    rw [hcard_eq, doubledCycleComplement_edgeFinset_card hm2]
  refine ⟨ZMod (4 * m + 2), inferInstance, inferInstance, Gc, inferInstance,
    ZMod.card _, hGc_reg, hGc_doub,
    ⟨doubledCycleComplementCirculantSet m, ⟨Iso.refl⟩⟩, ?_⟩
  intro W _ _ H _ hcardW hH
  have hev : Even (Fintype.card W) := ⟨2 * m + 1, by omega⟩
  have h4 : 4 ≤ Fintype.card W := by omega
  have hbound := two_mul_card_edgeFinset_le_of_isDoublyEulerian_of_even hH hev h4
  rw [hcardW] at hbound
  rw [hGc_card]
  have hmul : (4 * m + 2) * (4 * m + 2 - 4) = 2 * ((4 * m + 2) * (2 * m - 1)) := by
    have h42 : 4 ≤ 4 * m + 2 := by omega
    have h21 : 1 ≤ 2 * m := by omega
    zify [h42, h21]
    ring
  rw [hmul] at hbound
  omega

end ExampleAndHeadline

end Papers.arxiv_2304_11021
