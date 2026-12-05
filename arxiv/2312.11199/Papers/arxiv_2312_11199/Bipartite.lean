module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar and Eva Zmazek,
   "Strong Edge Geodetic Problem on Complete Multipartite Graphs and some Extremal Graphs for the
   Problem", arXiv:2312.11199 (v1), https://arxiv.org/abs/2312.11199v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11199.BipartiteLower

import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Strong Edge Geodetic Number of Complete Bipartite Graphs

Round-robin $(n - 1)$-edge-coloring coverings, upper-bound constructions, and exact closed-form
determination of $\mathrm{sg_e}(K_{n, m})$ from Section 2 (`\label{sec:multipartite}`, lines
164–186 and 244–331) of Sandi Klavžar and Eva Zmazek, *Strong Edge Geodetic Problem on Complete
Multipartite Graphs and some Extremal Graphs for the Problem* (`arXiv:2312.11199v1`), formalized
under standard Lean axioms on Mathlib's canonical `completeBipartiteGraph (Fin n) (Fin m)`.

## Main declarations (all in `namespace Papers.arxiv_2312_11199`)

* **Round-robin $(n - 1)$-edge-coloring and explicit upper-bound witness sets**:
  `roundRobinEdgeColor`, `finRoundRobinPartner`, `finRoundRobinPartner_ne`,
  `roundRobinEdgeColor_finRoundRobinPartner`, `roundRobinEdgeColor_eq_iff`,
  `finRoundRobinPartner_involutive`, `roundRobinEdgeColor_six_two`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_even`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_self_le_of_even`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_even`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_odd`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_sub_one_of_odd`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_odd`,
  `exists_bipartiteAssign_range_inl`, `exists_bipartiteAssign_range_inl_union_singleton`,
  `exists_bipartiteAssign_range_inl_union_pair`.
* **Exact formula and concrete evaluations**:
  `strongEdgeGeodeticNum_completeBipartiteGraph_of_even`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_of_odd`,
  `strongEdgeGeodeticNum_completeBipartiteGraph`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_two_two`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_four_two`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_six_six`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_three_three`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_three_two`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_five_three`.

## Source correspondence

`main.tex` (Section 2, lines 164–331):
* `\label{thm:complete bipartite}` (lines 164–186):
  `strongEdgeGeodeticNum_completeBipartiteGraph_of_even`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_of_odd`,
  `strongEdgeGeodeticNum_completeBipartiteGraph`.
* `\label{eq:n-n-even}`, and Case 1 / Case 2 constructions
  (lines 247–330): `roundRobinEdgeColor`, `finRoundRobinPartner`, `roundRobinEdgeColor_eq_iff`,
  `roundRobinEdgeColor_six_two`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_even`,
  `strongEdgeGeodeticNum_completeBipartiteGraph_self_le_of_even`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_even`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_odd`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_sub_one_of_odd`,
  `isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_11199

open SimpleGraph

/-! ### 1. Round-Robin Edge-Coloring and Explicit Upper-Bound Witness Sets -/

section RoundRobinAndUpperBounds

/-- Explicit round-robin `(n - 1)`-edge-coloring of `K_n` on `Fin n` (`2 ≤ n`):
for `i, k < n - 1` (`i ≠ k`), color `(i + k) % (n - 1)`; for `i < n - 1` paired with `n - 1`,
color `(2 * i) % (n - 1)`. -/
def roundRobinEdgeColor {n : ℕ} (hn : 2 ≤ n) (i k : Fin n) : Fin (n - 1) :=
  ⟨if i.val = n - 1 then (2 * k.val) % (n - 1)
    else if k.val = n - 1 then (2 * i.val) % (n - 1)
    else (i.val + k.val) % (n - 1),
    by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩

/-- Definitional expansion of `Papers.arxiv_2312_11199.roundRobinEdgeColor`. -/
theorem roundRobinEdgeColor_def {n : ℕ} (hn : 2 ≤ n) (i k : Fin n) :
    roundRobinEdgeColor hn i k =
      ⟨if i.val = n - 1 then (2 * k.val) % (n - 1)
        else if k.val = n - 1 then (2 * i.val) % (n - 1)
        else (i.val + k.val) % (n - 1),
        by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩ := by rfl

/-- `roundRobinEdgeColor` is symmetric in `i` and `k`. -/
theorem roundRobinEdgeColor_symm {n : ℕ} (hn : 2 ≤ n) (i k : Fin n) :
    roundRobinEdgeColor hn i k = roundRobinEdgeColor hn k i := by
  ext
  simp only [roundRobinEdgeColor]
  by_cases hi : i.val = n - 1 <;> by_cases hk : k.val = n - 1 <;> simp [hi, hk, Nat.add_comm]

/-- Explicit partner of `x : Fin n` in color class `j : Fin (n - 1)` of `roundRobinEdgeColor`
for even `n ≥ 2`. -/
def finRoundRobinPartner {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) (x : Fin n) : Fin n :=
  ⟨if x.val = n - 1 then ((n / 2) * j.val) % (n - 1)
    else if (2 * x.val) % (n - 1) = j.val then n - 1
    else (j.val + (n - 1) - x.val) % (n - 1),
    by split_ifs <;> [exact lt_trans (Nat.mod_lt _ (by omega)) (by omega); omega;
      exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)]⟩

/-- Definitional expansion of `Papers.arxiv_2312_11199.finRoundRobinPartner`. -/
theorem finRoundRobinPartner_def {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) (x : Fin n) :
    finRoundRobinPartner hn j x =
      ⟨if x.val = n - 1 then ((n / 2) * j.val) % (n - 1)
        else if (2 * x.val) % (n - 1) = j.val then n - 1
        else (j.val + (n - 1) - x.val) % (n - 1),
        by split_ifs <;> [exact lt_trans (Nat.mod_lt _ (by omega)) (by omega); omega;
          exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)]⟩ := by rfl

private lemma two_mul_half_mul_mod_pred {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (j : ℕ)
    (hj : j < n - 1) :
    (2 * (((n / 2) * j) % (n - 1))) % (n - 1) = j := by
  obtain ⟨r, hr⟩ := heven
  have h2r : 2 * (n / 2) = (n - 1) + 1 := by omega
  calc
    (2 * (((n / 2) * j) % (n - 1))) % (n - 1) = (2 * ((n / 2) * j)) % (n - 1) := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mul_mod]
    _ = ((2 * (n / 2)) * j) % (n - 1) := by ring_nf
    _ = (j + (n - 1) * j) % (n - 1) := by rw [h2r]; ring_nf
    _ = j % (n - 1) := Nat.add_mul_mod_self_left j (n - 1) j
    _ = j := Nat.mod_eq_of_lt hj

private lemma half_mul_two_mul_mod_pred {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (i : ℕ)
    (hi : i < n - 1) :
    ((n / 2) * ((2 * i) % (n - 1))) % (n - 1) = i := by
  obtain ⟨r, hr⟩ := heven
  have h2r : 2 * (n / 2) = (n - 1) + 1 := by omega
  calc
    ((n / 2) * ((2 * i) % (n - 1))) % (n - 1) = ((n / 2) * (2 * i)) % (n - 1) := by
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.mul_mod]
    _ = ((2 * (n / 2)) * i) % (n - 1) := by ring_nf
    _ = (i + (n - 1) * i) % (n - 1) := by rw [h2r]; ring_nf
    _ = i % (n - 1) := Nat.add_mul_mod_self_left i (n - 1) i
    _ = i := Nat.mod_eq_of_lt hi

private lemma add_sub_mod_pred {M x j : ℕ} (hx : x < M) (hj : j < M) :
    (x + (j + M - x) % M) % M = j := by
  have hsum : x + (j + M - x) = j + M * 1 := by omega
  calc
    (x + (j + M - x) % M) % M = (x + (j + M - x)) % M := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]
    _ = (j + M * 1) % M := by rw [hsum]
    _ = j % M := Nat.add_mul_mod_self_left j M 1
    _ = j := Nat.mod_eq_of_lt hj

/-- For even `n ≥ 2`, `finRoundRobinPartner hn j x` is never equal to `x`. -/
theorem finRoundRobinPartner_ne {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (j : Fin (n - 1))
    (x : Fin n) : finRoundRobinPartner hn j x ≠ x := by
  obtain ⟨r, hr⟩ := heven
  intro heq
  have hv : (finRoundRobinPartner hn j x).val = x.val := congrArg Fin.val heq
  simp only [finRoundRobinPartner] at hv
  split_ifs at hv with hx1 hx2
  · have hlt : ((n / 2) * j.val) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
    omega
  · omega
  · have hxlt : x.val < n - 1 := by have := x.isLt; omega
    have hmod := add_sub_mod_pred hxlt j.isLt
    rw [hv, ← two_mul] at hmod
    exact hx2 hmod

/-- For even `n ≥ 2`, the edge between `x` and `finRoundRobinPartner hn j x` receives color `j`. -/
theorem roundRobinEdgeColor_finRoundRobinPartner {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (j : Fin (n - 1)) (x : Fin n) :
    roundRobinEdgeColor hn x (finRoundRobinPartner hn j x) = j := by
  ext
  simp only [roundRobinEdgeColor, finRoundRobinPartner]
  by_cases hx1 : x.val = n - 1
  · simp only [hx1, ↓reduceIte]
    exact two_mul_half_mul_mod_pred hn heven j.val j.isLt
  · by_cases hx2 : (2 * x.val) % (n - 1) = j.val
    · simp only [hx1, hx2, ↓reduceIte]
    · have hlt : (j.val + (n - 1) - x.val) % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
      have hne : (j.val + (n - 1) - x.val) % (n - 1) ≠ n - 1 := by omega
      simp only [hx1, hx2, hne, ↓reduceIte]
      have hxlt : x.val < n - 1 := by have := x.isLt; omega
      exact add_sub_mod_pred hxlt j.isLt

private lemma sub_mod_eq_of_add_mod_eq {M a b j : ℕ} (ha : a < M) (hb : b < M)
    (h : (a + b) % M = j) : (j + M - a) % M = b := by
  have hsub : j + M - a = (a + b) % M + (M - a) := by omega
  have hsum : a + b + (M - a) = b + M * 1 := by omega
  calc
    (j + M - a) % M = ((a + b) % M + (M - a)) % M := by rw [hsub]
    _ = (a + b + (M - a)) % M := by rw [Nat.mod_add_mod]
    _ = (b + M * 1) % M := by rw [hsum]
    _ = b := (Nat.add_mul_mod_self_left b M 1).trans (Nat.mod_eq_of_lt hb)

/-- For even `n ≥ 2` and `x ≠ k`, `roundRobinEdgeColor hn x k = j` if and only if
`k = finRoundRobinPartner hn j x`. -/
theorem roundRobinEdgeColor_eq_iff {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {x k : Fin n}
    (hne : x ≠ k) (j : Fin (n - 1)) :
    roundRobinEdgeColor hn x k = j ↔ k = finRoundRobinPartner hn j x := by
  refine ⟨fun hc ↦ ?_, fun hk ↦ hk ▸ roundRobinEdgeColor_finRoundRobinPartner hn heven j x⟩
  have hcv : (roundRobinEdgeColor hn x k).val = j.val := congrArg Fin.val hc
  simp only [roundRobinEdgeColor] at hcv
  ext
  simp only [finRoundRobinPartner]
  by_cases hx1 : x.val = n - 1
  · have hklt : k.val < n - 1 := by have := k.isLt; have := Fin.val_ne_of_ne hne; omega
    simp only [hx1, ↓reduceIte] at hcv ⊢
    rw [← hcv]; exact (half_mul_two_mul_mod_pred hn heven k.val hklt).symm
  · have hxlt : x.val < n - 1 := by have := x.isLt; omega
    by_cases hk1 : k.val = n - 1
    · simp only [hx1, hk1, ↓reduceIte] at hcv; simp only [hx1, hcv, ↓reduceIte, hk1]
    · have hklt : k.val < n - 1 := by have := k.isLt; omega
      simp only [hx1, hk1, ↓reduceIte] at hcv
      have hk_eq := sub_mod_eq_of_add_mod_eq hxlt hklt hcv
      have hx2 : (2 * x.val) % (n - 1) ≠ j.val := fun h2x ↦
        Fin.val_ne_of_ne hne ((sub_mod_eq_of_add_mod_eq hxlt hxlt (by rwa [← two_mul])).symm.trans
          hk_eq)
      simp only [hx1, hx2, ↓reduceIte, hk_eq]

/-- For even `n ≥ 2`, `finRoundRobinPartner hn j` is an involution on `Fin n`. -/
theorem finRoundRobinPartner_involutive {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (j : Fin (n - 1))
    (x : Fin n) : finRoundRobinPartner hn j (finRoundRobinPartner hn j x) = x := by
  have hne := finRoundRobinPartner_ne hn heven j x
  have hc : roundRobinEdgeColor hn (finRoundRobinPartner hn j x) x = j := by
    rw [roundRobinEdgeColor_symm]; exact roundRobinEdgeColor_finRoundRobinPartner hn heven j x
  exact ((roundRobinEdgeColor_eq_iff hn heven hne j).mp hc).symm

/-- Concrete evaluation on `Fin 6` for color `2`: the pairs `(0, 2)`, `(1, 5)`, and `(3, 4)` all
receive color `2`. -/
theorem roundRobinEdgeColor_six_two :
    roundRobinEdgeColor (by decide : 2 ≤ 6) 0 2 = 2 ∧
      roundRobinEdgeColor (by decide : 2 ≤ 6) 1 5 = 2 ∧
      roundRobinEdgeColor (by decide : 2 ≤ 6) 3 4 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext; decide)

private def factorOrient {n m : ℕ} (c : ℕ) (u v : Fin n ⊕ Fin m) : Prop :=
  match u, v with
  | Sum.inl x₁, Sum.inl x₂ => x₁ < x₂
  | Sum.inl _, Sum.inr y => c ≤ y.val
  | _, _ => False

private lemma factorOrient_asymm {n m c : ℕ} {u v : Fin n ⊕ Fin m}
    (h : factorOrient c u v) : ¬ factorOrient c v u := by
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂ <;> simp only [factorOrient] at h ⊢
  · exact lt_asymm h
  · trivial

private def factorWalkFn {n m : ℕ} (c : ℕ) (col : Fin n → Fin n → Option (Fin m))
    (u v : Fin n ⊕ Fin m) (huv : factorOrient c u v) :
    Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v) :=
  match u, v, huv with
  | Sum.inl x₁, Sum.inl x₂, _ => (col x₁ x₂).map fun y ↦ bipartiteLeftTwoWalk x₁ y x₂
  | Sum.inl x, Sum.inr y, _ =>
    some (Walk.cons (by simp : (completeBipartiteGraph (Fin n) (Fin m)).Adj
      (Sum.inl x) (Sum.inr y)) Walk.nil)

private noncomputable def factorBipartiteAssign {n m : ℕ} (c : ℕ)
    (col : Fin n → Fin n → Option (Fin m)) :
    ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v) :=
  asymmWalkAssign (factorOrient c) (fun _ _ ↦ factorOrient_asymm) (factorWalkFn c col)

private lemma isStrongEdgeGeodeticAssign_factorBipartiteAssign {n m : ℕ} (c : ℕ)
    (col : Fin n → Fin n → Option (Fin m))
    (hsym : ∀ x₁ x₂, col x₁ x₂ = col x₂ x₁)
    (hcov : ∀ (x : Fin n) (y : Fin m), y.val < c → ∃ k : Fin n, x ≠ k ∧ col x k = some y) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
      (Set.range Sum.inl ∪ {w | ∃ y : Fin m, c ≤ y.val ∧ w = Sum.inr y})
      (factorBipartiteAssign c col) ∧
    ∀ y₁ y₂ : Fin m, factorBipartiteAssign c col (Sum.inr y₁) (Sum.inr y₂) = none := by
  refine ⟨?_, fun y₁ y₂ ↦ asymmWalkAssign_of_not_rel (by simp [factorOrient])
    (by simp [factorOrient])⟩
  dsimp only [factorBipartiteAssign]
  rw [isStrongEdgeGeodeticAssign_asymmWalkAssign]
  refine ⟨fun u v huv p hp ↦ ?_, fun e he ↦ ?_⟩
  · rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
    · simp only [factorWalkFn, Option.map_eq_some_iff] at hp
      obtain ⟨y, _, rfl⟩ := hp
      exact ⟨Or.inl ⟨x₁, rfl⟩, Or.inl ⟨x₂, rfl⟩,
        isGeodesic_bipartiteLeftTwoWalk_iff.mpr (ne_of_lt huv)⟩
    · simp only [factorWalkFn, Option.some.injEq] at hp
      subst hp
      exact ⟨Or.inl ⟨x₁, rfl⟩, Or.inr ⟨y₂, huv, rfl⟩, Walk.isGeodesic_cons_nil (by simp)⟩
    · cases huv
    · cases huv
  · have hedge : ∀ (x : Fin n) (y : Fin m),
        ∃ (u v : Fin n ⊕ Fin m) (huv : factorOrient c u v)
          (p : (completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
          factorWalkFn c col u v huv = some p ∧ s(Sum.inl x, Sum.inr y) ∈ p.edges := by
      intro x y
      by_cases hy : c ≤ y.val
      · exact ⟨Sum.inl x, Sum.inr y, hy, Walk.cons (by simp) Walk.nil, rfl, by simp⟩
      · push Not at hy
        obtain ⟨k, hne, hcol⟩ := hcov x y hy
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨Sum.inl x, Sum.inl k, hlt, bipartiteLeftTwoWalk x y k,
            by simp [factorWalkFn, hcol], by simp⟩
        · have hcol' : col k x = some y := (hsym k x).trans hcol
          exact ⟨Sum.inl k, Sum.inl x, hgt, bipartiteLeftTwoWalk k y x,
            by simp [factorWalkFn, hcol'], by simp [Sym2.eq_swap]⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj := (completeBipartiteGraph (Fin n) (Fin m)).mem_edgeSet.mp he
      rcases a with x | y <;> rcases b with x' | y'
      · simp at hadj
      · exact hedge x y'
      · obtain ⟨u, v, huv, p, hp, hep⟩ := hedge x' y
        exact ⟨u, v, huv, p, hp, by rwa [Sym2.eq_swap]⟩
      · simp at hadj

private lemma exists_evenBipartiteAssign {n m : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∃ P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ {w | ∃ y : Fin m, n - 1 ≤ y.val ∧ w = Sum.inr y}) P ∧
      ∀ y₁ y₂ : Fin m, P (Sum.inr y₁) (Sum.inr y₂) = none := by
  let col : Fin n → Fin n → Option (Fin m) := fun x₁ x₂ ↦
    let j := roundRobinEdgeColor hn x₁ x₂
    if hj : j.val < m then some ⟨j.val, hj⟩ else none
  refine ⟨factorBipartiteAssign (n - 1) col,
    isStrongEdgeGeodeticAssign_factorBipartiteAssign (n - 1) col (fun x₁ x₂ ↦ ?_) (fun x y hy ↦ ?_)⟩
  · dsimp only [col]; rw [roundRobinEdgeColor_symm]
  · let j : Fin (n - 1) := ⟨y.val, hy⟩
    let k : Fin n := finRoundRobinPartner hn j x
    have hc := roundRobinEdgeColor_finRoundRobinPartner hn heven j x
    refine ⟨k, (finRoundRobinPartner_ne hn heven j x).symm, ?_⟩
    dsimp only [col]
    have hj : (roundRobinEdgeColor hn x k).val < m := by rw [hc]; exact y.isLt
    simp only [hj, ↓reduceDIte, Option.some.injEq]
    have hval : (roundRobinEdgeColor hn x k).val = y.val := congrArg Fin.val hc
    exact Fin.ext hval

private lemma exists_oddBipartiteAssign {n m : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ {w | ∃ y : Fin m, n - 2 ≤ y.val ∧ w = Sum.inr y}) P ∧
      ∀ y₁ y₂ : Fin m, P (Sum.inr y₁) (Sum.inr y₂) = none := by
  have hn1 : 2 ≤ n - 1 := by omega
  have heven1 : Even (n - 1) := by obtain ⟨t, rfl⟩ := hodd; exact ⟨t, by omega⟩
  let col : Fin n → Fin n → Option (Fin m) := fun x₁ x₂ ↦
    if hx₁ : x₁.val < n - 1 then
      if hx₂ : x₂.val < n - 1 then
        let j := roundRobinEdgeColor hn1 ⟨x₁.val, hx₁⟩ ⟨x₂.val, hx₂⟩
        if hj : j.val < m then some ⟨j.val, hj⟩ else none
      else if hm₁ : x₁.val < min m (n - 2) then
        some ⟨x₁.val, lt_of_lt_of_le hm₁ (min_le_left _ _)⟩
      else none
    else if hx₂ : x₂.val < n - 1 then
      if hm₂ : x₂.val < min m (n - 2) then
        some ⟨x₂.val, lt_of_lt_of_le hm₂ (min_le_left _ _)⟩
      else none
    else none
  refine ⟨factorBipartiteAssign (n - 2) col,
    isStrongEdgeGeodeticAssign_factorBipartiteAssign (n - 2) col (fun x₁ x₂ ↦ ?_) (fun x y hy ↦ ?_)⟩
  · dsimp only [col]
    by_cases h1 : x₁.val < n - 1 <;> by_cases h2 : x₂.val < n - 1 <;>
      simp [h1, h2, roundRobinEdgeColor_symm]
  · by_cases hx : x.val < n - 1
    · let x' : Fin (n - 1) := ⟨x.val, hx⟩
      let j : Fin (n - 1 - 1) := ⟨y.val, by omega⟩
      let k' : Fin (n - 1) := finRoundRobinPartner hn1 j x'
      let k : Fin n := ⟨k'.val, lt_trans k'.isLt (by omega)⟩
      have hne' : x' ≠ k' := (finRoundRobinPartner_ne hn1 heven1 j x').symm
      have hc := roundRobinEdgeColor_finRoundRobinPartner hn1 heven1 j x'
      have hne_xk : x ≠ k := fun h ↦ by
        have hv : x.val = k.val := congrArg Fin.val h
        exact hne' (Fin.ext hv)
      refine ⟨k, hne_xk, ?_⟩
      dsimp only [col]
      have hk : k.val < n - 1 := k'.isLt
      have hj : (roundRobinEdgeColor hn1 x' k').val < m := by rw [hc]; exact y.isLt
      simp only [hx, hk, ↓reduceDIte]
      change (if hj' : (roundRobinEdgeColor hn1 x' k').val < m then
        some (⟨(roundRobinEdgeColor hn1 x' k').val, hj'⟩ : Fin m) else none) = some y
      simp only [hj, ↓reduceDIte, Option.some.injEq]
      have hval : (roundRobinEdgeColor hn1 x' k').val = y.val := congrArg Fin.val hc
      exact Fin.ext hval
    · let k : Fin n := ⟨y.val, by omega⟩
      have hk : k.val < n - 1 := by change y.val < n - 1; omega
      have hne : x ≠ k := fun h ↦ by
        have hv := congrArg Fin.val h; simp [k] at hv; omega
      refine ⟨k, hne, ?_⟩
      dsimp only [col]
      have hmk : k.val < min m (n - 2) := lt_min y.isLt hy
      simp only [hx, hk, hmk, ↓reduceDIte, Option.some.injEq]
      rfl

/-- For even `n ≥ 2`, `Set.range Sum.inl ∪ {Sum.inr ⟨n - 1, _⟩}` is a strong edge geodetic set of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
      (Set.range Sum.inl ∪ {Sum.inr ⟨n - 1, by omega⟩}) := by
  obtain ⟨P, hP, _⟩ := exists_evenBipartiteAssign (m := n) hn heven
  refine isStrongEdgeGeodeticSet_iff.mpr ⟨P, hP.mono ?_⟩
  rintro w (hw | ⟨y, hy, rfl⟩)
  · exact Or.inl hw
  · refine Or.inr ?_
    have hy_eq : y = ⟨n - 1, by omega⟩ := by ext; simp; have := y.isLt; omega
    simp [hy_eq]

/-- For even `n ≥ 2`, `(completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum ≤ n + 1`. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_self_le_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    (completeBipartiteGraph (Fin n) (Fin n)).strongEdgeGeodeticNum ≤ n + 1 := by
  classical
  let ylast : Fin n := ⟨n - 1, by omega⟩
  let U : Finset (Fin n ⊕ Fin n) :=
    insert (Sum.inr ylast) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
  have hcoe : (U : Set (Fin n ⊕ Fin n)) = Set.range Sum.inl ∪ {Sum.inr ylast} := by
    ext w; simp [U]
  have hU : (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
      (U : Set (Fin n ⊕ Fin n)) := by
    rw [hcoe]; exact isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_even hn heven
  exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet hU).trans_eq (by simp [U])

/-- For even `n ≥ 2` and `m + 1 ≤ n`, the left part `Set.range Sum.inl` is a strong edge geodetic
set of `completeBipartiteGraph (Fin n) (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_even {n m : ℕ}
    (hm1 : m + 1 ≤ n) (heven : Even n) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet (Set.range Sum.inl) := by
  have hn : 2 ≤ n := by obtain ⟨r, hr⟩ := heven; omega
  obtain ⟨P, hP, _⟩ := exists_evenBipartiteAssign (m := m) hn heven
  refine isStrongEdgeGeodeticSet_iff.mpr ⟨P, hP.mono ?_⟩
  rintro w (hw | ⟨y, hy, rfl⟩)
  · exact hw
  · have := y.isLt; omega

/-- For odd `n ≥ 3`, `Set.range Sum.inl ∪ {Sum.inr ⟨n - 2, _⟩, Sum.inr ⟨n - 1, _⟩}` is a strong
edge geodetic set of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_odd {n : ℕ} (hn : 3 ≤ n)
    (hodd : Odd n) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsStrongEdgeGeodeticSet
      (Set.range Sum.inl ∪ {Sum.inr ⟨n - 2, by omega⟩, Sum.inr ⟨n - 1, by omega⟩}) := by
  obtain ⟨P, hP, _⟩ := exists_oddBipartiteAssign (m := n) hn hodd
  refine isStrongEdgeGeodeticSet_iff.mpr ⟨P, hP.mono ?_⟩
  rintro w (hw | ⟨y, hy, rfl⟩)
  · exact Or.inl hw
  · refine Or.inr ?_
    have hlt := y.isLt
    rcases (by omega : y.val = n - 2 ∨ y.val = n - 1) with h2 | h1
    · left; congr 1; ext; exact h2
    · right; simp only [Set.mem_singleton_iff]; congr 1; ext; exact h1

/-- For odd `n ≥ 3` and `n = m + 1` (`2 ≤ m`), `Set.range Sum.inl ∪ {Sum.inr ⟨m - 1, _⟩}` is a
strong edge geodetic set of `completeBipartiteGraph (Fin n) (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_completeBipartiteGraph_sub_one_of_odd {n m : ℕ} (hm : 2 ≤ m)
    (hnm : n = m + 1) (hodd : Odd n) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (Set.range Sum.inl ∪ {Sum.inr ⟨m - 1, by omega⟩}) := by
  obtain ⟨P, hP, _⟩ := exists_oddBipartiteAssign (m := m) (by omega) hodd
  refine isStrongEdgeGeodeticSet_iff.mpr ⟨P, hP.mono ?_⟩
  rintro w (hw | ⟨y, hy, rfl⟩)
  · exact Or.inl hw
  · refine Or.inr ?_
    have hy_eq : y = ⟨m - 1, by omega⟩ := by ext; simp; have := y.isLt; omega
    simp [hy_eq]

/-- For odd `n` with `m + 2 ≤ n`, the left part `Set.range Sum.inl` is a strong edge geodetic set
of `completeBipartiteGraph (Fin n) (Fin m)`. -/
theorem isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_odd {n m : ℕ}
    (hm2 : m + 2 ≤ n) (hodd : Odd n) :
    (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet (Set.range Sum.inl) := by
  have hn : 3 ≤ n := by obtain ⟨r, hr⟩ := hodd; omega
  obtain ⟨P, hP, _⟩ := exists_oddBipartiteAssign (m := m) hn hodd
  refine isStrongEdgeGeodeticSet_iff.mpr ⟨P, hP.mono ?_⟩
  rintro w (hw | ⟨y, hy, rfl⟩)
  · exact hw
  · have := y.isLt; omega

private lemma transport_bipartiteAssign_right_perm {n m : ℕ} (σ : Fin m ≃ Fin m)
    {S : Set (Fin m)}
    {P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v)}
    (hP : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
      (Set.range Sum.inl ∪ Sum.inr '' S) P)
    (hnone : ∀ y₁ y₂ : Fin m, P (Sum.inr y₁) (Sum.inr y₂) = none) :
    ∃ Q : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ Sum.inr '' (σ.symm '' S)) Q ∧
      ∀ y₁ y₂ : Fin m, Q (Sum.inr y₁) (Sum.inr y₂) = none := by
  let e : completeBipartiteGraph (Fin n) (Fin m) ≃g completeBipartiteGraph (Fin n) (Fin m) :=
    completeBipartiteGraphCongr (Equiv.refl (Fin n)) σ.symm
  let Q : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v) :=
    fun x y ↦ (P (e.symm x) (e.symm y)).map fun p ↦
      (p.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)
  refine ⟨Q, isStrongEdgeGeodeticAssign_iff.mpr ⟨fun x y ↦ ?_, fun x y q hq ↦ ?_, fun f hf ↦ ?_⟩,
    fun y₁ y₂ ↦ ?_⟩
  · dsimp only [Q]
    rw [hP.symm_map (e.symm x) (e.symm y), Option.map_map, Option.map_map]
    rcases P (e.symm x) (e.symm y) with _ | p <;> simp [Walk.reverse_map]
  · dsimp only [Q] at hq
    rw [Option.map_eq_some_iff] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hmem_im : ∀ z : Fin n ⊕ Fin m, e.symm z ∈ Set.range Sum.inl ∪ Sum.inr '' S →
        z ∈ Set.range Sum.inl ∪ Sum.inr '' (σ.symm '' S) := by
      rintro (x' | y') hmem
      · exact Or.inl ⟨x', rfl⟩
      · rcases hmem with ⟨x'', hx''⟩ | ⟨s, hs, hsy⟩
        · simp [e, completeBipartiteGraphCongr] at hx''
        · refine Or.inr ⟨σ.symm s, ⟨s, hs, rfl⟩, ?_⟩
          have hsy' : (Sum.inr s : Fin n ⊕ Fin m) = Sum.inr (σ y') := by
            simpa [e, completeBipartiteGraphCongr] using hsy
          simp [Sum.inr.inj hsy']
    refine ⟨hmem_im x (hP.mem_left hp), hmem_im y (hP.mem_right hp), ?_⟩
    have hmap : (p.map e.toHom).IsGeodesic := Walk.IsGeodesic.map_iso (hP.isGeodesic hp) e
    rw [Walk.isGeodesic_iff] at hmap ⊢
    simpa [e.apply_symm_apply] using hmap
  · induction f using Sym2.ind with
    | _ x y =>
      have hadj : (completeBipartiteGraph (Fin n) (Fin m)).Adj (e.symm x) (e.symm y) :=
        e.symm.map_adj_iff.mpr ((completeBipartiteGraph (Fin n) (Fin m)).mem_edgeSet.mp hf)
      obtain ⟨u, v, p, hp, hep⟩ :=
        hP.exists_mem_edges ((completeBipartiteGraph (Fin n) (Fin m)).mem_edgeSet.mpr hadj)
      have hcov : ∀ (x' y' : Fin n ⊕ Fin m), e.symm x' = u → e.symm y' = v →
          ∃ q, Q x' y' = some q ∧ s(x, y) ∈ q.edges := by
        rintro x' y' rfl rfl
        refine ⟨(p.map e.toHom).copy (e.apply_symm_apply x') (e.apply_symm_apply y'),
          by simp [Q, hp], ?_⟩
        rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
        exact ⟨s(e.symm x, e.symm y), hep, by simp [e.apply_symm_apply]⟩
      obtain ⟨q, hq, heq⟩ := hcov (e u) (e v) (e.symm_apply_apply u) (e.symm_apply_apply v)
      exact ⟨e u, e v, q, hq, heq⟩
  · dsimp only [Q]
    change (P (Sum.inr (σ y₁)) (Sum.inr (σ y₂))).map _ = none
    rw [hnone]; rfl

/-- Reusable assignment witness for `Set.range Sum.inl` with no right-to-right walks when
`(Even n ∧ m + 1 ≤ n) ∨ (Odd n ∧ m + 2 ≤ n)`. -/
theorem exists_bipartiteAssign_range_inl {n m : ℕ}
    (h : Even n ∧ m + 1 ≤ n ∨ Odd n ∧ m + 2 ≤ n) :
    ∃ P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl) P ∧
      ∀ y₁ y₂ : Fin m, P (Sum.inr y₁) (Sum.inr y₂) = none := by
  have hset : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (Set.range Sum.inl) := by
    rcases h with ⟨heven, hm1⟩ | ⟨hodd, hm2⟩
    · exact isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_even hm1 heven
    · exact isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_odd hm2 hodd
  obtain ⟨P, hP⟩ := isStrongEdgeGeodeticSet_iff.mp hset
  refine ⟨P, hP, fun y₁ y₂ ↦ ?_⟩
  cases hp : P (Sum.inr y₁) (Sum.inr y₂) with
  | none => rfl
  | some p => obtain ⟨x, hx⟩ := hP.mem_left hp; cases hx

/-- Reusable assignment witness for `Set.range Sum.inl ∪ {Sum.inr y₀}` (for any `y₀ : Fin m`) with
no right-to-right walks when `2 ≤ m`, `m ≤ n`, and `Even n ∨ m + 1 ≤ n`. -/
theorem exists_bipartiteAssign_range_inl_union_singleton {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (h : Even n ∨ m + 1 ≤ n) (y₀ : Fin m) :
    ∃ P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ {Sum.inr y₀}) P ∧
      ∀ y₁ y₂ : Fin m, P (Sum.inr y₁) (Sum.inr y₂) = none := by
  classical
  let ylast : Fin m := ⟨m - 1, by omega⟩
  let σ : Fin m ≃ Fin m := Equiv.swap y₀ ylast
  suffices ∃ P₀,
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ Sum.inr '' ({ylast} : Set (Fin m))) P₀ ∧
      ∀ y₁ y₂ : Fin m, P₀ (Sum.inr y₁) (Sum.inr y₂) = none by
    obtain ⟨P₀, hP₀, hnone⟩ := this
    obtain ⟨Q, hQ, hQnone⟩ := transport_bipartiteAssign_right_perm σ hP₀ hnone
    refine ⟨Q, hQ.mono ?_, hQnone⟩
    rintro w (hw | ⟨y, ⟨z, rfl : z = ylast, rfl⟩, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ?_; simp [σ]
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨P, hP, hnone⟩ := exists_evenBipartiteAssign (m := m) (hm.trans hmn) heven
    refine ⟨P, hP.mono ?_, hnone⟩
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨ylast, rfl, ?_⟩
      congr 1; ext; simp [ylast]; have := y.isLt; omega
  · have hm1 : m + 1 ≤ n := h.resolve_left (Nat.not_even_iff_odd.mpr hodd)
    obtain ⟨P, hP, hnone⟩ := exists_oddBipartiteAssign (m := m) (by omega) hodd
    refine ⟨P, hP.mono ?_, hnone⟩
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨ylast, rfl, ?_⟩
      congr 1; ext; simp [ylast]; have := y.isLt; omega

/-- Reusable assignment witness for `Set.range Sum.inl ∪ {Sum.inr y₀, Sum.inr y₁}` (for any
`y₀ ≠ y₁` in `Fin m`) with no right-to-right walks when `2 ≤ m ≤ n`. -/
theorem exists_bipartiteAssign_range_inl_union_pair {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {y₀ y₁ : Fin m} (hy : y₀ ≠ y₁) :
    ∃ P : ∀ u v : Fin n ⊕ Fin m, Option ((completeBipartiteGraph (Fin n) (Fin m)).Walk u v),
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ {Sum.inr y₀, Sum.inr y₁}) P ∧
      ∀ a b : Fin m, P (Sum.inr a) (Sum.inr b) = none := by
  classical
  let z₀ : Fin m := ⟨m - 2, by omega⟩
  let z₁ : Fin m := ⟨m - 1, by omega⟩
  have hz : z₀ ≠ z₁ := fun hc ↦ by have hv := congrArg Fin.val hc; simp [z₀, z₁] at hv; omega
  let σ₁ : Fin m ≃ Fin m := Equiv.swap y₁ z₁
  let σ₂ : Fin m ≃ Fin m := Equiv.swap (σ₁ y₀) z₀
  let σ : Fin m ≃ Fin m := σ₁.trans σ₂
  have hσ₁_y₀_ne : σ₁ y₀ ≠ z₁ := fun hc ↦
    hy (σ₁.injective (hc.trans (Equiv.swap_apply_left y₁ z₁).symm))
  have hσ_y₀ : σ.symm z₀ = y₀ := σ.injective (by simp [σ, σ₂])
  have hσ_y₁ : σ.symm z₁ = y₁ := σ.injective <| by
    have h2 : σ₂ z₁ = z₁ := Equiv.swap_apply_of_ne_of_ne hσ₁_y₀_ne.symm hz.symm
    simp [σ, σ₁, h2]
  suffices ∃ P₀,
      (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticAssign
        (Set.range Sum.inl ∪ Sum.inr '' ({z₀, z₁} : Set (Fin m))) P₀ ∧
      ∀ a b : Fin m, P₀ (Sum.inr a) (Sum.inr b) = none by
    obtain ⟨P₀, hP₀, hnone⟩ := this
    obtain ⟨Q, hQ, hQnone⟩ := transport_bipartiteAssign_right_perm σ hP₀ hnone
    refine ⟨Q, hQ.mono ?_, hQnone⟩
    rintro w (hw | ⟨y, ⟨z, hz_mem, rfl⟩, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ?_
      rcases hz_mem with rfl | rfl <;> simp [hσ_y₀, hσ_y₁]
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨P, hP, hnone⟩ := exists_evenBipartiteAssign (m := m) (hm.trans hmn) heven
    refine ⟨P, hP.mono ?_, hnone⟩
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨z₁, Or.inr rfl, ?_⟩
      congr 1; ext; simp [z₁]; have := y.isLt; omega
  · have hn : 3 ≤ n := by obtain ⟨t, ht⟩ := hodd; have := hm.trans hmn; omega
    obtain ⟨P, hP, hnone⟩ := exists_oddBipartiteAssign (m := m) hn hodd
    refine ⟨P, hP.mono ?_, hnone⟩
    rintro w (hw | ⟨y, hy, rfl⟩)
    · exact Or.inl hw
    · have hlt := y.isLt
      rcases (by omega : y.val = m - 2 ∨ y.val = m - 1) with h2 | h1
      · refine Or.inr ⟨z₀, Or.inl rfl, ?_⟩; congr 1; ext; exact h2.symm
      · refine Or.inr ⟨z₁, Or.inr rfl, ?_⟩; congr 1; ext; exact h1.symm

end RoundRobinAndUpperBounds

/-! ### 2. Strong Edge Geodetic Number of $K_{n, m}$ and Concrete Evaluations -/

section MainTheorem

private lemma sge_bipartite_le_of_finset_right {n m : ℕ} (R : Finset (Fin m))
    (hS : (completeBipartiteGraph (Fin n) (Fin m)).IsStrongEdgeGeodeticSet
      (Set.range Sum.inl ∪ Sum.inr '' (R : Set (Fin m)))) :
    (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum ≤ n + R.card := by
  let U : Finset (Fin n ⊕ Fin m) := Finset.univ.disjSum R
  have hcoe : (U : Set (Fin n ⊕ Fin m)) = Set.range Sum.inl ∪ Sum.inr '' (R : Set (Fin m)) := by
    ext (x | y) <;> simp [U]
  exact (strongEdgeGeodeticNum_le_card_of_isStrongEdgeGeodeticSet (hcoe.symm ▸ hS)).trans_eq
    (by simp [U])

/-- Exact strong edge geodetic number of `completeBipartiteGraph (Fin n) (Fin m)` for `2 ≤ m ≤ n`
with `n` even: `n + 1` when `n = m`, and `n` when `n ≠ m`. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_of_even {n m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (heven : Even n) :
    (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum =
      if n = m then n + 1 else n := by
  classical
  split_ifs with hnm
  · subst hnm
    exact le_antisymm
      (strongEdgeGeodeticNum_completeBipartiteGraph_self_le_of_even hm heven)
      (add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_self (by omega))
  · refine le_antisymm ?_ (le_strongEdgeGeodeticNum_completeBipartiteGraph (by omega))
    simpa using sge_bipartite_le_of_finset_right ∅ (by
      simpa using isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_even (by omega) heven)

/-- Exact strong edge geodetic number of `completeBipartiteGraph (Fin n) (Fin m)` for `2 ≤ m ≤ n`
with `n` odd: `n + 2` when `n = m`, `n + 1` when `n = m + 1`, and `n` when `m + 2 ≤ n`. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_of_odd {n m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) (hodd : Odd n) :
    (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum =
      if n = m then n + 2 else if n = m + 1 then n + 1 else n := by
  classical
  have hn3 : 3 ≤ n := by obtain ⟨t, ht⟩ := hodd; omega
  split_ifs with hnm hnm1
  · subst hnm
    let y₁ : Fin n := ⟨n - 2, by omega⟩
    let y₂ : Fin n := ⟨n - 1, by omega⟩
    have hyne : y₁ ≠ y₂ := fun h ↦ by have hv := congrArg Fin.val h; simp [y₁, y₂] at hv; omega
    have hle := sge_bipartite_le_of_finset_right ({y₁, y₂} : Finset (Fin n)) (by
      simpa [Set.image_pair] using
        isStrongEdgeGeodeticSet_completeBipartiteGraph_self_of_odd hn3 hodd)
    rw [Finset.card_pair hyne] at hle
    exact le_antisymm hle
      (add_two_le_strongEdgeGeodeticNum_completeBipartiteGraph_self_of_odd hn3 hodd)
  · have hle := sge_bipartite_le_of_finset_right ({(⟨m - 1, by omega⟩ : Fin m)} : Finset (Fin m))
      (by simpa using isStrongEdgeGeodeticSet_completeBipartiteGraph_sub_one_of_odd hm hnm1 hodd)
    have hm_eq : m = n - 1 := by omega
    subst hm_eq
    exact le_antisymm (by simpa using hle)
      (add_one_le_strongEdgeGeodeticNum_completeBipartiteGraph_sub_one_of_odd hn3 hodd)
  · refine le_antisymm ?_ (le_strongEdgeGeodeticNum_completeBipartiteGraph (by omega))
    simpa using sge_bipartite_le_of_finset_right ∅ (by
      simpa using isStrongEdgeGeodeticSet_completeBipartiteGraph_range_inl_of_odd (by omega) hodd)

/-- Unified formula for the strong edge geodetic number of
`completeBipartiteGraph (Fin n) (Fin m)` for all `2 ≤ m ≤ n`. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin m)).strongEdgeGeodeticNum =
      if Even n then (if n = m then n + 1 else n)
      else (if n = m then n + 2 else if n = m + 1 then n + 1 else n) := by
  by_cases heven : Even n
  · simp only [heven, ↓reduceIte]
    exact strongEdgeGeodeticNum_completeBipartiteGraph_of_even hm hmn heven
  · simp only [heven, ↓reduceIte]
    exact strongEdgeGeodeticNum_completeBipartiteGraph_of_odd hm hmn
      (Nat.not_even_iff_odd.mp heven)

/-- Concrete evaluation: $\mathrm{sg_e}(K_{2, 2}) = 3$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).strongEdgeGeodeticNum = 3 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{4, 2}) = 4$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_four_two :
    (completeBipartiteGraph (Fin 4) (Fin 2)).strongEdgeGeodeticNum = 4 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{6, 6}) = 7$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_six_six :
    (completeBipartiteGraph (Fin 6) (Fin 6)).strongEdgeGeodeticNum = 7 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{3, 3}) = 5$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).strongEdgeGeodeticNum = 5 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{3, 2}) = 4$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_three_two :
    (completeBipartiteGraph (Fin 3) (Fin 2)).strongEdgeGeodeticNum = 4 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

/-- Concrete evaluation: $\mathrm{sg_e}(K_{5, 3}) = 5$. -/
theorem strongEdgeGeodeticNum_completeBipartiteGraph_five_three :
    (completeBipartiteGraph (Fin 5) (Fin 3)).strongEdgeGeodeticNum = 5 := by
  rw [strongEdgeGeodeticNum_completeBipartiteGraph (by decide) (by decide)]; decide

end MainTheorem

end Papers.arxiv_2312_11199
