module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Mayer, Michael J. Moorman, Gabriel
   B. Quijano, Matthew C. Williams, "Counting Rotational Sets for Laminations of the Unit Disk
   from First Principles", arXiv:2309.11660, https://arxiv.org/abs/2309.11660v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11660.CountingTheorem
public import Papers.arxiv_2309_11660.MaximalSets

/-!
# Concrete Cubic Rabbit Examples and Laminations (`arXiv:2309.11660`)

Formalizes the concrete Section 3.3 cubic (`d = 3`, rotation number `1 / 3`) rotational orbits,
maximal two-orbit pairings, circle laminations, pullback laminations, closed-form count evaluations,
and the subset-versus-multiset counterexample for the placement collection $P$ from
Mayer–Moorman–Quijano–Williams, *Counting Rotational Sets for Laminations of the Unit Disk from
First Principles* (`arXiv:2309.11660v2`, `arXiv:2309.11660`), under standard Lean axioms.

## Main declarations

- `orbit012`, `orbit002`, `orbit112`: the three cubic rotation-number-`1 / 3` orbits
  `[_012, _120, _201] = {5/26, 15/26, 19/26}`, `[_002, _020, _200] = {2/26, 6/26, 18/26}`, and
  `[_112, _121, _211] = {14/26, 16/26, 22/26}`, together with `isRotationalOrbit_*` and periodic
  base-`3` itinerary characterizations `orbitItinerary_orbit*`.
- `isRotationalSet_orbit012_union_orbit002`, `isRotationalSet_orbit012_union_orbit112`,
  `not_isRotationalSet_three_orbits_sigma_three`,
  `not_isRotationalSet_orbit012_union_orbit002_union_orbit112`: `orbit012` pairs into a rotational
  hexagon with `orbit002` and with `orbit112`, whereas uniting all three orbits is impossible under
  `circleMulMap 3`.
- `card_maximalRotationalSetsContaining_orbit012`, `maximalRotationalSetsContaining_orbit012`,
  `containingRotationalSets_orbit012`: exhaustive identification of the `2` maximal rotational sets
  and `3` total rotational sets containing `orbit012`.
- `isCircleLamination_orbit012`, `isCircleLamination_orbit012_union_orbit002`,
  `isCircleLamination_orbit012_union_orbit112`, `exists_pullback_lamination_orbit012`,
  `exists_pullback_lamination_orbit012_union_orbit002`,
  `exists_pullback_lamination_orbit012_union_orbit112`: geodesic polygon circle laminations and
  principal-preimage pullback laminations for the three cubic rabbit configurations.
- `card_rotationalSets_three_one_three_one`, `card_rotationalSets_three_one_three_two`,
  `card_rotationalSets_four_one_two_two`, `subsetPlacements`,
  `card_rotationalSets_ne_subsetPlacements_example`: closed-form count evaluations and the
  `(d, p, q, k) = (4, 1, 2, 2)` counterexample (`9 ≠ 7`) distinguishing multiset placements from
  subset placements.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v2`):
  - Section 3.1 (Theorem 21 `\label{count}`, Lemma 22 subset-vs-multiset placement collection
    $P$): `subsetPlacements`, `card_rotationalSets_ne_subsetPlacements_example`,
    `card_rotationalSets_three_one_three_one`, `card_rotationalSets_three_one_three_two`,
    `card_rotationalSets_four_one_two_two`.
  - Section 3.2 & Section 3.3 (`\label{rabbits}`, cubic `1 / 3` orbits, pairings, and laminations):
    `orbit012`, `orbit002`, `orbit112`, `isRotationalSet_orbit012_union_orbit002`,
    `isRotationalSet_orbit012_union_orbit112`,
    `not_isRotationalSet_orbit012_union_orbit002_union_orbit112`,
    `maximalRotationalSetsContaining_orbit012`, `containingRotationalSets_orbit012`,
    `isCircleLamination_orbit012`, `isCircleLamination_orbit012_union_orbit002`,
    `isCircleLamination_orbit012_union_orbit112`.

## Formalization Notes

- In Section 3.1, the prose statement of Lemma 22 defines $P$ as the collection of *sets* of
  $d - 2$ gap labels in $\{0, \dots, qk\}$ meeting every nonzero congruence class modulo $k$,
  whereas valid rotational sets allow multiple non-principal zero-preimages in the same gap
  (multisets of size $d - 2$). At $(d, p, q, k) = (4, 1, 2, 2)$, $|\mathcal{B}| = 9$ while the
  literal subset collection has cardinality $7$ (`card_rotationalSets_ne_subsetPlacements_example`);
  see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Function Set

section CubicRabbitOrbits

/-- The cubic rotational orbit `[_012, _120, _201] = {5/26, 15/26, 19/26}` of rotation number
`1 / 3` under `circleMulMap 3`. -/
noncomputable def orbit012 : Finset UnitAddCircle :=
  {((5 / 26 : ℝ) : UnitAddCircle), ((15 / 26 : ℝ) : UnitAddCircle),
    ((19 / 26 : ℝ) : UnitAddCircle)}

/-- Definitional unfolding of `orbit012`. -/
lemma orbit012_def :
    orbit012 =
      {((5 / 26 : ℝ) : UnitAddCircle), ((15 / 26 : ℝ) : UnitAddCircle),
        ((19 / 26 : ℝ) : UnitAddCircle)} := by rfl

/-- The cubic rotational orbit `[_002, _020, _200] = {2/26, 6/26, 18/26}` of rotation number
`1 / 3` under `circleMulMap 3`. -/
noncomputable def orbit002 : Finset UnitAddCircle :=
  {((2 / 26 : ℝ) : UnitAddCircle), ((6 / 26 : ℝ) : UnitAddCircle),
    ((18 / 26 : ℝ) : UnitAddCircle)}

/-- Definitional unfolding of `orbit002`. -/
lemma orbit002_def :
    orbit002 =
      {((2 / 26 : ℝ) : UnitAddCircle), ((6 / 26 : ℝ) : UnitAddCircle),
        ((18 / 26 : ℝ) : UnitAddCircle)} := by rfl

/-- The cubic rotational orbit `[_112, _121, _211] = {14/26, 16/26, 22/26}` of rotation number
`1 / 3` under `circleMulMap 3`. -/
noncomputable def orbit112 : Finset UnitAddCircle :=
  {((14 / 26 : ℝ) : UnitAddCircle), ((16 / 26 : ℝ) : UnitAddCircle),
    ((22 / 26 : ℝ) : UnitAddCircle)}

/-- Definitional unfolding of `orbit112`. -/
lemma orbit112_def :
    orbit112 =
      {((14 / 26 : ℝ) : UnitAddCircle), ((16 / 26 : ℝ) : UnitAddCircle),
        ((22 / 26 : ℝ) : UnitAddCircle)} := by rfl

/-- Nonemptiness of `orbit012`. -/
theorem orbit012_nonempty : orbit012.Nonempty := by
  rw [orbit012_def]; exact Finset.insert_nonempty _ _

/-- Nonemptiness of `orbit002`. -/
theorem orbit002_nonempty : orbit002.Nonempty := by
  rw [orbit002_def]; exact Finset.insert_nonempty _ _

/-- Nonemptiness of `orbit112`. -/
theorem orbit112_nonempty : orbit112.Nonempty := by
  rw [orbit112_def]; exact Finset.insert_nonempty _ _

private lemma cumDigit_singleton {p q k : ℕ} (g₀ : Fin (q * k + 1)) (j : Fin (q * k)) :
    cumDigit p q k (g₀ ::ₛ Sym.nil : Sym (Fin (q * k + 1)) 1) j =
      (if g₀.1 ≤ j.1 then 1 else 0) + if (q - p % q) * k ≤ j.1 then 1 else 0 := by
  rw [cumDigit_eq_card_filter, principalGapIndex_def]
  congr 1
  simp only [Sym.coe_cons, Sym.coe_nil, Multiset.filter_cons, Multiset.filter_zero]
  split_ifs <;> simp

private lemma placementPoint_three_singleton {k : ℕ}
    (g₀ : Fin (3 * k + 1)) (j : Fin (3 * k)) :
    placementPoint 3 1 3 k (g₀ ::ₛ Sym.nil : Sym (Fin (3 * k + 1)) (3 - 2)) j =
      ((((((if g₀.1 ≤ j.1 then 1 else 0) + if 2 * k ≤ j.1 then 1 else 0 : ℕ) : ℝ) * 9 +
          (((if g₀.1 ≤ (j.1 + k) % (3 * k) then 1 else 0) +
              if 2 * k ≤ (j.1 + k) % (3 * k) then 1 else 0 : ℕ) : ℝ) * 3 +
          (((if g₀.1 ≤ (j.1 + 2 * k) % (3 * k) then 1 else 0) +
              if 2 * k ≤ (j.1 + 2 * k) % (3 * k) then 1 else 0 : ℕ) : ℝ)) / 26 : ℝ) :
        UnitAddCircle) := by
  rw [placementPoint_def, placementPointReal_def]
  congr 1
  have hr : Finset.range 3 = {0, 1, 2} := by decide
  rw [hr, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hj0 : (j.1 + 0 * (1 * k)) % (3 * k) = j.1 := by simp [Nat.mod_eq_of_lt j.isLt]
  have hj1 : (j.1 + 1 * (1 * k)) % (3 * k) = (j.1 + k) % (3 * k) := by simp
  have hj2 : (j.1 + 2 * (1 * k)) % (3 * k) = (j.1 + 2 * k) % (3 * k) := by simp
  have hsub : 3 - 1 % 3 = 2 := by decide
  have hc0 := cumDigit_singleton (p := 1) (q := 3) (k := k) g₀ j
  have hc1 := cumDigit_singleton (p := 1) (q := 3) (k := k) g₀
    ⟨(j.1 + k) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩
  have hc2 := cumDigit_singleton (p := 1) (q := 3) (k := k) g₀
    ⟨(j.1 + 2 * k) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩
  rw [hsub] at hc0 hc1 hc2
  have heq0 : (⟨(j.1 + 0 * (1 * k)) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩ : Fin (3 * k)) = j :=
    Fin.ext hj0
  have heq1 : (⟨(j.1 + 1 * (1 * k)) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩ : Fin (3 * k)) =
      ⟨(j.1 + k) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩ := Fin.ext hj1
  have heq2 : (⟨(j.1 + 2 * (1 * k)) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩ : Fin (3 * k)) =
      ⟨(j.1 + 2 * k) % (3 * k), Nat.mod_lt _ (Fin.pos j)⟩ := Fin.ext hj2
  rw [heq0, heq1, heq2, hc0, hc1, hc2]
  norm_num
  ring

/-- Reconstruction of `orbit012` from the single non-principal preimage placement at gap `1`. -/
theorem placementToRotationalSet_orbit012 :
    placementToRotationalSet 3 1 3 1 ((1 : Fin 4) ::ₛ Sym.nil) = orbit012 := by
  rw [placementToRotationalSet_def, orbit012_def]
  have huniv : (Finset.univ : Finset (Fin (3 * 1))) = {0, 1, 2} := by decide
  rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [placementPoint_three_singleton]
  norm_num

/-- Reconstruction of `orbit002` from the single non-principal preimage placement at gap `2`. -/
theorem placementToRotationalSet_orbit002 :
    placementToRotationalSet 3 1 3 1 ((2 : Fin 4) ::ₛ Sym.nil) = orbit002 := by
  rw [placementToRotationalSet_def, orbit002_def]
  have huniv : (Finset.univ : Finset (Fin (3 * 1))) = {0, 1, 2} := by decide
  rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [placementPoint_three_singleton]
  norm_num

/-- Reconstruction of `orbit112` from the single non-principal preimage placement at gap `0`. -/
theorem placementToRotationalSet_orbit112 :
    placementToRotationalSet 3 1 3 1 ((0 : Fin 4) ::ₛ Sym.nil) = orbit112 := by
  rw [placementToRotationalSet_def, orbit112_def]
  have huniv : (Finset.univ : Finset (Fin (3 * 1))) = {0, 1, 2} := by decide
  rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  simp only [placementPoint_three_singleton]
  norm_num

private lemma singleton_mem_validPlacements_one (g : Fin 4) :
    (g ::ₛ Sym.nil : Sym (Fin (3 * 1 + 1)) (3 - 2)) ∈ validPlacements 3 3 1 := by
  rw [mem_validPlacements_iff]
  intro r hr
  exact absurd (Fin.val_eq_zero r) hr

/-- `orbit012` is a rotational periodic orbit of degree `3` and rotation number `1 / 3`. -/
theorem isRotationalOrbit_orbit012 : IsRotationalOrbit 3 1 3 orbit012 := by
  rw [orbit012_def]
  exact isRotationalOrbit_five_div_twenty_six

/-- `orbit002` is a rotational periodic orbit of degree `3` and rotation number `1 / 3`. -/
theorem isRotationalOrbit_orbit002 : IsRotationalOrbit 3 1 3 orbit002 := by
  rw [← mem_rotationalSets_one_iff, ← placementToRotationalSet_orbit002]
  exact placementToRotationalSet_mem_rotationalSets (by omega) (by omega) (by omega) (by decide)
    (singleton_mem_validPlacements_one 2)

/-- `orbit112` is a rotational periodic orbit of degree `3` and rotation number `1 / 3`. -/
theorem isRotationalOrbit_orbit112 : IsRotationalOrbit 3 1 3 orbit112 := by
  rw [← mem_rotationalSets_one_iff, ← placementToRotationalSet_orbit112]
  exact placementToRotationalSet_mem_rotationalSets (by omega) (by omega) (by omega) (by decide)
    (singleton_mem_validPlacements_one 0)

private lemma iterate_circleMulMap_placementPoint {d p q k : ℕ} (hd : 1 < d) (hq : 0 < q)
    (s : Sym (Fin (q * k + 1)) (d - 2)) (j : Fin (q * k)) (n : ℕ) :
    (circleMulMap d)^[n] (placementPoint d p q k s j) =
      placementPoint d p q k s ⟨(j.1 + n * (p * k)) % (q * k), Nat.mod_lt _ (Fin.pos j)⟩ := by
  induction n with
  | zero => exact congrArg (placementPoint d p q k s) (Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt]))
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, circleMulMap_placementPoint hd hq]
    exact congrArg (placementPoint d p q k s) (Fin.ext (by
      simp only [Nat.mod_add_mod, Nat.succ_mul]; ring_nf))

private lemma orbitItinerary_placementToRotationalSet_one (g₀ : Fin 4) (O : Finset UnitAddCircle)
    (hO_eq : placementToRotationalSet 3 1 3 1 (g₀ ::ₛ Sym.nil) = O) (hO : O.Nonempty) (n : ℕ) :
    orbitItinerary 3 O hO n =
      (if g₀.1 ≤ n % 3 then 1 else 0) + if 2 ≤ n % 3 then 1 else 0 := by
  subst hO_eq
  have hs := singleton_mem_validPlacements_one g₀
  rw [orbitItinerary_def,
    spatialPoint_placementToRotationalSet (by omega) (by omega) (by omega) (by decide) hs,
    baseItinerary_def]
  dsimp only
  rw [iterate_circleMulMap_placementPoint (by omega) (by omega),
    baseDigit_placementPoint (by omega) (by omega) (by omega) (by decide), cumDigit_singleton]
  have hmod : (0 + n * (1 * 1)) % (3 * 1) = n % 3 := by simp
  have hsub : (3 - 1 % 3) * 1 = 2 := by decide
  simp only [hmod, hsub]

/-- Base-`3` itinerary of `orbit012` is `_012` (`n % 3`). -/
theorem orbitItinerary_orbit012 (n : ℕ) :
    orbitItinerary 3 orbit012 orbit012_nonempty n = n % 3 := by
  rw [orbitItinerary_placementToRotationalSet_one 1 orbit012 placementToRotationalSet_orbit012]
  have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  rw [h1]
  have hm : n % 3 < 3 := Nat.mod_lt n (by omega)
  interval_cases n % 3 <;> decide

/-- Base-`3` itinerary of `orbit002` is `_002` (`2` when `n % 3 = 2`, else `0`). -/
theorem orbitItinerary_orbit002 (n : ℕ) :
    orbitItinerary 3 orbit002 orbit002_nonempty n = if n % 3 = 2 then 2 else 0 := by
  rw [orbitItinerary_placementToRotationalSet_one 2 orbit002 placementToRotationalSet_orbit002]
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  rw [h2]
  have hm : n % 3 < 3 := Nat.mod_lt n (by omega)
  interval_cases n % 3 <;> decide

/-- Base-`3` itinerary of `orbit112` is `_112` (`2` when `n % 3 = 2`, else `1`). -/
theorem orbitItinerary_orbit112 (n : ℕ) :
    orbitItinerary 3 orbit112 orbit112_nonempty n = if n % 3 = 2 then 2 else 1 := by
  rw [orbitItinerary_placementToRotationalSet_one 0 orbit112 placementToRotationalSet_orbit112]
  have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  rw [h0]
  have hm : n % 3 < 3 := Nat.mod_lt n (by omega)
  interval_cases n % 3 <;> decide

end CubicRabbitOrbits

section CubicRabbitPairingsAndLaminations

private lemma odd_singleton_mem_validPlacements_two {g : Fin 7} (hg : g.1 % 2 = 1) :
    (g ::ₛ Sym.nil : Sym (Fin (3 * 2 + 1)) (3 - 2)) ∈ validPlacements 3 3 2 := by
  rw [mem_validPlacements_iff]
  intro r hr
  have hr1 : r.1 = 1 := by have := r.isLt; omega
  exact ⟨g, Sym.mem_cons_self _ _, hg.trans hr1.symm⟩

/-- Reconstruction of the two-orbit rotational set `orbit012 ∪ orbit002` from gap `3 : Fin 7`. -/
theorem placementToRotationalSet_orbit012_union_orbit002 :
    placementToRotationalSet 3 1 3 2 ((3 : Fin 7) ::ₛ Sym.nil) = orbit012 ∪ orbit002 := by
  rw [placementToRotationalSet_def, orbit012_def, orbit002_def]
  have huniv : (Finset.univ : Finset (Fin (3 * 2))) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  repeat rw [Finset.image_insert]
  rw [Finset.image_singleton]
  simp only [placementPoint_three_singleton]
  norm_num
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Reconstruction of the two-orbit rotational set `orbit012 ∪ orbit112` from gap `1 : Fin 7`. -/
theorem placementToRotationalSet_orbit012_union_orbit112 :
    placementToRotationalSet 3 1 3 2 ((1 : Fin 7) ::ₛ Sym.nil) = orbit012 ∪ orbit112 := by
  rw [placementToRotationalSet_def, orbit012_def, orbit112_def]
  have huniv : (Finset.univ : Finset (Fin (3 * 2))) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  repeat rw [Finset.image_insert]
  rw [Finset.image_singleton]
  simp only [placementPoint_three_singleton]
  norm_num
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- `orbit012 ∪ orbit002` is a two-orbit rotational set of degree `3` and rotation number
`1 / 3`. -/
theorem isRotationalSet_orbit012_union_orbit002 :
    IsRotationalSet 3 1 3 2 (orbit012 ∪ orbit002) := by
  rw [← mem_rotationalSets_iff, ← placementToRotationalSet_orbit012_union_orbit002]
  exact placementToRotationalSet_mem_rotationalSets (by omega) (by omega) (by omega) (by decide)
    (odd_singleton_mem_validPlacements_two (by decide))

/-- `orbit012 ∪ orbit112` is a two-orbit rotational set of degree `3` and rotation number
`1 / 3`. -/
theorem isRotationalSet_orbit012_union_orbit112 :
    IsRotationalSet 3 1 3 2 (orbit012 ∪ orbit112) := by
  rw [← mem_rotationalSets_iff, ← placementToRotationalSet_orbit012_union_orbit112]
  exact placementToRotationalSet_mem_rotationalSets (by omega) (by omega) (by omega) (by decide)
    (odd_singleton_mem_validPlacements_two (by decide))

/-- No rotational set for `circleMulMap 3` can contain `3` orbits. -/
theorem not_isRotationalSet_three_orbits_sigma_three (p q : ℕ) (P : Finset UnitAddCircle) :
    ¬ IsRotationalSet 3 p q 3 P := fun h ↦ by
  have hk := h.orbits_le_pred_degree
  omega

/-- Uniting all three cubic `1 / 3` orbits `orbit012 ∪ orbit002 ∪ orbit112` cannot form a
rotational set for `circleMulMap 3` for any rotation number or orbit count. -/
theorem not_isRotationalSet_orbit012_union_orbit002_union_orbit112 :
    ¬ ∃ p q k, IsRotationalSet 3 p q k (orbit012 ∪ orbit002 ∪ orbit112) := by
  rintro ⟨p, q, k, hP⟩
  have hsub : orbit012 ⊆ orbit012 ∪ orbit002 ∪ orbit112 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨rfl, _, _, hk⟩ :=
    eq_period_and_mod_of_isRotationalOrbit_subset isRotationalOrbit_orbit012 hP hsub
  have hle : (orbit012 ∪ orbit002 ∪ orbit112).card ≤ 6 := by
    rw [hP.card_eq]; omega
  have hdisj : Disjoint (orbit012 ∪ orbit002) orbit112 := by
    rw [orbit012_def, orbit002_def, orbit112_def]
    refine Finset.disjoint_right.mpr fun x hx hmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hx with rfl | rfl | rfl <;> rcases hmem with (h | h | h) | (h | h | h)
    all_goals
      have hc := congrArg UnitAddCircle.coord h
      rw [UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩,
        UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩] at hc
      norm_num at hc
  have hc1 : (orbit012 ∪ orbit002).card = 6 := isRotationalSet_orbit012_union_orbit002.card_eq
  have hc2 : orbit112.card = 3 := ((isRotationalOrbit_iff 3 1 3 orbit112).mp
    isRotationalOrbit_orbit112).2.2.2.2.1
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  omega

/-- Closed-form evaluation showing `orbit012` is contained in exactly `2` maximal rotational sets
for `circleMulMap 3`. -/
theorem card_maximalRotationalSetsContaining_orbit012 :
    (maximalRotationalSetsContaining 3 1 3 orbit012).card = 2 := by
  rw [card_maximalRotationalSetsContaining_eq_factorial_div isRotationalOrbit_orbit012]
  have hmem : orbit012 ∈ rotationalSets 3 1 3 1 :=
    (mem_rotationalSets_one_iff 3 1 3 orbit012).mpr isRotationalOrbit_orbit012
  have hrot : rotationalSetToPlacement 3 1 3 1 orbit012 = (1 : Fin 4) ::ₛ Sym.nil := by
    have h1 := rotationalSetToPlacement_placementToRotationalSet (d := 3) (p := 1) (q := 3) (k := 1)
      (by omega) (by omega) (by omega) (by decide) (singleton_mem_validPlacements_one 1)
    rwa [placementToRotationalSet_orbit012] at h1
  have hcardO : orbit012.card = 3 :=
    ((isRotationalOrbit_iff 3 1 3 orbit012).mp isRotationalOrbit_orbit012).2.2.2.2.1
  have hadj : ∀ i : ℕ, i < 3 →
      orbitAdjDigit 3 1 3 orbit012 i = if 1 ≤ i then 1 else 0 := fun i hi ↦ by
    rw [orbitAdjDigit_def, orbitDigit_of_lt 3 orbit012 (hcardO ▸ hi),
      ← cumDigit_rotationalSetToPlacement_eq hmem ⟨i, by omega⟩, hrot, cumDigit_singleton]
    have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    simp only [h1]
    interval_cases i <;> norm_num
  have hg0 : orbitDigitGap 3 1 3 orbit012 0 = 0 := by
    rw [orbitDigitGap_zero (by omega), hadj 0 (by omega)]; decide
  have hg1 : orbitDigitGap 3 1 3 orbit012 1 = 1 := by
    rw [orbitDigitGap_of_pos_of_lt _ (by omega) (by omega), hadj 1 (by omega), hadj 0 (by omega)]
    decide
  have hg2 : orbitDigitGap 3 1 3 orbit012 2 = 0 := by
    rw [orbitDigitGap_of_pos_of_lt _ (by omega) (by omega), hadj 2 (by omega), hadj 1 (by omega)]
    decide
  have hg3 : orbitDigitGap 3 1 3 orbit012 3 = 0 := by
    rw [orbitDigitGap_period (by omega)]; change 3 - 2 - orbitAdjDigit 3 1 3 orbit012 2 = 0
    rw [hadj 2 (by omega)]; decide
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.prod_insert (by decide), Finset.prod_singleton, hg0, hg1, hg2, hg3]
  decide

private lemma orbit012_union_orbit002_ne_orbit112 :
    (orbit012 ∪ orbit002 : Finset UnitAddCircle) ≠ orbit012 ∪ orbit112 := by
  intro heq
  have hmem : ((2 / 26 : ℝ) : UnitAddCircle) ∈ orbit012 ∪ orbit002 := by
    rw [orbit002_def]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  rw [heq, orbit012_def, orbit112_def] at hmem
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with (h | h | h) | (h | h | h)
  all_goals
    have hc := congrArg UnitAddCircle.coord h
    rw [UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩,
      UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩] at hc
    norm_num at hc

/-- Exhaustive identification of the maximal rotational sets for `circleMulMap 3` containing
`orbit012`: `{orbit012 ∪ orbit002, orbit012 ∪ orbit112}`. -/
theorem maximalRotationalSetsContaining_orbit012 :
    maximalRotationalSetsContaining 3 1 3 orbit012 =
      {orbit012 ∪ orbit002, orbit012 ∪ orbit112} := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun P hP ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [mem_maximalRotationalSetsContaining_iff]
    rcases hP with rfl | rfl
    · exact ⟨(mem_rotationalSets_iff 3 1 3 2 _).mpr isRotationalSet_orbit012_union_orbit002,
        Finset.subset_union_left⟩
    · exact ⟨(mem_rotationalSets_iff 3 1 3 2 _).mpr isRotationalSet_orbit012_union_orbit112,
        Finset.subset_union_left⟩
  · have hnot : orbit012 ∪ orbit002 ∉ ({orbit012 ∪ orbit112} : Finset (Finset UnitAddCircle)) :=
      Finset.notMem_singleton.mpr orbit012_union_orbit002_ne_orbit112
    rw [card_maximalRotationalSetsContaining_orbit012, Finset.card_insert_of_notMem hnot,
      Finset.card_singleton]

/-- Exhaustive identification of all rotational sets for `circleMulMap 3` containing `orbit012`. -/
theorem containingRotationalSets_orbit012 :
    containingRotationalSets 3 1 3 orbit012 =
      {orbit012, orbit012 ∪ orbit002, orbit012 ∪ orbit112} := by
  classical
  have hk1 : containingRotationalSetsAt 3 1 3 1 orbit012 = {orbit012} := by
    ext P
    rw [mem_containingRotationalSetsAt_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hPr, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hcardP : P.card = 3 := ((mem_rotationalSets_iff 3 1 3 1 P).mp hPr).card_eq
      have hcardO : orbit012.card = 3 :=
        ((isRotationalOrbit_iff 3 1 3 orbit012).mp isRotationalOrbit_orbit012).2.2.2.2.1
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · subst h
      exact ⟨(mem_rotationalSets_one_iff 3 1 3 orbit012).mpr isRotationalOrbit_orbit012,
        Finset.Subset.refl _⟩
  rw [containingRotationalSets_def]
  have hicc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  ext P
  simp only [Finset.mem_insert, Finset.mem_singleton]
  convert Finset.mem_biUnion.trans ?_ using 2
  rw [hicc]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [hk1, ← maximalRotationalSetsContaining_def, maximalRotationalSetsContaining_orbit012]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- The convex-hull boundary of `orbit012` (rotational triangle) is a circle lamination. -/
theorem isCircleLamination_orbit012 :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary (orbit012 : Set UnitAddCircle)) :=
  isCircleLamination_convexHullBoundary_of_isRotationalSet
    (isRotationalSet_one_iff_isRotationalOrbit.mpr isRotationalOrbit_orbit012)

/-- The convex-hull boundary of `orbit012 ∪ orbit002` (rotational hexagon) is a circle
lamination. -/
theorem isCircleLamination_orbit012_union_orbit002 :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary
        ((orbit012 ∪ orbit002 : Finset UnitAddCircle) : Set UnitAddCircle)) :=
  isCircleLamination_convexHullBoundary_of_isRotationalSet isRotationalSet_orbit012_union_orbit002

/-- The convex-hull boundary of `orbit012 ∪ orbit112` (rotational hexagon) is a circle
lamination. -/
theorem isCircleLamination_orbit012_union_orbit112 :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary
        ((orbit012 ∪ orbit112 : Finset UnitAddCircle) : Set UnitAddCircle)) :=
  isCircleLamination_convexHullBoundary_of_isRotationalSet isRotationalSet_orbit012_union_orbit112

/-- Existence of a non-crossing principal-preimage pullback lamination for `orbit012`. -/
theorem exists_pullback_lamination_orbit012 :
    ∃ (P' : Finset UnitAddCircle) (U : Set UnitAddCircle),
      IsPrincipalPreimageSubset 3 orbit012 P' U ∧
        Order.Circular.IsCircleLamination
          (Order.Circular.convexHullBoundary (orbit012 : Set UnitAddCircle) ∪
            Order.Circular.convexHullBoundary (P' : Set UnitAddCircle)) := by
  have hP := isRotationalSet_one_iff_isRotationalOrbit.mpr isRotationalOrbit_orbit012
  obtain ⟨P', U, hsub⟩ := hP.exists_isPrincipalPreimageSubset
  exact ⟨P', U, hsub, isCircleLamination_convexHullBoundary_union_of_isPrincipalPreimageSubset hsub⟩

/-- Existence of a non-crossing principal-preimage pullback lamination for
`orbit012 ∪ orbit002`. -/
theorem exists_pullback_lamination_orbit012_union_orbit002 :
    ∃ (P' : Finset UnitAddCircle) (U : Set UnitAddCircle),
      IsPrincipalPreimageSubset 3 (orbit012 ∪ orbit002) P' U ∧
        Order.Circular.IsCircleLamination
          (Order.Circular.convexHullBoundary
              ((orbit012 ∪ orbit002 : Finset UnitAddCircle) : Set UnitAddCircle) ∪
            Order.Circular.convexHullBoundary (P' : Set UnitAddCircle)) := by
  obtain ⟨P', U, hsub⟩ := isRotationalSet_orbit012_union_orbit002.exists_isPrincipalPreimageSubset
  exact ⟨P', U, hsub, isCircleLamination_convexHullBoundary_union_of_isPrincipalPreimageSubset hsub⟩

/-- Existence of a non-crossing principal-preimage pullback lamination for
`orbit012 ∪ orbit112`. -/
theorem exists_pullback_lamination_orbit012_union_orbit112 :
    ∃ (P' : Finset UnitAddCircle) (U : Set UnitAddCircle),
      IsPrincipalPreimageSubset 3 (orbit012 ∪ orbit112) P' U ∧
        Order.Circular.IsCircleLamination
          (Order.Circular.convexHullBoundary
              ((orbit012 ∪ orbit112 : Finset UnitAddCircle) : Set UnitAddCircle) ∪
            Order.Circular.convexHullBoundary (P' : Set UnitAddCircle)) := by
  obtain ⟨P', U, hsub⟩ := isRotationalSet_orbit012_union_orbit112.exists_isPrincipalPreimageSubset
  exact ⟨P', U, hsub, isCircleLamination_convexHullBoundary_union_of_isPrincipalPreimageSubset hsub⟩

end CubicRabbitPairingsAndLaminations

section ConcreteCountsAndSubsetCounterexample

/-- There are `4` rotational orbits (`k = 1`) of rotation number `1 / 3` for `circleMulMap 3`. -/
theorem card_rotationalSets_three_one_three_one :
    (rotationalSets 3 1 3 1).card = 4 := by
  have hc : ((rotationalSets 3 1 3 1).card : ℤ) = 4 :=
    (card_rotationalSets (by omega) (by omega) (by omega) (by decide)).trans
      (by rw [maxIntraSupport_eq_min]; decide)
  exact_mod_cast hc

/-- There are `3` two-orbit rotational sets (`k = 2`) of rotation number `1 / 3` for
`circleMulMap 3`. -/
theorem card_rotationalSets_three_one_three_two :
    (rotationalSets 3 1 3 2).card = 3 := by
  have hc : ((rotationalSets 3 1 3 2).card : ℤ) = 3 :=
    (card_rotationalSets (by omega) (by omega) (by omega) (by decide)).trans
      (by rw [maxIntraSupport_eq_min]; decide)
  exact_mod_cast hc

/-- There are `9` two-orbit rotational sets (`k = 2`) of rotation number `1 / 2` for
`circleMulMap 4`. -/
theorem card_rotationalSets_four_one_two_two :
    (rotationalSets 4 1 2 2).card = 9 := by
  have hc : ((rotationalSets 4 1 2 2).card : ℤ) = 9 :=
    (card_rotationalSets (by omega) (by omega) (by omega) (by decide)).trans
      (by rw [maxIntraSupport_eq_min]; decide)
  exact_mod_cast hc

/-- Literal subset-valued placement collection of size-`(d - 2)` subsets of `Fin (q * k + 1)`
meeting every nonzero congruence class modulo `k`. -/
def subsetPlacements (d q k : ℕ) : Finset (Finset (Fin (q * k + 1))) :=
  ((Finset.univ : Finset (Fin (q * k + 1))).powersetCard (d - 2)).filter
    (fun s ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1)

/-- Definitional unfolding of `subsetPlacements`. -/
lemma subsetPlacements_def (d q k : ℕ) :
    subsetPlacements d q k =
      ((Finset.univ : Finset (Fin (q * k + 1))).powersetCard (d - 2)).filter
        (fun s ↦ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1) := by rfl

/-- Membership characterization for `subsetPlacements`. -/
@[simp, grind =] lemma mem_subsetPlacements_iff {d q k : ℕ} (s : Finset (Fin (q * k + 1))) :
    s ∈ subsetPlacements d q k ↔
      s.card = d - 2 ∧ ∀ r : Fin k, r.1 ≠ 0 → ∃ g ∈ s, g.1 % k = r.1 := by
  simp [subsetPlacements_def, Finset.mem_powersetCard]

/-- At `(d, p, q, k) = (4, 1, 2, 2)`, `(rotationalSets 4 1 2 2).card = 9` whereas the literal
subset placement collection `subsetPlacements 4 2 2` has cardinality `7 ≠ 9`, because the two
duplicate intra-group placements `{1, 1}` and `{3, 3}` are multisets rather than subsets. -/
theorem card_rotationalSets_ne_subsetPlacements_example :
    (rotationalSets 4 1 2 2).card = 9 ∧
      (subsetPlacements 4 2 2).card = 7 ∧
      (rotationalSets 4 1 2 2).card ≠ (subsetPlacements 4 2 2).card := by
  have hr := card_rotationalSets_four_one_two_two
  have hs : (subsetPlacements 4 2 2).card = 7 := by
    rw [subsetPlacements_def]
    decide
  exact ⟨hr, hs, by omega⟩

end ConcreteCountsAndSubsetCounterexample

end Papers.arxiv_2309_11660
