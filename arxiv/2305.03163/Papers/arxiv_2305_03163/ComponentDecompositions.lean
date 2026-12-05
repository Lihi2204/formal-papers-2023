module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.InvariantDecompositions
public import Papers.arxiv_2305_03163.ProductAndCycle

import Mathlib.Tactic.FinCases

/-!
# Isosceles-Free and Isosceles-Generated Component Decompositions

Formalizes the decompositions into isosceles-free and isosceles-generated components, the
four-cycle example $C_4$, and basic properties from Section 5 of Christian Bargetz, Adam Bartoš,
Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1133–1260) under standard Lean axioms.

## Main declarations

- Isosceles-free decomposition: `isoFreeSetoid`,
  `isInvariantSetoid_isoFreeSetoid`, `isoFreeSetoid_iff`,
  `isIsoscelesFree_equivClass_isoFreeSetoid`, `isUltrahomogeneous_equivClass_isoFreeSetoid`,
  `equivClass_isoFreeSetoid_isometryEquiv`.
- $C_4$ example (`main.tex` lines 1147–1153): `singletonDistSet_cycleSpace4`,
  `fintype_card_quotient_isoFreeSetoid_cycleSpace4`,
  `natCard_quotient_isoFreeSetoid_cycleSpace4`,
  `natCard_autFixSubgroup_isoFreeSetoid_cycleSpace4`,
  `natCard_aut_equivClass_isoFreeSetoid_cycleSpace4`,
  `surjective_componentRestrictHom_isoFreeSetoid_cycleSpace4`,
  `not_injective_componentRestrictHom_isoFreeSetoid_cycleSpace4`.
- Isosceles-generated decomposition (`\label{thm:iso-generated}`,
  `\label{itm:unique}`–`\label{itm:Abelian}`): `isoGenSetoid`, `Isometry.isoGenSetoid_map`,
  `isInvariantSetoid_isoGenSetoid`, `IsIsoscelesGenerated`, `isIsoscelesGenerated_def`,
  `isoGenSetoid_iff`, `exists_ne_dist_eq_iff_not_mem_singletonDistSet`,
  `mem_singletonDistSet_of_ne_isoGenSetoid`, `equivClass_isoGenSetoid_isometryEquiv`,
  `isHomogeneousOfDegree_equivClass_isoGenSetoid`,
  `isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen`,
  `aut_mem_autFixSubgroup_or_moves_all_sq_one`,
  `injective_componentRestrictHom_isoGenSetoid`, `conj_autFixSubgroup_eq_inv_isoGenSetoid`,
  `isBoolean_of_three_isoGen_components`, `autFixSubgroup_comm_of_nontrivial_isoGen`,
  `isIsoscelesGenerated_iff_forall_rel`, `isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid`.

## Source correspondence

- `\label{thm:isosceles-free-decomposition}` (`main.tex` lines 1133–1143): `isoFreeSetoid`,
  `isInvariantSetoid_isoFreeSetoid`, `isIsoscelesFree_equivClass_isoFreeSetoid`,
  `isUltrahomogeneous_equivClass_isoFreeSetoid`, `equivClass_isoFreeSetoid_isometryEquiv`.
- $C_4$ example (`main.tex` lines 1147–1153): `singletonDistSet_cycleSpace4`,
  `natCard_quotient_isoFreeSetoid_cycleSpace4`,
  `natCard_autFixSubgroup_isoFreeSetoid_cycleSpace4`,
  `natCard_aut_equivClass_isoFreeSetoid_cycleSpace4`,
  `surjective_componentRestrictHom_isoFreeSetoid_cycleSpace4`,
  `not_injective_componentRestrictHom_isoFreeSetoid_cycleSpace4`.
- `\label{thm:iso-generated}` (`main.tex` lines 1157–1224): `isoGenSetoid` through
  `autFixSubgroup_comm_of_nontrivial_isoGen`.
- Definition and remark (`main.tex` lines 1226–1228, 1256–1260): `IsIsoscelesGenerated`,
  `isIsoscelesGenerated_iff_forall_rel`,
  `isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Decomposition into isosceles-free components -/

section IsoFreeDecomposition

/-- On a $2$-homogeneous metric space `X`, the relation `dist x y ∈ singletonDistSet X` is an
equivalence relation. -/
def isoFreeSetoid (X : Type*) [MetricSpace X] (h2 : IsHomogeneousOfDegree X 2) : Setoid X where
  r x y := dist x y ∈ singletonDistSet X
  iseqv :=
    { refl := fun x ↦ by rw [dist_self]; exact zero_mem_singletonDistSet
      symm := fun {x y} h ↦ by rwa [dist_comm]
      trans := fun {x y z} hxy hyz ↦ by
        classical
        by_contra hxz
        have h1 := h2.mono (by omega : 1 ≤ 2)
        have hnot : ¬ ∃! w : X, dist x w = dist x z :=
          fun hu ↦ hxz ((h1.mem_singletonDistSet_iff_existsUnique_at x).mpr hu)
        obtain ⟨w, hw_dist, hw_ne⟩ : ∃ w : X, dist x w = dist x z ∧ w ≠ z := by
          by_contra hall; push Not at hall; exact hnot ⟨z, rfl, hall⟩
        have hxz_ne : x ≠ z := by
          rintro rfl; rw [dist_self, dist_eq_zero] at hw_dist; exact hw_ne hw_dist.symm
        let f : ({x, z} : Set X) ≃ᵢ ({x, w} : Set X) :=
          { toFun := fun a ↦ if (a : X) = x then ⟨x, Set.mem_insert x {w}⟩
              else ⟨w, Set.mem_insert_of_mem x (Set.mem_singleton w)⟩
            invFun := fun b ↦ if (b : X) = x then ⟨x, Set.mem_insert x {z}⟩
              else ⟨z, Set.mem_insert_of_mem x (Set.mem_singleton z)⟩
            left_inv := fun a ↦ Subtype.ext <| by
              rcases a.2 with ha | ha
              · simp [ha]
              · rw [Set.mem_singleton_iff] at ha; dsimp only; split_ifs <;> simp_all
            right_inv := fun b ↦ Subtype.ext <| by
              rcases b.2 with hb | hb
              · simp [hb]
              · rw [Set.mem_singleton_iff] at hb; dsimp only; split_ifs <;> simp_all
            isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
              change dist ((if (a₁ : X) = x then _ else _ : ({x, w} : Set X)) : X)
                ((if (a₂ : X) = x then _ else _ : ({x, w} : Set X)) : X) = dist (a₁ : X) (a₂ : X)
              rcases a₁.2 with ha₁ | ha₁ <;> rcases a₂.2 with ha₂ | ha₂ <;>
                try rw [Set.mem_singleton_iff] at ha₁
              all_goals try rw [Set.mem_singleton_iff] at ha₂
              all_goals simp [ha₁, ha₂, hxz_ne.symm, dist_comm w x, dist_comm z x, hw_dist] }
        obtain ⟨F, hF⟩ := h2 {x, z} {x, w} f ((Set.finite_singleton z).insert x)
          ((Set.ncard_insert_le x {z}).trans (by simp))
        have hFx : F x = x := by simpa [f] using hF ⟨x, Set.mem_insert x {z}⟩
        have hFz : F z = w := by
          simpa [f, hxz_ne.symm] using hF ⟨z, Set.mem_insert_of_mem x (Set.mem_singleton z)⟩
        have hFy : F y = y := IsSingletonDist.eq_of_dist_eq hxy
          (calc dist x (F y) = dist (F x) (F y) := by rw [hFx]
            _ = dist x y := F.dist_eq x y) rfl
        exact hw_ne (IsSingletonDist.eq_of_dist_eq hyz
          (calc dist y w = dist (F y) (F z) := by rw [hFy, hFz]
            _ = dist y z := F.dist_eq y z) rfl) }

/-- `isoFreeSetoid` is an invariant equivalence relation. -/
theorem isInvariantSetoid_isoFreeSetoid (X : Type*) [MetricSpace X]
    (h2 : IsHomogeneousOfDegree X 2) : IsInvariantSetoid (isoFreeSetoid X h2) :=
  fun F x y hxy ↦ (by rw [F.dist_eq]; exact hxy : dist (F x) (F y) ∈ singletonDistSet X)

variable {X : Type*} [MetricSpace X]

/-- Equivalence characterization of `isoFreeSetoid`. -/
theorem isoFreeSetoid_iff (h2 : IsHomogeneousOfDegree X 2) {x y : X} :
    isoFreeSetoid X h2 x y ↔ dist x y ∈ singletonDistSet X := Iff.rfl

/-- Every component of `isoFreeSetoid` is isosceles-free. -/
theorem isIsoscelesFree_equivClass_isoFreeSetoid (h2 : IsHomogeneousOfDegree X 2)
    (c : Quotient (isoFreeSetoid X h2)) : IsIsoscelesFree (EquivClass (isoFreeSetoid X h2) c) :=
  ⟨fun {x y _} hd ↦ Subtype.ext <|
    IsSingletonDist.eq_of_dist_eq (EquivClass.eq_of_mem x.2 y.2) rfl hd.symm⟩

/-- Every component of `isoFreeSetoid` is ultrahomogeneous. -/
theorem isUltrahomogeneous_equivClass_isoFreeSetoid (h2 : IsHomogeneousOfDegree X 2)
    (c : Quotient (isoFreeSetoid X h2)) : IsUltrahomogeneous (EquivClass (isoFreeSetoid X h2) c) :=
  have _ := isIsoscelesFree_equivClass_isoFreeSetoid h2 c
  IsIsoscelesFree.isUltrahomogeneous (((isInvariantSetoid_isoFreeSetoid X
    h2).isHomogeneousOfDegree_equivClass c h2).mono (by omega : 1 ≤ 2))

/-- All components of `isoFreeSetoid` are pairwise isometric. -/
theorem equivClass_isoFreeSetoid_isometryEquiv (h2 : IsHomogeneousOfDegree X 2)
    (c₁ c₂ : Quotient (isoFreeSetoid X h2)) :
    Nonempty (EquivClass (isoFreeSetoid X h2) c₁ ≃ᵢ EquivClass (isoFreeSetoid X h2) c₂) :=
  (isInvariantSetoid_isoFreeSetoid X h2).equivClass_isometryEquiv (h2.mono (by omega)) c₁ c₂

end IsoFreeDecomposition

/-! #### Example: isosceles-free decomposition of $C_4$ -/

section CycleSpace4Example

private lemma cycleSpace4_dist_cast (u v : CycleSpace 4) :
    dist u v = ((min (Int.natAbs ((u.val : ℤ) - v.val))
      (4 - Int.natAbs ((u.val : ℤ) - v.val)) : ℕ) : ℝ) := CycleSpace.dist_eq u v

/-- The singleton distances of `CycleSpace 4` are `{0, 2}`. -/
theorem singletonDistSet_cycleSpace4 : singletonDistSet (CycleSpace 4) = {0, 2} := by
  have h1 := (CycleSpace.isUltrahomogeneous 4).isHomogeneousOfDegree 1
  ext r; rw [h1.mem_singletonDistSet_iff_existsUnique_at ⟨0⟩]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨⟨y⟩, hy, huniq⟩; dsimp only at hy huniq; fin_cases y
    · left; rw [← hy, cycleSpace4_dist_cast]; norm_num
    · exfalso; have h13 : dist (⟨0⟩ : CycleSpace 4) ⟨3⟩ = dist (⟨0⟩ : CycleSpace 4) ⟨1⟩ := by
        rw [cycleSpace4_dist_cast, cycleSpace4_dist_cast]; norm_num
      exact absurd (congrArg CycleSpace.val (huniq ⟨3⟩ (h13.trans hy))) (by decide)
    · right; rw [← hy, cycleSpace4_dist_cast]; norm_num
    · exfalso; have h31 : dist (⟨0⟩ : CycleSpace 4) ⟨1⟩ = dist (⟨0⟩ : CycleSpace 4) ⟨3⟩ := by
        rw [cycleSpace4_dist_cast, cycleSpace4_dist_cast]; norm_num
      exact absurd (congrArg CycleSpace.val (huniq ⟨1⟩ (h31.trans hy))) (by decide)
  · rintro (rfl | rfl)
    · exact ⟨⟨0⟩, dist_self _, fun y hy ↦ (dist_eq_zero.mp hy).symm⟩
    · refine ⟨⟨2⟩, by dsimp only; rw [cycleSpace4_dist_cast]; norm_num, fun y hy ↦ ?_⟩
      dsimp only at hy; rw [cycleSpace4_dist_cast] at hy
      change ((min (Int.natAbs ((0 : ℤ) - y.val.val))
        (4 - Int.natAbs ((0 : ℤ) - y.val.val)) : ℕ) : ℝ) = ((2 : ℕ) : ℝ) at hy
      exact CycleSpace.ext <| (by decide : ∀ x : Fin 4, min (Int.natAbs ((0 : ℤ) - x.val))
        (4 - Int.natAbs ((0 : ℤ) - x.val)) = 2 → x = 2) y.val (Nat.cast_injective hy)

private lemma cycleSpace4_isoFreeSetoid_iff (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    (x y : CycleSpace 4) : isoFreeSetoid (CycleSpace 4) h2 x y ↔ x.val.val % 2 = y.val.val % 2 := by
  rw [isoFreeSetoid_iff, singletonDistSet_cycleSpace4, cycleSpace4_dist_cast]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdec := (by decide : ∀ a b : Fin 4, (min (Int.natAbs ((a : ℤ) - b))
    (4 - Int.natAbs ((a : ℤ) - b)) = 0 ∨ min (Int.natAbs ((a : ℤ) - b))
    (4 - Int.natAbs ((a : ℤ) - b)) = 2) ↔ a.val % 2 = b.val % 2) x.val y.val
  exact ⟨fun h ↦ hdec.mp (by rcases h with h | h <;> [left; right] <;> exact_mod_cast h),
    fun h ↦ by rcases hdec.mpr h with h | h <;> [left; right] <;> exact_mod_cast h⟩

private noncomputable def cycleSpace4IsoFreeQuotientEquiv
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2) :
    Quotient (isoFreeSetoid (CycleSpace 4) h2) ≃ Fin 2 where
  toFun := Quotient.lift (fun x : CycleSpace 4 ↦ ⟨x.val.val % 2, Nat.mod_lt _ (by omega)⟩)
    fun x y hxy ↦ Fin.ext ((cycleSpace4_isoFreeSetoid_iff h2 x y).mp hxy)
  invFun i := if i = 0 then ⟦⟨0⟩⟧ else ⟦⟨1⟩⟧
  left_inv c := Quotient.inductionOn c fun x ↦ by
    dsimp only; rcases (by decide : ∀ u : Fin 4, u.val % 2 = 0 ∨ u.val % 2 = 1) x.val with h | h
    · rw [Quotient.lift_mk, show (⟨x.val.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 from
        Fin.ext h]
      simpa using Quotient.eq.mpr
        ((cycleSpace4_isoFreeSetoid_iff h2 ⟨0⟩ x).mpr (by simpa using h.symm))
    · rw [Quotient.lift_mk, show (⟨x.val.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 from
        Fin.ext h]
      simpa using Quotient.eq.mpr
        ((cycleSpace4_isoFreeSetoid_iff h2 ⟨1⟩ x).mpr (by simpa using h.symm))
  right_inv i := by fin_cases i <;> simp

/-- The isosceles-free decomposition of `CycleSpace 4` has $2$ components. -/
theorem fintype_card_quotient_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    [Fintype (Quotient (isoFreeSetoid (CycleSpace 4) h2))] :
    Fintype.card (Quotient (isoFreeSetoid (CycleSpace 4) h2)) = 2 := by
  rw [Fintype.card_congr (cycleSpace4IsoFreeQuotientEquiv h2), Fintype.card_fin]

/-- `Nat.card` of the isosceles-free quotient of `CycleSpace 4` is $2$. -/
theorem natCard_quotient_isoFreeSetoid_cycleSpace4 (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2) :
    Nat.card (Quotient (isoFreeSetoid (CycleSpace 4) h2)) = 2 := by
  rw [Nat.card_congr (cycleSpace4IsoFreeQuotientEquiv h2), Nat.card_fin]

private def cycleSpace4SwapFn (ab : Fin 2 × Fin 2) (x : CycleSpace 4) : CycleSpace 4 :=
  if x.val.val % 2 = 0 then if ab.1 = 0 then x else ⟨x.val + 2⟩
  else if ab.2 = 0 then x else ⟨x.val + 2⟩

private lemma cycleSpace4SwapFn_invol (ab : Fin 2 × Fin 2) (x : CycleSpace 4) :
    cycleSpace4SwapFn ab (cycleSpace4SwapFn ab x) = x := by
  rcases ab with ⟨a, b⟩; rcases x with ⟨x⟩; fin_cases a <;> fin_cases b <;> fin_cases x <;> rfl

private lemma cycleSpace4SwapFn_dist (ab : Fin 2 × Fin 2) (x y : CycleSpace 4) :
    dist (cycleSpace4SwapFn ab x) (cycleSpace4SwapFn ab y) = dist x y := by
  rw [cycleSpace4_dist_cast, cycleSpace4_dist_cast]; congr 1
  exact (by decide : ∀ (p : Fin 2 × Fin 2) (u v : Fin 4),
    min (Int.natAbs (((cycleSpace4SwapFn p ⟨u⟩).val : ℤ) - (cycleSpace4SwapFn p ⟨v⟩).val))
      (4 - Int.natAbs (((cycleSpace4SwapFn p ⟨u⟩).val : ℤ) - (cycleSpace4SwapFn p ⟨v⟩).val)) =
    min (Int.natAbs ((u : ℤ) - v)) (4 - Int.natAbs ((u : ℤ) - v))) ab x.val y.val

private def cycleSpace4FixEquiv (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2) :
    autFixSubgroup (isoFreeSetoid (CycleSpace 4) h2) ≃ Fin 2 × Fin 2 where
  toFun F := (if F.1 ⟨0⟩ = ⟨0⟩ then 0 else 1, if F.1 ⟨1⟩ = ⟨1⟩ then 0 else 1)
  invFun ab :=
    ⟨{ toFun := cycleSpace4SwapFn ab, invFun := cycleSpace4SwapFn ab,
       left_inv := cycleSpace4SwapFn_invol ab, right_inv := cycleSpace4SwapFn_invol ab,
       isometry_toFun := Isometry.of_dist_eq (cycleSpace4SwapFn_dist ab) },
      mem_autFixSubgroup.mpr fun ⟨x⟩ ↦ by
        rw [cycleSpace4_isoFreeSetoid_iff]
        rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> fin_cases x <;> decide⟩
  left_inv F := by
    ext ⟨x⟩
    have hmod : ∀ u : CycleSpace 4, (F.1 u).val.val % 2 = u.val.val % 2 := fun u ↦
      (cycleSpace4_isoFreeSetoid_iff h2 (F.1 u) u).mp ((mem_autFixSubgroup.mp F.2) u)
    have hev : ∀ u : CycleSpace 4, u.val.val % 2 = 0 → u = ⟨0⟩ ∨ u = ⟨2⟩ :=
      fun ⟨v⟩ hv ↦ by fin_cases v <;> simp_all
    have hod : ∀ u : CycleSpace 4, u.val.val % 2 = 1 → u = ⟨1⟩ ∨ u = ⟨3⟩ :=
      fun ⟨v⟩ hv ↦ by fin_cases v <;> simp_all
    have hF0 := hev _ (hmod ⟨0⟩); have hF1 := hod _ (hmod ⟨1⟩)
    have hF2 := hev _ (hmod ⟨2⟩); have hF3 := hod _ (hmod ⟨3⟩)
    fin_cases x
    · rcases hF0 with h | h <;> simp [cycleSpace4SwapFn, h]
    · rcases hF1 with h | h <;> simp [cycleSpace4SwapFn, h]
    · rcases hF2 with h | h <;> rcases hF0 with h0 | h0 <;>
        first | exact absurd (F.1.injective (h.trans h0.symm)) (by decide)
              | simp [cycleSpace4SwapFn, h, h0]
    · rcases hF3 with h | h <;> rcases hF1 with h1 | h1 <;>
        first | exact absurd (F.1.injective (h.trans h1.symm)) (by decide)
              | simp [cycleSpace4SwapFn, h, h1]
  right_inv ab := by rcases ab with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- In `CycleSpace 4`, `autFixSubgroup` of the isosceles-free decomposition has cardinality $4$. -/
theorem natCard_autFixSubgroup_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2) :
    Nat.card (autFixSubgroup (isoFreeSetoid (CycleSpace 4) h2)) = 4 := by
  rw [Nat.card_congr (cycleSpace4FixEquiv h2), Nat.card_prod, Nat.card_fin]

private lemma card_equivClass_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    (c : Quotient (isoFreeSetoid (CycleSpace 4) h2)) :
    Nat.card (EquivClass (isoFreeSetoid (CycleSpace 4) h2) c) = 2 := by
  obtain ⟨e⟩ := equivClass_isoFreeSetoid_isometryEquiv h2 c ⟦⟨0⟩⟧
  let hsub : EquivClass (isoFreeSetoid (CycleSpace 4) h2) ⟦⟨0⟩⟧ ≃ Fin 2 :=
    ⟨fun x ↦ if x.1 = ⟨0⟩ then 0 else 1,
     fun i ↦ if i = 0 then ⟨⟨0⟩, rfl⟩ else ⟨⟨2⟩, Quotient.sound (by
       change isoFreeSetoid (CycleSpace 4) h2 ⟨2⟩ ⟨0⟩
       rw [cycleSpace4_isoFreeSetoid_iff]; decide)⟩,
     fun ⟨⟨x⟩, hx⟩ ↦ Subtype.ext <| by
       have hmod := (cycleSpace4_isoFreeSetoid_iff h2 ⟨x⟩ ⟨0⟩).mp (Quotient.eq.mp hx)
       fin_cases x <;> simp_all,
     fun i ↦ by fin_cases i <;> rfl⟩
  rw [Nat.card_congr (e.toEquiv.trans hsub), Nat.card_fin]

/-- Each isosceles-free component of `CycleSpace 4` has automorphism group of cardinality $2$. -/
theorem natCard_aut_equivClass_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    (c : Quotient (isoFreeSetoid (CycleSpace 4) h2)) :
    Nat.card (EquivClass (isoFreeSetoid (CycleSpace 4) h2) c ≃ᵢ
      EquivClass (isoFreeSetoid (CycleSpace 4) h2) c) = 2 := by
  have _ := isIsoscelesFree_equivClass_isoFreeSetoid h2 c
  have h1c := (isInvariantSetoid_isoFreeSetoid (CycleSpace 4) h2).isHomogeneousOfDegree_equivClass
    c (h2.mono (by omega : 1 ≤ 2))
  let a : EquivClass (isoFreeSetoid (CycleSpace 4) h2) c := ⟨c.out, EquivClass.out_mem _ c⟩
  rw [Nat.card_congr (Equiv.ofBijective (evalMap a)
      (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨h1c, ‹_›⟩ a).2),
    card_equivClass_isoFreeSetoid_cycleSpace4 h2 c]

/-- For every component `c` of `CycleSpace 4`, `componentRestrictHom` is surjective. -/
theorem surjective_componentRestrictHom_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    (c : Quotient (isoFreeSetoid (CycleSpace 4) h2)) :
    Function.Surjective
      (componentRestrictHom (isInvariantSetoid_isoFreeSetoid (CycleSpace 4) h2) c) := by
  have _ := isIsoscelesFree_equivClass_isoFreeSetoid h2 c
  let x₀ : EquivClass (isoFreeSetoid (CycleSpace 4) h2) c := ⟨c.out, EquivClass.out_mem _ c⟩
  let swapAll := (cycleSpace4FixEquiv h2).symm (1, 1)
  let sx₀ := componentRestrictHom (isInvariantSetoid_isoFreeSetoid (CycleSpace 4) h2) c swapAll x₀
  have hmove : sx₀ ≠ x₀ := fun h ↦ (by decide : ∀ v : Fin 4, cycleSpace4SwapFn (1, 1) ⟨v⟩ ≠ ⟨v⟩)
    c.out.val (by simpa [sx₀, swapAll, cycleSpace4FixEquiv] using congrArg Subtype.val h)
  intro g; by_cases hg : g x₀ = x₀
  · exact ⟨1, IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
      (componentRestrictHom _ c 1).isometry g.isometry (x := x₀) (by simpa using hg.symm)))⟩
  · have heq : sx₀ = g x₀ := by
      apply Subtype.ext
      have h1 := (cycleSpace4_isoFreeSetoid_iff h2 sx₀.1 x₀.1).mp (EquivClass.eq_of_mem sx₀.2 x₀.2)
      have h2' := (cycleSpace4_isoFreeSetoid_iff h2 (g x₀).1 x₀.1).mp
        (EquivClass.eq_of_mem (g x₀).2 x₀.2)
      have hn1 : sx₀.1 ≠ x₀.1 := fun h ↦ hmove (Subtype.ext h)
      have hn2 : (g x₀).1 ≠ x₀.1 := fun h ↦ hg (Subtype.ext h)
      exact CycleSpace.ext <| (by decide : ∀ x y z : Fin 4,
        x.val % 2 = z.val % 2 → y.val % 2 = z.val % 2 → x ≠ z → y ≠ z → x = y)
        sx₀.1.val (g x₀).1.val x₀.1.val h1 h2'
        (fun h ↦ hn1 (CycleSpace.ext h)) (fun h ↦ hn2 (CycleSpace.ext h))
    exact ⟨swapAll, IsometryEquiv.ext (congrFun (IsIsoscelesFree.isometry_eq_of_eq_at
      (componentRestrictHom _ c swapAll).isometry g.isometry (x := x₀) heq))⟩

/-- For every component `c` of `CycleSpace 4`, `componentRestrictHom` is not injective. -/
theorem not_injective_componentRestrictHom_isoFreeSetoid_cycleSpace4
    (h2 : IsHomogeneousOfDegree (CycleSpace 4) 2)
    (c : Quotient (isoFreeSetoid (CycleSpace 4) h2)) :
    ¬ Function.Injective
      (componentRestrictHom (isInvariantSetoid_isoFreeSetoid (CycleSpace 4) h2) c) := by
  intro hinj; have h1 := natCard_autFixSubgroup_isoFreeSetoid_cycleSpace4 h2
  have h2' := natCard_aut_equivClass_isoFreeSetoid_cycleSpace4 h2 c
  have _ : Finite (EquivClass (isoFreeSetoid (CycleSpace 4) h2) c ≃ᵢ
      EquivClass (isoFreeSetoid (CycleSpace 4) h2) c) := Nat.finite_of_card_ne_zero (by omega)
  have hle := Nat.card_le_card_of_injective _ hinj; omega

end CycleSpace4Example

/-! ### Decomposition into isosceles-generated components -/

section IsoGenDecomposition

/-- The equivalence relation on `X` generated by identifying points along non-singleton distances
(i.e. collapsing non-degenerate isosceles triangles). -/
def isoGenSetoid (X : Type*) [MetricSpace X] : Setoid X :=
  Relation.EqvGen.setoid (fun x y ↦ ∃ z : X, z ≠ y ∧ dist x y = dist x z)

/-- Isometries preserve the isosceles-generated equivalence relation. -/
theorem Isometry.isoGenSetoid_map {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (hf : Isometry f) {x₁ x₂ : X} (h : isoGenSetoid X x₁ x₂) :
    isoGenSetoid Y (f x₁) (f x₂) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨z, hz, hd⟩ := h; exact Relation.EqvGen.rel _ _
      ⟨f z, fun hfz ↦ hz (hf.injective hfz), by simpa only [hf.dist_eq] using hd⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `isoGenSetoid` is an invariant equivalence relation. -/
theorem isInvariantSetoid_isoGenSetoid (X : Type*) [MetricSpace X] :
    IsInvariantSetoid (isoGenSetoid X) := fun F _ _ h ↦ Isometry.isoGenSetoid_map F.isometry h

/-- A metric space is isosceles-generated if its decomposition into isosceles-generated components
has at most one component. -/
def IsIsoscelesGenerated (X : Type*) [MetricSpace X] : Prop :=
  Subsingleton (Quotient (isoGenSetoid X))

/-- Definitional characterization of `IsIsoscelesGenerated`. -/
theorem isIsoscelesGenerated_def (X : Type*) [MetricSpace X] :
    IsIsoscelesGenerated X ↔ Subsingleton (Quotient (isoGenSetoid X)) := Iff.rfl

variable {X : Type*} [MetricSpace X]

/-- Definitional expansion of `isoGenSetoid`. -/
theorem isoGenSetoid_iff {x y : X} : isoGenSetoid X x y ↔
    Relation.EqvGen (fun a b : X ↦ ∃ z : X, z ≠ b ∧ dist a b = dist a z) x y := Iff.rfl

/-- Under $1$-homogeneity, the generating relation of `isoGenSetoid` characterizes non-singleton
distances. -/
theorem exists_ne_dist_eq_iff_not_mem_singletonDistSet (h1 : IsHomogeneousOfDegree X 1)
    (x y : X) : (∃ z : X, z ≠ y ∧ dist x y = dist x z) ↔ dist x y ∉ singletonDistSet X := by
  constructor
  · rintro ⟨z, hzy, hdz⟩ hr; exact hzy (IsSingletonDist.eq_of_dist_eq hr hdz.symm rfl)
  · intro hnot; rw [h1.mem_singletonDistSet_iff_existsUnique_at x] at hnot
    by_contra hall; push Not at hall
    exact hnot ⟨y, rfl, fun z hz ↦ by_contra fun hne ↦ hall z hne hz.symm⟩

/-- In a $1$-homogeneous space, points in distinct `isoGenSetoid` components lie at a singleton
distance. -/
theorem mem_singletonDistSet_of_ne_isoGenSetoid (h1 : IsHomogeneousOfDegree X 1) {x y : X}
    (hxy : (⟦x⟧ : Quotient (isoGenSetoid X)) ≠ ⟦y⟧) : dist x y ∈ singletonDistSet X := by
  by_contra hnot; exact hxy (Quotient.sound (Relation.EqvGen.rel x y
    ((exists_ne_dist_eq_iff_not_mem_singletonDistSet h1 x y).mpr hnot)))

/-- In a $1$-homogeneous space, all components of `isoGenSetoid` are pairwise isometric. -/
theorem equivClass_isoGenSetoid_isometryEquiv (h1 : IsHomogeneousOfDegree X 1)
    (c₁ c₂ : Quotient (isoGenSetoid X)) :
    Nonempty (EquivClass (isoGenSetoid X) c₁ ≃ᵢ EquivClass (isoGenSetoid X) c₂) :=
  (isInvariantSetoid_isoGenSetoid X).equivClass_isometryEquiv h1 c₁ c₂

/-- In a $1$-homogeneous space, every component of `isoGenSetoid` is $1$-homogeneous. -/
theorem isHomogeneousOfDegree_equivClass_isoGenSetoid (h1 : IsHomogeneousOfDegree X 1)
    (c : Quotient (isoGenSetoid X)) : IsHomogeneousOfDegree (EquivClass (isoGenSetoid X) c) 1 :=
  (isInvariantSetoid_isoGenSetoid X).isHomogeneousOfDegree_equivClass c h1

/-- If a $1$-homogeneous metric space `X` has at least two isosceles-generated components, then
`X` is uniquely $1$-homogeneous. -/
theorem isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen (h1 : IsHomogeneousOfDegree X 1)
    [Nontrivial (Quotient (isoGenSetoid X))] : IsUniquelyHomogeneousOfDegree X 1 := by
  rw [isUniquelyHomogeneousOfDegree_one_iff]; intro x y
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  refine ⟨F, hF, fun G hG ↦ IsometryEquiv.ext fun z ↦ ?_⟩
  obtain ⟨c', hc'⟩ := exists_ne (⟦x⟧ : Quotient (isoGenSetoid X)); let x' := c'.out
  have hx' : (⟦x'⟧ : Quotient (isoGenSetoid X)) ≠ ⟦x⟧ := (Quotient.out_eq c').symm ▸ hc'
  have hfx' : F x' = G x' := IsSingletonDist.eq_of_dist_eq
    (mem_singletonDistSet_of_ne_isoGenSetoid h1 hx'.symm) (x := y)
    (by rw [← hF, F.dist_eq]) (by rw [← hG, G.dist_eq])
  by_cases hzx : (⟦z⟧ : Quotient (isoGenSetoid X)) = ⟦x⟧
  · exact IsSingletonDist.eq_of_dist_eq (mem_singletonDistSet_of_ne_isoGenSetoid h1 (hzx ▸ hx'))
      (x := F x') (by rw [hfx', G.dist_eq]) (F.dist_eq x' z)
  · exact IsSingletonDist.eq_of_dist_eq (mem_singletonDistSet_of_ne_isoGenSetoid h1 (Ne.symm hzx))
      (x := y) (by rw [← hG, G.dist_eq]) (by rw [← hF, F.dist_eq])

/-- In a $1$-homogeneous metric space, every automorphism either fixes all isosceles-generated
components setwise or moves every component and satisfies $f \circ f = \mathrm{id}$. -/
theorem aut_mem_autFixSubgroup_or_moves_all_sq_one (h1 : IsHomogeneousOfDegree X 1)
    (f : X ≃ᵢ X) :
    f ∈ autFixSubgroup (isoGenSetoid X) ∨
      ((∀ c : Quotient (isoGenSetoid X), Quotient.mk (isoGenSetoid X) (f c.out) ≠ c) ∧
        f * f = 1) := by
  by_cases hf : f ∈ autFixSubgroup (isoGenSetoid X)
  · exact Or.inl hf
  · right; rw [mem_autFixSubgroup] at hf; push Not at hf
    obtain ⟨x, hx⟩ := hf; let y := f x
    have hxy : (⟦x⟧ : Quotient (isoGenSetoid X)) ≠ ⟦y⟧ := fun h ↦ hx (Quotient.eq.mp h.symm)
    have hfy : f y = x := IsSingletonDist.eq_of_dist_eq (mem_singletonDistSet_of_ne_isoGenSetoid h1
      hxy.symm) (by change dist (f x) (f y) = dist y x; rw [f.dist_eq, dist_comm]) rfl
    have hz_ne : ∀ z : X, (⟦z⟧ : Quotient (isoGenSetoid X)) ≠ ⟦f z⟧ := fun z ↦ by
      by_cases hzx : (⟦z⟧ : Quotient (isoGenSetoid X)) = ⟦x⟧
      · intro heq; exact hxy ((hzx.symm.trans heq).trans (Quotient.sound
          (((isInvariantSetoid_isoGenSetoid X).rel_iff f z x).mpr (Quotient.eq.mp hzx))))
      · by_cases hzy : (⟦z⟧ : Quotient (isoGenSetoid X)) = ⟦y⟧
        · intro heq; exact hxy ((congrArg (Quotient.mk (isoGenSetoid X)) hfy).symm.trans
            ((Quotient.sound (((isInvariantSetoid_isoGenSetoid X).rel_iff f z y).mpr
              (Quotient.eq.mp hzy))).symm.trans (heq.symm.trans hzy)))
        · obtain ⟨h, hh⟩ := isHomogeneousOfDegree_one_iff.mp h1 z y
          have hyz : h y = z := IsSingletonDist.eq_of_dist_eq
            (mem_singletonDistSet_of_ne_isoGenSetoid h1 (Ne.symm hzy)) (x := y)
            (by rw [← hh, h.dist_eq, dist_comm]) rfl
          have hxf : h x = f z := IsSingletonDist.eq_of_dist_eq
            (mem_singletonDistSet_of_ne_isoGenSetoid h1 (Ne.symm hzx)) (x := y)
            (by rw [← hh, h.dist_eq, dist_comm]) (f.dist_eq x z)
          have hdz : dist z (f z) = dist x y := by
            nth_rw 1 [← hyz]; rw [← hxf, h.dist_eq, dist_comm]
          obtain ⟨k, hk⟩ := isHomogeneousOfDegree_one_iff.mp h1 z x
          have hkf : k (f z) = y := IsSingletonDist.eq_of_dist_eq
            (mem_singletonDistSet_of_ne_isoGenSetoid h1 hxy) (x := x)
            (by nth_rw 1 [← hk]; rw [k.dist_eq, hdz]) rfl
          intro hrel
          have hkrel := (isInvariantSetoid_isoGenSetoid X) k z (f z) (Quotient.eq.mp hrel)
          rw [hk, hkf] at hkrel; exact hxy (Quotient.sound hkrel)
    refine ⟨fun c ↦ ?_, IsometryEquiv.ext fun z ↦ ?_⟩
    · simpa only [Quotient.out_eq] using (hz_ne c.out).symm
    · exact IsSingletonDist.eq_of_dist_eq (mem_singletonDistSet_of_ne_isoGenSetoid h1
        (hz_ne z).symm) (by rw [IsometryEquiv.mul_apply, f.dist_eq, dist_comm]) rfl

/-- For every component `c` of a $1$-homogeneous space, `componentRestrictHom` on `isoGenSetoid`
is injective. -/
theorem injective_componentRestrictHom_isoGenSetoid (h1 : IsHomogeneousOfDegree X 1)
    (c : Quotient (isoGenSetoid X)) :
    Function.Injective (componentRestrictHom (isInvariantSetoid_isoGenSetoid X) c) := by
  intro f g hfg; rcases subsingleton_or_nontrivial (Quotient (isoGenSetoid X)) with _ | _
  · ext x; simpa only [coe_componentRestrictHom_apply] using congrArg Subtype.val
      (DFunLike.congr_fun hfg ⟨x, Subsingleton.elim ⟦x⟧ c⟩)
  · have hu := isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen h1
    obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu c.out (f.1 c.out)
    have hpt : g.1 c.out = f.1 c.out := by
      simpa only [coe_componentRestrictHom_apply] using
        congrArg Subtype.val (DFunLike.congr_fun hfg.symm ⟨c.out, EquivClass.out_mem _ c⟩)
    exact Subtype.ext ((huniq f.1 rfl).trans (huniq g.1 hpt).symm)

/-- In a $1$-homogeneous metric space, conjugation by any automorphism outside
`autFixSubgroup (isoGenSetoid X)` inverts elements of `autFixSubgroup (isoGenSetoid X)`. -/
theorem conj_autFixSubgroup_eq_inv_isoGenSetoid (h1 : IsHomogeneousOfDegree X 1)
    {h : X ≃ᵢ X} (hh : h ∈ autFixSubgroup (isoGenSetoid X))
    {f : X ≃ᵢ X} (hf : f ∉ autFixSubgroup (isoGenSetoid X)) : f * h * f⁻¹ = h⁻¹ := by
  have hsq : f * f = 1 := ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 f).resolve_left hf).2
  have hhf : h * f ∉ autFixSubgroup (isoGenSetoid X) := fun hmem ↦
    hf (by simpa only [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hmem)
  have hsq2 := ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 (h * f)).resolve_left hhf).2
  rw [inv_eq_of_mul_eq_one_right hsq]
  calc f * h * f = h⁻¹ * (h * f * (h * f)) := by group
    _ = h⁻¹ := by rw [hsq2, mul_one]

/-- If a $1$-homogeneous metric space `X` has at least three isosceles-generated components, then
`X ≃ᵢ X` is a Boolean group and `X` is a Boolean metric space. -/
theorem isBoolean_of_three_isoGen_components (h1 : IsHomogeneousOfDegree X 1)
    (h3 : ∃ c₀ c₁ c₂ : Quotient (isoGenSetoid X), c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂) :
    IsBooleanGroup (X ≃ᵢ X) ∧ IsBooleanMetricSpace X := by
  obtain ⟨c₀, c₁, c₂, h01, h12, h02⟩ := h3
  have hnot : ∀ {u v : Quotient (isoGenSetoid X)} {g : X ≃ᵢ X},
      u ≠ v → g u.out = v.out → g ∉ autFixSubgroup (isoGenSetoid X) :=
    fun {u v g} huv hg hmem ↦ huv (by
      rw [← Quotient.out_eq u, ← Quotient.out_eq v, ← hg]
      exact (Quotient.sound ((mem_autFixSubgroup.mp hmem) u.out)).symm)
  have hbool : IsBooleanGroup (X ≃ᵢ X) := fun g ↦ by
    by_cases hg : g ∈ autFixSubgroup (isoGenSetoid X)
    · obtain ⟨f₁, hf₁⟩ := isHomogeneousOfDegree_one_iff.mp h1 c₀.out c₁.out
      obtain ⟨f₂, hf₂⟩ := isHomogeneousOfDegree_one_iff.mp h1 c₀.out c₂.out
      have hf₁_out := hnot h01 hf₁; have hf₂_out := hnot h02 hf₂
      have hf₁_sq := ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 f₁).resolve_left hf₁_out).2
      have hf₁_back : f₁ c₁.out = c₀.out := by
        have h := DFunLike.congr_fun hf₁_sq c₀.out
        rwa [IsometryEquiv.mul_apply, IsometryEquiv.coe_one, id_eq, hf₁] at h
      have hf₂₁_out := hnot h12 (show (f₂ * f₁) c₁.out = c₂.out by
        rw [IsometryEquiv.mul_apply, hf₁_back, hf₂])
      have hc1 := conj_autFixSubgroup_eq_inv_isoGenSetoid h1 hg hf₁_out
      have hc2 := conj_autFixSubgroup_eq_inv_isoGenSetoid h1
        ((autFixSubgroup (isoGenSetoid X)).inv_mem hg) hf₂_out
      have hc21 := conj_autFixSubgroup_eq_inv_isoGenSetoid h1 hg hf₂₁_out
      have hinv : g⁻¹ = g := calc g⁻¹ = (f₂ * f₁) * g * (f₂ * f₁)⁻¹ := hc21.symm
        _ = f₂ * (f₁ * g * f₁⁻¹) * f₂⁻¹ := by group
        _ = (g⁻¹)⁻¹ := by rw [hc1]; exact hc2
        _ = g := inv_inv g
      rw [← mul_inv_cancel g, hinv]
    · exact ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 g).resolve_left hg).2
  exact ⟨hbool, ⟨c₀.out⟩, h1, hbool⟩

/-- If a $1$-homogeneous metric space `X` has at least two isosceles-generated components, then
`autFixSubgroup (isoGenSetoid X)` is Abelian. -/
theorem autFixSubgroup_comm_of_nontrivial_isoGen (h1 : IsHomogeneousOfDegree X 1)
    [Nontrivial (Quotient (isoGenSetoid X))] {h k : X ≃ᵢ X}
    (hh : h ∈ autFixSubgroup (isoGenSetoid X)) (hk : k ∈ autFixSubgroup (isoGenSetoid X)) :
    h * k = k * h := by
  obtain ⟨c₀, c₁, h01⟩ := exists_pair_ne (Quotient (isoGenSetoid X))
  obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 c₀.out c₁.out
  have hf_out : f ∉ autFixSubgroup (isoGenSetoid X) := fun hmem ↦ h01 (by
    rw [← Quotient.out_eq c₀, ← Quotient.out_eq c₁, ← hf]
    exact (Quotient.sound ((mem_autFixSubgroup.mp hmem) c₀.out)).symm)
  have hhf_out : h * f ∉ autFixSubgroup (isoGenSetoid X) := fun hmem ↦ hf_out (by
    simpa only [inv_mul_cancel_left] using Subgroup.mul_mem _ (Subgroup.inv_mem _ hh) hmem)
  have hcomm : h * k⁻¹ = k⁻¹ * h := mul_inv_eq_iff_eq_mul.mp <| calc
    h * k⁻¹ * h⁻¹ = h * (f * k * f⁻¹) * h⁻¹ := by
      rw [conj_autFixSubgroup_eq_inv_isoGenSetoid h1 hk hf_out]
    _ = (h * f) * k * (h * f)⁻¹ := by group
    _ = k⁻¹ := conj_autFixSubgroup_eq_inv_isoGenSetoid h1 hk hhf_out
  calc h * k = k * (k⁻¹ * h * k) := by group
    _ = k * (h * k⁻¹ * k) := by rw [hcomm]
    _ = k * h := by group

/-- `X` is isosceles-generated iff every two points of `X` are `isoGenSetoid`-equivalent. -/
theorem isIsoscelesGenerated_iff_forall_rel :
    IsIsoscelesGenerated X ↔ ∀ x y : X, isoGenSetoid X x y :=
  ⟨fun h x y ↦ Quotient.eq.mp (@Subsingleton.elim _ h ⟦x⟧ ⟦y⟧),
    fun h ↦ ⟨Quotient.ind₂ fun x y ↦ Quotient.sound (h x y)⟩⟩

/-- `X` is isosceles-free iff every `isoGenSetoid` component is a subsingleton. -/
theorem isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid :
    IsIsoscelesFree X ↔
      ∀ c : Quotient (isoGenSetoid X), (EquivClass (isoGenSetoid X) c).Subsingleton := by
  constructor
  · intro hfree c x hx y hy
    have h : ∀ {a b : X}, isoGenSetoid X a b → a = b := fun hab ↦ by
      induction hab with
      | rel u v huv => obtain ⟨z, hz, hd⟩ := huv; exact absurd (hfree.eq_of_dist_eq hd).symm hz
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact h (EquivClass.eq_of_mem hx hy)
  · intro hsub; refine ⟨fun {x y z} hd ↦ ?_⟩; by_contra hyz
    have hxy : x = y :=
      hsub ⟦x⟧ rfl (Quotient.sound (Relation.EqvGen.rel x y ⟨z, Ne.symm hyz, hd⟩)).symm
    rw [hxy, dist_self, eq_comm, dist_eq_zero] at hd; exact hyz hd

end IsoGenDecomposition

end Papers.arxiv_2305_03163
