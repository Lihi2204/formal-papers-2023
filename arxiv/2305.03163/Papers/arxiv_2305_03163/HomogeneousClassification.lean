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

public import Papers.arxiv_2305_03163.RainbowDuplicate

/-!
# Two-Component Spaces and Classification of 1- and 2-Homogeneous Metric Spaces

Formalizes the characterization of $1$-homogeneous spaces with two isosceles-generated components
as rainbow duplicates and the classification of $1$- and $2$-homogeneous metric spaces from
Section 5 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous
isosceles-free spaces* (`arXiv:2305.03163`, `main.tex`, lines
1453–1551) under standard Lean axioms.

## Main declarations

- Two-component rainbow duplicate characterization (`\label{thm:two_components}`,
  `\label{itm:q_swap}`–`\label{itm:r}`): `twoCompHMulEquiv`, `twoCompH_comm`,
  `twoComp_image2_dist_eq`, `twoComp_mem_singletonDistSet`, `twoCompSwap`, `twoCompSwap_dist`,
  `twoCompSwap_eq`, `twoCompSwap_invol`, `twoCompSwap_mem_right`, `twoCompSwap_mem_left`,
  `twoCompSwap_isometry`, `twoCompSwap_comm`, `twoCompEquiv`, `twoCompEquiv_same_copy_dist`,
  `twoCompH_unique`, `twoCompR`, `twoCompR_eq`, `twoCompR_mem_Ioi_sdiff`, `twoCompR_injective`,
  `exists_isometryEquiv_rainbowDuplicate_of_two_components`.
- Classification theorems:
  `isIsoscelesGenerated_equivClass_isoGenSetoid`, `homogeneous_one_cases`,
  `homogeneous_two_cases`.

## Source correspondence

- `\label{thm:two_components}` (`main.tex` lines 1453–1526): `twoCompHMulEquiv` through
  `exists_isometryEquiv_rainbowDuplicate_of_two_components`.
- `\label{thm:homogeneous_cases}` (`main.tex` lines 1529–1551):
  `isIsoscelesGenerated_equivClass_isoGenSetoid`, `homogeneous_one_cases`,
  `homogeneous_two_cases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Two-component $1$-homogeneous spaces -/

section TwoComponentsH

variable {Y : Type*} [MetricSpace Y] (h1 : IsHomogeneousOfDegree Y 1)
include h1

/-- Group isomorphism between `im(ρ_{c₀})` and `autFixSubgroup` for a $1$-homogeneous space. -/
noncomputable def twoCompHMulEquiv (c₀ : Quotient (isoGenSetoid Y)) :
    (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range ≃*
      autFixSubgroup (isoGenSetoid Y) :=
  (MulEquiv.ofBijective
    (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).rangeRestrict
    ⟨fun _ _ h ↦ injective_componentRestrictHom_isoGenSetoid h1 c₀ (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm

/-- For a $1$-homogeneous space with two components, `H = im(ρ_{c₀})` is Abelian. -/
theorem twoCompH_comm {c₀ c₁ : Quotient (isoGenSetoid Y)} (hc : c₀ ≠ c₁)
    (a b : (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range) :
    a * b = b * a := by
  have _ : Nontrivial (Quotient (isoGenSetoid Y)) := ⟨⟨c₀, c₁, hc⟩⟩
  apply (twoCompHMulEquiv h1 c₀).injective; rw [map_mul, map_mul]
  exact Subtype.ext (autFixSubgroup_comm_of_nontrivial_isoGen h1
    (twoCompHMulEquiv h1 c₀ a).2 (twoCompHMulEquiv h1 c₀ b).2)

end TwoComponentsH

section TwoComponents

variable {Y : Type*} [MetricSpace Y] (h1 : IsHomogeneousOfDegree Y 1)
  {c₀ c₁ : Quotient (isoGenSetoid Y)} (hc : c₀ ≠ c₁)
  (hcov : ∀ c : Quotient (isoGenSetoid Y), c = c₀ ∨ c = c₁)
include h1 hc hcov

/-- Cross distances between two components equal `distSet Y \ distSet (EquivClass _ c₀)`. -/
theorem twoComp_image2_dist_eq :
    Set.image2 dist (EquivClass (isoGenSetoid Y) c₀) (EquivClass (isoGenSetoid Y) c₁) =
      distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀) := by
  ext q; simp only [Set.mem_image2, Set.mem_sdiff, mem_distSet]; constructor
  · rintro ⟨x, hx, x', hx', rfl⟩
    refine ⟨⟨x, x', rfl⟩, fun ⟨a, b, hab⟩ ↦ ?_⟩
    obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 a.1 x
    have hsing : dist x x' ∈ singletonDistSet Y := mem_singletonDistSet_of_ne_isoGenSetoid h1
      (by rw [mem_equivClass.mp hx, mem_equivClass.mp hx']; exact hc)
    have hFb : F b.1 = x' := IsSingletonDist.eq_of_dist_eq hsing (x := x)
      (calc dist x (F b.1) = dist (F a.1) (F b.1) := by rw [hF]
        _ = dist a.1 b.1 := F.dist_eq a.1 b.1
        _ = dist x x' := hab) rfl
    have hrel := isInvariantSetoid_isoGenSetoid Y F a.1 b.1 (EquivClass.eq_of_mem a.2 b.2)
    rw [hF, hFb] at hrel; exact hc ((mem_equivClass.mp hx).symm.trans
      ((Quotient.sound hrel).trans (mem_equivClass.mp hx')))
  · rintro ⟨⟨a, b, rfl⟩, hnot⟩
    have hx₀ : c₀.out ∈ EquivClass (isoGenSetoid Y) c₀ := EquivClass.out_mem _ c₀
    obtain ⟨y, hy⟩ := h1.exists_dist_eq_of_mem_distSet (dist_mem_distSet a b) c₀.out
    refine ⟨c₀.out, hx₀, y, ?_, hy⟩; rw [mem_equivClass]
    exact (hcov ⟦y⟧).resolve_left fun hy0 ↦ hnot ⟨⟨c₀.out, hx₀⟩, ⟨y, hy0⟩, hy⟩

/-- Every inter-component distance is a singleton distance in `Y`. -/
theorem twoComp_mem_singletonDistSet {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀)) : q ∈ singletonDistSet Y := by
  rw [← twoComp_image2_dist_eq h1 hc hcov] at hq; obtain ⟨x, hx, x', hx', rfl⟩ := hq
  exact mem_singletonDistSet_of_ne_isoGenSetoid h1
    (by rw [mem_equivClass.mp hx, mem_equivClass.mp hx']; exact hc)

/-- Unique involution $f_q : Y \to Y$ sending each point to its partner at distance $q$. -/
noncomputable def twoCompSwap {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀)) (y : Y) : Y :=
  ((twoComp_mem_singletonDistSet h1 hc hcov hq) y).choose

/-- Distance specification for `twoCompSwap`. -/
theorem twoCompSwap_dist {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (y : Y) : dist y (twoCompSwap h1 hc hcov hq y) = q :=
  ((twoComp_mem_singletonDistSet h1 hc hcov hq) y).choose_spec.1

/-- Uniqueness characterization of `twoCompSwap`. -/
theorem twoCompSwap_eq {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    {y y' : Y} (hdist : dist y y' = q) : y' = twoCompSwap h1 hc hcov hq y :=
  ((twoComp_mem_singletonDistSet h1 hc hcov hq) y).choose_spec.2 y' hdist

/-- `twoCompSwap` is an involution on $Y$. -/
theorem twoCompSwap_invol {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (y : Y) : twoCompSwap h1 hc hcov hq (twoCompSwap h1 hc hcov hq y) = y :=
  (twoCompSwap_eq h1 hc hcov hq ((dist_comm _ _).trans (twoCompSwap_dist h1 hc hcov hq y))).symm

/-- `twoCompSwap` maps `c₀` into `c₁`. -/
theorem twoCompSwap_mem_right
    {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    {x : Y} (hx : x ∈ EquivClass (isoGenSetoid Y) c₀) :
    twoCompSwap h1 hc hcov hq x ∈ EquivClass (isoGenSetoid Y) c₁ := by
  rw [mem_equivClass]; refine (hcov _).resolve_left fun h0 ↦ hq.2 ?_
  exact mem_distSet.mpr ⟨⟨x, hx⟩, ⟨twoCompSwap h1 hc hcov hq x, h0⟩,
    twoCompSwap_dist h1 hc hcov hq x⟩

/-- `twoCompSwap` maps `c₁` into `c₀`. -/
theorem twoCompSwap_mem_left {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    {x' : Y} (hx' : x' ∈ EquivClass (isoGenSetoid Y) c₁) :
    twoCompSwap h1 hc hcov hq x' ∈ EquivClass (isoGenSetoid Y) c₀ := by
  rw [mem_equivClass]; refine (hcov _).resolve_right fun h1' ↦ hq.2 ?_
  obtain ⟨e⟩ := equivClass_isoGenSetoid_isometryEquiv h1 c₁ c₀
  refine mem_distSet.mpr ⟨e ⟨x', hx'⟩, e ⟨twoCompSwap h1 hc hcov hq x', h1'⟩, ?_⟩
  simpa only [e.dist_eq, Subtype.dist_eq] using twoCompSwap_dist h1 hc hcov hq x'

/-- Restricted to `EquivClass (isoGenSetoid Y) c₀`, `twoCompSwap` is an isometry. -/
theorem twoCompSwap_isometry {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    {x y : Y} (hx : x ∈ EquivClass (isoGenSetoid Y) c₀)
    (hy : y ∈ EquivClass (isoGenSetoid Y) c₀) :
    dist (twoCompSwap h1 hc hcov hq x) (twoCompSwap h1 hc hcov hq y) = dist x y := by
  let fq := twoCompSwap h1 hc hcov hq
  have hsing_q' : dist x (fq y) ∈ singletonDistSet Y := mem_singletonDistSet_of_ne_isoGenSetoid h1
    (by rw [mem_equivClass.mp hx, mem_equivClass.mp (twoCompSwap_mem_right h1 hc hcov hq hy)]
        exact hc)
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 (fq y) x
  have hFy : F y = fq x := IsSingletonDist.eq_of_dist_eq
    (twoComp_mem_singletonDistSet h1 hc hcov hq) (x := x)
    (by rw [← hF, F.dist_eq, dist_comm, twoCompSwap_dist]) (twoCompSwap_dist h1 hc hcov hq x)
  have hFx : F x = fq y := IsSingletonDist.eq_of_dist_eq hsing_q' (x := x)
    (by rw [← hF, F.dist_eq, dist_comm]) rfl
  calc dist (fq x) (fq y) = dist (F y) (F x) := by rw [hFy, hFx]
    _ = dist x y := (F.dist_eq y x).trans (dist_comm y x)

/-- `twoCompSwap` commutes with every isometric automorphism of $Y$. -/
theorem twoCompSwap_comm {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (g : Y ≃ᵢ Y) (y : Y) : twoCompSwap h1 hc hcov hq (g y) = g (twoCompSwap h1 hc hcov hq y) :=
  (twoCompSwap_eq h1 hc hcov hq ((g.dist_eq y _).trans (twoCompSwap_dist h1 hc hcov hq y))).symm

/-- Canonical bijection `RainbowDuplicate (EquivClass (isoGenSetoid Y) c₀) ≃ Y`. -/
noncomputable def twoCompEquiv {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀)) :
    RainbowDuplicate (EquivClass (isoGenSetoid Y) c₀) ≃ Y := by
  classical
  exact
    { toFun := fun p ↦ if p.copy = 0 then p.pt.1 else twoCompSwap h1 hc hcov hq p.pt.1
      invFun := fun y ↦ if hy : ⟦y⟧ = c₀ then ⟨⟨y, hy⟩, 0⟩
        else ⟨⟨twoCompSwap h1 hc hcov hq y,
          twoCompSwap_mem_left h1 hc hcov hq ((hcov ⟦y⟧).resolve_left hy)⟩, 1⟩
      left_inv := fun p ↦ by
        rcases fin2_cases p.copy with h | h <;> simp only [h, ↓reduceIte, one_ne_zero]
        · simp only [mem_equivClass.mp p.pt.2, ↓reduceDIte]; exact RainbowDuplicate.ext rfl h.symm
        · have h1' : ¬ ⟦twoCompSwap h1 hc hcov hq p.pt.1⟧ = c₀ := fun h0 ↦
            hc.symm ((mem_equivClass.mp (twoCompSwap_mem_right h1 hc hcov hq p.pt.2)).symm.trans h0)
          simp only [h1', ↓reduceDIte]
          exact RainbowDuplicate.ext (Subtype.ext (twoCompSwap_invol h1 hc hcov hq _)) h.symm
      right_inv := fun y ↦ by by_cases hy : ⟦y⟧ = c₀ <;> simp [hy, twoCompSwap_invol] }

/-- Within each copy, `twoCompEquiv` preserves distances on `c₀`. -/
theorem twoCompEquiv_same_copy_dist {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    {a b : RainbowDuplicate (EquivClass (isoGenSetoid Y) c₀)} (hcp : a.copy = b.copy) :
    dist (twoCompEquiv h1 hc hcov hq a) (twoCompEquiv h1 hc hcov hq b) = dist a.pt b.pt := by
  dsimp only [twoCompEquiv, Equiv.coe_fn_mk]
  rcases fin2_cases a.copy with ha | ha <;> rw [← hcp, ha]
  · simp [Subtype.dist_eq]
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact twoCompSwap_isometry h1 hc hcov hq a.pt.2 b.pt.2

/-- For a $1$-homogeneous space with two components, `H = im(ρ_{c₀})` acts simply transitively
on `EquivClass (isoGenSetoid Y) c₀`. -/
theorem twoCompH_unique : ∀ x y : EquivClass (isoGenSetoid Y) c₀,
    ∃! h : (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range, h.1 x = y := by
  have _ : Nontrivial (Quotient (isoGenSetoid Y)) := ⟨⟨c₀, c₁, hc⟩⟩
  have hu := isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen h1
  have hle : ∀ a b c : Quotient (isoGenSetoid Y), a = b ∨ b = c ∨ a = c := fun a b c ↦ by
    rcases hcov a with rfl | rfl <;> rcases hcov b with rfl | rfl <;>
      rcases hcov c with rfl | rfl <;> tauto
  intro x y
  let f : ({x} : Set (EquivClass (isoGenSetoid Y) c₀)) ≃ᵢ
      ({y} : Set (EquivClass (isoGenSetoid Y) c₀)) :=
    { toFun := fun _ ↦ ⟨y, Set.mem_singleton y⟩, invFun := fun _ ↦ ⟨x, Set.mem_singleton x⟩
      left_inv := fun a ↦ Subtype.ext (Set.mem_singleton_iff.mp a.2).symm
      right_inv := fun b ↦ Subtype.ext (Set.mem_singleton_iff.mp b.2).symm
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        simp [Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
          (Set.mem_singleton_iff.mp b.2).symm)] }
  obtain ⟨g, hg, hgx⟩ :=
    (isInvariantSetoid_isoGenSetoid Y).exists_mem_range_componentRestrictHom_of_le_two
      hle c₀ h1 {x} {y} f (Set.finite_singleton x) (by simp)
  refine ⟨⟨g, hg⟩, hgx ⟨x, Set.mem_singleton x⟩, fun ⟨g', hg'⟩ hgx' ↦ ?_⟩
  obtain ⟨k, hk⟩ := hg; obtain ⟨k', hk'⟩ := hg'
  obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu x.1 y.1
  have hkx := hgx ⟨x, Set.mem_singleton x⟩; dsimp only [f] at hkx
  have hk_eq : k = k' := Subtype.ext ((huniq k.1 (by
    simpa [← hk] using congrArg Subtype.val hkx)).trans
    (huniq k'.1 (by simpa [← hk'] using congrArg Subtype.val hgx')).symm)
  exact Subtype.ext (hk'.symm.trans (hk_eq ▸ hk))

/-- The inter-component distance map `r(h) = dist x (f_q (h x))`. -/
noncomputable def twoCompR {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (h : (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range) : ℝ :=
  dist c₀.out (twoCompSwap h1 hc hcov hq (h.1 ⟨c₀.out, EquivClass.out_mem _ c₀⟩).1)

/-- `twoCompR` is independent of the choice of basepoint $x \in X$. -/
theorem twoCompR_eq {q : ℝ} (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (h : (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range)
    (x : EquivClass (isoGenSetoid Y) c₀) :
    twoCompR h1 hc hcov hq h = dist x.1 (twoCompSwap h1 hc hcov hq (h.1 x).1) := by
  let x₀ : EquivClass (isoGenSetoid Y) c₀ := ⟨c₀.out, EquivClass.out_mem _ c₀⟩
  obtain ⟨k, hkx⟩ := (twoCompH_unique h1 hc hcov x₀ x).exists; obtain ⟨kY, hkY⟩ := k.2
  have hcomm := congrArg (fun u : (componentRestrictHom _ c₀).range ↦ u.1 x₀)
    (twoCompH_comm h1 hc h k)
  change h.1 (k.1 x₀) = k.1 (h.1 x₀) at hcomm; rw [hkx] at hcomm
  have hkx_val : kY.1 x₀.1 = x.1 := by simpa [← hkY] using congrArg Subtype.val hkx
  have hkh_val : (h.1 x).1 = kY.1 (h.1 x₀).1 := by simpa [← hkY] using congrArg Subtype.val hcomm
  dsimp only [twoCompR]; rw [hkh_val, twoCompSwap_comm h1 hc hcov hq kY.1]
  conv_lhs => rw [← kY.1.dist_eq x₀.1 (twoCompSwap h1 hc hcov hq (h.1 x₀).1)]
  rw [hkx_val]

/-- Every value of `twoCompR` belongs to `(0, ∞) \ distSet X`. -/
theorem twoCompR_mem_Ioi_sdiff {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀))
    (h : (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range) :
    twoCompR h1 hc hcov hq h ∈ Set.Ioi (0 : ℝ) \ distSet (EquivClass (isoGenSetoid Y) c₀) := by
  let x₀ : EquivClass (isoGenSetoid Y) c₀ := ⟨c₀.out, EquivClass.out_mem _ c₀⟩
  let y := twoCompSwap h1 hc hcov hq (h.1 x₀).1
  have hy1 : y ∈ EquivClass (isoGenSetoid Y) c₁ := twoCompSwap_mem_right h1 hc hcov hq (h.1 x₀).2
  refine ⟨dist_pos.mpr fun heq ↦ hc (by
    change x₀.1 = y at heq; rw [← mem_equivClass.mp x₀.2, heq, mem_equivClass.mp hy1]),
    fun hd ↦ ?_⟩
  have hmem : dist x₀.1 y ∈ Set.image2 dist (EquivClass (isoGenSetoid Y) c₀)
      (EquivClass (isoGenSetoid Y) c₁) := Set.mem_image2_of_mem x₀.2 hy1
  rw [twoComp_image2_dist_eq h1 hc hcov] at hmem; exact hmem.2 hd

/-- `twoCompR` is injective. -/
theorem twoCompR_injective {q : ℝ}
    (hq : q ∈ distSet Y \ distSet (EquivClass (isoGenSetoid Y) c₀)) :
    Function.Injective (twoCompR h1 hc hcov hq) := fun h₁ h₂ heq ↦ by
  let x₀ : EquivClass (isoGenSetoid Y) c₀ := ⟨c₀.out, EquivClass.out_mem _ c₀⟩
  have hsing : dist x₀.1 (twoCompSwap h1 hc hcov hq (h₁.1 x₀).1) ∈ singletonDistSet Y :=
    mem_singletonDistSet_of_ne_isoGenSetoid h1 (by
      rw [mem_equivClass.mp x₀.2,
        mem_equivClass.mp (twoCompSwap_mem_right h1 hc hcov hq (h₁.1 x₀).2)]
      exact hc)
  have hpt : h₁.1 x₀ = h₂.1 x₀ := Subtype.ext <| by
    simpa [twoCompSwap_invol] using
      congrArg (twoCompSwap h1 hc hcov hq) (IsSingletonDist.eq_of_dist_eq hsing rfl heq.symm)
  exact (twoCompH_unique h1 hc hcov x₀ (h₁.1 x₀)).unique rfl hpt.symm

/-- Every $1$-homogeneous space $Y$ with two isosceles-generated components `X, X'` is isometric
to an admissible rainbow duplicate of `X`. -/
theorem exists_isometryEquiv_rainbowDuplicate_of_two_components :
    let X := EquivClass (isoGenSetoid Y) c₀
    let H := (componentRestrictHom (isInvariantSetoid_isoGenSetoid Y) c₀).range
    ∃ (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
      (hr_tri : ∀ a b c : RainbowDuplicate X,
        RainbowDuplicate.distFun h_uniq r a c ≤
          RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c)
      (g : X ≃ᵢ X),
      (∀ a b : H, a * b = b * a) ∧ (∀ h : H, r h ∉ distSet X) ∧ Function.Injective r ∧
        g * g = 1 ∧ (∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) ∧
        let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
        Nonempty (RainbowDuplicate X ≃ᵢ Y) := by
  dsimp only; let hs := isInvariantSetoid_isoGenSetoid Y
  let X := EquivClass (isoGenSetoid Y) c₀; let X' := EquivClass (isoGenSetoid Y) c₁
  let H := (componentRestrictHom hs c₀).range; let h_uniq := twoCompH_unique h1 hc hcov
  have hq : dist c₀.out c₁.out ∈ distSet Y \ distSet X := by
    rw [← twoComp_image2_dist_eq h1 hc hcov]
    exact Set.mem_image2_of_mem (EquivClass.out_mem _ c₀) (EquivClass.out_mem _ c₁)
  let fq := twoCompSwap h1 hc hcov hq; let φ := twoCompEquiv h1 hc hcov hq
  let r := twoCompR h1 hc hcov hq
  have hfq_invol : ∀ y, fq (fq y) = y := twoCompSwap_invol h1 hc hcov hq
  have hfq_comm : ∀ k : Y ≃ᵢ Y, ∀ y, fq (k y) = k (fq y) := twoCompSwap_comm h1 hc hcov hq
  have hφ_dist : ∀ a b : RainbowDuplicate X,
      dist (φ a) (φ b) = RainbowDuplicate.distFun h_uniq r a b := fun ⟨xa, ca⟩ ⟨xb, cb⟩ ↦ by
    rcases fin2_cases ca with rfl | rfl <;> rcases fin2_cases cb with rfl | rfl
    · simp only [RainbowDuplicate.distFun_same]
      exact twoCompEquiv_same_copy_dist h1 hc hcov hq rfl
    · simp only [RainbowDuplicate.distFun_zero_one, φ, twoCompEquiv, Equiv.coe_fn_mk,
        one_ne_zero, ↓reduceIte]
      dsimp only [r]; rw [twoCompR_eq h1 hc hcov hq _ xa, uniqueShift_apply]
    · simp only [RainbowDuplicate.distFun_one_zero, φ, twoCompEquiv, Equiv.coe_fn_mk,
        one_ne_zero, ↓reduceIte]
      dsimp only [r]; rw [dist_comm, twoCompR_eq h1 hc hcov hq _ xb, uniqueShift_apply]
    · simp only [RainbowDuplicate.distFun_same]
      exact twoCompEquiv_same_copy_dist h1 hc hcov hq rfl
  obtain ⟨f, hf⟩ := isHomogeneousOfDegree_one_iff.mp h1 c₀.out c₁.out
  have hf_out : f ∉ autFixSubgroup (isoGenSetoid Y) := fun hmem ↦ hc (by
    rw [← Quotient.out_eq c₀, ← Quotient.out_eq c₁, ← hf]
    exact (Quotient.sound ((mem_autFixSubgroup.mp hmem) c₀.out)).symm)
  have hf_sq : f * f = 1 :=
    ((aut_mem_autFixSubgroup_or_moves_all_sq_one h1 f).resolve_left hf_out).2
  have hff : ∀ y : Y, f (f y) = y := fun y ↦ DFunLike.congr_fun hf_sq y
  have hf_swap : ∀ y : Y, y ∈ X → f y ∈ X' := fun y hy ↦ by
    rw [mem_equivClass]
    refine (hcov _).resolve_left fun hy0 ↦ hf_out (mem_autFixSubgroup.mpr fun _ ↦ ?_)
    have hrel := hs f y c₀.out (EquivClass.eq_of_mem hy (EquivClass.out_mem _ c₀))
    have hfc₀ : f c₀.out ∈ X := mem_equivClass.mpr ((Quotient.sound hrel).symm.trans hy0)
    rw [hf, mem_equivClass, Quotient.out_eq] at hfc₀; exact absurd hfc₀ hc.symm
  have hf_swap' : ∀ y' : Y, y' ∈ X' → f y' ∈ X := fun y' hy' ↦ by
    have hf_im : f '' X = X' := by
      rw [hs.image_equivClass_eq f (EquivClass.out_mem _ c₀), hf, Quotient.out_eq]
    obtain ⟨y, _, rfl⟩ := hf_im.symm.subset hy'; rwa [hff y]
  let g : X ≃ᵢ X :=
    { toFun := fun x ↦ ⟨fq (f x.1), twoCompSwap_mem_left h1 hc hcov hq (hf_swap x.1 x.2)⟩
      invFun := fun x ↦ ⟨f (fq x.1), hf_swap' _ (twoCompSwap_mem_right h1 hc hcov hq x.2)⟩
      left_inv := fun x ↦ Subtype.ext (by change f (fq (fq (f x.1))) = x.1; rw [hfq_invol, hff])
      right_inv := fun x ↦ Subtype.ext (by change fq (f (f (fq x.1))) = x.1; rw [hff, hfq_invol])
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        change dist (fq (f x₁.1)) (fq (f x₂.1)) = dist x₁.1 x₂.1
        rw [hfq_comm f x₁.1, hfq_comm f x₂.1, f.dist_eq]
        exact twoCompSwap_isometry h1 hc hcov hq x₁.2 x₂.2 }
  have hg_sq : g * g = 1 := IsometryEquiv.ext fun x ↦ Subtype.ext <| by
    change fq (f (fq (f x.1))) = x.1; rw [hfq_comm f (fq (f x.1)), hfq_invol, hff]
  have hr_pos : ∀ h : H, 0 < r h := fun h ↦ (twoCompR_mem_Ioi_sdiff h1 hc hcov hq h).1
  have hr_tri : ∀ a b c : RainbowDuplicate X,
      RainbowDuplicate.distFun h_uniq r a c ≤
        RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c :=
    fun a b c ↦ by rw [← hφ_dist, ← hφ_dist, ← hφ_dist]; exact dist_triangle (φ a) (φ b) (φ c)
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  let φ_iso : RainbowDuplicate X ≃ᵢ Y :=
    { toEquiv := φ, isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        change dist (φ a) (φ b) = dist a b; rw [RainbowDuplicate.dist_eq, hφ_dist] }
  refine ⟨h_uniq, r, hr_pos, hr_tri, g, twoCompH_comm h1 hc,
    fun h ↦ (twoCompR_mem_Ioi_sdiff h1 hc hcov hq h).2, twoCompR_injective h1 hc hcov hq,
    hg_sq, fun ⟨h, k, hk⟩ ↦ ?_, ⟨φ_iso⟩⟩
  rw [inv_eq_of_mul_eq_one_right hg_sq]; refine IsometryEquiv.ext fun x ↦ Subtype.ext ?_
  have hk_eq : ∀ u : X, (h u).1 = k.1 u.1 := fun u ↦ by
    rw [← hk]; exact coe_componentRestrictHom_apply hs c₀ k u
  have hinv_eq : ∀ u : X, (h⁻¹ u).1 = (k⁻¹).1 u.1 := fun u ↦ by
    rw [← hk, ← map_inv]; exact coe_componentRestrictHom_apply hs c₀ k⁻¹ u
  change fq (f (h (g x)).1) = (h⁻¹ x).1; rw [hk_eq, hinv_eq]
  change fq (f (k.1 (fq (f x.1)))) = (k⁻¹).1 x.1
  rw [← hfq_comm k.1 (f x.1), ← hfq_comm f (k.1 (f x.1)), hfq_invol]
  have hconj := DFunLike.congr_fun (conj_autFixSubgroup_eq_inv_isoGenSetoid h1 k.2 hf_out) x.1
  rw [inv_eq_of_mul_eq_one_right hf_sq] at hconj; exact hconj

end TwoComponents

/-! ### Classification of $1$- and $2$-homogeneous metric spaces -/

section Classification

/-- Every isosceles-generated component of a $1$-homogeneous metric space is itself
isosceles-generated. -/
theorem isIsoscelesGenerated_equivClass_isoGenSetoid {X : Type*} [MetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (c : Quotient (isoGenSetoid X)) :
    IsIsoscelesGenerated (EquivClass (isoGenSetoid X) c) := by
  rw [isIsoscelesGenerated_iff_forall_rel]; rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hxy : isoGenSetoid X x y := EquivClass.eq_of_mem hx hy; rw [isoGenSetoid_iff] at hxy
  have haux : ∀ {a b : X},
      Relation.EqvGen (fun p q : X ↦ ∃ z : X, z ≠ q ∧ dist p q = dist p z) a b →
      ∀ ha : a ∈ EquivClass (isoGenSetoid X) c, ∀ hb : b ∈ EquivClass (isoGenSetoid X) c,
        Relation.EqvGen (fun p q : EquivClass (isoGenSetoid X) c ↦
          ∃ z : EquivClass (isoGenSetoid X) c, z ≠ q ∧ dist p q = dist p z)
          ⟨a, ha⟩ ⟨b, hb⟩ := fun hab ↦ by
    induction hab with
    | rel p q hpq =>
      intro hp hq; obtain ⟨z, hzq, hd⟩ := hpq
      have hz : z ∈ EquivClass (isoGenSetoid X) c := by
        rw [mem_equivClass]; by_contra hzc
        have hne : (⟦p⟧ : Quotient (isoGenSetoid X)) ≠ ⟦z⟧ := by
          rw [mem_equivClass.mp hp]; exact Ne.symm hzc
        exact hzq (IsSingletonDist.eq_of_dist_eq (mem_singletonDistSet_of_ne_isoGenSetoid h1 hne)
          rfl hd)
      exact Relation.EqvGen.rel _ _ ⟨⟨z, hz⟩, fun h ↦ hzq (congrArg Subtype.val h), hd⟩
    | refl _ => intro _ _; exact Relation.EqvGen.refl _
    | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
    | trans _ q _ hpq _ ih1 ih2 =>
      intro hp hs
      have hq : q ∈ EquivClass (isoGenSetoid X) c :=
        mem_equivClass.mpr ((Quotient.sound hpq).symm.trans (mem_equivClass.mp hp))
      exact Relation.EqvGen.trans _ _ _ (ih1 hp hq) (ih2 hq hs)
  exact isoGenSetoid_iff.mpr (haux hxy hx hy)

/-- Every $1$-homogeneous metric space is either isosceles-generated, isometric to an admissible
rainbow duplicate of an isosceles-generated space, or a Boolean metric space. -/
theorem homogeneous_one_cases (X : Type*) [MetricSpace X] (h1 : IsHomogeneousOfDegree X 1) :
    IsIsoscelesGenerated X ∨
      (∃ (c : Quotient (isoGenSetoid X)) (H : Subgroup (EquivClass (isoGenSetoid X) c ≃ᵢ
          EquivClass (isoGenSetoid X) c))
        (h_uniq : ∀ x y : EquivClass (isoGenSetoid X) c, ∃! h : H, h.1 x = y)
        (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
        (hr_tri : ∀ a b c' : RainbowDuplicate (EquivClass (isoGenSetoid X) c),
          RainbowDuplicate.distFun h_uniq r a c' ≤
            RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c')
        (g : EquivClass (isoGenSetoid X) c ≃ᵢ EquivClass (isoGenSetoid X) c),
        IsIsoscelesGenerated (EquivClass (isoGenSetoid X) c) ∧ (∀ a b : H, a * b = b * a) ∧
          (∀ h : H, r h ∉ distSet (EquivClass (isoGenSetoid X) c)) ∧ Function.Injective r ∧
          g * g = 1 ∧ (∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) ∧
          let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
          Nonempty (RainbowDuplicate (EquivClass (isoGenSetoid X) c) ≃ᵢ X)) ∨
      IsBooleanMetricSpace X := by
  by_cases hsub : Subsingleton (Quotient (isoGenSetoid X))
  · exact Or.inl hsub
  · have hnt : Nontrivial (Quotient (isoGenSetoid X)) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨c₀, c₁, hc⟩ := exists_pair_ne (Quotient (isoGenSetoid X))
    by_cases hcov : ∀ c : Quotient (isoGenSetoid X), c = c₀ ∨ c = c₁
    · obtain ⟨h_uniq, r, hr_pos, hr_tri, g, h_ab, hr_disj, hr_inj, hg_sq, hg_conj, he⟩ :=
        exists_isometryEquiv_rainbowDuplicate_of_two_components h1 hc hcov
      exact Or.inr (Or.inl ⟨c₀, _, h_uniq, r, hr_pos, hr_tri, g,
        isIsoscelesGenerated_equivClass_isoGenSetoid h1 c₀,
        h_ab, hr_disj, hr_inj, hg_sq, hg_conj, he⟩)
    · push Not at hcov; obtain ⟨c₂, hc20, hc21⟩ := hcov
      exact Or.inr (Or.inr
        (isBoolean_of_three_isoGen_components h1 ⟨c₀, c₁, c₂, hc, hc21.symm, hc20.symm⟩).2)

/-- Every $2$-homogeneous metric space is either isosceles-generated or isosceles-free. -/
theorem homogeneous_two_cases (X : Type*) [MetricSpace X] (h2 : IsHomogeneousOfDegree X 2) :
    IsIsoscelesGenerated X ∨ IsIsoscelesFree X := by
  by_cases hsub : Subsingleton (Quotient (isoGenSetoid X))
  · exact Or.inl hsub
  · right
    have _ : Nontrivial (Quotient (isoGenSetoid X)) := not_subsingleton_iff_nontrivial.mp hsub
    have h1 := h2.mono (by omega : 1 ≤ 2)
    rw [isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid]; intro c'
    obtain ⟨c, hc⟩ := exists_ne c'; let x := c.out
    have hsub_free : EquivClass (isoGenSetoid X) c' ⊆ EquivClass (isoFreeSetoid X h2) ⟦x⟧ :=
      fun y hy ↦ by
        rw [mem_equivClass, Quotient.eq]
        exact mem_singletonDistSet_of_ne_isoGenSetoid h1
          (by rw [mem_equivClass.mp hy, Quotient.out_eq]; exact hc.symm)
    have hfree_c' : IsIsoscelesFree (EquivClass (isoGenSetoid X) c') :=
      ⟨fun {y₁ y₂ y₃} hd ↦ Subtype.ext <| congrArg (Subtype.val : EquivClass _ ⟦x⟧ → X) <|
        @IsIsoscelesFree.eq_of_dist_eq _ _ (isIsoscelesFree_equivClass_isoFreeSetoid h2 ⟦x⟧)
          ⟨y₁.1, hsub_free y₁.2⟩ ⟨y₂.1, hsub_free y₂.2⟩ ⟨y₃.1, hsub_free y₃.2⟩ hd⟩
    intro y₁ hy₁ y₂ hy₂
    have hrel := isIsoscelesGenerated_iff_forall_rel.mp
      (isIsoscelesGenerated_equivClass_isoGenSetoid h1 c') ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact congrArg Subtype.val ((@isIsoscelesFree_iff_subsingleton_equivClass_isoGenSetoid _ _).mp
      hfree_c' ⟦⟨y₁, hy₁⟩⟧ rfl (Quotient.sound hrel).symm)

end Classification

end Papers.arxiv_2305_03163
