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

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2305_03163.AdditiveZ2Norms
public import Papers.arxiv_2305_03163.ComponentDecompositions

import Mathlib.Tactic.FinCases

/-!
# Rainbow Duplicate Construction

Formalizes the rainbow duplicate construction $X \times_r 2$, its unique-$1$-homogeneity,
Booleanity, and iterated rainbow duplicate properties, and the generation of finite homogeneous
isosceles-free spaces from a singleton space from Section 5 of Christian Bargetz, Adam Bartoš,
Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1356–1439) under standard Lean axioms.

## Main declarations

- `fin2_cases`: binary case split on `Fin 2`.
- Rainbow duplicate construction: `RainbowDuplicate` (`RainbowDuplicate.equivProd`,
  `card_rainbowDuplicate`), `uniqueShift` (`uniqueShift_spec`, `uniqueShift_eq`,
  `uniqueShift_apply`, `uniqueShift_self`, `uniqueShift_eq_of_abelian`, `uniqueShift_refl_flip`),
  `RainbowDuplicate.distFun`, `RainbowDuplicate.distFun_def`, `RainbowDuplicate.distFun_same`,
  `RainbowDuplicate.distFun_zero_one`, `RainbowDuplicate.distFun_one_zero`,
  `rainbowDuplicateMetricSpace`, `RainbowDuplicate.dist_eq`,
  `rainbowDuplicate_triangle_of_bounds`, `RainbowDuplicate.distSet_eq`,
  `RainbowDuplicate.disjoint_distSet_range`, `RainbowDuplicate.isoGenSetoid_refines`,
  `RainbowDuplicate.isoGenSetoid_iff_copy_eq_iff`, `RainbowDuplicate.embedH`,
  `RainbowDuplicate.embedH_apply`, `RainbowDuplicate.embedH_injective`, `RainbowDuplicate.flipIso`,
  `RainbowDuplicate.flipIso_apply`, `RainbowDuplicate.flipIso_mul_self`,
  `RainbowDuplicate.flipIso_ne_one`, `RainbowDuplicate.orderOf_flipIso`,
  `RainbowDuplicate.flipHom`, `RainbowDuplicate.flipHom_injective`,
  `RainbowDuplicate.zpowersFlipMulEquiv`, `RainbowDuplicate.isHomogeneousOfDegree_one`,
  `RainbowDuplicate.invMulAut`, `RainbowDuplicate.invHom`,
  `RainbowDuplicate.autMulEquivSemidirect`, `RainbowDuplicate.autMulEquivSemidirect_apply`.
- Iterated duplicate, Booleanity, and finite homogeneous isosceles-free generation:
  `RainbowDuplicate.isUniquelyHomogeneousOfDegree_one`,
  `RainbowDuplicate.isBooleanMetricSpace_iff`, `RainbowDuplicate.iterated_isBooleanMetricSpace`,
  `IsIteratedRainbowDuplicateOfSingleton`, `IsIteratedRainbowDuplicateOfSingleton.of_isometryEquiv`,
  `IsIsoscelesFree.isIteratedRainbowDuplicateOfSingleton`.

## Source correspondence

- `\label{rainbow}` (`main.tex` lines 1356–1408): `RainbowDuplicate`–
  `RainbowDuplicate.autMulEquivSemidirect`.
- `\label{itm:rainbow_unique}` & `\label{itm:rainbow_Boolean}` (`main.tex` lines 1414–1435):
  `RainbowDuplicate.isUniquelyHomogeneousOfDegree_one`–
  `RainbowDuplicate.iterated_isBooleanMetricSpace`.
- Iterated rainbow duplicate of a singleton remark (`main.tex` lines 1437–1439):
  `IsIteratedRainbowDuplicateOfSingleton`, `IsIsoscelesFree.isIteratedRainbowDuplicateOfSingleton`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-- Case split into `0` and `1` for elements of `Fin 2`. -/
theorem fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### Rainbow duplicate $X \times_r 2$ -/

/-- Underlying carrier $X \times \{0, 1\}$ for the rainbow duplicate construction. -/
@[ext]
structure RainbowDuplicate (X : Type*) where
  /-- Point coordinate in $X$. -/
  pt : X
  /-- Copy index in $\{0, 1\}$. -/
  copy : Fin 2
  deriving DecidableEq

/-- Canonical equivalence `RainbowDuplicate X ≃ X × Fin 2`. -/
def RainbowDuplicate.equivProd (X : Type*) : RainbowDuplicate X ≃ X × Fin 2 :=
  ⟨fun p ↦ (p.pt, p.copy), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem RainbowDuplicate.equivProd_apply {X : Type*} (p : RainbowDuplicate X) :
    RainbowDuplicate.equivProd X p = (p.pt, p.copy) := rfl

@[simp, grind =]
theorem RainbowDuplicate.equivProd_symm_apply {X : Type*} (q : X × Fin 2) :
    (RainbowDuplicate.equivProd X).symm q = ⟨q.1, q.2⟩ := rfl

/-- Finite-type instance on `RainbowDuplicate X`. -/
instance (X : Type*) [Fintype X] : Fintype (RainbowDuplicate X) :=
  Fintype.ofEquiv (X × Fin 2) (RainbowDuplicate.equivProd X).symm

/-- Nonemptiness of `RainbowDuplicate X` inherited from `X`. -/
instance (X : Type*) [Nonempty X] : Nonempty (RainbowDuplicate X) :=
  Nonempty.map (fun x ↦ ⟨x, 0⟩) inferInstance

@[simp, grind =]
theorem card_rainbowDuplicate (X : Type*) [Fintype X] :
    Fintype.card (RainbowDuplicate X) = Fintype.card X * 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_prod, Fintype.card_fin]

section UniqueShift

variable {X : Type*} [PseudoMetricSpace X]

/-- Unique element $h_x^y \in H$ mapping $x$ to $y$ under a simply transitive subgroup $H$. -/
noncomputable def uniqueShift (H : Subgroup (X ≃ᵢ X)) (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (x y : X) : H := (h_uniq x y).choose

/-- Existence and uniqueness specification for `uniqueShift`. -/
theorem uniqueShift_spec (H : Subgroup (X ≃ᵢ X)) (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (x y : X) : (uniqueShift H h_uniq x y).1 x = y ∧
      ∀ h : H, h.1 x = y → h = uniqueShift H h_uniq x y := (h_uniq x y).choose_spec

/-- Uniqueness characterization of `uniqueShift`. -/
theorem uniqueShift_eq (H : Subgroup (X ≃ᵢ X)) (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    {x y : X} {h : H} (hh : h.1 x = y) : uniqueShift H h_uniq x y = h :=
  ((uniqueShift_spec H h_uniq x y).2 h hh).symm

@[simp, grind =]
theorem uniqueShift_apply (H : Subgroup (X ≃ᵢ X)) (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (x y : X) : (uniqueShift H h_uniq x y).1 x = y := (uniqueShift_spec H h_uniq x y).1

@[simp, grind =]
theorem uniqueShift_self (H : Subgroup (X ≃ᵢ X)) (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (x : X) : uniqueShift H h_uniq x x = 1 := uniqueShift_eq H h_uniq rfl

/-- When $H$ is Abelian, $h_{f(x)}^{f(y)} = h_x^y$ for every $f \in H$ and $x, y \in X$. -/
theorem uniqueShift_eq_of_abelian {H : Subgroup (X ≃ᵢ X)}
    (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (h_ab : ∀ a b : H, a * b = b * a)
    (f : H) (x y : X) : uniqueShift H h_uniq (f.1 x) (f.1 y) = uniqueShift H h_uniq x y := by
  refine uniqueShift_eq H h_uniq ?_
  have hc := congrArg (fun k : H ↦ k.1 x) (h_ab (uniqueShift H h_uniq x y) f)
  change (uniqueShift H h_uniq x y).1 (f.1 x) = f.1 ((uniqueShift H h_uniq x y).1 x) at hc
  rwa [uniqueShift_apply] at hc

/-- If $g \in \mathrm{Aut}(X)$ satisfies $g h g^{-1} = h^{-1}$ for every $h \in H$, then
$h_{g(y)}^{g(x)} = h_x^y$. -/
theorem uniqueShift_refl_flip {H : Subgroup (X ≃ᵢ X)}
    (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) {g : X ≃ᵢ X}
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) (x y : X) :
    uniqueShift H h_uniq (g y) (g x) = uniqueShift H h_uniq x y := by
  let h := uniqueShift H h_uniq x y; refine uniqueShift_eq H h_uniq ?_
  have heq : g * (h⁻¹).1 * g⁻¹ = h.1 := by
    simpa [mul_assoc, Subgroup.coe_inv] using congrArg Inv.inv (hg_conj h)
  have hx : (h⁻¹).1 y = x := by
    change h.1.symm y = x; rw [← uniqueShift_apply H h_uniq x y, IsometryEquiv.symm_apply_apply]
  calc h.1 (g y) = (g * (h⁻¹).1 * g⁻¹) (g y) := by rw [heq]
    _ = g x := by change g ((h⁻¹).1 (g⁻¹ (g y))) = g x; rw [IsometryEquiv.inv_apply_self, hx]

end UniqueShift

section RainbowMetric

/-- Distance function on `RainbowDuplicate X` parametrized by inter-copy weights `r`. -/
noncomputable def RainbowDuplicate.distFun {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) (a b : RainbowDuplicate X) : ℝ :=
  if a.copy = b.copy then dist a.pt b.pt
  else if a.copy = 0 then r (uniqueShift H h_uniq a.pt b.pt)
  else r (uniqueShift H h_uniq b.pt a.pt)

/-- Definitional expansion of `RainbowDuplicate.distFun`. -/
theorem RainbowDuplicate.distFun_def {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) (a b : RainbowDuplicate X) :
    RainbowDuplicate.distFun h_uniq r a b =
      (if a.copy = b.copy then dist a.pt b.pt
       else if a.copy = 0 then r (uniqueShift H h_uniq a.pt b.pt)
       else r (uniqueShift H h_uniq b.pt a.pt)) := rfl

@[simp, grind =]
theorem RainbowDuplicate.distFun_same {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) {a b : RainbowDuplicate X} (h : a.copy = b.copy) :
    RainbowDuplicate.distFun h_uniq r a b = dist a.pt b.pt := by
  simp [RainbowDuplicate.distFun, h]

@[simp, grind =]
theorem RainbowDuplicate.distFun_zero_one {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) (x y : X) :
    RainbowDuplicate.distFun h_uniq r ⟨x, 0⟩ ⟨y, 1⟩ = r (uniqueShift H h_uniq x y) := by
  simp [RainbowDuplicate.distFun]

@[simp, grind =]
theorem RainbowDuplicate.distFun_one_zero {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) (x y : X) :
    RainbowDuplicate.distFun h_uniq r ⟨x, 1⟩ ⟨y, 0⟩ = r (uniqueShift H h_uniq y x) := by
  simp [RainbowDuplicate.distFun]

/-- Metric space structure on `RainbowDuplicate X` induced by inter-copy distances `r`. -/
@[instance_reducible]
noncomputable def rainbowDuplicateMetricSpace {X : Type*} [MetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y)
    (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
    (hr_tri : ∀ a b c : RainbowDuplicate X,
      RainbowDuplicate.distFun h_uniq r a c ≤
        RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c) :
    MetricSpace (RainbowDuplicate X) where
  dist := RainbowDuplicate.distFun h_uniq r
  dist_self a := by simp [RainbowDuplicate.distFun]
  dist_comm a b := by
    rcases a with ⟨xa, ca⟩; rcases b with ⟨xb, cb⟩; dsimp only [RainbowDuplicate.distFun]
    fin_cases ca <;> fin_cases cb <;> simp [dist_comm]
  dist_triangle := hr_tri
  eq_of_dist_eq_zero {a b} h := by
    rcases a with ⟨xa, ca⟩; rcases b with ⟨xb, cb⟩; dsimp only [RainbowDuplicate.distFun] at h
    fin_cases ca <;> fin_cases cb <;> first
      | exact RainbowDuplicate.ext (dist_eq_zero.mp (by simpa using h)) rfl
      | (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, zero_ne_one, one_ne_zero,
          ↓reduceIte] at h; exact absurd h (hr_pos _).ne')

/-- Closed-form distance formula on `RainbowDuplicate X`. -/
theorem RainbowDuplicate.dist_eq {X : Type*} [MetricSpace X] {H : Subgroup (X ≃ᵢ X)}
    (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
    (hr_tri : ∀ a b c : RainbowDuplicate X,
      RainbowDuplicate.distFun h_uniq r a c ≤
        RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c)
    (a b : RainbowDuplicate X) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    dist a b = RainbowDuplicate.distFun h_uniq r a b := rfl

private lemma uniqueShift_ne_left {X : Type*} [PseudoMetricSpace X] {H : Subgroup (X ≃ᵢ X)}
    (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) {x y z : X} (hxy : x ≠ y) :
    uniqueShift H h_uniq x z ≠ uniqueShift H h_uniq y z := fun heq ↦ by
  have hz : (uniqueShift H h_uniq y z).1 x = z := by rw [← heq, uniqueShift_apply]
  exact hxy ((uniqueShift H h_uniq y z).1.injective
    (hz.trans (uniqueShift_apply H h_uniq y z).symm))

private lemma uniqueShift_ne_right {X : Type*} [PseudoMetricSpace X] {H : Subgroup (X ≃ᵢ X)}
    (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) {x y z : X} (hyz : y ≠ z) :
    uniqueShift H h_uniq x y ≠ uniqueShift H h_uniq x z := fun heq ↦ by
  have h1 := uniqueShift_apply H h_uniq x y; rw [heq] at h1
  exact hyz (h1.symm.trans (uniqueShift_apply H h_uniq x z))

/-- Criterion for the rainbow duplicate triangle inequality via separation `m` and diameter `M`. -/
theorem rainbowDuplicate_triangle_of_bounds {X : Type*} [PseudoMetricSpace X]
    {H : Subgroup (X ≃ᵢ X)} (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (r : H → ℝ) {m M : ℝ}
    (hm : ∀ x y : X, x ≠ y → m ≤ dist x y) (hM : ∀ x y : X, dist x y ≤ M)
    (hdiff : ∀ h h' : H, h ≠ h' → |r h - r h'| ≤ m) (hge : ∀ h : H, M ≤ r h)
    (a b c : RainbowDuplicate X) :
    RainbowDuplicate.distFun h_uniq r a c ≤
      RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c := by
  have h1 : ∀ {u v : X} {h₁ h₂ : H}, (u = v → h₁ = h₂) → (u ≠ v → h₁ ≠ h₂) →
      r h₁ ≤ dist u v + r h₂ := fun {u v h₁ h₂} heq hne ↦ by
    by_cases huv : u = v
    · rw [heq huv, huv, dist_self, zero_add]
    · linarith [abs_sub_le_iff.mp (hdiff h₁ h₂ (hne huv)), hm u v huv]
  have h2 : ∀ (u v : X) (h₁ h₂ : H), dist u v ≤ r h₁ + r h₂ := fun u v h₁ h₂ ↦ by
    have hM0 : 0 ≤ M := dist_nonneg.trans (hM u v); linarith [hM u v, hge h₁, hge h₂]
  rcases a with ⟨xa, ca⟩; rcases b with ⟨xb, cb⟩; rcases c with ⟨xc, cc⟩
  dsimp only [RainbowDuplicate.distFun]
  fin_cases ca <;> fin_cases cb <;> fin_cases cc <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte] <;>
    first
      | exact dist_triangle xa xb xc | exact h2 xa xc _ _
      | exact h1 (fun h ↦ by subst h; rfl) (uniqueShift_ne_left h_uniq)
      | exact h1 (fun h ↦ by subst h; rfl) (uniqueShift_ne_right h_uniq)
      | (rw [add_comm]; exact h1 (fun h ↦ by subst h; rfl)
          (fun hne ↦ (uniqueShift_ne_right h_uniq hne).symm))
      | (rw [add_comm]; exact h1 (fun h ↦ by subst h; rfl)
          (fun hne ↦ uniqueShift_ne_left h_uniq hne.symm))

end RainbowMetric

section RainbowConstruction

variable {X : Type*} [MetricSpace X] {H : Subgroup (X ≃ᵢ X)}
  (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
  (hr_tri : ∀ a b c : RainbowDuplicate X,
    RainbowDuplicate.distFun h_uniq r a c ≤
      RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c)

/-- The distance set of a nonempty rainbow duplicate is `distSet X ∪ Set.range r`. -/
theorem RainbowDuplicate.distSet_eq [Nonempty X] :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    distSet (RainbowDuplicate X) = distSet X ∪ Set.range r := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  ext d; simp only [mem_distSet, Set.mem_union, Set.mem_range]; constructor
  · rintro ⟨a, b, rfl⟩; rw [RainbowDuplicate.dist_eq]; dsimp only [RainbowDuplicate.distFun]
    split_ifs <;> [exact Or.inl ⟨a.pt, b.pt, rfl⟩; exact Or.inr ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]
  · rintro (⟨x, y, rfl⟩ | ⟨h, rfl⟩)
    · refine ⟨⟨x, 0⟩, ⟨y, 0⟩, ?_⟩; rw [RainbowDuplicate.dist_eq]; simp [RainbowDuplicate.distFun]
    · obtain ⟨x₀⟩ := ‹Nonempty X›; refine ⟨⟨x₀, 0⟩, ⟨h.1 x₀, 1⟩, ?_⟩
      rw [RainbowDuplicate.dist_eq]; dsimp only [RainbowDuplicate.distFun]
      simp only [zero_ne_one, ↓reduceIte, uniqueShift_eq H h_uniq rfl]

/-- When `r` takes values outside `distSet X`, `distSet X` and `Set.range r` are disjoint. -/
theorem RainbowDuplicate.disjoint_distSet_range (hr_disj : ∀ h : H, r h ∉ distSet X) :
    Disjoint (distSet X) (Set.range r) := Set.disjoint_right.mpr fun _ ⟨h, hh⟩ ↦ hh ▸ hr_disj h

/-- When `r` is injective and disjoint from `distSet X`, `isoGenSetoid` refines the copies. -/
theorem RainbowDuplicate.isoGenSetoid_refines
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    {u v : RainbowDuplicate X} :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    isoGenSetoid (RainbowDuplicate X) u v → u.copy = v.copy := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  intro h; rw [isoGenSetoid_iff] at h
  induction h with
  | rel a b hab =>
    by_contra hne; obtain ⟨z, hzb, hd⟩ := hab
    rw [RainbowDuplicate.dist_eq, RainbowDuplicate.dist_eq] at hd
    dsimp only [RainbowDuplicate.distFun] at hd
    rcases fin2_cases a.copy with ha | ha <;> rcases fin2_cases b.copy with hb | hb <;>
      rcases fin2_cases z.copy with hz | hz <;>
      simp only [ha, hb, hz, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] at hd <;>
      first
        | exact absurd (ha.trans hb.symm) hne | exact hr_disj _ (hd ▸ dist_mem_distSet a.pt z.pt)
        | (have h1 := uniqueShift_apply H h_uniq a.pt b.pt
           rw [hr_inj hd, uniqueShift_apply H h_uniq a.pt z.pt] at h1
           exact hzb (RainbowDuplicate.ext h1 (hz.trans hb.symm)))
        | (have h1 := uniqueShift_apply H h_uniq b.pt a.pt; rw [hr_inj hd] at h1
           exact hzb (RainbowDuplicate.ext ((uniqueShift H h_uniq z.pt a.pt).1.injective
             (h1.trans (uniqueShift_apply H h_uniq z.pt a.pt).symm)).symm (hz.trans hb.symm)))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- `isoGenSetoid` on `RainbowDuplicate X` coincides with copy equality iff `X` is
isosceles-generated. -/
theorem RainbowDuplicate.isoGenSetoid_iff_copy_eq_iff
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    (∀ u v : RainbowDuplicate X, isoGenSetoid (RainbowDuplicate X) u v ↔ u.copy = v.copy) ↔
      IsIsoscelesGenerated X := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri; constructor
  · intro heq; rw [isIsoscelesGenerated_iff_forall_rel]; intro x y
    have hrel := isoGenSetoid_iff.mp ((heq ⟨x, 0⟩ ⟨y, 0⟩).mpr rfl)
    have haux : ∀ {a b : RainbowDuplicate X},
        Relation.EqvGen (fun p q : RainbowDuplicate X ↦
          ∃ z : RainbowDuplicate X, z ≠ q ∧ dist p q = dist p z) a b →
        a.copy = 0 → b.copy = 0 → isoGenSetoid X a.pt b.pt := fun hab ↦ by
      induction hab with
      | rel p q hpq =>
        intro hp0 hq0; obtain ⟨z, hzq, hd⟩ := hpq
        rw [RainbowDuplicate.dist_eq, RainbowDuplicate.dist_eq] at hd
        dsimp only [RainbowDuplicate.distFun] at hd
        rcases fin2_cases z.copy with hz | hz <;>
          simp only [hp0, hq0, hz, Fin.isValue, zero_ne_one, ↓reduceIte] at hd
        · exact Relation.EqvGen.rel p.pt q.pt
            ⟨z.pt, fun h ↦ hzq (RainbowDuplicate.ext h (hz.trans hq0.symm)), hd⟩
        · exact absurd hd (fun h' ↦ hr_disj _ (h' ▸ dist_mem_distSet p.pt q.pt))
      | refl _ => intro _ _; exact Relation.EqvGen.refl _
      | symm _ _ _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
      | trans _ q _ hpq _ ih1 ih2 =>
        intro hp0 hs0; exact Relation.EqvGen.trans _ _ _
          (ih1 hp0 ((RainbowDuplicate.isoGenSetoid_refines
            h_uniq r hr_pos hr_tri hr_disj hr_inj hpq).symm.trans hp0))
          (ih2 ((RainbowDuplicate.isoGenSetoid_refines
            h_uniq r hr_pos hr_tri hr_disj hr_inj hpq).symm.trans hp0) hs0)
    exact haux hrel rfl rfl
  · intro hgen u v
    refine ⟨RainbowDuplicate.isoGenSetoid_refines h_uniq r hr_pos hr_tri hr_disj hr_inj,
      fun hcp ↦ ?_⟩
    let layer : X → RainbowDuplicate X := fun x ↦ ⟨x, u.copy⟩
    have hlayer : Isometry layer := Isometry.of_dist_eq fun x y ↦ by
      rw [RainbowDuplicate.dist_eq]; simp [RainbowDuplicate.distFun, layer]
    exact (RainbowDuplicate.ext rfl hcp : layer v.pt = v) ▸
      Isometry.isoGenSetoid_map hlayer (isIsoscelesGenerated_iff_forall_rel.mp hgen u.pt v.pt)

/-- Group embedding $h \mapsto h \times \mathrm{id}$ into $\mathrm{Aut}(X \times_r 2)$. -/
noncomputable def RainbowDuplicate.embedH (h_ab : ∀ a b : H, a * b = b * a) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    H →* (RainbowDuplicate X ≃ᵢ RainbowDuplicate X) := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  exact
    { toFun := fun h ↦
        { toFun := fun p ↦ ⟨h.1 p.pt, p.copy⟩, invFun := fun p ↦ ⟨h.1.symm p.pt, p.copy⟩
          left_inv := fun p ↦ RainbowDuplicate.ext (h.1.symm_apply_apply p.pt) rfl
          right_inv := fun p ↦ RainbowDuplicate.ext (h.1.apply_symm_apply p.pt) rfl
          isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
            rw [RainbowDuplicate.dist_eq, RainbowDuplicate.dist_eq]
            dsimp only [RainbowDuplicate.distFun]; split_ifs
            · exact h.1.dist_eq a.pt b.pt
            · rw [uniqueShift_eq_of_abelian h_uniq h_ab h]
            · rw [uniqueShift_eq_of_abelian h_uniq h_ab h] }
      map_one' := IsometryEquiv.ext fun _ ↦ RainbowDuplicate.ext rfl rfl
      map_mul' := fun _ _ ↦ IsometryEquiv.ext fun _ ↦ RainbowDuplicate.ext rfl rfl }

/-- Evaluation formula for `RainbowDuplicate.embedH`. -/
theorem RainbowDuplicate.embedH_apply
    (h_ab : ∀ a b : H, a * b = b * a) (h : H) (p : RainbowDuplicate X) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab h p = ⟨h.1 p.pt, p.copy⟩ := rfl

/-- The embedding `RainbowDuplicate.embedH` is injective. -/
theorem RainbowDuplicate.embedH_injective (h_ab : ∀ a b : H, a * b = b * a) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    Function.Injective (RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab) := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  intro h₁ h₂ heq; apply Subtype.ext; apply IsometryEquiv.ext; intro x
  exact congrArg RainbowDuplicate.pt (DFunLike.congr_fun heq ⟨x, 0⟩)

/-- Copy-swapping automorphism $g \times \sigma$ of `RainbowDuplicate X`. -/
noncomputable def RainbowDuplicate.flipIso (g : X ≃ᵢ X)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate X ≃ᵢ RainbowDuplicate X := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  have hadd : ∀ b : Fin 2, b + 1 + 1 = b := by decide
  exact
    { toFun := fun p ↦ ⟨g p.pt, p.copy + 1⟩, invFun := fun p ↦ ⟨g.symm p.pt, p.copy + 1⟩
      left_inv := fun p ↦ RainbowDuplicate.ext (g.symm_apply_apply p.pt) (hadd p.copy)
      right_inv := fun p ↦ RainbowDuplicate.ext (g.apply_symm_apply p.pt) (hadd p.copy)
      isometry_toFun := Isometry.of_dist_eq fun ⟨xa, ca⟩ ⟨xb, cb⟩ ↦ by
        rw [RainbowDuplicate.dist_eq, RainbowDuplicate.dist_eq]
        dsimp only [RainbowDuplicate.distFun]
        fin_cases ca <;> fin_cases cb
        · simp [g.dist_eq]
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
            show (0 : Fin 2) + 1 = 1 by decide, show (1 : Fin 2) + 1 = 0 by decide, ↓reduceIte]
          rw [uniqueShift_refl_flip h_uniq hg_conj]
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
            show (0 : Fin 2) + 1 = 1 by decide, show (1 : Fin 2) + 1 = 0 by decide, ↓reduceIte]
          rw [uniqueShift_refl_flip h_uniq hg_conj]
        · simp [g.dist_eq] }

/-- Evaluation formula for `RainbowDuplicate.flipIso`. -/
theorem RainbowDuplicate.flipIso_apply (g : X ≃ᵢ X) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1)
    (p : RainbowDuplicate X) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj p = ⟨g p.pt, p.copy + 1⟩ := rfl

/-- When $g^2 = \mathrm{id}$, `RainbowDuplicate.flipIso` has square `1`. -/
theorem RainbowDuplicate.flipIso_mul_self (g : X ≃ᵢ X) (hg_sq : g * g = 1)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj *
      RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj = 1 := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  ext p
  · exact DFunLike.congr_fun hg_sq p.pt
  · exact congrArg Fin.val ((by decide : ∀ b : Fin 2, b + 1 + 1 = b) p.copy)

/-- When $X$ is nonempty, `RainbowDuplicate.flipIso` is not the identity. -/
theorem RainbowDuplicate.flipIso_ne_one [Nonempty X] (g : X ≃ᵢ X)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj ≠ 1 := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  obtain ⟨x₀⟩ := ‹Nonempty X›; intro h
  have hcopy := congrArg RainbowDuplicate.copy (DFunLike.congr_fun h ⟨x₀, 0⟩)
  simp only [RainbowDuplicate.flipIso_apply, IsometryEquiv.coe_one, id_eq] at hcopy
  exact absurd hcopy (by decide)

/-- When $X$ is nonempty and $g^2 = \mathrm{id}$, `RainbowDuplicate.flipIso` has order $2$. -/
theorem RainbowDuplicate.orderOf_flipIso [Nonempty X] (g : X ≃ᵢ X) (hg_sq : g * g = 1)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    orderOf (RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj) = 2 := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  refine orderOf_eq_prime ?_ (RainbowDuplicate.flipIso_ne_one h_uniq r hr_pos hr_tri g hg_conj)
  rw [sq]; exact RainbowDuplicate.flipIso_mul_self h_uniq r hr_pos hr_tri g hg_sq hg_conj

/-- Group homomorphism from `Multiplicative (ZMod 2)` onto the subgroup generated by `g × σ`. -/
noncomputable def RainbowDuplicate.flipHom (g : X ≃ᵢ X) (hg_sq : g * g = 1)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    Multiplicative (ZMod 2) →* (RainbowDuplicate X ≃ᵢ RainbowDuplicate X) := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  exact
    { toFun := fun k ↦ if Multiplicative.toAdd k = 0 then 1 else
        RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj
      map_one' := by simp
      map_mul' := fun k₁ k₂ ↦ by
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₁) with hk₁ | hk₁ <;>
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₂) with hk₂ | hk₂ <;>
          simp [toAdd_mul, hk₁, hk₂, show (1 : ZMod 2) + 1 = 0 by decide,
            show (1 : ZMod 2) ≠ 0 by decide,
            RainbowDuplicate.flipIso_mul_self h_uniq r hr_pos hr_tri g hg_sq hg_conj] }

/-- When $X$ is nonempty, `RainbowDuplicate.flipHom` is injective. -/
theorem RainbowDuplicate.flipHom_injective [Nonempty X] (g : X ≃ᵢ X) (hg_sq : g * g = 1)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    Function.Injective (RainbowDuplicate.flipHom h_uniq r hr_pos hr_tri g hg_sq hg_conj) := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  intro k₁ k₂ heq
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₁) with hk₁ | hk₁ <;>
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₂) with hk₂ | hk₂ <;> first
    | exact Multiplicative.toAdd.injective (hk₁.trans hk₂.symm)
    | (simp only [RainbowDuplicate.flipHom, MonoidHom.coe_mk, OneHom.coe_mk, hk₁, hk₂,
        ↓reduceIte, h10] at heq
       first | exact absurd heq (RainbowDuplicate.flipIso_ne_one h_uniq r hr_pos hr_tri g hg_conj)
             | exact absurd heq.symm
                 (RainbowDuplicate.flipIso_ne_one h_uniq r hr_pos hr_tri g hg_conj))

/-- When $X$ is nonempty and $g^2 = \mathrm{id}$, the subgroup generated by `g × σ` is isomorphic to
`Multiplicative (ZMod 2)`. -/
noncomputable def RainbowDuplicate.zpowersFlipMulEquiv [Nonempty X] (g : X ≃ᵢ X) (hg_sq : g * g = 1)
    (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    Subgroup.zpowers (RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj) ≃*
      Multiplicative (ZMod 2) := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  let hom := RainbowDuplicate.flipHom h_uniq r hr_pos hr_tri g hg_sq hg_conj
  have hkz : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = Multiplicative.ofAdd 1 :=
    fun k ↦ zmod2_eq_zero_or_one (Multiplicative.toAdd k)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hhom1 : hom (Multiplicative.ofAdd 1) =
      RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj := by
    dsimp only [hom, RainbowDuplicate.flipHom, MonoidHom.coe_mk, OneHom.coe_mk]
    have hto : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := rfl
    rw [hto, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
  let toZ : Multiplicative (ZMod 2) →*
      Subgroup.zpowers (RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj) :=
    hom.codRestrict _ fun k ↦ by
      rcases hkz k with rfl | rfl
      · rw [map_one]; exact Subgroup.one_mem _
      · rw [hhom1]; exact Subgroup.mem_zpowers _
  refine (MulEquiv.ofBijective toZ ⟨fun _ _ h ↦
    RainbowDuplicate.flipHom_injective h_uniq r hr_pos hr_tri g hg_sq hg_conj
      (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ ?_⟩).symm
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hsq : RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj ^ (2 : ℤ) = 1 := by
    rw [zpow_two]; exact RainbowDuplicate.flipIso_mul_self h_uniq r hr_pos hr_tri g hg_sq hg_conj
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
  · refine ⟨1, Subtype.ext ?_⟩; change (hom 1 : RainbowDuplicate X ≃ᵢ RainbowDuplicate X) = _
    dsimp only; rw [map_one, show m = 2 * (m / 2) by omega, zpow_mul, hsq, one_zpow]
  · refine ⟨Multiplicative.ofAdd 1, Subtype.ext ?_⟩
    change (hom (Multiplicative.ofAdd 1) : RainbowDuplicate X ≃ᵢ RainbowDuplicate X) = _
    dsimp only; rw [show m = 2 * (m / 2) + 1 by omega, zpow_add, zpow_mul, hsq, one_zpow,
      one_mul, zpow_one, hhom1]

/-- Every rainbow duplicate is $1$-homogeneous. -/
theorem RainbowDuplicate.isHomogeneousOfDegree_one (h_ab : ∀ a b : H, a * b = b * a)
    (g : X ≃ᵢ X) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    IsHomogeneousOfDegree (RainbowDuplicate X) 1 := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  rw [isHomogeneousOfDegree_one_iff]; rintro ⟨xu, cu⟩ ⟨xv, cv⟩
  by_cases hcp : cu = cv
  · exact ⟨RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab (uniqueShift H h_uniq xu xv),
      RainbowDuplicate.ext (uniqueShift_apply H h_uniq xu xv) hcp⟩
  · have hcp1 : cu + 1 = cv := by
      rcases fin2_cases cu with rfl | rfl <;> rcases fin2_cases cv with rfl | rfl <;> simp_all
    refine ⟨RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab (uniqueShift H h_uniq (g xu) xv) *
      RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj, ?_⟩
    rw [IsometryEquiv.mul_apply, RainbowDuplicate.flipIso_apply, RainbowDuplicate.embedH_apply]
    exact RainbowDuplicate.ext (uniqueShift_apply H h_uniq (g xu) xv) hcp1

/-- Inversion automorphism of an Abelian subgroup `H ≤ Aut(X)`. -/
def RainbowDuplicate.invMulAut {H : Subgroup (X ≃ᵢ X)} (h_ab : ∀ a b : H, a * b = b * a) :
    MulAut H where
  toFun h := h⁻¹; invFun h := h⁻¹; left_inv := inv_inv; right_inv := inv_inv
  map_mul' a b := by rw [mul_inv_rev, h_ab b⁻¹ a⁻¹]

/-- Action of `Multiplicative (ZMod 2)` on an Abelian subgroup `H` by inversion. -/
def RainbowDuplicate.invHom {H : Subgroup (X ≃ᵢ X)} (h_ab : ∀ a b : H, a * b = b * a) :
    Multiplicative (ZMod 2) →* MulAut H where
  toFun k := if Multiplicative.toAdd k = 0 then 1 else RainbowDuplicate.invMulAut h_ab
  map_one' := by simp
  map_mul' k₁ k₂ := by
    have hinv_sq : RainbowDuplicate.invMulAut h_ab * RainbowDuplicate.invMulAut h_ab = 1 :=
      MulEquiv.ext fun a ↦ inv_inv a
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₁) with hk₁ | hk₁ <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k₂) with hk₂ | hk₂ <;>
      simp [toAdd_mul, hk₁, hk₂, show (1 : ZMod 2) + 1 = 0 by decide,
        show (1 : ZMod 2) ≠ 0 by decide, hinv_sq]

/-- Group isomorphism $(H \rtimes \mathbb{Z}_2) \simeq^* \mathrm{Aut}(X \times_r 2)$ when $X$ is
nonempty and $r$ is injective into $(0, \infty) \setminus \mathrm{Dist}(X)$. -/
noncomputable def RainbowDuplicate.autMulEquivSemidirect [Nonempty X]
    (h_ab : ∀ a b : H, a * b = b * a)
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    (g : X ≃ᵢ X) (hg_sq : g * g = 1) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    (H ⋊[RainbowDuplicate.invHom h_ab] Multiplicative (ZMod 2)) ≃*
      (RainbowDuplicate X ≃ᵢ RainbowDuplicate X) := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  let fn := RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab
  let fg := RainbowDuplicate.flipHom h_uniq r hr_pos hr_tri g hg_sq hg_conj
  have hkz : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = Multiplicative.ofAdd 1 :=
    fun k ↦ zmod2_eq_zero_or_one (Multiplicative.toAdd k)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hto : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := rfl
  have hfg_1 : fg (Multiplicative.ofAdd 1) =
      RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj := by
    dsimp only [fg, RainbowDuplicate.flipHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hto, ite_eq_right_iff.mpr fun h ↦ absurd h h10]
  have hinv_a : ∀ a : H,
      (RainbowDuplicate.invHom h_ab (Multiplicative.ofAdd 1)) a = a⁻¹ := fun _ ↦ by
    dsimp only [RainbowDuplicate.invHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hto, ite_eq_right_iff.mpr fun h ↦ absurd h h10]; rfl
  have hinv_flip : (RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj)⁻¹ =
      RainbowDuplicate.flipIso h_uniq r hr_pos hr_tri g hg_conj :=
    inv_eq_of_mul_eq_one_right
      (RainbowDuplicate.flipIso_mul_self h_uniq r hr_pos hr_tri g hg_sq hg_conj)
  let hom : (H ⋊[RainbowDuplicate.invHom h_ab] Multiplicative (ZMod 2)) →*
      (RainbowDuplicate X ≃ᵢ RainbowDuplicate X) :=
    SemidirectProduct.lift fn fg fun k ↦ by
      refine MonoidHom.ext fun a ↦ IsometryEquiv.ext fun p ↦ RainbowDuplicate.ext ?_ ?_ <;>
        rcases hkz k with rfl | rfl
      · rw [map_one, map_one]; rfl
      · change (fn ((RainbowDuplicate.invHom h_ab (Multiplicative.ofAdd 1)) a) p).pt =
          ((fg (Multiplicative.ofAdd 1) * fn a * (fg (Multiplicative.ofAdd 1))⁻¹) p).pt
        rw [hinv_a, hfg_1, hinv_flip]; change (a⁻¹).1 p.pt = g (a.1 (g p.pt))
        have hc := DFunLike.congr_fun (hg_conj a) p.pt
        rw [inv_eq_of_mul_eq_one_right hg_sq] at hc; exact hc.symm
      · rw [map_one, map_one]; rfl
      · change (fn ((RainbowDuplicate.invHom h_ab (Multiplicative.ofAdd 1)) a) p).copy =
          ((fg (Multiplicative.ofAdd 1) * fn a * (fg (Multiplicative.ofAdd 1))⁻¹) p).copy
        rw [hfg_1, hinv_flip]; exact ((by decide : ∀ b : Fin 2, b + 1 + 1 = b) p.copy).symm
  refine MulEquiv.ofBijective hom ⟨fun x y hxy ↦ ?_, fun F ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hcopy := congrArg RainbowDuplicate.copy (DFunLike.congr_fun hxy ⟨x₀, 0⟩)
    have hval : ∀ z : H ⋊[RainbowDuplicate.invHom h_ab] Multiplicative (ZMod 2),
        (hom z ⟨x₀, 0⟩).copy = if z.right = 1 then 0 else 1 := fun z ↦ by
      change (fn z.left (fg z.right ⟨x₀, 0⟩)).copy = _
      rcases hkz z.right with hz | hz
      · rw [hz, map_one]; rfl
      · rw [hz, hfg_1, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; rfl
    rw [hval x, hval y] at hcopy
    have hright : x.right = y.right := by
      rcases hkz x.right with hx | hx <;> rcases hkz y.right with hy | hy <;>
        simp [hx, hy, show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide] at hcopy ⊢
    have hfn : fn x.left = fn y.left := by
      have hmul : fn x.left * fg x.right = fn y.left * fg y.right := hxy
      rw [hright] at hmul; exact mul_right_cancel hmul
    exact SemidirectProduct.ext (RainbowDuplicate.embedH_injective h_uniq r hr_pos hr_tri h_ab hfn)
      hright
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hne_q : (⟦⟨x₀, 0⟩⟧ : Quotient (isoGenSetoid (RainbowDuplicate X))) ≠ ⟦⟨x₀, 1⟩⟧ :=
      fun h ↦ absurd (RainbowDuplicate.isoGenSetoid_refines h_uniq r hr_pos hr_tri hr_disj hr_inj
        (Quotient.eq.mp h)) (show (0 : Fin 2) ≠ 1 by decide)
    have _ : Nontrivial (Quotient (isoGenSetoid (RainbowDuplicate X))) := ⟨⟨_, _, hne_q⟩⟩
    have hu := isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen
      (RainbowDuplicate.isHomogeneousOfDegree_one h_uniq r hr_pos hr_tri h_ab g hg_conj)
    obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu ⟨x₀, 0⟩ (F ⟨x₀, 0⟩)
    rcases fin2_cases (F ⟨x₀, 0⟩).copy with hcp | hcp
    · refine ⟨⟨uniqueShift H h_uniq x₀ (F ⟨x₀, 0⟩).pt, 1⟩, (huniq _ ?_).trans (huniq F rfl).symm⟩
      change fn (uniqueShift H h_uniq x₀ (F ⟨x₀, 0⟩).pt) (fg 1 ⟨x₀, 0⟩) = F ⟨x₀, 0⟩
      rw [map_one]; exact RainbowDuplicate.ext (uniqueShift_apply H h_uniq x₀ _) hcp.symm
    · refine ⟨⟨uniqueShift H h_uniq (g x₀) (F ⟨x₀, 0⟩).pt, Multiplicative.ofAdd 1⟩,
        (huniq _ ?_).trans (huniq F rfl).symm⟩
      change fn (uniqueShift H h_uniq (g x₀) (F ⟨x₀, 0⟩).pt)
        (fg (Multiplicative.ofAdd 1) ⟨x₀, 0⟩) = F ⟨x₀, 0⟩
      rw [hfg_1, RainbowDuplicate.flipIso_apply, RainbowDuplicate.embedH_apply, zero_add]
      exact RainbowDuplicate.ext (uniqueShift_apply H h_uniq (g x₀) _) hcp.symm

/-- Evaluation formula for `RainbowDuplicate.autMulEquivSemidirect`. -/
theorem RainbowDuplicate.autMulEquivSemidirect_apply [Nonempty X]
    (h_ab : ∀ a b : H, a * b = b * a)
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    (g : X ≃ᵢ X) (hg_sq : g * g = 1) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1)
    (z : H ⋊[RainbowDuplicate.invHom h_ab] Multiplicative (ZMod 2)) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    RainbowDuplicate.autMulEquivSemidirect h_uniq r hr_pos hr_tri h_ab hr_disj hr_inj
        g hg_sq hg_conj z =
      RainbowDuplicate.embedH h_uniq r hr_pos hr_tri h_ab z.left *
        RainbowDuplicate.flipHom h_uniq r hr_pos hr_tri g hg_sq hg_conj z.right := rfl

end RainbowConstruction

/-! ### Unique $1$-homogeneity, Booleanity, and iterated rainbow duplicates -/

section RainbowProperties

variable {X : Type*} [MetricSpace X] {H : Subgroup (X ≃ᵢ X)}
  (h_uniq : ∀ x y : X, ∃! h : H, h.1 x = y) (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
  (hr_tri : ∀ a b c : RainbowDuplicate X,
    RainbowDuplicate.distFun h_uniq r a c ≤
      RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c)

/-- Every nonempty rainbow duplicate with injective inter-copy distances outside `distSet X` is
uniquely $1$-homogeneous. -/
theorem RainbowDuplicate.isUniquelyHomogeneousOfDegree_one [Nonempty X]
    (h_ab : ∀ a b : H, a * b = b * a)
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    (g : X ≃ᵢ X) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    IsUniquelyHomogeneousOfDegree (RainbowDuplicate X) 1 := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (⟦⟨x₀, 0⟩⟧ : Quotient (isoGenSetoid (RainbowDuplicate X))) ≠ ⟦⟨x₀, 1⟩⟧ :=
    fun h ↦ absurd (RainbowDuplicate.isoGenSetoid_refines h_uniq r hr_pos hr_tri hr_disj hr_inj
      (Quotient.eq.mp h)) (show (0 : Fin 2) ≠ 1 by decide)
  have _ : Nontrivial (Quotient (isoGenSetoid (RainbowDuplicate X))) := ⟨⟨_, _, hne⟩⟩
  exact isUniquelyHomogeneousOfDegree_one_of_nontrivial_isoGen
    (RainbowDuplicate.isHomogeneousOfDegree_one h_uniq r hr_pos hr_tri h_ab g hg_conj)

/-- A nonempty rainbow duplicate $X \times_r 2$ is Boolean iff $H$ is Boolean. -/
theorem RainbowDuplicate.isBooleanMetricSpace_iff [Nonempty X]
    (h_ab : ∀ a b : H, a * b = b * a)
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    (g : X ≃ᵢ X) (hg_sq : g * g = 1) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    IsBooleanMetricSpace (RainbowDuplicate X) ↔ IsBooleanGroup H := by
  dsimp only; let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  constructor
  · intro hB h; apply RainbowDuplicate.embedH_injective h_uniq r hr_pos hr_tri h_ab
    rw [map_mul, map_one]; exact hB.isBooleanGroup _
  · intro hH; have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hbool_semi :
        IsBooleanGroup (H ⋊[RainbowDuplicate.invHom h_ab] Multiplicative (ZMod 2)) := by
      intro ⟨h, k⟩; apply SemidirectProduct.ext
      · rw [SemidirectProduct.mul_left, SemidirectProduct.one_left]
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k) with hk | hk
        · rw [show k = 1 from Multiplicative.toAdd.injective hk]
          simp [RainbowDuplicate.invHom, hH.mul_self_eq_one h]
        · rw [show k = Multiplicative.ofAdd 1 from Multiplicative.toAdd.injective hk]
          dsimp only [RainbowDuplicate.invHom, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1 from rfl,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' h10]
          change h * h⁻¹ = 1; exact mul_inv_cancel h
      · rw [SemidirectProduct.mul_right, SemidirectProduct.one_right]
        apply Multiplicative.toAdd.injective
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k) with hk | hk <;>
          simp [toAdd_mul, hk, show (1 : ZMod 2) + 1 = 0 by decide]
    exact ⟨inferInstance,
      RainbowDuplicate.isHomogeneousOfDegree_one h_uniq r hr_pos hr_tri h_ab g hg_conj,
      IsBooleanGroup.of_mulEquiv (RainbowDuplicate.autMulEquivSemidirect h_uniq r hr_pos hr_tri
        h_ab hr_disj hr_inj g hg_sq hg_conj) hbool_semi⟩

/-- If a rainbow duplicate $Y = X \times_r 2$ admits a second rainbow duplicate with parameters
$(H', r', g')$, then $H' = \top$, $Y$ is Boolean, and the iterated duplicate is Boolean. -/
theorem RainbowDuplicate.iterated_isBooleanMetricSpace [Nonempty X]
    (h_ab : ∀ a b : H, a * b = b * a)
    (hr_disj : ∀ h : H, r h ∉ distSet X) (hr_inj : Function.Injective r)
    (g : X ≃ᵢ X) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1)
    {H' : Subgroup (@IsometryEquiv (RainbowDuplicate X) (RainbowDuplicate X)
      (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoEMetricSpace
      (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoEMetricSpace)}
    (h'_uniq : ∀ u v : RainbowDuplicate X, ∃! h' : H', h'.1 u = v)
    (h'_ab : ∀ a b : H', a * b = b * a) (r' : H' → ℝ) (hr'_pos : ∀ h', 0 < r' h')
    (hr'_tri : ∀ a b c : RainbowDuplicate (RainbowDuplicate X),
      @RainbowDuplicate.distFun (RainbowDuplicate X)
          (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoMetricSpace H' h'_uniq
          r' a c ≤
        @RainbowDuplicate.distFun (RainbowDuplicate X)
            (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoMetricSpace H' h'_uniq
            r' a b +
          @RainbowDuplicate.distFun (RainbowDuplicate X)
            (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoMetricSpace H' h'_uniq
            r' b c)
    (hr'_disj : ∀ h' : H', r' h' ∉ @distSet (RainbowDuplicate X)
      (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoMetricSpace)
    (hr'_inj : Function.Injective r')
    (g' : @IsometryEquiv (RainbowDuplicate X) (RainbowDuplicate X)
      (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoEMetricSpace
      (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoEMetricSpace)
    (hg'_sq : g' * g' = 1) (hg'_conj : ∀ h' : H', g' * h'.1 * g'⁻¹ = (h'⁻¹).1) :
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    let _ := rainbowDuplicateMetricSpace h'_uniq r' hr'_pos hr'_tri
    H' = ⊤ ∧ IsBooleanMetricSpace (RainbowDuplicate X) ∧
      IsBooleanMetricSpace (RainbowDuplicate (RainbowDuplicate X)) := by
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  let _ := rainbowDuplicateMetricSpace h'_uniq r' hr'_pos hr'_tri
  have hu := RainbowDuplicate.isUniquelyHomogeneousOfDegree_one
    h_uniq r hr_pos hr_tri h_ab hr_disj hr_inj g hg_conj
  have htop : H' = ⊤ := eq_top_iff.mpr fun f _ ↦ by
    obtain ⟨u⟩ := (inferInstance : Nonempty (RainbowDuplicate X))
    obtain ⟨h', hh'⟩ := (h'_uniq u (f u)).exists
    obtain ⟨_, _, huniq⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu u (f u)
    rw [(huniq f rfl).trans (huniq h'.1 hh').symm]; exact h'.2
  have hcomm : ∀ f₁ f₂ : RainbowDuplicate X ≃ᵢ RainbowDuplicate X, f₁ * f₂ = f₂ * f₁ := fun f₁ f₂ ↦
    congrArg Subtype.val (h'_ab ⟨f₁, htop ▸ Subgroup.mem_top f₁⟩ ⟨f₂, htop ▸ Subgroup.mem_top f₂⟩)
  have h1 := RainbowDuplicate.isHomogeneousOfDegree_one h_uniq r hr_pos hr_tri h_ab g hg_conj
  have hB_aut : IsBooleanGroup (RainbowDuplicate X ≃ᵢ RainbowDuplicate X) :=
    (isBooleanGroup_isometryEquiv_iff_comm h1).mp hcomm
  exact ⟨htop, ⟨inferInstance, h1, hB_aut⟩,
    (RainbowDuplicate.isBooleanMetricSpace_iff h'_uniq r' hr'_pos hr'_tri h'_ab hr'_disj hr'_inj
      g' hg'_sq hg'_conj).mpr (hB_aut.subgroup H')⟩

end RainbowProperties

/-! ### Iterated rainbow duplicates of a singleton space -/

section IteratedSingletonDuplicate

universe u

/-- Inductive predicate characterizing metric spaces in `Type u` obtainable up to isometric
equivalence by starting from a singleton space and repeatedly applying the admissible rainbow
duplicate construction `X ×_r 2`. -/
inductive IsIteratedRainbowDuplicateOfSingleton : ∀ (X : Type u) [MetricSpace X], Prop
  | singleton (X : Type u) [MetricSpace X] [Unique X] :
      IsIteratedRainbowDuplicateOfSingleton X
  | rainbowDuplicate {Y X : Type u} [MetricSpace Y] [MetricSpace X]
      (hY : IsIteratedRainbowDuplicateOfSingleton Y)
      (H : Subgroup (Y ≃ᵢ Y)) (h_uniq : ∀ u v : Y, ∃! h : H, h.1 u = v)
      (h_ab : ∀ a b : H, a * b = b * a)
      (r : H → ℝ) (hr_pos : ∀ h, 0 < r h)
      (hr_tri : ∀ a b c : RainbowDuplicate Y,
        RainbowDuplicate.distFun h_uniq r a c ≤
          RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c)
      (hr_disj : ∀ h : H, r h ∉ distSet Y) (hr_inj : Function.Injective r)
      (g : Y ≃ᵢ Y) (hg_sq : g * g = 1) (hg_conj : ∀ h : H, g * h.1 * g⁻¹ = (h⁻¹).1)
      (e : @IsometryEquiv (RainbowDuplicate Y) X
        (rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri).toPseudoEMetricSpace
        PseudoMetricSpace.toPseudoEMetricSpace) :
      IsIteratedRainbowDuplicateOfSingleton X

/-- `IsIteratedRainbowDuplicateOfSingleton` is invariant under isometric equivalence within
`Type u`. -/
theorem IsIteratedRainbowDuplicateOfSingleton.of_isometryEquiv {X Z : Type u}
    [MetricSpace X] [MetricSpace Z] (hX : IsIteratedRainbowDuplicateOfSingleton X)
    (eXZ : X ≃ᵢ Z) : IsIteratedRainbowDuplicateOfSingleton Z := by
  induction hX generalizing Z with
  | singleton X =>
    have : Unique Z := eXZ.symm.toEquiv.unique
    exact .singleton Z
  | rainbowDuplicate hY H h_uniq h_ab r hr_pos hr_tri hr_disj hr_inj g hg_sq hg_conj e _ =>
    let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
    exact .rainbowDuplicate hY H h_uniq h_ab r hr_pos hr_tri hr_disj hr_inj g hg_sq hg_conj
      (e.trans eXZ)

private noncomputable def finsetVecEmbed {J I : Type u} (ι : J ↪ I) :
    FinsetVec J →+ FinsetVec I where
  toFun u := ⟨u.supp.map ι⟩
  map_zero' := FinsetVec.ext (by simp)
  map_add' u v := FinsetVec.ext <| by
    ext x
    rw [FinsetVec.mem_supp_add]
    simp only [Finset.mem_map, FinsetVec.mem_supp_add]
    constructor
    · rintro ⟨a, (⟨hau, hav⟩ | ⟨hav, hau⟩), rfl⟩
      · exact Or.inl ⟨⟨a, hau, rfl⟩, fun ⟨b, hbv, hb⟩ ↦ hav (ι.injective hb ▸ hbv)⟩
      · exact Or.inr ⟨⟨a, hav, rfl⟩, fun ⟨b, hbu, hb⟩ ↦ hau (ι.injective hb ▸ hbu)⟩
    · rintro (⟨⟨a, hau, rfl⟩, hv⟩ | ⟨⟨a, hav, rfl⟩, hu⟩)
      · exact ⟨a, Or.inl ⟨hau, fun hav ↦ hv ⟨a, hav, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨hav, fun hau ↦ hu ⟨a, hau, rfl⟩⟩, rfl⟩

private noncomputable def restrictAddGroupNorm {J I : Type u} (ι : J ↪ I)
    (n : AddGroupNorm (FinsetVec I)) : AddGroupNorm (FinsetVec J) where
  toFun u := n (finsetVecEmbed ι u)
  map_zero' := by rw [map_zero, map_zero]
  add_le' u v := by rw [map_add]; exact n.add_le' _ _
  neg' _ := rfl
  eq_zero_of_map_eq_zero' u hu := by
    have h0 := n.eq_zero_of_map_eq_zero' _ hu
    apply FinsetVec.ext
    ext j
    have hm : ι j ∈ (finsetVecEmbed ι u).supp ↔ ι j ∈ (0 : FinsetVec I).supp := by rw [h0]
    simpa [finsetVecEmbed] using hm

private lemma restrictAddGroupNorm_injective {J I : Type u} (ι : J ↪ I)
    {n : AddGroupNorm (FinsetVec I)} (hn : Function.Injective n) :
    Function.Injective (restrictAddGroupNorm ι n) := fun u v huv ↦ by
  have heq : (finsetVecEmbed ι u).supp = (finsetVecEmbed ι v).supp :=
    congrArg FinsetVec.supp (hn huv)
  apply FinsetVec.ext
  ext j
  have hm : ι j ∈ u.supp.map ι ↔ ι j ∈ v.supp.map ι := by
    simpa [finsetVecEmbed] using congrArg (ι j ∈ ·) heq
  simpa using hm

private lemma z2NormedSpace_step_option (m : ℕ)
    (ih : ∀ (K : Type u) [Finite K] (nK : AddGroupNorm (FinsetVec K)),
      Nat.card K = m → Function.Injective nK →
      IsIteratedRainbowDuplicateOfSingleton (Z2NormedSpace K nK))
    (J : Type u) [Finite J] (n : AddGroupNorm (FinsetVec (Option J))) (hn : Function.Injective n)
    (hJ_card : Nat.card J = m) :
    IsIteratedRainbowDuplicateOfSingleton (Z2NormedSpace (Option J) n) := by
  classical
  let ι : J ↪ Option J := ⟨Option.some, Option.some_injective J⟩
  let nJ := restrictAddGroupNorm ι n
  have hnJ : Function.Injective nJ := restrictAddGroupNorm_injective ι hn
  let Y := Z2NormedSpace J nJ
  have hY_iter : IsIteratedRainbowDuplicateOfSingleton Y := ih J nJ hJ_card hnJ
  have : IsIsoscelesFree Y := Z2NormedSpace.isIsoscelesFree_of_injective hnJ
  have hY1 : IsHomogeneousOfDegree Y 1 := Z2NormedSpace.isHomogeneousOfDegree_one nJ
  have hY_u1 : IsUniquelyHomogeneousOfDegree Y 1 :=
    IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one hY1
  let H : Subgroup (Y ≃ᵢ Y) := ⊤
  have hB : IsBooleanGroup (Y ≃ᵢ Y) := IsIsoscelesFree.isBooleanGroup_isometryEquiv
  have hHB : IsBooleanGroup H := hB.subgroup H
  have h_ab : ∀ a b : H, a * b = b * a := fun a b ↦ hHB.mul_comm a b
  have h_uniq : ∀ u v : Y, ∃! h : H, h.1 u = v := fun u v ↦ by
    obtain ⟨f, hf, hfun⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hY_u1 u v
    exact ⟨⟨f, Subgroup.mem_top f⟩, hf, fun h hh ↦ Subtype.ext (hfun h.1 hh)⟩
  let basePt : FinsetVec (Option J) := ⟨{none}⟩
  have hnone_not_mem : ∀ u : FinsetVec J, (none : Option J) ∉ (finsetVecEmbed ι u).supp := by
    intro u hmem
    rw [show (finsetVecEmbed ι u).supp = u.supp.map ι from rfl, Finset.mem_map] at hmem
    rcases hmem with ⟨j, _, hj⟩
    cases hj
  have hnone_mem_add : ∀ u : FinsetVec J,
      (none : Option J) ∈ (basePt + finsetVecEmbed ι u).supp := by
    intro u
    rw [FinsetVec.mem_supp_add]
    exact Or.inl ⟨Finset.mem_singleton_self none, hnone_not_mem u⟩
  let r : H → ℝ := fun h ↦ n (basePt + finsetVecEmbed ι (h.1 (0 : Y)).toFinsetVec)
  have hr_pos : ∀ h : H, 0 < r h := fun h ↦ by
    refine lt_of_le_of_ne (apply_nonneg n _) fun h0 ↦ ?_
    have heq := n.eq_zero_of_map_eq_zero' _ h0.symm
    have hm := hnone_mem_add (h.1 (0 : Y)).toFinsetVec
    rw [heq] at hm
    exact Finset.notMem_empty none hm
  have hr_inj : Function.Injective r := fun h₁ h₂ hr ↦ by
    have heq : basePt + finsetVecEmbed ι (h₁.1 (0 : Y)).toFinsetVec =
        basePt + finsetVecEmbed ι (h₂.1 (0 : Y)).toFinsetVec := hn hr
    have hemb : finsetVecEmbed ι (h₁.1 (0 : Y)).toFinsetVec =
        finsetVecEmbed ι (h₂.1 (0 : Y)).toFinsetVec := add_left_cancel heq
    have hpt : (h₁.1 (0 : Y) : Y) = h₂.1 (0 : Y) := Z2NormedSpace.ext <| FinsetVec.ext <| by
      ext j
      have hm := congrArg (Option.some j ∈ FinsetVec.supp ·) hemb
      simpa [finsetVecEmbed, ι] using hm
    exact (uniqueShift_eq H h_uniq hpt).symm.trans (uniqueShift_eq H h_uniq rfl)
  have hr_disj : ∀ h : H, r h ∉ distSet Y := fun h hmem ↦ by
    obtain ⟨u, v, huv⟩ := mem_distSet.mp hmem
    rw [Z2NormedSpace.dist_eq] at huv
    have heq : finsetVecEmbed ι (u.toFinsetVec + v.toFinsetVec) =
        basePt + finsetVecEmbed ι (h.1 (0 : Y)).toFinsetVec := hn huv
    have hm := hnone_mem_add (h.1 (0 : Y)).toFinsetVec
    rw [← heq] at hm
    exact hnone_not_mem (u.toFinsetVec + v.toFinsetVec) hm
  have hshift_zero : ∀ u v : Y,
      ((uniqueShift H h_uniq u v).1 (0 : Y)).toFinsetVec = u.toFinsetVec + v.toFinsetVec := by
    intro u v
    let tr : Y ≃ᵢ Y :=
      { toFun := fun w ↦ w + (u + v)
        invFun := fun w ↦ w + (u + v)
        left_inv := fun w ↦ Z2NormedSpace.ext <| by
          change w.toFinsetVec + (u.toFinsetVec + v.toFinsetVec) +
            (u.toFinsetVec + v.toFinsetVec) = w.toFinsetVec
          rw [add_assoc, FinsetVec.add_self, add_zero]
        right_inv := fun w ↦ Z2NormedSpace.ext <| by
          change w.toFinsetVec + (u.toFinsetVec + v.toFinsetVec) +
            (u.toFinsetVec + v.toFinsetVec) = w.toFinsetVec
          rw [add_assoc, FinsetVec.add_self, add_zero]
        isometry_toFun := Isometry.of_dist_eq fun w₁ w₂ ↦ by
          rw [Z2NormedSpace.dist_eq, Z2NormedSpace.dist_eq]
          congr 1
          change (w₁.toFinsetVec + (u.toFinsetVec + v.toFinsetVec)) +
            (w₂.toFinsetVec + (u.toFinsetVec + v.toFinsetVec)) =
            w₁.toFinsetVec + w₂.toFinsetVec
          calc (w₁.toFinsetVec + (u.toFinsetVec + v.toFinsetVec)) +
                (w₂.toFinsetVec + (u.toFinsetVec + v.toFinsetVec))
              = (w₁.toFinsetVec + w₂.toFinsetVec) +
                ((u.toFinsetVec + v.toFinsetVec) + (u.toFinsetVec + v.toFinsetVec)) := by abel
            _ = w₁.toFinsetVec + w₂.toFinsetVec := by rw [FinsetVec.add_self, add_zero] }
    have htr_u : tr u = v := Z2NormedSpace.ext <| by
      change u.toFinsetVec + (u.toFinsetVec + v.toFinsetVec) = v.toFinsetVec
      rw [← add_assoc, FinsetVec.add_self, zero_add]
    have hsh : uniqueShift H h_uniq u v = ⟨tr, Subgroup.mem_top tr⟩ :=
      uniqueShift_eq H h_uniq htr_u
    rw [hsh]
    change ((0 : Y) + (u + v)).toFinsetVec = u.toFinsetVec + v.toFinsetVec
    rw [zero_add]
    rfl
  let toZ : RainbowDuplicate Y → Z2NormedSpace (Option J) n := fun p ↦
    if p.copy = 0 then ⟨finsetVecEmbed ι p.pt.toFinsetVec⟩
    else ⟨basePt + finsetVecEmbed ι p.pt.toFinsetVec⟩
  have hdist_toZ : ∀ a b : RainbowDuplicate Y,
      RainbowDuplicate.distFun h_uniq r a b = dist (toZ a) (toZ b) := fun a b ↦ by
    rcases a with ⟨ua, ca⟩
    rcases b with ⟨ub, cb⟩
    fin_cases ca <;> fin_cases cb
    · simp only [Fin.zero_eta, Fin.isValue, RainbowDuplicate.distFun_same,
        Z2NormedSpace.dist_eq, toZ, ↓reduceIte]
      change n (finsetVecEmbed ι (ua.toFinsetVec + ub.toFinsetVec)) =
        n (finsetVecEmbed ι ua.toFinsetVec + finsetVecEmbed ι ub.toFinsetVec)
      rw [map_add]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, RainbowDuplicate.distFun_zero_one,
        Z2NormedSpace.dist_eq, toZ, ↓reduceIte, one_ne_zero]
      dsimp only [r]
      rw [hshift_zero ua ub, (finsetVecEmbed ι).map_add]
      congr 1
      abel
    · simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, RainbowDuplicate.distFun_one_zero,
        Z2NormedSpace.dist_eq, toZ, ↓reduceIte, one_ne_zero]
      dsimp only [r]
      rw [hshift_zero ub ua, (finsetVecEmbed ι).map_add]
      congr 1
      abel
    · simp only [Fin.isValue, Fin.mk_one, RainbowDuplicate.distFun_same,
        Z2NormedSpace.dist_eq, toZ, one_ne_zero, ↓reduceIte]
      change n (finsetVecEmbed ι (ua.toFinsetVec + ub.toFinsetVec)) =
        n ((basePt + finsetVecEmbed ι ua.toFinsetVec) +
          (basePt + finsetVecEmbed ι ub.toFinsetVec))
      rw [map_add]
      congr 1
      calc finsetVecEmbed ι ua.toFinsetVec + finsetVecEmbed ι ub.toFinsetVec
          = (basePt + basePt) +
            (finsetVecEmbed ι ua.toFinsetVec + finsetVecEmbed ι ub.toFinsetVec) := by
              rw [FinsetVec.add_self, zero_add]
        _ = (basePt + finsetVecEmbed ι ua.toFinsetVec) +
            (basePt + finsetVecEmbed ι ub.toFinsetVec) := by abel
  have hr_tri : ∀ a b c : RainbowDuplicate Y,
      RainbowDuplicate.distFun h_uniq r a c ≤
        RainbowDuplicate.distFun h_uniq r a b + RainbowDuplicate.distFun h_uniq r b c :=
    fun a b c ↦ by
      rw [hdist_toZ a c, hdist_toZ a b, hdist_toZ b c]
      exact dist_triangle (toZ a) (toZ b) (toZ c)
  let _ := rainbowDuplicateMetricSpace h_uniq r hr_pos hr_tri
  let fromZ : Z2NormedSpace (Option J) n → RainbowDuplicate Y := fun z ↦
    let sJ : Finset J := z.toFinsetVec.supp.preimage Option.some (Option.some_injective J).injOn
    if (none : Option J) ∈ z.toFinsetVec.supp then ⟨⟨⟨sJ⟩⟩, 1⟩ else ⟨⟨⟨sJ⟩⟩, 0⟩
  have hemb_preimage_of_not_none : ∀ s : Finset (Option J), (none : Option J) ∉ s →
      (finsetVecEmbed ι ⟨s.preimage Option.some (Option.some_injective J).injOn⟩).supp = s := by
    intro s hnone
    ext x
    cases x with
    | none =>
      simp [finsetVecEmbed, ι, hnone]
    | some j =>
      simp [finsetVecEmbed, ι]
  have hleft : Function.LeftInverse fromZ toZ := fun ⟨u, c⟩ ↦ by
    fin_cases c
    · dsimp only [toZ, fromZ]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hnone_not_mem u.toFinsetVec]
      refine RainbowDuplicate.ext (Z2NormedSpace.ext (FinsetVec.ext ?_)) rfl
      ext j
      simp [finsetVecEmbed, ι]
    · dsimp only [toZ, fromZ]
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, hnone_mem_add u.toFinsetVec]
      refine RainbowDuplicate.ext (Z2NormedSpace.ext (FinsetVec.ext ?_)) rfl
      ext j
      simp only [Finset.mem_preimage, FinsetVec.mem_supp_add]
      have hj_base : Option.some j ∉ basePt.supp := by simp [basePt]
      simp [hj_base, finsetVecEmbed, ι]
  have hright : Function.RightInverse fromZ toZ := fun z ↦ by
    by_cases hnone : (none : Option J) ∈ z.toFinsetVec.supp
    · dsimp only [fromZ, toZ]
      simp only [hnone, ↓reduceIte, Fin.isValue, one_ne_zero]
      refine Z2NormedSpace.ext (FinsetVec.ext ?_)
      ext x
      rw [FinsetVec.mem_supp_add]
      cases x with
      | none =>
        have h1 : (none : Option J) ∈ basePt.supp := Finset.mem_singleton_self none
        have h2 : (none : Option J) ∉
            (finsetVecEmbed ι
              ⟨z.toFinsetVec.supp.preimage Option.some (Option.some_injective J).injOn⟩).supp :=
          hnone_not_mem _
        simp [h1, h2, hnone]
      | some j =>
        have h1 : Option.some j ∉ basePt.supp := by simp [basePt]
        simp [h1, finsetVecEmbed, ι]
    · dsimp only [fromZ, toZ]
      simp only [hnone, ↓reduceIte, Fin.isValue]
      exact Z2NormedSpace.ext (FinsetVec.ext (hemb_preimage_of_not_none z.toFinsetVec.supp hnone))
  let e : RainbowDuplicate Y ≃ᵢ Z2NormedSpace (Option J) n :=
    { toFun := toZ
      invFun := fromZ
      left_inv := hleft
      right_inv := hright
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ (hdist_toZ a b).symm }
  exact .rainbowDuplicate hY_iter H h_uniq h_ab r hr_pos hr_tri hr_disj hr_inj 1 (one_mul 1)
    (fun h ↦ by simp [hHB.inv_eq_self h]) e

private lemma z2NormedSpace_isIteratedRainbowDuplicate :
    ∀ (m : ℕ) (I : Type u) [Finite I] (n : AddGroupNorm (FinsetVec I)),
      Nat.card I = m → Function.Injective n →
      IsIteratedRainbowDuplicateOfSingleton (Z2NormedSpace I n)
  | 0, I, _, n, hcard, _ => by
    have : IsEmpty I := Nat.card_eq_zero.mp hcard |>.resolve_right (not_infinite_iff_finite.mpr ‹_›)
    have : Unique (Z2NormedSpace I n) :=
      { default := 0
        uniq := fun u ↦ Z2NormedSpace.ext <| FinsetVec.ext <|
          Finset.eq_empty_of_isEmpty u.toFinsetVec.supp }
    exact .singleton (Z2NormedSpace I n)
  | m + 1, I, _, n, hcard, hn => by
    classical
    have : Fintype I := Fintype.ofFinite I
    have hpos : 0 < Fintype.card I := by rw [← Nat.card_eq_fintype_card, hcard]; omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    let J : Type u := {i : I // i ≠ i₀}
    let eOpt : Option J ≃ I :=
      { toFun := fun o ↦ match o with | none => i₀ | some j => j.1
        invFun := fun i ↦ if h : i = i₀ then none else some ⟨i, h⟩
        left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.2]
        right_inv := fun i ↦ by by_cases h : i = i₀ <;> simp [h] }
    let nOpt : AddGroupNorm (FinsetVec (Option J)) := restrictAddGroupNorm eOpt.toEmbedding n
    have hnOpt : Function.Injective nOpt := restrictAddGroupNorm_injective eOpt.toEmbedding hn
    have hJ_card : Nat.card J = m := by
      have hcardOpt : Nat.card (Option J) = m + 1 :=
        (Nat.card_congr eOpt).trans hcard
      rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcardOpt
      omega
    have hOpt : IsIteratedRainbowDuplicateOfSingleton (Z2NormedSpace (Option J) nOpt) :=
      z2NormedSpace_step_option m (z2NormedSpace_isIteratedRainbowDuplicate m) J nOpt hnOpt hJ_card
    let eSpace : Z2NormedSpace (Option J) nOpt ≃ᵢ Z2NormedSpace I n :=
      { toFun := fun u ↦ ⟨finsetVecEmbed eOpt.toEmbedding u.toFinsetVec⟩
        invFun := fun v ↦ ⟨finsetVecEmbed eOpt.symm.toEmbedding v.toFinsetVec⟩
        left_inv := fun u ↦ Z2NormedSpace.ext <| FinsetVec.ext <| by
          ext x; simp [finsetVecEmbed]
        right_inv := fun v ↦ Z2NormedSpace.ext <| FinsetVec.ext <| by
          ext x; simp [finsetVecEmbed]
        isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
          rw [Z2NormedSpace.dist_eq, Z2NormedSpace.dist_eq, ← map_add]; rfl }
    exact hOpt.of_isometryEquiv eSpace

/-- Every finite nonempty $1$-homogeneous isosceles-free metric space can be obtained as an
iterated rainbow duplicate of a singleton space. -/
theorem IsIsoscelesFree.isIteratedRainbowDuplicateOfSingleton {X : Type u}
    [MetricSpace X] [Nonempty X] [Finite X] [IsIsoscelesFree X]
    (h1 : IsHomogeneousOfDegree X 1) :
    IsIteratedRainbowDuplicateOfSingleton X := by
  obtain ⟨I, n, hn_inj, ⟨e⟩⟩ := exists_z2NormedSpace_injective_of_homogeneous_isIsoscelesFree h1
  have : Finite (Z2NormedSpace I n) := Finite.of_equiv X e.toEquiv
  have hsing_inj : Function.Injective (fun i : I ↦ (⟨⟨{i}⟩⟩ : Z2NormedSpace I n)) :=
    fun i₁ i₂ h ↦ by
      have hs : ({i₁} : Finset I) = {i₂} :=
        congrArg (fun z : Z2NormedSpace I n ↦ z.toFinsetVec.supp) h
      exact Finset.singleton_injective hs
  have : Finite I := Finite.of_injective _ hsing_inj
  exact (z2NormedSpace_isIteratedRainbowDuplicate (Nat.card I) I n rfl hn_inj).of_isometryEquiv
    e.symm

end IteratedSingletonDuplicate

end Papers.arxiv_2305_03163
