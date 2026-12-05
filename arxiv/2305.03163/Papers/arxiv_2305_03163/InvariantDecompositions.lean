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

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2305_03163.BooleanMetric

import Papers.arxiv_2305_03163.ProductAndCycle

/-!
# Invariant Decompositions and Singleton Distances

Formalizes Definition `\ref{def:invariant_decomposition}`, Proposition `\ref{thm:invariant}`, and
Definition `\ref{def:singleton}` from Section 5 of Christian Bargetz, Adam Bartoš, Wiesław Kubiś,
and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 1087–1131) under standard Lean axioms.

## Main declarations

- Invariant decompositions:
  `EquivClass`, `equivClass_def`, `mem_equivClass`, `EquivClass.out_mem`,
  `EquivClass.nonempty`, `EquivClass.eq_of_mem`, `EquivClass.eq_iff`,
  `EquivClass.disjoint_of_ne`, `IsInvariantSetoid`, `autFixSubgroup`,
  `isInvariantSetoid_def`, `IsInvariantSetoid.rel_iff`,
  `IsInvariantSetoid.image_equivClass_eq`, `isInvariantSetoid_iff_image_equivClass`,
  `IsInvariantSetoid.isQuasiInvariant`, `mem_autFixSubgroup`, `mem_autFixSubgroup_iff_image`,
  `IsInvariantSetoid.autFixSubgroup_normal`,
  `IsInvariantSetoid.image_equivClass_of_mem_autFixSubgroup`, `componentRestrictHom`,
  `coe_componentRestrictHom_apply`, `coe_componentRestrictHom_symm_apply`,
  `componentRestrictHom_apply`, `IsInvariantSetoid.equivClass_isometryEquiv`,
  `IsInvariantSetoid.isHomogeneousOfDegree_equivClass`,
  `IsInvariantSetoid.isUltrahomogeneous_equivClass`,
  `IsInvariantSetoid.exists_restrict_isometryEquiv_equivClass`,
  `IsInvariantSetoid.exists_mem_range_componentRestrictHom_of_le_two`,
  `exists_invariantSetoid_not_witnessed_by_autFixSubgroup_one`,
  `exists_invariantSetoid_not_witnessed_by_autFixSubgroup_two`.
- Singleton distances: `IsSingletonDist`, `singletonDistSet`,
  `isSingletonDist_def`, `singletonDistSet_def`, `mem_singletonDistSet`,
  `IsSingletonDist.eq_of_dist_eq`, `singletonDistSet_subset_distSet`,
  `zero_mem_singletonDistSet`, `IsHomogeneousOfDegree.exists_dist_eq_of_mem_distSet`,
  `IsHomogeneousOfDegree.mem_singletonDistSet_iff_existsUnique_at`,
  `IsHomogeneousOfDegree.mem_singletonDistSet_iff_no_isosceles`,
  `IsHomogeneousOfDegree.singletonDistSet_eq_distSet_iff`.

## Source correspondence

- `\label{def:invariant_decomposition}` & `\label{thm:invariant}` (`main.tex` lines 1092–1119):
  `EquivClass`, `IsInvariantSetoid`, `autFixSubgroup`, `componentRestrictHom`,
  `IsInvariantSetoid.equivClass_isometryEquiv`,
  `IsInvariantSetoid.isHomogeneousOfDegree_equivClass`,
  `IsInvariantSetoid.isUltrahomogeneous_equivClass`,
  `IsInvariantSetoid.exists_restrict_isometryEquiv_equivClass`,
  `IsInvariantSetoid.exists_mem_range_componentRestrictHom_of_le_two`.
- `\label{def:singleton}` (`main.tex` lines 1123–1131): `IsSingletonDist`, `singletonDistSet`,
  `IsHomogeneousOfDegree.mem_singletonDistSet_iff_existsUnique_at`,
  `IsHomogeneousOfDegree.mem_singletonDistSet_iff_no_isosceles`,
  `IsHomogeneousOfDegree.singletonDistSet_eq_distSet_iff`.

## Formalization Notes

- Statement discrepancy in `\label{thm:invariant}` (4) (`arXiv:2305.03163`, `main.tex` lines
  1105, 1115): components are $n$-homogeneous / ultrahomogeneous via ambient automorphisms
  stabilizing $C$ (`IsInvariantSetoid.exists_restrict_isometryEquiv_equivClass`), not necessarily
  via $\mathrm{im}(\rho_C)$ when $|X/{\sim}| \ge 3$
  (`exists_invariantSetoid_not_witnessed_by_autFixSubgroup_one`,
  `exists_invariantSetoid_not_witnessed_by_autFixSubgroup_two`); for $|X/{\sim}| \le 2$,
  $\mathrm{im}(\rho_C)$ suffices
  (`IsInvariantSetoid.exists_mem_range_componentRestrictHom_of_le_two`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Invariant decompositions and $\mathrm{Aut}_*(X)$ -/

section EquivClassSection

/-- The equivalence class (component) in `X` corresponding to `c : Quotient s`. -/
def EquivClass {X : Type*} (s : Setoid X) (c : Quotient s) : Set X := {x | ⟦x⟧ = c}

/-- Definitional expansion of `EquivClass`. -/
theorem equivClass_def {X : Type*} (s : Setoid X) (c : Quotient s) :
    EquivClass s c = {x | ⟦x⟧ = c} := rfl

@[simp, grind =]
theorem mem_equivClass {X : Type*} {s : Setoid X} {c : Quotient s} {x : X} :
    x ∈ EquivClass s c ↔ ⟦x⟧ = c := Iff.rfl

/-- The quotient representative `c.out` belongs to `EquivClass s c`. -/
theorem EquivClass.out_mem {X : Type*} (s : Setoid X) (c : Quotient s) :
    c.out ∈ EquivClass s c := Quotient.out_eq c

/-- Every equivalence class `EquivClass s c` is nonempty. -/
theorem EquivClass.nonempty {X : Type*} (s : Setoid X) (c : Quotient s) :
    (EquivClass s c).Nonempty := ⟨c.out, EquivClass.out_mem s c⟩

/-- Elements of the same `EquivClass` are `s`-related. -/
theorem EquivClass.eq_of_mem {X : Type*} {s : Setoid X} {c : Quotient s} {x y : X}
    (hx : x ∈ EquivClass s c) (hy : y ∈ EquivClass s c) : s x y := Quotient.eq.mp (hx.trans hy.symm)

/-- Equality of `EquivClass` sets holds iff their quotient elements are equal. -/
theorem EquivClass.eq_iff {X : Type*} {s : Setoid X} {c₁ c₂ : Quotient s} :
    EquivClass s c₁ = EquivClass s c₂ ↔ c₁ = c₂ :=
  ⟨fun h ↦ (Quotient.out_eq c₁).symm.trans (mem_equivClass.mp (h ▸ EquivClass.out_mem s c₁)),
    fun h ↦ h ▸ rfl⟩

/-- Distinct quotient elements correspond to disjoint equivalence classes. -/
theorem EquivClass.disjoint_of_ne {X : Type*} {s : Setoid X} {c₁ c₂ : Quotient s} (h : c₁ ≠ c₂) :
    Disjoint (EquivClass s c₁) (EquivClass s c₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ h (hx₁.symm.trans hx₂)

end EquivClassSection

section InvariantDecomposition

/-- An equivalence relation `s` on a metric space `X` is invariant if every isometric automorphism
of `X` preserves `s`. -/
def IsInvariantSetoid {X : Type*} [MetricSpace X] (s : Setoid X) : Prop :=
  ∀ F : X ≃ᵢ X, ∀ x y : X, s x y → s (F x) (F y)

/-- The subgroup $\mathrm{Aut}_*(X) \le \mathrm{Aut}(X)$ of automorphisms fixing every equivalence
class of `s` setwise. -/
def autFixSubgroup {X : Type*} [MetricSpace X] (s : Setoid X) : Subgroup (X ≃ᵢ X) where
  carrier := {F | ∀ x : X, s (F x) x}
  one_mem' x := s.refl x
  mul_mem' {F G} hF hG x := s.trans (hF (G x)) (hG x)
  inv_mem' {F} hF x := s.symm (by have h := hF (F⁻¹ x); rwa [IsometryEquiv.apply_inv_self] at h)

variable {X : Type*} [MetricSpace X]

/-- Definitional expansion of `IsInvariantSetoid`. -/
theorem isInvariantSetoid_def (s : Setoid X) :
    IsInvariantSetoid s = (∀ F : X ≃ᵢ X, ∀ x y : X, s x y → s (F x) (F y)) := rfl

/-- Automorphisms preserve an invariant setoid in both directions. -/
theorem IsInvariantSetoid.rel_iff {s : Setoid X} (hs : IsInvariantSetoid s) (F : X ≃ᵢ X)
    (x y : X) : s (F x) (F y) ↔ s x y :=
  ⟨fun h ↦ by simpa only [F.symm_apply_apply] using hs F.symm (F x) (F y) h, hs F x y⟩

/-- For an invariant setoid `s`, an automorphism `F` maps `EquivClass s c` onto
`EquivClass s ⟦F x⟧` for any `x ∈ EquivClass s c`. -/
theorem IsInvariantSetoid.image_equivClass_eq {s : Setoid X} (hs : IsInvariantSetoid s)
    (F : X ≃ᵢ X) {c : Quotient s} {x : X} (hx : x ∈ EquivClass s c) :
    F '' EquivClass s c = EquivClass s ⟦F x⟧ := by
  ext y; simp only [Set.mem_image, mem_equivClass]; constructor
  · rintro ⟨z, hz, rfl⟩; exact Quotient.sound (hs F z x (Quotient.eq.mp (hz.trans hx.symm)))
  · intro hy; refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
    exact (Quotient.sound (by
      simpa only [F.symm_apply_apply] using hs F.symm y (F x) (Quotient.eq.mp hy))).trans hx

/-- A setoid `s` on `X` is invariant iff every isometric automorphism maps every component
`EquivClass s c` onto some component `EquivClass s c'`. -/
theorem isInvariantSetoid_iff_image_equivClass (s : Setoid X) :
    IsInvariantSetoid s ↔
      ∀ (F : X ≃ᵢ X) (c : Quotient s),
        ∃ c' : Quotient s, F '' EquivClass s c = EquivClass s c' :=
  ⟨fun hs F c ↦ ⟨⟦F c.out⟧, hs.image_equivClass_eq F (EquivClass.out_mem s c)⟩,
    fun h F x y hxy ↦ by
      obtain ⟨c', hc'⟩ := h F ⟦x⟧
      exact EquivClass.eq_of_mem (hc' ▸ Set.mem_image_of_mem F rfl)
        (hc' ▸ Set.mem_image_of_mem F (Quotient.sound hxy).symm)⟩

/-- Every component of an invariant decomposition is quasi-invariant. -/
theorem IsInvariantSetoid.isQuasiInvariant {s : Setoid X} (hs : IsInvariantSetoid s)
    (c : Quotient s) : IsQuasiInvariant (EquivClass s c) := by
  rw [isQuasiInvariant_def]; intro F ⟨y, ⟨x, hx, hFx⟩, hy⟩; subst hFx
  rw [hs.image_equivClass_eq F hx]; exact congrArg (EquivClass s) hy

@[simp, grind =]
theorem mem_autFixSubgroup {s : Setoid X} {F : X ≃ᵢ X} :
    F ∈ autFixSubgroup s ↔ ∀ x : X, s (F x) x := Iff.rfl

/-- An automorphism belongs to `autFixSubgroup s` iff it stabilizes every component
`EquivClass s c` setwise. -/
theorem mem_autFixSubgroup_iff_image {s : Setoid X} {F : X ≃ᵢ X} :
    F ∈ autFixSubgroup s ↔ ∀ c : Quotient s, F '' EquivClass s c = EquivClass s c := by
  constructor
  · intro hF c; ext y; simp only [Set.mem_image, mem_equivClass]
    refine ⟨fun ⟨x, hx, hFx⟩ ↦ hFx ▸ (Quotient.sound (hF x)).trans hx, fun hy ↦
      ⟨F.symm y, (Quotient.sound (s.symm (by
        have h := hF (F.symm y); rwa [F.apply_symm_apply] at h))).trans hy, F.apply_symm_apply y⟩⟩
  · intro h x
    have hx : F x ∈ EquivClass s ⟦x⟧ := h ⟦x⟧ ▸ Set.mem_image_of_mem F rfl
    exact Quotient.eq.mp hx

/-- For an invariant setoid `s`, `autFixSubgroup s` is a normal subgroup of `X ≃ᵢ X`. -/
theorem IsInvariantSetoid.autFixSubgroup_normal {s : Setoid X} (hs : IsInvariantSetoid s) :
    (autFixSubgroup s).Normal where
  conj_mem h hh g := mem_autFixSubgroup.mpr fun x ↦ by
    change s (g (h (g.symm x))) x
    simpa only [g.apply_symm_apply] using hs g (h (g.symm x)) (g.symm x) (hh (g.symm x))

/-- Elements of `autFixSubgroup s` fix every component `EquivClass s c` setwise. -/
theorem IsInvariantSetoid.image_equivClass_of_mem_autFixSubgroup {s : Setoid X}
    (hs : IsInvariantSetoid s) (c : Quotient s) {f : X ≃ᵢ X} (hf : f ∈ autFixSubgroup s) :
    f '' EquivClass s c = EquivClass s c := by
  refine hs.isQuasiInvariant c f ⟨f c.out, Set.mem_image_of_mem f (EquivClass.out_mem s c), ?_⟩
  rw [mem_equivClass, Quotient.sound (mem_autFixSubgroup.mp hf c.out), Quotient.out_eq]

/-- Restriction homomorphism $\rho_C : \mathrm{Aut}_*(X) \to \mathrm{Aut}(C)$ on a component of
an invariant decomposition. -/
def componentRestrictHom {s : Setoid X} (hs : IsInvariantSetoid s) (c : Quotient s) :
    autFixSubgroup s →* (EquivClass s c ≃ᵢ EquivClass s c) where
  toFun f := IsQuasiInvariant.restrictIsometryEquiv
    (IsInvariantSetoid.image_equivClass_of_mem_autFixSubgroup hs c f.2)
  map_one' := IsometryEquiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := IsometryEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =]
theorem coe_componentRestrictHom_apply {s : Setoid X} (hs : IsInvariantSetoid s) (c : Quotient s)
    (f : autFixSubgroup s) (x : EquivClass s c) :
    ((componentRestrictHom hs c f x : EquivClass s c) : X) = f.1 x.1 := rfl

@[simp, grind =]
theorem coe_componentRestrictHom_symm_apply {s : Setoid X} (hs : IsInvariantSetoid s)
    (c : Quotient s) (f : autFixSubgroup s) (x : EquivClass s c) :
    (((componentRestrictHom hs c f).symm x : EquivClass s c) : X) = f.1.symm x.1 := rfl

/-- Evaluation of `componentRestrictHom` as a subtype element of `EquivClass s c`. -/
theorem componentRestrictHom_apply {s : Setoid X} (hs : IsInvariantSetoid s) (c : Quotient s)
    (f : autFixSubgroup s) (x : EquivClass s c) :
    componentRestrictHom hs c f x =
      ⟨f.1 x.1, (IsInvariantSetoid.image_equivClass_of_mem_autFixSubgroup hs c f.2).subset
        (Set.mem_image_of_mem f.1 x.2)⟩ := rfl

/-- In a $1$-homogeneous space, all components of an invariant decomposition are pairwise
isometric. -/
theorem IsInvariantSetoid.equivClass_isometryEquiv {s : Setoid X} (hs : IsInvariantSetoid s)
    (h1 : IsHomogeneousOfDegree X 1) (c₁ c₂ : Quotient s) :
    Nonempty (EquivClass s c₁ ≃ᵢ EquivClass s c₂) := by
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 c₁.out c₂.out
  have hIm : F '' EquivClass s c₁ = EquivClass s c₂ := by
    rw [hs.image_equivClass_eq F (EquivClass.out_mem s c₁), hF, Quotient.out_eq]
  refine ⟨{ toFun := fun x ↦ ⟨F x.1, hIm ▸ Set.mem_image_of_mem F x.2⟩
            invFun := fun y ↦
              ⟨F.symm y.1, by obtain ⟨x, hx, hFx⟩ := hIm.symm.subset y.2; simpa [← hFx]⟩
            left_inv := fun x ↦ Subtype.ext (F.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (F.apply_symm_apply y.1)
            isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ F.dist_eq x₁.1 x₂.1 }⟩

/-- Every component of an invariant decomposition of an $n$-homogeneous space is $n$-homogeneous.
-/
theorem IsInvariantSetoid.isHomogeneousOfDegree_equivClass {s : Setoid X}
    (hs : IsInvariantSetoid s) (c : Quotient s) {n : ℕ} (hX : IsHomogeneousOfDegree X n) :
    IsHomogeneousOfDegree (EquivClass s c) n := (hs.isQuasiInvariant c).isHomogeneousOfDegree hX

/-- Every component of an invariant decomposition of an ultrahomogeneous space is
ultrahomogeneous. -/
theorem IsInvariantSetoid.isUltrahomogeneous_equivClass {s : Setoid X} (hs : IsInvariantSetoid s)
    (c : Quotient s) (hX : IsUltrahomogeneous X) : IsUltrahomogeneous (EquivClass s c) :=
  (hs.isQuasiInvariant c).isUltrahomogeneous hX

/-- Finite partial isometries of a component `EquivClass s c` of an invariant decomposition
extend to ambient automorphisms stabilizing `EquivClass s c`. -/
theorem IsInvariantSetoid.exists_restrict_isometryEquiv_equivClass {s : Setoid X}
    (hs : IsInvariantSetoid s) (c : Quotient s) {n : ℕ} (hX : IsHomogeneousOfDegree X n)
    (A B : Set (EquivClass s c)) (f : A ≃ᵢ B) (hfin : A.Finite) (hcard : A.ncard ≤ n) :
    ∃ (F : X ≃ᵢ X) (hF : F '' EquivClass s c = EquivClass s c),
      ∀ a : A, IsQuasiInvariant.restrictIsometryEquiv hF a = f a :=
  (hs.isQuasiInvariant c).exists_restrictIsometryEquiv hX A B f hfin hcard

/-- When an invariant decomposition has at most $2$ components, `IsHomogeneousOfDegree
(EquivClass s c) n` is witnessed by elements of `(componentRestrictHom hs c).range`. -/
theorem IsInvariantSetoid.exists_mem_range_componentRestrictHom_of_le_two {s : Setoid X}
    (hs : IsInvariantSetoid s) (hle : ∀ c₁ c₂ c₃ : Quotient s, c₁ = c₂ ∨ c₂ = c₃ ∨ c₁ = c₃)
    (c : Quotient s) {n : ℕ} (hX : IsHomogeneousOfDegree X n) (A B : Set (EquivClass s c))
    (f : A ≃ᵢ B) (hfin : A.Finite) (hcard : A.ncard ≤ n) :
    ∃ g ∈ (componentRestrictHom hs c).range, ∀ a : A, g a = f a := by
  obtain ⟨F, hF, hext⟩ := (hs.isQuasiInvariant c).exists_restrictIsometryEquiv hX A B f hfin hcard
  have hmem : F ∈ autFixSubgroup s := mem_autFixSubgroup.mpr fun x ↦ by
    by_cases hxc : ⟦x⟧ = c
    · exact Quotient.eq.mp ((mem_equivClass.mp (hF.subset (Set.mem_image_of_mem F hxc))).trans
        hxc.symm)
    · have hFxc : ⟦F x⟧ ≠ c := fun heq ↦ by
        obtain ⟨y, hy, hFy⟩ := hF.symm.subset (mem_equivClass.mpr heq)
        exact hxc ((congrArg Quotient.mk' (F.injective hFy).symm).trans hy)
      rcases hle c ⟦x⟧ ⟦F x⟧ with h1 | h2 | h3 <;>
        first | exact absurd h1.symm hxc | exact Quotient.eq.mp h2.symm | exact absurd h3.symm hFxc
  exact ⟨componentRestrictHom hs c ⟨F, hmem⟩, ⟨⟨F, hmem⟩, rfl⟩,
    fun a ↦ Subtype.ext (congrArg Subtype.val (hext a))⟩

/-! #### Counterexamples for $\mathrm{im}(\rho_C)$ witnessing homogeneity when $|X/{\sim}| \ge 3$ -/

@[ext]
private structure D3Space where
  i : Fin 3
  b : Fin 2
  deriving DecidableEq

private instance : Fintype D3Space :=
  Fintype.ofEquiv (Fin 3 × Fin 2) ⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ (p.i, p.b), fun _ ↦ rfl,
    fun _ ↦ rfl⟩

private def d3Mul (p q : D3Space) : D3Space :=
  ⟨if p.b = 0 then p.i + q.i else p.i - q.i, p.b + q.b⟩

private def d3Inv (p : D3Space) : D3Space :=
  ⟨if p.b = 0 then -p.i else p.i, p.b⟩

private def d3Ndist (p q : D3Space) : ℕ :=
  let d := d3Mul (d3Inv p) q
  if d.b = 0 then if d.i = 0 then 0 else 14
  else if d.i = 0 then 11 else if d.i = 1 then 12 else 13

private instance : MetricSpace D3Space where
  dist p q := (d3Ndist p q : ℝ)
  dist_self p := by exact_mod_cast (by decide : ∀ x : D3Space, d3Ndist x x = 0) p
  dist_comm p q := by exact_mod_cast (by decide : ∀ x y : D3Space, d3Ndist x y = d3Ndist y x) p q
  dist_triangle p q r := by
    by_cases hpq : p = q; · subst hpq; simp [(by decide : ∀ x : D3Space, d3Ndist x x = 0) p]
    · by_cases hqr : q = r; · subst hqr; simp [(by decide : ∀ x : D3Space, d3Ndist x x = 0) q]
      · exact_mod_cast (by
          have h1 := (by decide : ∀ x y : D3Space, x ≠ y → 11 ≤ d3Ndist x y) p q hpq
          have h2 := (by decide : ∀ x y : D3Space, x ≠ y → 11 ≤ d3Ndist x y) q r hqr
          have h3 := (by decide : ∀ x y : D3Space, d3Ndist x y ≤ 14) p r; omega :
          d3Ndist p r ≤ d3Ndist p q + d3Ndist q r)
  eq_of_dist_eq_zero {p q} h :=
    (by decide : ∀ x y : D3Space, d3Ndist x y = 0 → x = y) p q (Nat.cast_eq_zero.mp h)

private lemma D3Space.dist_eq (p q : D3Space) : dist p q = (d3Ndist p q : ℝ) := rfl

private lemma D3Space.isHomogeneousOfDegree_one : IsHomogeneousOfDegree D3Space 1 := by
  rw [isHomogeneousOfDegree_one_iff]; intro p q; let g := d3Mul q (d3Inv p)
  have hmi : ∀ a : D3Space, d3Mul a (d3Inv a) = ⟨0, 0⟩ := by decide
  have him : ∀ a : D3Space, d3Mul (d3Inv a) a = ⟨0, 0⟩ := by decide
  have hass : ∀ a b c : D3Space, d3Mul (d3Mul a b) c = d3Mul a (d3Mul b c) := by decide
  have hdist : ∀ a x y : D3Space, d3Ndist (d3Mul a x) (d3Mul a y) = d3Ndist x y := by decide
  have h1m : ∀ a : D3Space, d3Mul ⟨0, 0⟩ a = a := by decide
  refine ⟨{ toFun := fun x ↦ d3Mul g x, invFun := fun x ↦ d3Mul (d3Inv g) x
            left_inv := fun x ↦ by dsimp only; rw [← hass, him, h1m]
            right_inv := fun x ↦ by dsimp only; rw [← hass, hmi, h1m]
            isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
              rw [D3Space.dist_eq, D3Space.dist_eq, hdist] },
    by dsimp [g]; rw [hass, him]; exact (by decide : ∀ a : D3Space, d3Mul a ⟨0, 0⟩ = a) q⟩

/-- Six-point $1$-homogeneous counterexample showing that for an invariant decomposition with $3$
components, `IsHomogeneousOfDegree (EquivClass s c) 1` need not be witnessed by
`(componentRestrictHom hs c).range`. -/
theorem exists_invariantSetoid_not_witnessed_by_autFixSubgroup_one :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (s : Setoid X) (hs : IsInvariantSetoid s)
      (c : Quotient s), IsHomogeneousOfDegree X 1 ∧
        ∃ (A B : Set (EquivClass s c)) (f : A ≃ᵢ B), A.Finite ∧ A.ncard ≤ 1 ∧
          ¬ ∃ g ∈ (componentRestrictHom hs c).range, ∀ a : A, g a = f a := by
  let s : Setoid D3Space := Setoid.ker D3Space.i
  have hs_iff : ∀ p q : D3Space, p.i = q.i ↔ d3Ndist p q = 0 ∨ d3Ndist p q = 11 := by decide
  have hs : IsInvariantSetoid s := fun F p q hpq ↦ by
    have hd := F.dist_eq p q; rw [D3Space.dist_eq, D3Space.dist_eq] at hd
    change (F p).i = (F q).i; rw [hs_iff, Nat.cast_injective hd]; exact (hs_iff p q).mp hpq
  let c : Quotient s := ⟦⟨0, 0⟩⟧; let p₀ : EquivClass s c := ⟨⟨0, 0⟩, rfl⟩
  let p₁ : EquivClass s c :=
    ⟨⟨0, 1⟩, Quotient.sound (show (⟨0, 1⟩ : D3Space).i = (⟨0, 0⟩ : D3Space).i from rfl)⟩
  let f : ({p₀} : Set (EquivClass s c)) ≃ᵢ ({p₁} : Set (EquivClass s c)) :=
    { toFun := fun _ ↦ ⟨p₁, rfl⟩, invFun := fun _ ↦ ⟨p₀, rfl⟩,
      left_inv := fun x ↦ Subtype.ext (Set.mem_singleton_iff.mp x.2).symm,
      right_inv := fun y ↦ Subtype.ext (Set.mem_singleton_iff.mp y.2).symm,
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        simp [Subtype.ext ((Set.mem_singleton_iff.mp x₁.2).trans
          (Set.mem_singleton_iff.mp x₂.2).symm)] }
  refine ⟨D3Space, inferInstance, inferInstance, s, hs, c, D3Space.isHomogeneousOfDegree_one,
    {p₀}, {p₁}, f, Set.finite_singleton p₀, by simp, ?_⟩
  rintro ⟨_, ⟨⟨F, hFfix⟩, rfl⟩, hFext⟩
  have hF0 : F ⟨0, 0⟩ = ⟨0, 1⟩ := by simpa [p₀, p₁, f] using congrArg Subtype.val (hFext ⟨p₀, rfl⟩)
  have hd12 : d3Ndist ⟨0, 1⟩ (F ⟨1, 1⟩) = 12 := by
    have hd := (F.dist_eq ⟨0, 0⟩ ⟨1, 1⟩).trans (D3Space.dist_eq ⟨0, 0⟩ ⟨1, 1⟩)
    rw [hF0, D3Space.dist_eq] at hd; exact (Nat.cast_injective hd).trans (by decide)
  have hF1 : F ⟨1, 1⟩ = ⟨2, 0⟩ :=
    (by decide : ∀ u : D3Space, d3Ndist ⟨0, 1⟩ u = 12 → u = ⟨2, 0⟩) (F ⟨1, 1⟩) hd12
  have hrel : (F ⟨1, 1⟩).i = (⟨1, 1⟩ : D3Space).i := (mem_autFixSubgroup.mp hFfix) ⟨1, 1⟩
  rw [hF1] at hrel; exact absurd hrel (by decide)

private lemma cycleSpace9_aut_eq (F : CycleSpace 9 ≃ᵢ CycleSpace 9) :
    ∃ k : Fin 9, F = CycleSpace.rot k ∨ F = CycleSpace.refl k := by
  let k := (F ⟨0⟩).val; let G := (CycleSpace.rot k).symm * F
  have hG0 : G ⟨0⟩ = ⟨0⟩ := CycleSpace.ext (sub_self k)
  have hd1 : dist (⟨0⟩ : CycleSpace 9) (G ⟨1⟩) = ((1 : ℕ) : ℝ) := by
    have h := G.dist_eq ⟨0⟩ ⟨1⟩; rw [hG0] at h; refine h.trans ?_; rw [CycleSpace.dist_eq]; norm_num
  rw [CycleSpace.dist_eq] at hd1
  have hG1 : G ⟨1⟩ = ⟨1⟩ ∨ G ⟨1⟩ = ⟨8⟩ := by
    have h0z : (((⟨0⟩ : CycleSpace 9).val : ℕ) : ℤ) = 0 := rfl; rw [h0z] at hd1
    rcases (by decide : ∀ x : Fin 9, min (Int.natAbs ((0 : ℤ) - x.val))
        (9 - Int.natAbs ((0 : ℤ) - x.val)) = 1 → x = 1 ∨ x = 8)
      (G ⟨1⟩).val (Nat.cast_injective hd1) with h | h <;>
      [exact Or.inl (CycleSpace.ext h); exact Or.inr (CycleSpace.ext h)]
  have huniq : ∀ H : CycleSpace 9 ≃ᵢ CycleSpace 9, H ⟨0⟩ = ⟨0⟩ → H ⟨1⟩ = ⟨1⟩ →
      H = IsometryEquiv.refl (CycleSpace 9) := fun H hH0 hH1 ↦ IsometryEquiv.ext fun x ↦ by
    have h0 := H.dist_eq ⟨0⟩ x; have h1 := H.dist_eq ⟨1⟩ x
    rw [hH0, CycleSpace.dist_eq, CycleSpace.dist_eq] at h0
    rw [hH1, CycleSpace.dist_eq, CycleSpace.dist_eq] at h1
    exact CycleSpace.ext <| (by decide : ∀ a b : Fin 9,
      min (Int.natAbs ((0 : ℤ) - b.val)) (9 - Int.natAbs ((0 : ℤ) - b.val)) =
        min (Int.natAbs ((0 : ℤ) - a.val)) (9 - Int.natAbs ((0 : ℤ) - a.val)) →
      min (Int.natAbs ((1 : ℤ) - b.val)) (9 - Int.natAbs ((1 : ℤ) - b.val)) =
        min (Int.natAbs ((1 : ℤ) - a.val)) (9 - Int.natAbs ((1 : ℤ) - a.val)) →
      b = a) x.val (H x).val (Nat.cast_injective h0) (Nat.cast_injective h1)
  rcases hG1 with h1 | h8
  · refine ⟨k, Or.inl (IsometryEquiv.ext fun x ↦ ?_)⟩
    exact congrArg (CycleSpace.rot k) (DFunLike.congr_fun (huniq G hG0 h1) x)
      |>.symm.trans (by simp [G, IsometryEquiv.mul_apply]) |>.symm
  · refine ⟨k, Or.inr (IsometryEquiv.ext fun x ↦ ?_)⟩
    have hRG0 : (CycleSpace.refl (0 : Fin 9) * G) ⟨0⟩ = ⟨0⟩ := by
      simp [IsometryEquiv.mul_apply, hG0]
    have hRG1 : (CycleSpace.refl (0 : Fin 9) * G) ⟨1⟩ = ⟨1⟩ := by
      apply CycleSpace.ext
      simp only [Fin.isValue, IsometryEquiv.coe_mul, Function.comp_apply, CycleSpace.refl_apply,
        h8, zero_sub]
      decide
    have hRGx : (CycleSpace.refl (0 : Fin 9) * G) x = x := DFunLike.congr_fun (huniq _ hRG0 hRG1) x
    have hFx' : F x = ⟨(0 - x.val) + k⟩ := CycleSpace.ext <| by
      simpa [G, IsometryEquiv.mul_apply, CycleSpace.refl_apply] using
        congrArg CycleSpace.val (congrArg (CycleSpace.rot k) (congrArg (CycleSpace.refl 0) hRGx))
    rw [hFx', CycleSpace.refl_apply]; exact CycleSpace.ext (by rw [zero_sub, neg_add_eq_sub])

/-- Ultrahomogeneous counterexample on `CycleSpace 9` showing that for an invariant decomposition
with $3$ components, `2`-homogeneity of components need not be witnessed by
`(componentRestrictHom hs c).range`. -/
theorem exists_invariantSetoid_not_witnessed_by_autFixSubgroup_two :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (s : Setoid X) (hs : IsInvariantSetoid s)
      (c : Quotient s), IsUltrahomogeneous X ∧
        ∃ (A B : Set (EquivClass s c)) (f : A ≃ᵢ B), A.Finite ∧ A.ncard ≤ 2 ∧
          ¬ ∃ g ∈ (componentRestrictHom hs c).range, ∀ a : A, g a = f a := by
  let s : Setoid (CycleSpace 9) := Setoid.ker fun x : CycleSpace 9 ↦ x.val.val % 3
  have hs : IsInvariantSetoid s := fun F x y hxy ↦ by
    obtain ⟨k, rfl | rfl⟩ := cycleSpace9_aut_eq F
    · exact (by decide : ∀ k a b : Fin 9,
        a.val % 3 = b.val % 3 → (a + k).val % 3 = (b + k).val % 3) k x.val y.val hxy
    · exact (by decide : ∀ k a b : Fin 9,
        a.val % 3 = b.val % 3 → (k - a).val % 3 = (k - b).val % 3) k x.val y.val hxy
  let c : Quotient s := ⟦⟨0⟩⟧; let x₀ : EquivClass s c := ⟨⟨0⟩, rfl⟩
  let x₃ : EquivClass s c :=
    ⟨⟨3⟩, Quotient.sound (show (3 : Fin 9).val % 3 = (0 : Fin 9).val % 3 by decide)⟩
  have hne : x₀ ≠ x₃ := fun h ↦ absurd (congrArg (fun u : EquivClass s c ↦ u.1.val) h) (by decide)
  let sw : EquivClass s c → EquivClass s c := fun x ↦ if x = x₀ then x₃ else x₀
  have hsw : ∀ {a : ({x₀, x₃} : Set (EquivClass s c))}, sw a.1 ∈ ({x₀, x₃} : Set _) := by
    intro a; dsimp only [sw]; split_ifs <;> simp
  let f : ({x₀, x₃} : Set (EquivClass s c)) ≃ᵢ ({x₀, x₃} : Set (EquivClass s c)) :=
    { toFun := fun a ↦ ⟨sw a.1, hsw⟩, invFun := fun a ↦ ⟨sw a.1, hsw⟩,
      left_inv := fun a ↦ Subtype.ext <| by
        dsimp only [sw]; rcases a.2 with h | h <;> try rw [Set.mem_singleton_iff] at h
        all_goals simp [h, hne.symm]
      right_inv := fun a ↦ Subtype.ext <| by
        dsimp only [sw]; rcases a.2 with h | h <;> try rw [Set.mem_singleton_iff] at h
        all_goals simp [h, hne.symm]
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        change dist (sw a.1) (sw b.1) = dist a.1 b.1; dsimp only [sw]
        rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
          try rw [Set.mem_singleton_iff] at ha
        all_goals try rw [Set.mem_singleton_iff] at hb
        all_goals simp [ha, hb, hne.symm, dist_comm] }
  refine ⟨CycleSpace 9, inferInstance, inferInstance, s, hs, c, CycleSpace.isUltrahomogeneous 9,
    {x₀, x₃}, {x₀, x₃}, f, (Set.finite_singleton x₃).insert x₀,
    (Set.ncard_insert_le x₀ {x₃}).trans (by simp), ?_⟩
  rintro ⟨_, ⟨⟨F, hFfix⟩, rfl⟩, hFext⟩
  have hF0 : F ⟨0⟩ = ⟨3⟩ := by
    simpa [x₀, x₃, f, sw] using congrArg Subtype.val (hFext ⟨x₀, Set.mem_insert x₀ {x₃}⟩)
  have hF3 : F ⟨3⟩ = ⟨0⟩ := by
    simpa [x₀, x₃, f, sw, hne.symm] using
      congrArg Subtype.val (hFext ⟨x₃, Set.mem_insert_of_mem x₀ (Set.mem_singleton x₃)⟩)
  have hs1 : s (F ⟨1⟩) ⟨1⟩ := (mem_autFixSubgroup.mp hFfix) ⟨1⟩
  obtain ⟨k, rfl | rfl⟩ := cycleSpace9_aut_eq F
  · have hk : k = 3 := by simpa using congrArg CycleSpace.val hF0
    subst hk; exact absurd (congrArg CycleSpace.val hF3) (by decide)
  · have hk : k = 3 := by simpa using congrArg CycleSpace.val hF0
    subst hk; exact absurd hs1 (show ¬ (CycleSpace.refl (3 : Fin 9) ⟨1⟩).val.val % 3 =
      (⟨1⟩ : CycleSpace 9).val.val % 3 by decide)

end InvariantDecomposition

/-! ### Singleton distances -/

section SingletonDistances

/-- A real number `r` is a singleton distance in `X` if every `x : X` has a unique `y : X` at
distance `r` from `x`. -/
def IsSingletonDist (X : Type*) [MetricSpace X] (r : ℝ) : Prop := ∀ x : X, ∃! y : X, dist x y = r

/-- The set $S_X$ of all singleton distances in `X`. -/
def singletonDistSet (X : Type*) [MetricSpace X] : Set ℝ := {r | IsSingletonDist X r}

/-- Definitional expansion of `IsSingletonDist`. -/
theorem isSingletonDist_def (X : Type*) [MetricSpace X] (r : ℝ) :
    IsSingletonDist X r = (∀ x : X, ∃! y : X, dist x y = r) := rfl

/-- Definitional expansion of `singletonDistSet`. -/
theorem singletonDistSet_def (X : Type*) [MetricSpace X] :
    singletonDistSet X = {r | IsSingletonDist X r} := rfl

variable {X : Type*} [MetricSpace X]

@[simp, grind =]
theorem mem_singletonDistSet {r : ℝ} : r ∈ singletonDistSet X ↔ IsSingletonDist X r := Iff.rfl

/-- Uniqueness of endpoints at a singleton distance `r`. -/
theorem IsSingletonDist.eq_of_dist_eq {r : ℝ} (hr : r ∈ singletonDistSet X) {x y z : X}
    (hxy : dist x y = r) (hxz : dist x z = r) : y = z := (hr x).unique hxy hxz

/-- In a nonempty metric space, every singleton distance belongs to `distSet X`. -/
theorem singletonDistSet_subset_distSet [Nonempty X] : singletonDistSet X ⊆ distSet X :=
  fun _ hr ↦ let ⟨x⟩ := ‹Nonempty X›; let ⟨y, hy, _⟩ := hr x; mem_distSet.mpr ⟨x, y, hy⟩

/-- Zero is a singleton distance in every metric space. -/
theorem zero_mem_singletonDistSet : (0 : ℝ) ∈ singletonDistSet X := fun x ↦
  ⟨x, dist_self x, fun _ hy ↦ (dist_eq_zero.mp hy).symm⟩

/-- In a $1$-homogeneous metric space, every distance in `distSet X` is attained from every base
point. -/
theorem IsHomogeneousOfDegree.exists_dist_eq_of_mem_distSet (h1 : IsHomogeneousOfDegree X 1)
    {r : ℝ} (hr : r ∈ distSet X) (x : X) : ∃ y : X, dist x y = r := by
  obtain ⟨a, b, rfl⟩ := mem_distSet.mp hr; obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 a x
  exact ⟨F b, by rw [← hF, F.dist_eq]⟩

/-- By $1$-homogeneity, membership in `singletonDistSet X` reduces to uniqueness at `x₀`. -/
theorem IsHomogeneousOfDegree.mem_singletonDistSet_iff_existsUnique_at
    (h1 : IsHomogeneousOfDegree X 1) (x₀ : X) {r : ℝ} :
    r ∈ singletonDistSet X ↔ ∃! y : X, dist x₀ y = r := by
  refine ⟨fun hr ↦ hr x₀, fun ⟨y₀, hy₀, huniq⟩ x ↦ ?_⟩
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x₀ x
  refine ⟨F y₀, by dsimp only; rw [← hF, F.dist_eq, hy₀], fun z hz ↦ ?_⟩
  have hz' : dist x₀ (F.symm z) = r := by
    calc dist x₀ (F.symm z) = dist (F x₀) (F (F.symm z)) := (F.dist_eq x₀ (F.symm z)).symm
      _ = r := by rw [hF, F.apply_symm_apply, hz]
  simpa only [F.apply_symm_apply] using congrArg F (huniq (F.symm z) hz')

/-- In a nonempty $1$-homogeneous metric space, `r` is a singleton distance iff `r ∈ distSet X` and
there is no $(r, r, t)$-isosceles triangle with $0 < t$. -/
theorem IsHomogeneousOfDegree.mem_singletonDistSet_iff_no_isosceles [Nonempty X]
    (h1 : IsHomogeneousOfDegree X 1) {r : ℝ} :
    r ∈ singletonDistSet X ↔
      r ∈ distSet X ∧ ¬ ∃ x y z : X, dist x y = r ∧ dist x z = r ∧ 0 < dist y z := by
  constructor
  · intro hr; refine ⟨singletonDistSet_subset_distSet hr, ?_⟩
    rintro ⟨x, y, z, hxy, hxz, hpos⟩
    rw [IsSingletonDist.eq_of_dist_eq hr hxy hxz, dist_self] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨hr, hno⟩ x; obtain ⟨y, hy⟩ := h1.exists_dist_eq_of_mem_distSet hr x
    exact ⟨y, hy, fun z hz ↦ by_contra fun hne ↦ hno ⟨x, z, y, hz, hy, dist_pos.mpr hne⟩⟩

/-- A nonempty $1$-homogeneous metric space is isosceles-free iff
`singletonDistSet X = distSet X`. -/
theorem IsHomogeneousOfDegree.singletonDistSet_eq_distSet_iff [Nonempty X]
    (h1 : IsHomogeneousOfDegree X 1) : singletonDistSet X = distSet X ↔ IsIsoscelesFree X := by
  constructor
  · intro heq; exact ⟨fun {x y z} hd ↦
      IsSingletonDist.eq_of_dist_eq (heq ▸ dist_mem_distSet x y) rfl hd.symm⟩
  · intro hfree; refine Set.Subset.antisymm singletonDistSet_subset_distSet fun r hr x ↦ ?_
    obtain ⟨y, hy⟩ := h1.exists_dist_eq_of_mem_distSet hr x
    exact ⟨y, hy, fun z hz ↦ hfree.eq_of_dist_eq (hz.trans hy.symm)⟩

end SingletonDistances

end Papers.arxiv_2305_03163
