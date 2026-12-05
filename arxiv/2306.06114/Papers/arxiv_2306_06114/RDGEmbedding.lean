module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.Order.ConvexLatticeSubgroup
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import PaperLib.Algebra.Order.RepresentableLatticeGroup
public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Representable
public import PaperLib.Algebra.PseudoMVAlgebra.Interval
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Perfect
public import PaperLib.Algebra.PseudoMVAlgebra.Representation.Reflection
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.UnitInterval
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Order.Hom.Lattice

import Mathlib.Order.Zorn

/-!
# $\mathcal{RDG}$ $\ell$-Groups and Strict Square Root Embeddings

This module formalizes $2$-divisible $\ell$-groups (`IsTwoDivisible`), the class $\mathcal{RDG}$
of $\ell$-groups embeddable into representable $2$-divisible $\ell$-groups (`IsRDG`), universe
invariance and closure properties of $\mathcal{RDG}$, embedding of MV-algebras into MV-algebras with
square roots, unit-interval strict square root criteria over unital representable $\ell$-groups,
lexicographic embeddings, linearly ordered $2$-divisible hulls of linearly ordered $\mathcal{RDG}$
unital $\ell$-groups, and strict square root embeddings for symmetric representable $\mathcal{RDG}$
pseudo MV-algebras.

## Main declarations

- `IsTwoDivisible`, `IsTwoDivisible.half`: $2$-divisibility predicate and halving map.
- `IsRDG`, `isRDG_of_exists_ulift`, `isRDG_of_addCommGroup`: $\mathcal{RDG}$ class and closures.
- `exists_mvHom_injective_hasSquareRoot`, `exists_mvHom_injective_hasStrictSquareRoot`:
  embedding of MV-algebras into MV-algebras with (strict) square roots.
- `isSymmetricPseudoMV_of_hasSquareRoot`, `half_unit_mem_center_of_hasSquareRoot`, `divSquareRoot`,
  `isStrictSquareRoot_divSquareRoot`, `half_unit_mem_center_of_isTwoDivisible`: unit-interval
  symmetry, group-center membership of $u/2$, and strict square root formula $x \mapsto (x-u)/2+u$.
- `exists_pseudoMVHom_injective_hasStrictSquareRoot_lexLatticeProd`: strict square root embedding
  for $\Gamma(H \times_{\mathrm{lex}} G, (u, 0))$ with $G \in \mathcal{RDG}$ and abelian chain $H$.
- `exists_linearOrder_isTwoDivisible_of_isRDG`,
  `exists_linearOrder_hasStrictSquareRoot_of_isRDG`,
  `exists_pseudoMVChain_hasStrictSquareRoot_of_isRDG`: $2$-divisible linearly ordered unital
  embeddings of linearly ordered $\mathcal{RDG}$ groups and unit-interval strict embeddings.
- `isRepresentablePseudoMV_of_isRDG`,
  `exists_hasStrictSquareRoot_of_isSymmetric_of_isRepresentable_of_isRDG`: strict square root
  embeddings for arbitrary symmetric representable $\mathcal{RDG}$ pseudo MV-algebras.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.06114`):
- Section 5.1 (`main.tex:123-125`): `exists_mvHom_injective_hasSquareRoot`,
  `exists_mvHom_injective_hasStrictSquareRoot`.
- Section 5.2 (`main.tex:137`): `IsRDG`, `isRDG_of_addCommGroup`, `IsRDG.prod`, `IsRDG.pi`,
  `IsRDG.of_injective`.
- Lemma `\label{div01}` (`main.tex:142-150`): `isSymmetricPseudoMV_of_hasSquareRoot`,
  `half_unit_mem_center_of_hasSquareRoot`, `divSquareRoot`,
  `isStrictSquareRoot_divSquareRoot`, `half_unit_mem_center_of_isTwoDivisible`.
- Theorem `\label{div1}` (`main.tex:180-182`):
  `exists_pseudoMVHom_injective_hasStrictSquareRoot_lexLatticeProd`.
- Theorem `\label{div4}` (`main.tex:236-243`): `exists_linearOrder_isTwoDivisible_of_isRDG`,
  `exists_linearOrder_hasStrictSquareRoot_of_isRDG`,
  `exists_pseudoMVChain_hasStrictSquareRoot_of_isRDG`.
- Corollary `\label{div05}` (`main.tex:298-300`):
  `exists_hasStrictSquareRoot_of_isSymmetric_of_isRepresentable_of_isRDG`.

## Formalization Notes

None.
-/

@[expose] public section

open PseudoMVAlgebra UnitIntervalPseudoMV

universe u v w

namespace Papers.arxiv_2306_06114

section TwoDivisibleAndRDG

/-- An additive group `G` is *$2$-divisible* if every element `g : G` admits `x : G` with
`2 • x = g`. -/
def IsTwoDivisible (G : Type*) [AddGroup G] : Prop :=
  ∀ g : G, ∃ x : G, 2 • x = g

/-- Definitional `@[simp, grind =]` characterization of `IsTwoDivisible`. -/
@[simp, grind =]
theorem isTwoDivisible_iff (G : Type*) [AddGroup G] :
    IsTwoDivisible G ↔ ∀ g : G, ∃ x : G, 2 • x = g :=
  Iff.rfl

/-- Every `ℕ`-divisible commutative group (`DivisibleBy G ℕ`) is $2$-divisible. -/
theorem isTwoDivisible_of_divisibleByNat (G : Type*) [AddCommGroup G] [DivisibleBy G ℕ] :
    IsTwoDivisible G :=
  fun g ↦ ⟨DivisibleBy.div g 2, DivisibleBy.div_cancel g (by decide)⟩

/-- Canonical halving map on a $2$-divisible additive group `G`. -/
noncomputable def IsTwoDivisible.half {G : Type*} [AddGroup G]
    (hdiv : IsTwoDivisible G) (g : G) : G :=
  (hdiv g).choose

/-- Definitional unfolding of `IsTwoDivisible.half`. -/
lemma IsTwoDivisible.half_def {G : Type*} [AddGroup G]
    (hdiv : IsTwoDivisible G) (g : G) :
    hdiv.half g = (hdiv g).choose :=
  rfl

/-- Doubling `hdiv.half g` recovers `g`. -/
@[simp, grind =]
theorem IsTwoDivisible.two_nsmul_half {G : Type*} [AddGroup G]
    (hdiv : IsTwoDivisible G) (g : G) :
    2 • hdiv.half g = g :=
  (hdiv g).choose_spec

/-- Uniqueness of halves in any representable $\ell$-group: if `2 • x = g`, then
`x = hdiv.half g`. -/
theorem IsTwoDivisible.eq_half_of_two_nsmul {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {g x : G}
    (hx : 2 • x = g) : x = hdiv.half g :=
  nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) (hx.trans (hdiv.two_nsmul_half g).symm)

/-- `hdiv.half 0 = 0` in any representable $2$-divisible $\ell$-group. -/
@[simp, grind =]
theorem IsTwoDivisible.half_zero {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) :
    hdiv.half 0 = 0 :=
  (hdiv.eq_half_of_two_nsmul (nsmul_zero 2)).symm

/-- In a representable $2$-divisible $\ell$-group `G`, `2 • a ≤ 2 • b → a ≤ b`. -/
theorem IsTwoDivisible.le_of_two_nsmul_le {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (_hdiv : IsTwoDivisible G) {a b : G}
    (h : 2 • a ≤ 2 • b) : a ≤ b :=
  (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp h

/-- In a representable $2$-divisible $\ell$-group `G`, `hdiv.half` is monotone. -/
theorem IsTwoDivisible.half_mono {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {a b : G}
    (hab : a ≤ b) : hdiv.half a ≤ hdiv.half b :=
  hdiv.le_of_two_nsmul_le (by simpa [hdiv.two_nsmul_half] using hab)

/-- In any representable $2$-divisible $\ell$-group `G`, if `g ∈ AddSubgroup.center G`, then
`hdiv.half g ∈ AddSubgroup.center G`. -/
theorem IsTwoDivisible.half_mem_center {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {g : G}
    (hg : g ∈ AddSubgroup.center G) : hdiv.half g ∈ AddSubgroup.center G :=
  AddSubgroup.mem_center_of_nsmul_mem_center (by decide : 0 < 2)
    (by simpa [hdiv.two_nsmul_half] using hg)

/-- Surjective image of a $2$-divisible $\ell$-group under a `LatticeAddMonoidHom` is
$2$-divisible. -/
theorem IsTwoDivisible.of_surjective {G H : Type*} [AddGroup G] [Lattice G]
    [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible G) (f : LatticeAddMonoidHom G H) (hf : Function.Surjective f) :
    IsTwoDivisible H := fun h ↦ by
  obtain ⟨g, rfl⟩ := hf h
  obtain ⟨x, hx⟩ := hdiv g
  exact ⟨f x, by rw [← map_nsmul, hx]⟩

/-- The class $\mathcal{RDG}$ of $\ell$-groups `G` that can be embedded into a representable
$2$-divisible $\ell$-group via an injective `LatticeAddMonoidHom`. -/
def IsRDG (G : Type u) [AddGroup G] [Lattice G] : Prop :=
  ∃ (H : Type u) (_ : AddGroup H) (_ : Lattice H) (_ : AddLeftMono H) (_ : AddRightMono H)
    (_ : IsRepresentableLatticeGroup H) (_ : IsTwoDivisible H) (f : LatticeAddMonoidHom G H),
    Function.Injective f

/-- Definitional `@[simp, grind =]` characterization of `IsRDG`. -/
@[simp, grind =]
theorem isRDG_iff (G : Type u) [AddGroup G] [Lattice G] :
    IsRDG G ↔
      ∃ (H : Type u) (_ : AddGroup H) (_ : Lattice H) (_ : AddLeftMono H) (_ : AddRightMono H)
        (_ : IsRepresentableLatticeGroup H) (_ : IsTwoDivisible H) (f : LatticeAddMonoidHom G H),
        Function.Injective f :=
  Iff.rfl

private inductive RDGTerm (G : Type u) : Type u
  | of (g : G) : RDGTerm G
  | zero : RDGTerm G
  | add (x y : RDGTerm G) : RDGTerm G
  | neg (x : RDGTerm G) : RDGTerm G
  | sup (x y : RDGTerm G) : RDGTerm G
  | inf (x y : RDGTerm G) : RDGTerm G
  | half (x : RDGTerm G) : RDGTerm G

private noncomputable def rdgTermEval {G : Type u} {H : Type v} [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : G → H) :
    RDGTerm G → H
  | .of g => f g
  | .zero => 0
  | .add x y => rdgTermEval hdiv f x + rdgTermEval hdiv f y
  | .neg x => -(rdgTermEval hdiv f x)
  | .sup x y => rdgTermEval hdiv f x ⊔ rdgTermEval hdiv f y
  | .inf x y => rdgTermEval hdiv f x ⊓ rdgTermEval hdiv f y
  | .half x => hdiv.half (rdgTermEval hdiv f x)

private def rdgTermSetoid {G : Type u} {H : Type v} [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : G → H) :
    Setoid (RDGTerm G) where
  r x y := rdgTermEval hdiv f x = rdgTermEval hdiv f y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private noncomputable def rdgHullLift {G : Type u} {H : Type v} [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : G → H) :
    Quotient (rdgTermSetoid hdiv f) → H :=
  Quotient.lift (rdgTermEval hdiv f) fun _ _ h ↦ h

private lemma rdgHullLift_injective {G : Type u} {H : Type v} [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : G → H) :
    Function.Injective (rdgHullLift hdiv f) :=
  fun x y h ↦ Quotient.inductionOn₂ x y (fun _ _ hxy ↦ Quotient.sound hxy) h

/-- Universe-polymorphic characterization of `IsRDG`: if `G : Type u` embeds into any
representable $2$-divisible $\ell$-group `H : Type v` (in any universe `v`), then `IsRDG G` holds
in universe `u`. -/
theorem isRDG_of_exists_ulift {G : Type u} [AddGroup G] [Lattice G]
    {H : Type v} [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]
    [IsRepresentableLatticeGroup H] (hdiv : IsTwoDivisible H) (f : LatticeAddMonoidHom G H)
    (hf : Function.Injective f) : IsRDG G := by
  let S := rdgTermSetoid hdiv f
  let Q := Quotient S
  let φ : Q → H := rdgHullLift hdiv f
  have hφ_inj : Function.Injective φ := rdgHullLift_injective hdiv f
  let addQ : Q → Q → Q := Quotient.map₂ RDGTerm.add fun _ _ h1 _ _ h2 ↦ congrArg₂ (· + ·) h1 h2
  let negQ : Q → Q := Quotient.map RDGTerm.neg fun _ _ h ↦ congrArg (- ·) h
  let subQ : Q → Q → Q := fun x y ↦ addQ x (negQ y)
  let supQ : Q → Q → Q := Quotient.map₂ RDGTerm.sup fun _ _ h1 _ _ h2 ↦ congrArg₂ (· ⊔ ·) h1 h2
  let infQ : Q → Q → Q := Quotient.map₂ RDGTerm.inf fun _ _ h1 _ _ h2 ↦ congrArg₂ (· ⊓ ·) h1 h2
  let halfQ : Q → Q := Quotient.map RDGTerm.half fun _ _ h ↦ congrArg hdiv.half h
  let _ : Zero Q := ⟨Quotient.mk S .zero⟩
  let _ : Add Q := ⟨addQ⟩
  let _ : Neg Q := ⟨negQ⟩
  let _ : Sub Q := ⟨subQ⟩
  let _ : SMul ℕ Q := ⟨nsmulRec⟩
  let _ : SMul ℤ Q := ⟨zsmulRec⟩
  have hφ_zero : φ 0 = 0 := rfl
  have hφ_add : ∀ x y : Q, φ (x + y) = φ x + φ y :=
    fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  have hφ_neg : ∀ x : Q, φ (-x) = -φ x :=
    fun x ↦ Quotient.inductionOn x fun _ ↦ rfl
  have hφ_sub : ∀ x y : Q, φ (x - y) = φ x - φ y := fun x y ↦ by
    change φ (addQ x (negQ y)) = φ x - φ y
    exact (hφ_add x (-y)).trans ((congrArg (φ x + ·) (hφ_neg y)).trans (sub_eq_add_neg _ _).symm)
  have hφ_nsmul : ∀ (n : ℕ) (x : Q), φ (n • x) = n • φ x := fun n x ↦ by
    induction n with
    | zero => exact hφ_zero.trans (zero_nsmul (φ x)).symm
    | succ k ih =>
      change φ (addQ (k • x) x) = (k + 1) • φ x
      exact (hφ_add (k • x) x).trans ((congrArg (· + φ x) ih).trans (succ_nsmul (φ x) k).symm)
  have hφ_zsmul : ∀ (z : ℤ) (x : Q), φ (z • x) = z • φ x := fun z x ↦ by
    cases z with
    | ofNat n =>
      change φ (n • x) = (n : ℤ) • φ x
      rw [hφ_nsmul, natCast_zsmul]
    | negSucc n =>
      change φ (negQ ((n + 1) • x)) = Int.negSucc n • φ x
      rw [show negQ ((n + 1) • x) = -((n + 1) • x) from rfl, hφ_neg, hφ_nsmul, negSucc_zsmul]
  let grpQ : AddGroup Q :=
    hφ_inj.addGroup φ hφ_zero hφ_add hφ_neg hφ_sub
      (fun x n ↦ hφ_nsmul n x) (fun x z ↦ hφ_zsmul z x)
  have hφ_sup : ∀ x y : Q, φ (supQ x y) = φ x ⊔ φ y :=
    fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  have hφ_inf : ∀ x y : Q, φ (infQ x y) = φ x ⊓ φ y :=
    fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ rfl
  let latQ : Lattice Q :=
    { PartialOrder.lift φ hφ_inj with
      sup := supQ
      le_sup_left := fun x y ↦ by change φ x ≤ φ (supQ x y); rw [hφ_sup]; exact le_sup_left
      le_sup_right := fun x y ↦ by change φ y ≤ φ (supQ x y); rw [hφ_sup]; exact le_sup_right
      sup_le := fun x y z hxz hyz ↦ by
        change φ (supQ x y) ≤ φ z; rw [hφ_sup]; exact sup_le hxz hyz
      inf := infQ
      inf_le_left := fun x y ↦ by change φ (infQ x y) ≤ φ x; rw [hφ_inf]; exact inf_le_left
      inf_le_right := fun x y ↦ by change φ (infQ x y) ≤ φ y; rw [hφ_inf]; exact inf_le_right
      le_inf := fun x y z hxy hxz ↦ by
        change φ x ≤ φ (infQ y z); rw [hφ_inf]; exact le_inf hxy hxz }
  let almQ : AddLeftMono Q :=
    ⟨fun c x y (hxy : φ x ≤ φ y) ↦ by
      change φ (c + x) ≤ φ (c + y); rw [hφ_add, hφ_add]; exact add_le_add_right hxy (φ c)⟩
  let armQ : AddRightMono Q :=
    ⟨fun c x y (hxy : φ x ≤ φ y) ↦ by
      change φ (x + c) ≤ φ (y + c); rw [hφ_add, hφ_add]; exact add_le_add_left hxy (φ c)⟩
  let φHom : LatticeAddMonoidHom Q H :=
    { toFun := φ, map_zero' := hφ_zero, map_add' := hφ_add, map_sup' := hφ_sup, map_inf' := hφ_inf }
  have hrepQ : IsRepresentableLatticeGroup Q := IsRepresentableLatticeGroup.of_injective φHom hφ_inj
  have hdivQ : IsTwoDivisible Q := fun x ↦ by
    refine ⟨halfQ x, hφ_inj ?_⟩
    rw [hφ_nsmul]
    exact Quotient.inductionOn x fun t ↦ hdiv.two_nsmul_half (rdgTermEval hdiv f t)
  let fQ : LatticeAddMonoidHom G Q :=
    { toFun := fun g ↦ Quotient.mk S (.of g)
      map_zero' := hφ_inj (map_zero f)
      map_add' := fun a b ↦ hφ_inj (map_add f a b)
      map_sup' := fun a b ↦ hφ_inj (map_sup f a b)
      map_inf' := fun a b ↦ hφ_inj (map_inf f a b) }
  exact ⟨Q, grpQ, latQ, almQ, armQ, hrepQ, hdivQ, fQ, fun a b hab ↦ hf (congrArg φ hab)⟩

/-- Every $\ell$-group `G` in $\mathcal{RDG}$ is representable. -/
theorem IsRDG.isRepresentableLatticeGroup {G : Type u} [AddGroup G] [Lattice G]
    (h : IsRDG G) : IsRepresentableLatticeGroup G := by
  obtain ⟨_, _, _, _, _, _, _, f, hf⟩ := h
  exact IsRepresentableLatticeGroup.of_injective f hf

/-- Every abelian $\ell$-group belongs to $\mathcal{RDG}$. -/
theorem isRDG_of_addCommGroup (A : Type u) [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] :
    IsRDG A :=
  ⟨LatticeDivisibleHull A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isTwoDivisible_of_divisibleByNat (LatticeDivisibleHull A),
    LatticeDivisibleHull.coeLatticeAddMonoidHom A,
    LatticeDivisibleHull.coeLatticeAddMonoidHom_injective⟩

/-- Closure of $\mathcal{RDG}$ under injective $\ell$-group homomorphisms. -/
theorem IsRDG.of_injective {G : Type u} [AddGroup G] [Lattice G]
    {K : Type v} [AddGroup K] [Lattice K]
    (hK : IsRDG K) (g : LatticeAddMonoidHom G K) (hg : Function.Injective g) :
    IsRDG G := by
  obtain ⟨H, _, _, _, _, _, hdiv, f, hf⟩ := hK
  exact isRDG_of_exists_ulift hdiv (f.comp g) (hf.comp hg)

/-- Closure of $\mathcal{RDG}$ under binary direct products. -/
theorem IsRDG.prod {G : Type u} [AddGroup G] [Lattice G]
    {K : Type v} [AddGroup K] [Lattice K]
    (hG : IsRDG G) (hK : IsRDG K) : IsRDG (G × K) := by
  obtain ⟨H₁, _, _, _, _, _, hdiv₁, f₁, hf₁⟩ := hG
  obtain ⟨H₂, _, _, _, _, _, hdiv₂, f₂, hf₂⟩ := hK
  let f : LatticeAddMonoidHom (G × K) (H₁ × H₂) :=
    { toFun := fun p ↦ (f₁ p.1, f₂ p.2)
      map_zero' := Prod.ext (map_zero f₁) (map_zero f₂)
      map_add' := fun p q ↦ Prod.ext (map_add f₁ p.1 q.1) (map_add f₂ p.2 q.2)
      map_sup' := fun p q ↦ Prod.ext (map_sup f₁ p.1 q.1) (map_sup f₂ p.2 q.2)
      map_inf' := fun p q ↦ Prod.ext (map_inf f₁ p.1 q.1) (map_inf f₂ p.2 q.2) }
  have hdiv : IsTwoDivisible (H₁ × H₂) := fun p ↦ by
    obtain ⟨x₁, hx₁⟩ := hdiv₁ p.1
    obtain ⟨x₂, hx₂⟩ := hdiv₂ p.2
    exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩
  exact isRDG_of_exists_ulift hdiv f (hf₁.prodMap hf₂)

/-- Closure of $\mathcal{RDG}$ under arbitrary indexed direct products. -/
theorem IsRDG.pi {ι : Type w} {G : ι → Type u} [∀ i, AddGroup (G i)] [∀ i, Lattice (G i)]
    (hG : ∀ i, IsRDG (G i)) :
    IsRDG (∀ i, G i) := by
  choose H instAdd instLat instALM instARM hrep hdiv f hf using hG
  let φ : LatticeAddMonoidHom (∀ i, G i) (∀ i, H i) :=
    { toFun := fun x i ↦ f i (x i)
      map_zero' := funext fun i ↦ map_zero (f i)
      map_add' := fun x y ↦ funext fun i ↦ map_add (f i) (x i) (y i)
      map_sup' := fun x y ↦ funext fun i ↦ map_sup (f i) (x i) (y i)
      map_inf' := fun x y ↦ funext fun i ↦ map_inf (f i) (x i) (y i) }
  have hdivPi : IsTwoDivisible (∀ i, H i) := fun y ↦ by
    choose x hx using fun i ↦ hdiv i (y i)
    exact ⟨x, funext hx⟩
  have hφ_inj : Function.Injective φ :=
    fun x y hxy ↦ funext fun i ↦ hf i (congrFun hxy i)
  exact isRDG_of_exists_ulift hdivPi φ hφ_inj

end TwoDivisibleAndRDG

section Theorem51CommutativeEmbedding

private theorem isStrictSquareRoot_toPseudoMVAlgebra_unitInterval
    {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    {r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u}
    (hr : IsStrictSquareRoot r) :
    @IsStrictSquareRoot (UnitIntervalPseudoMV G u) (MVAlgebra.toPseudoMVAlgebra _) r := by
  have hpNegR : ∀ z : UnitIntervalPseudoMV G u, pNegR z = pNegL z := fun z ↦ ext <| by
    rw [UnitIntervalPseudoMV.val_pNegR, UnitIntervalPseudoMV.val_pNegL, sub_eq_add_neg, add_comm]
  have hpMul : ∀ x y : UnitIntervalPseudoMV G u,
      @pMul _ (MVAlgebra.toPseudoMVAlgebra _) x y = pMul x y := fun x y ↦ by
    rw [MVAlgebra.pMul_toPseudoMVAlgebra]
    change pNegL (pNegL x + pNegL y) = pMul x y
    rw [show pNegL x + pNegL y = pNegL y + pNegL x from
      ext (by rw [UnitIntervalPseudoMV.val_add, UnitIntervalPseudoMV.val_add, add_comm]),
      ← hpNegR (pNegL y + pNegL x), pMul_def]
  have h1 : @OfNat.ofNat (UnitIntervalPseudoMV G u) 1
      (@One.toOfNat1 _ (MVAlgebra.toPseudoMVAlgebra _).toOne) = 1 :=
    ext (sub_zero u)
  have hle : ∀ x y : UnitIntervalPseudoMV G u,
      @LE.le _ (MVAlgebra.toPseudoMVAlgebra _).toLE x y ↔ x ≤ y := fun x y ↦ by
    rw [@PseudoMVAlgebra.le_iff_pNegL_add_eq_one _ (MVAlgebra.toPseudoMVAlgebra _) x y]
    change pNegL x + y = @OfNat.ofNat (UnitIntervalPseudoMV G u) 1
      (@One.toOfNat1 _ (MVAlgebra.toPseudoMVAlgebra _).toOne) ↔ x ≤ y
    rw [h1]
    exact (PseudoMVAlgebra.le_iff_pNegL_add_eq_one x y).symm
  have hweak : @IsWeakSquareRoot _ (MVAlgebra.toPseudoMVAlgebra _) r :=
    ⟨fun x ↦ (hpMul (r x) (r x)).trans (hr.isWeakSquareRoot.pMul_self x),
     fun x y hxy ↦ (hle y (r x)).mpr
       (hr.isWeakSquareRoot.le_of_pMul_self_le ((hle _ x).mp ((hpMul y y).symm ▸ hxy)))⟩
  have hsq : @IsSquareRoot _ (MVAlgebra.toPseudoMVAlgebra _) r :=
    (@MVAlgebra.isWeakSquareRoot_iff_isSquareRoot _ UnitIntervalPseudoMV.instMVAlgebra r).mp hweak
  exact ⟨hsq, hr.apply_zero_eq_pNegL⟩

/-- Every MV-algebra `M` can be embedded into an MV-algebra `N` admitting a strict square
root. -/
theorem exists_mvHom_injective_hasStrictSquareRoot (M : Type u) [MVAlgebra M] :
    ∃ (N : Type u) (instN : MVAlgebra N) (f : MVHom M N),
      Function.Injective f ∧
        @PseudoMVAlgebra.HasStrictSquareRoot N (@MVAlgebra.toPseudoMVAlgebra N instN) := by
  let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  let G := UniversalGroup M
  let u := universalUnit M
  let _ : AddCommGroup G := UniversalGroup.toAddCommGroup MVAlgebra.mvAdd_comm
  let _ : IsOrderedAddMonoid G :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left h c
      add_le_add_right := fun _ _ h c ↦ add_le_add_right h c }
  have hu : Order.IsStrongOrderUnit u := isStrongOrderUnit_universalUnit M
  let D := LatticeDivisibleHull G
  let w : D := LatticeDivisibleHull.coeLatticeAddMonoidHom G u
  have hw : Order.IsStrongOrderUnit w :=
    (LatticeDivisibleHull.isStrongOrderUnit_coe_iff (A := G) (u := u)).mpr hu
  have _ : Fact (0 ≤ w) := ⟨hw.nonneg⟩
  let N := UnitIntervalPseudoMV D w
  let η : PseudoMVEquiv M (UnitIntervalPseudoMV G u) := universalUnitIntervalEquiv M
  let ιG : UnitalLatticeAddMonoidHom G D u w :=
    ⟨LatticeDivisibleHull.coeLatticeAddMonoidHom G, rfl⟩
  let fPseudo : PseudoMVHom M N := (UnitIntervalPseudoMV.mapHom ιG).comp η.toPseudoMVHom
  let f : MVHom M N :=
    ⟨fPseudo, map_zero fPseudo, fun x ↦ fPseudo.map_pNegL' x, fun x y ↦ map_add fPseudo x y⟩
  have hf_inj : Function.Injective f := by
    refine ((UnitIntervalPseudoMV.mapHom_injective_iff hu ιG).mpr ?_).comp η.injective
    exact LatticeDivisibleHull.coeLatticeAddMonoidHom_injective
  let halfD : D → D := fun d ↦ DivisibleBy.div d 2
  have hhalf : ∀ d : D, 2 • halfD d = d :=
    fun d ↦ DivisibleBy.div_cancel d (by decide)
  have hmono : ∀ ⦃a b : D⦄, 2 • a ≤ 2 • b → a ≤ b :=
    fun a b hab ↦ (IsRepresentableLatticeGroup.nsmul_le_nsmul_iff (by decide : 0 < 2)).mp hab
  have hcent : halfD w ∈ AddSubgroup.center D :=
    AddSubgroup.mem_center_iff.mpr fun g ↦ add_comm g (halfD w)
  let r : N → N := UnitIntervalPseudoMV.halfSquareRoot halfD hhalf hmono
  have hstrict1 : IsStrictSquareRoot r :=
    UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot halfD hhalf hmono hcent
  exact ⟨N, UnitIntervalPseudoMV.instMVAlgebra, f, hf_inj,
    ⟨r, isStrictSquareRoot_toPseudoMVAlgebra_unitInterval hstrict1⟩⟩

/-- Every MV-algebra `M` can be embedded into an MV-algebra `N` admitting a square root. -/
theorem exists_mvHom_injective_hasSquareRoot (M : Type u) [MVAlgebra M] :
    ∃ (N : Type u) (instN : MVAlgebra N) (f : MVHom M N),
      Function.Injective f ∧
        @PseudoMVAlgebra.HasSquareRoot N (@MVAlgebra.toPseudoMVAlgebra N instN) := by
  obtain ⟨N, instN, f, hf_inj, ⟨r, hr⟩⟩ := exists_mvHom_injective_hasStrictSquareRoot M
  let _ : PseudoMVAlgebra N := MVAlgebra.toPseudoMVAlgebra N
  exact ⟨N, instN, f, hf_inj, ⟨r, hr.isSquareRoot⟩⟩

end Theorem51CommutativeEmbedding

section Lemma52UnitIntervalCriteria

/-- If `(G, u)` is a unital $\ell$-group (`0 ≤ u`) and `UnitIntervalPseudoMV G u` has a square
root, then `UnitIntervalPseudoMV G u` is symmetric. -/
theorem isSymmetricPseudoMV_of_hasSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] {u : G} [Fact (0 ≤ u)]
    (h : HasSquareRoot (UnitIntervalPseudoMV G u)) :
    IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
  h.isSymmetricPseudoMV

/-- Under `hu : Order.IsStrongOrderUnit u`, if `UnitIntervalPseudoMV G u` over a representable
$\ell$-group `G` has a square root and `u / 2` exists in `G` (`2 • c = u`), then
`c ∈ AddSubgroup.center G`. -/
theorem half_unit_mem_center_of_hasSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u) (h : HasSquareRoot (UnitIntervalPseudoMV G u))
    {c : G} (hc : 2 • c = u) : c ∈ AddSubgroup.center G := by
  have hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u) :=
    isSymmetricPseudoMV_of_hasSquareRoot h
  have hu_center : u ∈ AddSubgroup.center G :=
    (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym
  exact AddSubgroup.mem_center_of_nsmul_mem_center (by decide : 0 < 2) (hc.symm ▸ hu_center)

/-- Explicit halving square root `x ↦ (x - u)/2 + u` on `UnitIntervalPseudoMV G u` when `G` is
representable and $2$-divisible with `u ∈ AddSubgroup.center G`. -/
noncomputable def divSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {u : G}
    [Fact (0 ≤ u)] (hcent : u ∈ AddSubgroup.center G) (x : UnitIntervalPseudoMV G u) :
    UnitIntervalPseudoMV G u where
  val := hdiv.half (x.val - u) + u
  val_nonneg := by
    refine hdiv.le_of_two_nsmul_le ?_
    have hc : AddCommute (hdiv.half (x.val - u)) u :=
      AddSubgroup.mem_center_iff.mp hcent _
    rw [nsmul_zero, hc.add_nsmul, hdiv.two_nsmul_half, two_nsmul]
    exact calc (0 : G) = 0 + 0 := (add_zero 0).symm
      _ ≤ (x.val - u + u) + u := add_le_add (by simp [x.val_nonneg]) (Fact.out : 0 ≤ u)
      _ = x.val - u + (u + u) := add_assoc _ _ _
  val_le_unit := by
    rw [add_le_iff_nonpos_left]
    refine hdiv.le_of_two_nsmul_le ?_
    rw [nsmul_zero, hdiv.two_nsmul_half, sub_nonpos]
    exact x.val_le_unit

/-- Underlying group value of `divSquareRoot hdiv hcent x`. -/
@[simp, grind =]
lemma val_divSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {u : G}
    [Fact (0 ≤ u)] (hcent : u ∈ AddSubgroup.center G) (x : UnitIntervalPseudoMV G u) :
    (divSquareRoot hdiv hcent x).val = hdiv.half (x.val - u) + u :=
  rfl

/-- Definitional unfolding of `divSquareRoot hdiv hcent`. -/
lemma divSquareRoot_def {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {u : G}
    [Fact (0 ≤ u)] (hcent : u ∈ AddSubgroup.center G) :
    divSquareRoot hdiv hcent = fun x : UnitIntervalPseudoMV G u ↦
      ⟨hdiv.half (x.val - u) + u, (divSquareRoot hdiv hcent x).val_nonneg,
        (divSquareRoot hdiv hcent x).val_le_unit⟩ :=
  rfl

/-- If `G` is a representable $2$-divisible $\ell$-group, `0 ≤ u`, and
`u ∈ AddSubgroup.center G`, then `divSquareRoot hdiv hcent` (`x ↦ (x - u)/2 + u`) is a strict
square root on `UnitIntervalPseudoMV G u`. -/
theorem isStrictSquareRoot_divSquareRoot {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G)
    {u : G} [Fact (0 ≤ u)] (hcent : u ∈ AddSubgroup.center G) :
    IsStrictSquareRoot (divSquareRoot hdiv hcent) := by
  have hc_half : hdiv.half u ∈ AddSubgroup.center G := hdiv.half_mem_center hcent
  have hbase : IsStrictSquareRoot
      (UnitIntervalPseudoMV.halfSquareRoot hdiv.half hdiv.two_nsmul_half
        (fun _ _ h ↦ hdiv.le_of_two_nsmul_le h)) :=
    UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot hdiv.half hdiv.two_nsmul_half
      (fun _ _ h ↦ hdiv.le_of_two_nsmul_le h) hc_half
  have heq : divSquareRoot hdiv hcent =
      UnitIntervalPseudoMV.halfSquareRoot hdiv.half hdiv.two_nsmul_half
        (fun _ _ h ↦ hdiv.le_of_two_nsmul_le h) := by
    ext x
    rw [val_divSquareRoot, UnitIntervalPseudoMV.val_halfSquareRoot]
    refine hdiv.eq_half_of_two_nsmul ?_
    have hc : AddCommute (hdiv.half (x.val - u)) u :=
      AddSubgroup.mem_center_iff.mp hcent _
    rw [hc.add_nsmul, hdiv.two_nsmul_half, two_nsmul, ← add_assoc, sub_add_cancel]
  exact heq ▸ hbase

/-- If `G` is a representable $2$-divisible $\ell$-group and `u ∈ AddSubgroup.center G`, then
`u / 2 ∈ AddSubgroup.center G`. -/
theorem half_unit_mem_center_of_isTwoDivisible {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] [IsRepresentableLatticeGroup G] (hdiv : IsTwoDivisible G) {u : G}
    (hcent : u ∈ AddSubgroup.center G) : hdiv.half u ∈ AddSubgroup.center G :=
  hdiv.half_mem_center hcent

end Lemma52UnitIntervalCriteria

section Theorem53LexicographicEmbedding

/-- Linear order on `LatticeDivisibleHull A` whenever `A` is a linearly ordered abelian group. -/
@[instance_reducible]
noncomputable def latticeDivisibleHullLinearOrder (A : Type*) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] : LinearOrder (LatticeDivisibleHull A) :=
  let htot : Std.Total (α := LatticeDivisibleHull A) (· ≤ ·) :=
    ⟨fun x y ↦ by
      induction x with | mk mx sx =>
      induction y with | mk my sy =>
      rw [LatticeDivisibleHull.mk_le_mk, LatticeDivisibleHull.mk_le_mk]
      exact le_total _ _⟩
  have _ : Std.Total (α := LatticeDivisibleHull A) (· ≤ ·) := htot
  Lattice.toLinearOrderOfIsTotal (LatticeDivisibleHull A)

/-- Lexicographic extension `LexLatticeProd H G` is representable whenever `H` is linearly ordered
and `G` is representable. -/
theorem isRepresentableLatticeGroup_lexLatticeProd {H G : Type*} [AddGroup H] [LinearOrder H]
    [AddLeftMono H] [AddRightMono H] [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    [IsRepresentableLatticeGroup G] :
    IsRepresentableLatticeGroup (LexLatticeProd H G) where
  conj_inf_eq_zero a b hab g := by
    have ha0 : (0 : LexLatticeProd H G) ≤ a := hab ▸ inf_le_left
    have hb0 : (0 : LexLatticeProd H G) ≤ b := hab ▸ inf_le_right
    have ha_fst0 : (0 : H) ≤ a.fst :=
      (LexLatticeProd.le_iff.mp ha0).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
    have hb_fst0 : (0 : H) ≤ b.fst :=
      (LexLatticeProd.le_iff.mp hb0).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
    rcases lt_or_eq_of_le ha_fst0 with ha_pos | ha_eq
    · have hb_eq : b.fst = 0 := by
        by_contra hb_ne
        have hb_pos : 0 < b.fst := lt_of_le_of_ne hb_fst0 (Ne.symm hb_ne)
        have h0_lt : (0 : LexLatticeProd H G) < a ⊓ b := by
          rcases lt_trichotomy a.fst b.fst with h1 | h1 | h1
          · rw [LexLatticeProd.inf_of_lt h1]; exact LexLatticeProd.lt_iff.mpr (Or.inl ha_pos)
          · rw [show a ⊓ b = ⟨a.fst, a.snd ⊓ b.snd⟩ from by
              rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; dsimp only at h1; subst h1; simp]
            exact LexLatticeProd.lt_iff.mpr (Or.inl ha_pos)
          · rw [LexLatticeProd.inf_of_gt h1]; exact LexLatticeProd.lt_iff.mpr (Or.inl hb_pos)
        exact h0_lt.ne' hab
      have hba : b < a := LexLatticeProd.lt_iff.mpr (Or.inl (hb_eq.symm ▸ ha_pos))
      have hb_zero : b = 0 := (inf_eq_right.mpr hba.le).symm.trans hab
      have hconj0 : (0 : LexLatticeProd H G) ≤ -g + a + g :=
        calc (0 : LexLatticeProd H G) = -g + 0 + g := by simp
          _ ≤ -g + a + g := add_le_add (add_le_add le_rfl ha0) le_rfl
      rw [hb_zero, inf_eq_right.mpr hconj0]
    · rcases lt_or_eq_of_le hb_fst0 with hb_pos | hb_eq
      · have hab_lt : a < b := LexLatticeProd.lt_iff.mpr (Or.inl (ha_eq ▸ hb_pos))
        have ha_zero : a = 0 := (inf_eq_left.mpr hab_lt.le).symm.trans hab
        rw [ha_zero, add_zero, neg_add_cancel, inf_eq_left.mpr hb0]
      · have ha_mk : a = ⟨0, a.snd⟩ := LexLatticeProd.ext ha_eq.symm rfl
        have hb_mk : b = ⟨0, b.snd⟩ := LexLatticeProd.ext hb_eq.symm rfl
        rw [ha_mk, hb_mk, LexLatticeProd.inf_same] at hab
        have hsnd_inf : a.snd ⊓ b.snd = 0 := congrArg LexLatticeProd.snd hab
        have hconj_eq : -g + a + g = ⟨0, -g.snd + a.snd + g.snd⟩ := by
          ext <;> simp [ha_eq.symm]
        rw [hconj_eq, hb_mk, LexLatticeProd.inf_same,
          IsRepresentableLatticeGroup.conj_inf_eq_zero hsnd_inf g.snd]
        rfl

/-- Let `G` belong to $\mathcal{RDG}$ and `(H, u)` be an abelian linearly ordered unital
$\ell$-group (`Order.IsStrongOrderUnit u`). Then
`UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩` embeds into a pseudo MV-algebra with strict
square root. -/
theorem exists_pseudoMVHom_injective_hasStrictSquareRoot_lexLatticeProd
    {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G] (hG : IsRDG G)
    {H : Type v} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] {u : H}
    [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u) :
    ∃ (N : Type (max u v)) (_ : PseudoMVAlgebra N)
      (β : PseudoMVHom (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩) N),
      Function.Injective β ∧ HasStrictSquareRoot N := by
  obtain ⟨D, _, _, _, _, hrepD, hdivD, g, hg⟩ := hG
  let Hd := LatticeDivisibleHull H
  let _ : LinearOrder Hd := latticeDivisibleHullLinearOrder H
  let fH : LatticeAddMonoidHom H Hd := LatticeDivisibleHull.coeLatticeAddMonoidHom H
  let w : Hd := fH u
  have hw0 : 0 ≤ w := by
    simpa only [map_zero] using
      (LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff (a := 0) (b := u)).mpr hu.nonneg
  have _ : Fact ((0 : LexLatticeProd Hd D) ≤ ⟨w, 0⟩) := ⟨LexLatticeProd.zero_le_mk_zero hw0⟩
  have hrepHD : IsRepresentableLatticeGroup (LexLatticeProd Hd D) :=
    isRepresentableLatticeGroup_lexLatticeProd
  have hdivHD : IsTwoDivisible (LexLatticeProd Hd D) := fun p ↦ by
    obtain ⟨x₁, hx₁⟩ := isTwoDivisible_of_divisibleByNat Hd p.fst
    obtain ⟨x₂, hx₂⟩ := hdivD p.snd
    exact ⟨⟨x₁, x₂⟩, LexLatticeProd.ext hx₁ hx₂⟩
  have hw_cent : (⟨w, (0 : D)⟩ : LexLatticeProd Hd D) ∈
      AddSubgroup.center (LexLatticeProd Hd D) :=
    AddSubgroup.mem_center_iff.mpr fun p ↦ LexLatticeProd.ext (add_comm p.fst w) (by simp)
  have hstrict : IsStrictSquareRoot (divSquareRoot hdivHD hw_cent) :=
    isStrictSquareRoot_divSquareRoot hdivHD hw_cent
  have hlt_fH : ∀ {a b : H}, a < b → fH a < fH b := fun hab ↦ by
    rw [lt_iff_le_and_ne, LatticeDivisibleHull.coeLatticeAddMonoidHom_le_iff,
      LatticeDivisibleHull.coeLatticeAddMonoidHom_injective.ne_iff]
    exact ⟨hab.le, hab.ne⟩
  let α : UnitalLatticeAddMonoidHom (LexLatticeProd H G) (LexLatticeProd Hd D) ⟨u, 0⟩ ⟨w, 0⟩ :=
    { toFun := fun p ↦ ⟨fH p.fst, g p.snd⟩
      map_zero' := LexLatticeProd.ext (map_zero fH) (map_zero g)
      map_add' := fun p q ↦ LexLatticeProd.ext (map_add fH p.fst q.fst) (map_add g p.snd q.snd)
      map_sup' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.sup_of_lt hlt, LexLatticeProd.sup_of_lt (hlt_fH hlt)]
        · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          dsimp only at heq; subst heq; simp [map_sup g]
        · rw [LexLatticeProd.sup_of_gt hgt, LexLatticeProd.sup_of_gt (hlt_fH hgt)]
      map_inf' := fun p q ↦ by
        rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
        · rw [LexLatticeProd.inf_of_lt hlt, LexLatticeProd.inf_of_lt (hlt_fH hlt)]
        · rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          dsimp only at heq; subst heq; simp [map_inf g]
        · rw [LexLatticeProd.inf_of_gt hgt, LexLatticeProd.inf_of_gt (hlt_fH hgt)]
      map_unit' := LexLatticeProd.ext rfl (map_zero g) }
  let β : PseudoMVHom (UnitIntervalPseudoMV (LexLatticeProd H G) ⟨u, 0⟩)
      (UnitIntervalPseudoMV (LexLatticeProd Hd D) ⟨w, 0⟩) :=
    UnitIntervalPseudoMV.mapHom α
  have hβ_inj : Function.Injective β := fun x y hxy ↦
    UnitIntervalPseudoMV.ext (LexLatticeProd.ext
      (LatticeDivisibleHull.coeLatticeAddMonoidHom_injective
        (congrArg (LexLatticeProd.fst ∘ val) hxy))
      (hg (congrArg (LexLatticeProd.snd ∘ val) hxy)))
  exact ⟨UnitIntervalPseudoMV (LexLatticeProd Hd D) ⟨w, 0⟩, inferInstance, β, hβ_inj, ⟨_, hstrict⟩⟩

end Theorem53LexicographicEmbedding

section Theorem56AndCorollary57

private lemma latticeHom_mono {G H : Type*} [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] (f : LatticeAddMonoidHom G H) {a b : G}
    (h : a ≤ b) : f a ≤ f b := by
  rw [← sup_eq_right, ← map_sup f, sup_eq_right.mpr h]

private inductive DivSubHull {G H : Type*} [AddGroup G] [Lattice G] [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : LatticeAddMonoidHom G H) : H → Prop
  | of (g : G) : DivSubHull hdiv f (f g)
  | zero : DivSubHull hdiv f 0
  | add {x y : H} : DivSubHull hdiv f x → DivSubHull hdiv f y → DivSubHull hdiv f (x + y)
  | neg {x : H} : DivSubHull hdiv f x → DivSubHull hdiv f (-x)
  | sup {x y : H} : DivSubHull hdiv f x → DivSubHull hdiv f y → DivSubHull hdiv f (x ⊔ y)
  | inf {x y : H} : DivSubHull hdiv f x → DivSubHull hdiv f y → DivSubHull hdiv f (x ⊓ y)
  | half {x : H} : DivSubHull hdiv f x → DivSubHull hdiv f (hdiv.half x)

private def divSubHullSubgroup {G H : Type*} [AddGroup G] [Lattice G] [AddGroup H] [Lattice H]
    (hdiv : IsTwoDivisible H) (f : LatticeAddMonoidHom G H) : AddSubgroup H where
  carrier := {x | DivSubHull hdiv f x}
  zero_mem' := DivSubHull.zero
  add_mem' hx hy := DivSubHull.add hx hy
  neg_mem' hx := DivSubHull.neg hx

private lemma divSubHull_bounded {G H : Type*} [AddGroup G] [Lattice G]
    [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]
    [IsRepresentableLatticeGroup H] (hdiv : IsTwoDivisible H) (f : LatticeAddMonoidHom G H)
    {u : G} (hu : Order.IsStrongOrderUnit u) :
    ∀ {x : H}, DivSubHull hdiv f x → ∃ m : ℕ, |x| ≤ m • f u := by
  have hfu0 : 0 ≤ f u := (map_zero f).symm.trans_le (latticeHom_mono f hu.nonneg)
  intro x hx
  induction hx with
  | of g =>
    obtain ⟨m, hm⟩ := hu.2 g
    refine ⟨m, ?_⟩
    rw [← LatticeHomClass.map_abs f g, ← map_nsmul f m u]
    exact latticeHom_mono f hm
  | zero => exact ⟨0, by simp⟩
  | add _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx; obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n + m, (abs_add_le_triple _ _).trans ?_⟩
    rw [add_nsmul, add_nsmul]
    exact add_le_add (add_le_add hm hn) hm
  | neg _ ih => simpa [abs_neg] using ih
  | @sup a b _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx; obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n, ?_⟩
    have hle : |a ⊔ b| ≤ |a| + |b| := by
      refine sup_le (sup_le ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))
          ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a)))) ?_
      rw [neg_sup]
      exact inf_le_of_left_le ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))
    exact hle.trans ((add_le_add hm hn).trans_eq (add_nsmul (f u) m n).symm)
  | @inf a b _ _ ihx ihy =>
    obtain ⟨m, hm⟩ := ihx; obtain ⟨n, hn⟩ := ihy
    refine ⟨m + n, ?_⟩
    have hle : |a ⊓ b| ≤ |a| + |b| := by
      refine sup_le (inf_le_of_left_le
          ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))) ?_
      rw [neg_inf]
      exact sup_le ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))
        ((neg_le_abs b).trans (le_add_of_nonneg_left (abs_nonneg a)))
    exact hle.trans ((add_le_add hm hn).trans_eq (add_nsmul (f u) m n).symm)
  | @half y _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m, hdiv.le_of_two_nsmul_le ?_⟩
    rw [← abs_nsmul_of_addGroup, hdiv.two_nsmul_half y, two_nsmul]
    exact hm.trans (le_add_of_nonneg_right (nsmul_nonneg hfu0 m))

private lemma comm_of_two_nsmul_comm {H : Type*} [AddGroup H] [Lattice H] [AddLeftMono H]
    [AddRightMono H] [IsRepresentableLatticeGroup H] {a v : H}
    (h2 : 2 • a + v = v + 2 • a) : a + v = v + a := by
  apply IsRepresentableLatticeGroup.primeSubdirectPi_injective
  ext P
  have htot : Std.Total (α := H ⧸ P.1) (· ≤ ·) :=
    (QuotientAddGroup.isTotal_iff P.1).mpr P.2.mem_or_mem_of_inf_eq_zero
  set x : H ⧸ P.1 := (a : H ⧸ P.1)
  set y : H ⧸ P.1 := (v : H ⧸ P.1)
  have h2P : 2 • x + y = y + 2 • x := by
    have h := congrArg (fun z : H ↦ (z : H ⧸ P.1)) h2
    simpa [x, y, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul] using h
  change x + y = y + x
  rcases htot.total (x + y) (y + x) with h | h
  · refine le_antisymm h (le_of_add_le_add_left (a := x) ?_)
    calc x + (y + x) = (x + y) + x := (add_assoc x y x).symm
      _ ≤ (y + x) + x := add_le_add_left h x
      _ = y + 2 • x := by rw [add_assoc, two_nsmul]
      _ = 2 • x + y := h2P.symm
      _ = x + (x + y) := by rw [two_nsmul, add_assoc]
  · refine le_antisymm (le_of_add_le_add_left (a := x) ?_) h
    calc x + (x + y) = 2 • x + y := by rw [two_nsmul, add_assoc]
      _ = y + 2 • x := h2P
      _ = (y + x) + x := by rw [two_nsmul, add_assoc]
      _ ≤ (x + y) + x := add_le_add_left h x
      _ = x + (y + x) := add_assoc x y x

private lemma divSubHull_comm_unit {G H : Type*} [AddGroup G] [Lattice G]
    [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]
    [IsRepresentableLatticeGroup H] (hdiv : IsTwoDivisible H) (f : LatticeAddMonoidHom G H)
    {u : G} (hu : u ∈ AddSubgroup.center G) :
    ∀ {x : H}, DivSubHull hdiv f x → x + f u = f u + x := by
  intro x hx
  induction hx with
  | of g => rw [← map_add f, ← map_add f, (AddSubgroup.mem_center_iff.mp hu g).symm]
  | zero => simp
  | add _ _ ihx ihy => rw [add_assoc, ihy, ← add_assoc, ihx, add_assoc]
  | @neg y _ ih =>
    have h := congrArg (fun z ↦ -y + z + -y) ih
    simpa [add_assoc] using h.symm
  | sup _ _ ihx ihy => rw [sup_add, add_sup, ihx, ihy]
  | inf _ _ ihx ihy => rw [inf_add, add_inf, ihx, ihy]
  | @half y _ ih => exact comm_of_two_nsmul_comm (by simpa [hdiv.two_nsmul_half] using ih)

/-- Every linearly ordered $\ell$-group `G` in $\mathcal{RDG}$ with strong unit `u` embeds via
an injective `LatticeAddMonoidHom` into a $2$-divisible linearly ordered unital $\ell$-group
`(A, f u)`; furthermore, if `u ∈ AddSubgroup.center G`, then `f u ∈ AddSubgroup.center A`. -/
theorem exists_linearOrder_isTwoDivisible_of_isRDG {G : Type u} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] (hG : IsRDG G) {u : G}
    (hu : Order.IsStrongOrderUnit u) :
    ∃ (A : Type u) (_ : AddGroup A) (_ : LinearOrder A) (_ : AddLeftMono A)
      (_ : AddRightMono A) (f : LatticeAddMonoidHom G A),
      Function.Injective f ∧ IsTwoDivisible A ∧ Order.IsStrongOrderUnit (f u) ∧
        (u ∈ AddSubgroup.center G → f u ∈ AddSubgroup.center A) := by
  obtain ⟨H, _, _, _, _, hrepH, hdivH, f, hf⟩ := hG
  let BSub := divSubHullSubgroup hdivH f
  let B := ↥BSub
  let _ : Lattice B :=
    { sup := fun x y ↦ ⟨x.1 ⊔ y.1, DivSubHull.sup x.2 y.2⟩
      le_sup_left := fun _ _ ↦ le_sup_left
      le_sup_right := fun _ _ ↦ le_sup_right
      sup_le := fun _ _ _ h1 h2 ↦ sup_le h1 h2
      inf := fun x y ↦ ⟨x.1 ⊓ y.1, DivSubHull.inf x.2 y.2⟩
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2 }
  let _ : AddLeftMono B := ⟨fun c x y (hxy : x.1 ≤ y.1) ↦ add_le_add_right hxy c.1⟩
  let _ : AddRightMono B := ⟨fun c x y (hxy : x.1 ≤ y.1) ↦ add_le_add_left hxy c.1⟩
  let coeB : LatticeAddMonoidHom B H :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl }
  have hrepB : IsRepresentableLatticeGroup B :=
    IsRepresentableLatticeGroup.of_injective coeB Subtype.val_injective
  have hdivB : IsTwoDivisible B := fun x ↦
    ⟨⟨hdivH.half x.1, DivSubHull.half x.2⟩, Subtype.ext (hdivH.two_nsmul_half x.1)⟩
  let fB : LatticeAddMonoidHom G B :=
    { toFun := fun g ↦ ⟨f g, DivSubHull.of g⟩, map_zero' := Subtype.ext (map_zero f),
      map_add' := fun a b ↦ Subtype.ext (map_add f a b),
      map_sup' := fun a b ↦ Subtype.ext (map_sup f a b),
      map_inf' := fun a b ↦ Subtype.ext (map_inf f a b) }
  have hfB : Function.Injective fB := fun a b hab ↦ hf (congrArg Subtype.val hab)
  let S : Set (AddSubgroup B) :=
    {P | AddSubgroup.IsLatticeIdeal B P ∧ ∀ g : G, fB g ∈ P → g = 0}
  obtain ⟨P, hPmax⟩ := zorn_le₀ S fun C hCS hchain ↦ by
    rcases C.eq_empty_or_nonempty with rfl | ⟨J₀, hJ₀⟩
    · refine ⟨⊥, ⟨inferInstance, fun g hg ↦ hfB ?_⟩, fun _ h ↦ False.elim h⟩
      simpa [AddSubgroup.mem_bot] using hg
    · refine ⟨sSup C, ⟨AddSubgroup.isLatticeIdeal_sSup_of_directedOn ⟨J₀, hJ₀⟩
        hchain.directedOn (fun J hJ ↦ (hCS hJ).1), fun g hg ↦ ?_⟩, fun _ hJ ↦ le_sSup hJ⟩
      obtain ⟨J, hJC, hgJ⟩ :=
        (AddSubgroup.mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn).mp hg
      exact (hCS hJC).2 g hgJ
  obtain ⟨hPideal, hPinj⟩ := hPmax.prop
  have _ : AddSubgroup.IsLatticeIdeal B P := hPideal
  have htot : Std.Total (α := B ⧸ P) (· ≤ ·) := (QuotientAddGroup.isTotal_iff P).mpr <| by
    intro a b hab
    by_contra hnor; push Not at hnor
    obtain ⟨haP, hbP⟩ := hnor
    have ha0 : 0 ≤ a := hab ▸ inf_le_left
    have hb0 : 0 ≤ b := hab ▸ inf_le_right
    let Ja := AddSubgroup.supConjLatticeIdeal P a
    let Jb := AddSubgroup.supConjLatticeIdeal P b
    have hPJa : P < Ja := lt_of_le_not_ge (AddSubgroup.le_supConjLatticeIdeal P a)
      (fun hle ↦ haP (hle (AddSubgroup.mem_supConjLatticeIdeal_self P a)))
    have hPJb : P < Jb := lt_of_le_not_ge (AddSubgroup.le_supConjLatticeIdeal P b)
      (fun hle ↦ hbP (hle (AddSubgroup.mem_supConjLatticeIdeal_self P b)))
    obtain ⟨g₁, hg₁Ja, hg₁⟩ : ∃ g₁ : G, fB g₁ ∈ Ja ∧ g₁ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hPJa.not_ge (hPmax.le_of_ge ⟨inferInstance, hno⟩ hPJa.le)
    obtain ⟨g₂, hg₂Jb, hg₂⟩ : ∃ g₂ : G, fB g₂ ∈ Jb ∧ g₂ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hPJb.not_ge (hPmax.le_of_ge ⟨inferInstance, hno⟩ hPJb.le)
    let g : G := |g₁| ⊓ |g₂|
    have hg_pos : 0 < g := lt_min (abs_pos.mpr hg₁) (abs_pos.mpr hg₂)
    have hg_le1 : fB g ≤ |fB g₁| :=
      (LatticeHomClass.map_abs fB g₁).symm ▸ latticeHom_mono fB inf_le_left
    have hg_le2 : fB g ≤ |fB g₂| :=
      (LatticeHomClass.map_abs fB g₂).symm ▸ latticeHom_mono fB inf_le_right
    have hfg0 : 0 ≤ fB g := (map_zero fB).symm.trans_le (latticeHom_mono fB hg_pos.le)
    have hfgJa : fB g ∈ Ja := AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
      hfg0 hg_le1 (AddSubgroup.IsConvexLatticeSubgroup.abs_mem hg₁Ja)
    have hfgJb : fB g ∈ Jb := AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
      hfg0 hg_le2 (AddSubgroup.IsConvexLatticeSubgroup.abs_mem hg₂Jb)
    obtain ⟨p, hp, _, ws₁, hgp⟩ := (AddSubgroup.mem_supConjLatticeIdeal_iff P).mp hfgJa
    obtain ⟨q, hq, _, ws₂, hgq⟩ := (AddSubgroup.mem_supConjLatticeIdeal_iff P).mp hfgJb
    rw [abs_of_nonneg ha0] at hgp; rw [abs_of_nonneg hb0] at hgq
    set r := p ⊔ q
    have hrP : r ∈ P := AddSubgroup.IsConvexLatticeSubgroup.sup_mem hp hq
    have horth_sums : AddSubgroup.conjSum a ws₁ ⊓ AddSubgroup.conjSum b ws₂ = 0 := by
      refine List.sum_inf_sum_eq_zero ?_ ?_ ?_
      · intro x hx; obtain ⟨u', _, rfl⟩ := List.mem_map.mp hx
        exact (by simp : (0 : B) = -u' + 0 + u').trans_le
          (add_le_add (add_le_add le_rfl ha0) le_rfl)
      · intro y hy; obtain ⟨w', _, rfl⟩ := List.mem_map.mp hy
        exact (by simp : (0 : B) = -w' + 0 + w').trans_le
          (add_le_add (add_le_add le_rfl hb0) le_rfl)
      · intro x hx y hy
        obtain ⟨u', _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨w', _, rfl⟩ := List.mem_map.mp hy
        have h1 : (-(u' - w') + a + (u' - w')) ⊓ b = 0 := hrepB.conj_inf_eq_zero hab (u' - w')
        have hconj := conj_inf w' (-(u' - w') + a + (u' - w')) b
        have heq_u : -w' + (-(u' - w') + a + (u' - w')) + w' = -u' + a + u' :=
          calc -w' + (-(u' - w') + a + (u' - w')) + w'
            _ = -w' + ((w' + -u') + a + (u' + -w')) + w' := by
                rw [sub_eq_add_neg, neg_add_rev, neg_neg]
            _ = (-w' + w') + -u' + a + u' + (-w' + w') := by simp only [add_assoc]
            _ = -u' + a + u' := by simp
        rw [heq_u, h1] at hconj
        simpa using hconj.symm
    have hbound : |fB g| ≤ r :=
      calc |fB g| = |fB g| ⊓ |fB g| := (inf_idem |fB g|).symm
        _ ≤ (p + AddSubgroup.conjSum a ws₁) ⊓ (q + AddSubgroup.conjSum b ws₂) :=
            inf_le_inf hgp hgq
        _ ≤ (r + AddSubgroup.conjSum a ws₁) ⊓ (r + AddSubgroup.conjSum b ws₂) :=
            inf_le_inf (add_le_add_left (le_sup_left : p ≤ r) _)
              (add_le_add_left (le_sup_right : q ≤ r) _)
        _ = r + (AddSubgroup.conjSum a ws₁ ⊓ AddSubgroup.conjSum b ws₂) := (add_inf _ _ r).symm
        _ = r := by rw [horth_sums, add_zero]
    have hfgP : fB g ∈ P := AddSubgroup.IsConvexLatticeSubgroup.abs_mem_iff.mp
      (AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le (abs_nonneg _) hbound hrP)
    exact hg_pos.ne' (hPinj g hfgP)
  let A := B ⧸ P
  let qP : LatticeAddMonoidHom B A := LatticeAddMonoidHom.mkQ P
  let φ : LatticeAddMonoidHom G A := qP.comp fB
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun g hg ↦
    hPinj g ((QuotientAddGroup.eq_zero_iff (fB g)).mp hg)
  have hdivA : IsTwoDivisible A := hdivB.of_surjective qP QuotientAddGroup.mk_surjective
  have huA : Order.IsStrongOrderUnit (φ u) := by
    refine ⟨(map_zero φ).symm.trans_le (latticeHom_mono φ hu.nonneg), fun x ↦ ?_⟩
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨m, hm⟩ := divSubHull_bounded hdivH f hu b.2
    refine ⟨m, ?_⟩
    have hmB : |b| ≤ m • fB u := Subtype.coe_le_coe.mp hm
    calc |((b : B) : A)| = qP |b| := (LatticeHomClass.map_abs qP b).symm
      _ ≤ qP (m • fB u) := latticeHom_mono qP hmB
      _ = m • φ u := map_nsmul qP m (fB u)
  let linA : LinearOrder A := Lattice.toLinearOrderOfIsTotal A
  refine ⟨A, inferInstance, linA, inferInstance, inferInstance, φ, hφ_inj, hdivA, huA, ?_⟩
  intro hu_cent
  rw [AddSubgroup.mem_center_iff]
  intro x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrArg (fun z : B ↦ (z : A)) (Subtype.ext (divSubHull_comm_unit hdivH f hu_cent b.2))

/-- If `G` is a linearly ordered $\ell$-group in $\mathcal{RDG}$ with strong unit `u` such that
`UnitIntervalPseudoMV G u` is symmetric, then `UnitIntervalPseudoMV G u` embeds into a totally
ordered pseudo MV-algebra with strict square root. -/
theorem exists_linearOrder_hasStrictSquareRoot_of_isRDG {G : Type u} [AddGroup G] [LinearOrder G]
    [AddLeftMono G] [AddRightMono G] (hG : IsRDG G) {u : G} [Fact (0 ≤ u)]
    (hu : Order.IsStrongOrderUnit u) (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N)
      (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      Function.Injective β ∧ (∀ x y : N, x ≤ y ∨ y ≤ x) ∧ HasStrictSquareRoot N := by
  obtain ⟨A, grpA, linA, almA, armA, f, hf_inj, hdivA, huA, hcentA⟩ :=
    exists_linearOrder_isTwoDivisible_of_isRDG hG hu
  have hu_centA : f u ∈ AddSubgroup.center A :=
    hcentA ((UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym)
  have _ : Fact (0 ≤ f u) := ⟨huA.nonneg⟩
  let N := UnitIntervalPseudoMV A (f u)
  have htotN : ∀ x y : N, x ≤ y ∨ y ≤ x :=
    ((UnitIntervalPseudoMV.total_le_iff huA).mp ⟨le_total⟩).total
  have hstrictN : HasStrictSquareRoot N := ⟨_, isStrictSquareRoot_divSquareRoot hdivA hu_centA⟩
  let uf : UnitalLatticeAddMonoidHom G A u (f u) := ⟨f, rfl⟩
  let β : PseudoMVHom (UnitIntervalPseudoMV G u) N := UnitIntervalPseudoMV.mapHom uf
  exact ⟨N, inferInstance, β, (UnitIntervalPseudoMV.mapHom_injective_iff hu uf).mpr hf_inj,
    htotN, hstrictN⟩

/-- If `G` is a nontrivial linearly ordered $\ell$-group in $\mathcal{RDG}$ with strong unit `u`
such that `UnitIntervalPseudoMV G u` is symmetric, then `UnitIntervalPseudoMV G u` embeds into a
pseudo MV-chain (`IsPseudoMVChain`) with strict square root. -/
theorem exists_pseudoMVChain_hasStrictSquareRoot_of_isRDG {G : Type u} [AddGroup G]
    [LinearOrder G] [AddLeftMono G] [AddRightMono G] [Nontrivial G] (hG : IsRDG G) {u : G}
    [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N)
      (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      Function.Injective β ∧ IsPseudoMVChain N ∧ HasStrictSquareRoot N := by
  obtain ⟨A, grpA, linA, almA, armA, f, hf_inj, hdivA, huA, hcentA⟩ :=
    exists_linearOrder_isTwoDivisible_of_isRDG hG hu
  have hu_centA : f u ∈ AddSubgroup.center A :=
    hcentA ((UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym)
  have _ : Fact (0 ≤ f u) := ⟨huA.nonneg⟩
  let N := UnitIntervalPseudoMV A (f u)
  have hfu_ne : f u ≠ 0 := fun h ↦
    Order.not_isStrongOrderUnit_zero (hf_inj (h.trans (map_zero f).symm) ▸ hu)
  have _ : Nontrivial A := ⟨⟨f u, 0, hfu_ne⟩⟩
  have hchainN : IsPseudoMVChain N :=
    (UnitIntervalPseudoMV.total_iff_isPseudoMVChain huA).mp ⟨le_total⟩
  have hstrictN : HasStrictSquareRoot N := ⟨_, isStrictSquareRoot_divSquareRoot hdivA hu_centA⟩
  let uf : UnitalLatticeAddMonoidHom G A u (f u) := ⟨f, rfl⟩
  let β : PseudoMVHom (UnitIntervalPseudoMV G u) N := UnitIntervalPseudoMV.mapHom uf
  exact ⟨N, inferInstance, β, (UnitIntervalPseudoMV.mapHom_injective_iff hu uf).mpr hf_inj,
    hchainN, hstrictN⟩

/-- Every unit-interval pseudo MV-algebra `UnitIntervalPseudoMV G u` over a unital $\ell$-group
`(G, u)` with `G ∈ \mathcal{RDG}` is representable. -/
theorem isRepresentablePseudoMV_of_isRDG {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G]
    [AddRightMono G] (hG : IsRDG G) {u : G} [Fact (0 ≤ u)] :
    IsRepresentablePseudoMV (UnitIntervalPseudoMV G u) :=
  UnitIntervalPseudoMV.isRepresentablePseudoMV_of_isRepresentableLatticeGroup
    hG.isRepresentableLatticeGroup

/-- Every symmetric representable pseudo MV-algebra `UnitIntervalPseudoMV G u` with
`G ∈ \mathcal{RDG}` can be embedded into a pseudo MV-algebra with strict square root. -/
theorem exists_hasStrictSquareRoot_of_isSymmetric_of_isRepresentable_of_isRDG
    {G : Type u} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
    (hG : IsRDG G) {u : G} [Fact (0 ≤ u)] (hu : Order.IsStrongOrderUnit u)
    (hsym : IsSymmetricPseudoMV (UnitIntervalPseudoMV G u)) :
    ∃ (N : Type u) (_ : PseudoMVAlgebra N)
      (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      Function.Injective β ∧ HasStrictSquareRoot N := by
  obtain ⟨H, _, _, _, _, hrepH, hdivH, f, hf⟩ := hG
  have hu_centG : u ∈ AddSubgroup.center G :=
    (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV hu).mpr hsym
  let ι := {Q : AddSubgroup H // AddSubgroup.IsPrimeLatticeIdeal H Q}
  have hfactor : ∀ Q : ι, ∃ (N : Type u) (_ : PseudoMVAlgebra N)
      (β : PseudoMVHom (UnitIntervalPseudoMV G u) N),
      HasStrictSquareRoot N ∧ ∀ x y : UnitIntervalPseudoMV G u,
        β x = β y → f (x.val - y.val) ∈ Q.1 := by
    intro Q
    have _ : AddSubgroup.IsPrimeLatticeIdeal H Q.1 := Q.2
    let I : AddSubgroup G := Q.1.comap (f : G →+ H)
    have _ : AddSubgroup.IsLatticeIdeal G I :=
      { toNormal := AddSubgroup.Normal.comap
          (inferInstance : AddSubgroup.IsLatticeIdeal H Q.1).toNormal _
        sup_mem' := fun {a b} ha hb ↦ by
          change f (a ⊔ b) ∈ Q.1; rw [map_sup]
          exact AddSubgroup.IsConvexLatticeSubgroup.sup_mem ha hb
        mem_of_nonneg_of_le' := fun {x y} hx hxy hy ↦ by
          change f x ∈ Q.1
          exact AddSubgroup.IsConvexLatticeSubgroup.mem_of_nonneg_of_le
            ((map_zero f).symm.trans_le (latticeHom_mono f hx)) (latticeHom_mono f hxy) hy }
    let GQ := G ⧸ I
    let _ : LinearOrder (H ⧸ Q.1) := Lattice.toLinearOrderOfIsTotal (H ⧸ Q.1)
    let gQ : LatticeAddMonoidHom GQ (H ⧸ Q.1) :=
      LatticeAddMonoidHom.quotientLift I ((LatticeAddMonoidHom.mkQ Q.1).comp f)
        (fun x hx ↦ (QuotientAddGroup.eq_zero_iff (f x)).mpr hx)
    have hgQ_inj : Function.Injective gQ := (injective_iff_map_eq_zero gQ).mpr fun q hq ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        exact (QuotientAddGroup.eq_zero_iff x).mpr ((QuotientAddGroup.eq_zero_iff (f x)).mp hq)
    have hdivHQ : IsTwoDivisible (H ⧸ Q.1) :=
      hdivH.of_surjective (LatticeAddMonoidHom.mkQ Q.1) QuotientAddGroup.mk_surjective
    have hGQ_rdg : IsRDG GQ := isRDG_of_exists_ulift hdivHQ gQ hgQ_inj
    have htotGQ : Std.Total (α := GQ) (· ≤ ·) := ⟨fun a b ↦ by
      rcases le_total (gQ a) (gQ b) with hab | hba
      · exact Or.inl (hgQ_inj ((map_sup gQ a b).trans (sup_eq_right.mpr hab)))
      · exact Or.inr (hgQ_inj ((map_sup gQ b a).trans (sup_eq_right.mpr hba)))⟩
    let uQ : GQ := (u : GQ)
    have huQ : Order.IsStrongOrderUnit uQ := by
      refine ⟨(QuotientAddGroup.mk_zero I).symm.trans_le
        (latticeHom_mono (LatticeAddMonoidHom.mkQ I) hu.nonneg), fun q ↦ ?_⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨m, hm⟩ := hu.2 x
      refine ⟨m, ?_⟩
      calc |((x : G) : GQ)| = ((|x| : G) : GQ) :=
          (LatticeHomClass.map_abs (LatticeAddMonoidHom.mkQ I) x).symm
        _ ≤ ((m • u : G) : GQ) := latticeHom_mono (LatticeAddMonoidHom.mkQ I) hm
        _ = m • uQ := QuotientAddGroup.mk_nsmul I u m
    let _ : LinearOrder GQ := Lattice.toLinearOrderOfIsTotal GQ
    have _ : Fact (0 ≤ uQ) := ⟨huQ.nonneg⟩
    have huQ_cent : uQ ∈ AddSubgroup.center GQ :=
      AddSubgroup.mem_center_iff.mpr fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        exact congrArg (fun z : G ↦ (z : GQ)) (AddSubgroup.mem_center_iff.mp hu_centG x)
    have hsymQ : IsSymmetricPseudoMV (UnitIntervalPseudoMV GQ uQ) :=
      (UnitIntervalPseudoMV.unit_mem_center_iff_isSymmetricPseudoMV huQ).mp huQ_cent
    obtain ⟨NQ, _, γQ, hγQ_inj, _, hstrictQ⟩ :=
      exists_linearOrder_hasStrictSquareRoot_of_isRDG hGQ_rdg huQ hsymQ
    let πQ : PseudoMVHom (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV GQ uQ) :=
      UnitIntervalPseudoMV.quotientMkHom I
    refine ⟨NQ, inferInstance, γQ.comp πQ, hstrictQ, fun x y hxy ↦ ?_⟩
    have hvalxy : ((x.val : G) : GQ) = ((y.val : G) : GQ) :=
      congrArg UnitIntervalPseudoMV.val (hγQ_inj hxy)
    have hsub0 : ((x.val - y.val : G) : GQ) = 0 := by
      rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hvalxy, add_neg_cancel]
    exact (QuotientAddGroup.eq_zero_iff (x.val - y.val)).mp hsub0
  choose N instPMV β hstrict hmem using hfactor
  let ProdN := ∀ Q : ι, N Q
  have hstrictProd : HasStrictSquareRoot ProdN := Pi.hasStrictSquareRoot_pi_iff.mpr hstrict
  let Φ : PseudoMVHom (UnitIntervalPseudoMV G u) ProdN := PseudoMVHom.pi β
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    have hQ : ∀ Q : ι, f (x.val - y.val) ∈ Q.1 := fun Q ↦ hmem Q x y (congrFun hxy Q)
    have hsInf :
        f (x.val - y.val) ∈ sInf {Q : AddSubgroup H | AddSubgroup.IsPrimeLatticeIdeal H Q} :=
      AddSubgroup.mem_sInf.mpr fun Q hQp ↦ hQ ⟨Q, hQp⟩
    rw [IsRepresentableLatticeGroup.sInf_isPrimeLatticeIdeal_eq_bot, AddSubgroup.mem_bot] at hsInf
    exact UnitIntervalPseudoMV.ext (sub_eq_zero.mp (hf (hsInf.trans (map_zero f).symm)))
  exact ⟨ProdN, inferInstance, Φ, hΦ_inj, hstrictProd⟩

end Theorem56AndCorollary57

end Papers.arxiv_2306_06114

