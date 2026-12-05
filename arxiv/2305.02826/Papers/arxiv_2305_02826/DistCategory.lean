module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.Representable
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# The Finitely Supported Distribution Category `Dist` and Strong Representability

Formalization of the Kleisli category `Dist` of the finitely supported real probability distribution
monad (`Convexity.StdSimplex ℝ`) and the proof that `Dist` is a strongly representable Markov
category (Section 1.1 and Appendix A.1 of Nathaniel Virgo, *Unifilar Machines and the Adjoint
Structure of Bayesian Filtering*, `arXiv:2305.02826v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_02826.stdSimplexMonad`, `Papers.arxiv_2305_02826.Dist`, `Dist.of`,
  `Dist.prob`: finitely supported real distribution monad on `Type u` and Kleisli category `Dist`.
* `Papers.arxiv_2305_02826.instMonoidalCategoryDist`, `instSymmetricCategoryDist`,
  `instMarkovCategoryDist`: symmetric monoidal and Markov category structures on `Dist.{u}`.
* `Papers.arxiv_2305_02826.deterministic_dist_iff`, `isDeterministicGiven_dist_iff`,
  `exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven`: characterizations of
  deterministic and conditionally deterministic morphisms in `Dist.{u}`, and g.a.s. equivalence of
  conditionals of `IsDeterministicGiven` morphisms to deterministic morphisms.
* `Papers.arxiv_2305_02826.instRepresentableMarkovCategoryDist`, `distCondSlice`,
  `distCondDist`, `instStronglyRepresentableMarkovCategoryDist`: representability and strong
  representability of `Dist.{u}`.
* `Papers.arxiv_2305_02826.dist_eq_zero_outside_marginal_support`,
  `dist_no_nonzero_outside_marginal_support_bool`: vanishing of every valid `X ⊗ distObj Y` lift
  outside the support of the `X`-marginal and concrete `Bool` sharpness witness.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Section 1.1 and Appendix A.1
  `\label{dist-is-strongly-representable}`):
  - Conditionals (Definition 1.1), g.a.s. equality, and determinism given `X`:
    `isConditional_dist_iff`, `isGASEq₂_dist_iff`,
    `isDeterministicGiven_dist_iff`,
    `exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven`.
  - Conditional factorization of `f^⋄` (`f^⋄(x, p | a) = f^•(x | a) c(p | x, a)`,
    `act2023.tex`, Eq. `(30)` at line 2417): `prob_condSource_comp`, `isConditional_dist_iff`.
  - Conditional-distribution point-mass formula (`\label{f-diamond-det-given-X-condition}`,
    Eq. `(31)`): `distCondDist`, `prob_distCondDist`, `isDeterministicGiven_distCondDist`.
  - Sampling constraint (`\label{pxa-constraint}`, Eq. `(32)`): `distCondDist_comp_samp`.
  - Normalized conditional slice (`\label{last-step-dist-is-strong-rep}`, Eq. `(33)`):
    `distCondSlice`, `weights_distCondSlice_of_pos`.
  - Piecewise characterization and uniqueness of `f^⋄` (`act2023.tex`, Eq. `(34)`):
    `distCondDist_unique`, `instStronglyRepresentableMarkovCategoryDist`,
    `dist_eq_zero_outside_marginal_support`.

## Formalization notes

* In Eq. `(34)` (`act2023.tex`, lines 2476–2487), the second branch writes `"arbitrary"` when
  `f^•(x | a) = 0`, whereas nonnegativity and `X`-marginal compatibility force
  `f^⋄(x, p | a) = 0` identically outside the marginal support
  (`dist_eq_zero_outside_marginal_support`, `dist_no_nonzero_outside_marginal_support_bool`;
  `Papers/arxiv_2305_02826/README.md` under `## Formalization Notes`).
-/

@[expose] public noncomputable section

universe u

namespace Papers.arxiv_2305_02826

open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory Convexity

/-! ### 1. The standard-simplex distribution monad and Kleisli category `Dist` -/

/-- Monadic bind `(w.map k).join` on finitely supported real probability distributions. -/
def stdSimplexBind {X Y : Type*} (w : StdSimplex ℝ X) (k : X → StdSimplex ℝ Y) : StdSimplex ℝ Y :=
  (w.map k).join

@[simp] theorem weights_stdSimplexBind {X Y : Type*} (w : StdSimplex ℝ X) (k : X → StdSimplex ℝ Y) :
    (stdSimplexBind w k).weights = w.weights.sum (fun x r ↦ r • (k x).weights) := by
  simp [stdSimplexBind, StdSimplex.weights_join, Finsupp.sum_mapDomain_index, add_smul]
/-- Pointwise weight expansion of `stdSimplexBind`. -/
theorem weights_stdSimplexBind_apply {X Y : Type*} (w : StdSimplex ℝ X)
    (k : X → StdSimplex ℝ Y) (y : Y) :
    (stdSimplexBind w k).weights y = w.weights.sum (fun x r ↦ r * (k x).weights y) := by
  rw [weights_stdSimplexBind, Finsupp.sum_apply]; rfl
@[simp] theorem stdSimplexBind_single {X Y : Type*} (x : X) (k : X → StdSimplex ℝ Y) :
    stdSimplexBind (StdSimplex.single x) k = k x := by ext y; simp
@[simp] theorem stdSimplexBind_comp_single {X Y : Type*} (w : StdSimplex ℝ X) (φ : X → Y) :
    stdSimplexBind w (fun x ↦ StdSimplex.single (φ x)) = w.map φ := by
  ext y; simp [weights_stdSimplexBind, Finsupp.mapDomain]
@[simp] theorem stdSimplexBind_map {X Y Z : Type*} (w : StdSimplex ℝ X) (φ : X → Y)
    (k : Y → StdSimplex ℝ Z) :
    stdSimplexBind (w.map φ) k = stdSimplexBind w (fun x ↦ k (φ x)) := by
  rw [stdSimplexBind, ← StdSimplex.map_comp]; rfl

/-- Associativity of `stdSimplexBind`. -/
theorem stdSimplexBind_assoc {X Y Z : Type*} (w : StdSimplex ℝ X) (k₁ : X → StdSimplex ℝ Y)
    (k₂ : Y → StdSimplex ℝ Z) :
    stdSimplexBind (stdSimplexBind w k₁) k₂ =
      stdSimplexBind w (fun x ↦ stdSimplexBind (k₁ x) k₂) := by
  ext z
  rw [weights_stdSimplexBind_apply, weights_stdSimplexBind,
    Finsupp.sum_sum_index (by simp) (by intros; ring), weights_stdSimplexBind_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_smul_index (by simp), weights_stdSimplexBind_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_assoc]

private lemma weights_stdSimplexBind_pairMap {X Y : Type*} (p : StdSimplex ℝ X)
    (k : X → StdSimplex ℝ Y) (x : X) (y : Y) :
    (stdSimplexBind p (fun x' ↦ (k x').map (x', ·))).weights (x, y) =
      p.weights x * (k x).weights y := by
  rw [weights_stdSimplexBind_apply, Finsupp.sum]
  by_cases hx : x ∈ p.weights.support
  · rw [Finset.sum_eq_single x]
    · rw [StdSimplex.weights_map, show (x, y) = (x, ·) y from rfl,
        Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective x)]
    · intro x' _ hx'
      have hnot : (x, y) ∉ Set.range (x', ·) := by rintro ⟨_, h⟩; exact hx' (congr_arg Prod.fst h)
      simp [Finsupp.mapDomain_of_notMem_range (k x').weights (x, y) hnot]
    · exact fun hnot ↦ absurd hx hnot
  · rw [Finsupp.notMem_support_iff] at hx; rw [hx, zero_mul]
    refine Finset.sum_eq_zero fun x' hx' ↦ ?_
    have hne : x' ≠ x := fun hEq ↦ Finsupp.mem_support_iff.mp hx' (hEq ▸ hx)
    have hnot : (x, y) ∉ Set.range (x', ·) := by rintro ⟨_, hEq⟩; exact hne (congr_arg Prod.fst hEq)
    simp [Finsupp.mapDomain_of_notMem_range (k x').weights (x, y) hnot]

/-- The finitely supported real probability distribution monad on `Type u`, sending `X` to
`Convexity.StdSimplex ℝ X` with unit `StdSimplex.single` and multiplication `StdSimplex.join`. -/
@[implicit_reducible]
def stdSimplexMonad : CategoryTheory.Monad (Type u) where
  obj X := StdSimplex ℝ X
  map f := TypeCat.ofHom (StdSimplex.map f)
  map_id _ := by ext p x; simp
  map_comp f g := by
    ext p x; exact congr_arg (fun q ↦ q.weights x) (StdSimplex.map_comp p f g)
  η :=
    { app _ := TypeCat.ofHom StdSimplex.single
      naturality _ _ f := by
        ext x y
        exact congr_arg (StdSimplex.weights · y) (StdSimplex.map_single (R := ℝ) x f).symm }
  μ :=
    { app _ := TypeCat.ofHom StdSimplex.join
      naturality _ _ f := by
        ext σ y; exact congr_arg (fun q ↦ q.weights y) (StdSimplex.map_sConvexComb σ f).symm }
  assoc _ := by
    ext σ x; exact congr_arg (fun q ↦ q.weights x) (Convexity.sConvexComb_sConvexComb σ).symm
  left_unit _ := by ext p x; simp [StdSimplex.weights_join, ← StdSimplex.mk_single]
  right_unit _ := by
    ext p x; exact congr_arg (fun q ↦ q.weights x) (StdSimplex.iConvexComb_single p)

/-- The category `Dist` of types and finitely supported real-valued stochastic kernels, realized as
the Kleisli category of `stdSimplexMonad`. -/
abbrev Dist : Type (u + 1) := CategoryTheory.Kleisli stdSimplexMonad.{u}

namespace Dist

/-- Embed a type `X : Type u` as an object of `Dist.{u}`. -/
abbrev of (X : Type u) : Dist.{u} := Kleisli.mk stdSimplexMonad.{u} X

/-- Construct a morphism `A ⟶ B` in `Dist.{u}` from a kernel `Kleisli.of A → StdSimplex ℝ _`. -/
def homMk {A B : Dist.{u}} (f : Kleisli.of A → StdSimplex ℝ (Kleisli.of B)) : A ⟶ B :=
  ⟨TypeCat.ofHom f⟩

/-- Construct a point-mass morphism `A ⟶ B` in `Dist.{u}` from a function `Kleisli.of A → _`. -/
def detMk {A B : Dist.{u}} (f : Kleisli.of A → Kleisli.of B) : A ⟶ B :=
  homMk (fun a ↦ StdSimplex.single (f a))

/-- The transition probability `f(b | a)` assigned to `b` by `f : A ⟶ B` on input `a`. -/
def prob {A B : Dist.{u}} (f : A ⟶ B) (a : Kleisli.of A) (b : Kleisli.of B) : ℝ :=
  (f.of a).weights b

/-- Definitional formula for `Dist.prob`. -/
theorem prob_def {A B : Dist.{u}} (f : A ⟶ B) (a : Kleisli.of A) (b : Kleisli.of B) :
    prob f a b = (f.of a).weights b := rfl

@[simp] theorem homMk_of {A B : Dist.{u}} (f : Kleisli.of A → StdSimplex ℝ (Kleisli.of B)) :
    (homMk f).of = TypeCat.ofHom f := rfl
@[simp] theorem detMk_of {A B : Dist.{u}} (f : Kleisli.of A → Kleisli.of B) :
    (detMk f).of = TypeCat.ofHom (fun a ↦ StdSimplex.single (f a)) := rfl
@[simp] theorem prob_homMk {A B : Dist.{u}} (f : Kleisli.of A → StdSimplex ℝ (Kleisli.of B))
    (a : Kleisli.of A) (b : Kleisli.of B) : prob (homMk f) a b = (f a).weights b := rfl
@[simp] theorem prob_detMk {A B : Dist.{u}} (f : Kleisli.of A → Kleisli.of B)
    (a : Kleisli.of A) (b : Kleisli.of B) : prob (detMk f) a b = Finsupp.single (f a) 1 b := rfl

/-- Transition probabilities are nonnegative. -/
theorem prob_nonneg {A B : Dist.{u}} (f : A ⟶ B) (a : Kleisli.of A) (b : Kleisli.of B) :
    0 ≤ prob f a b := (f.of a).weights_nonneg b

/-- Extensionality of `Dist` morphisms by kernel evaluation. -/
theorem hom_ext_apply {A B : Dist.{u}} {f g : A ⟶ B} (h : ∀ a : Kleisli.of A, f.of a = g.of a) :
    f = g := by apply Kleisli.hom_ext; ext a; exact h a

/-- Extensionality of `Dist` morphisms by transition probabilities `f(b | a)`. -/
theorem ext_prob {A B : Dist.{u}} {f g : A ⟶ B}
    (h : ∀ (a : Kleisli.of A) (b : Kleisli.of B), prob f a b = prob g a b) : f = g :=
  hom_ext_apply fun a ↦ StdSimplex.ext <| Finsupp.ext fun b ↦ h a b

/-- Identity morphism in `Dist.{u}` acts by `StdSimplex.single`. -/
theorem id_of_apply (A : Dist.{u}) (a : Kleisli.of A) :
    (𝟙 A : A ⟶ A).of a = StdSimplex.single a := rfl
/-- Composition in `Dist.{u}` acts by `stdSimplexBind`. -/
theorem comp_of_apply {A B C : Dist.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : Kleisli.of A) :
    (f ≫ g).of a = stdSimplexBind (f.of a) (fun b ↦ g.of b) := rfl

/-- Chapman–Kolmogorov transition-probability formula for Kleisli composition in `Dist`. -/
theorem prob_comp {A B C : Dist.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : Kleisli.of A) (c : Kleisli.of C) :
    prob (f ≫ g) a c = (f.of a).weights.sum (fun b r ↦ r * prob g b c) :=
  weights_stdSimplexBind_apply (f.of a) (fun b ↦ g.of b) c

@[simp] theorem detMk_id (A : Dist.{u}) : detMk (id : Kleisli.of A → Kleisli.of A) = 𝟙 A :=
  hom_ext_apply fun _ ↦ rfl
@[simp, reassoc] theorem detMk_comp {A B C : Dist.{u}} (φ : Kleisli.of A → Kleisli.of B)
    (g : B ⟶ C) : detMk φ ≫ g = homMk (fun a ↦ g.of (φ a)) :=
  hom_ext_apply fun a ↦ stdSimplexBind_single (φ a) (fun b ↦ g.of b)
@[simp] theorem comp_detMk {A B C : Dist.{u}} (f : A ⟶ B) (ψ : Kleisli.of B → Kleisli.of C) :
    f ≫ detMk ψ = homMk (fun a ↦ (f.of a).map ψ) :=
  hom_ext_apply fun a ↦ stdSimplexBind_comp_single (f.of a) ψ
/-- Composition of two point-mass morphisms in `Dist.{u}` is the point-mass of their composite. -/
theorem detMk_comp_detMk {A B C : Dist.{u}} (φ : Kleisli.of A → Kleisli.of B)
    (ψ : Kleisli.of B → Kleisli.of C) :
    detMk (A := A) (B := B) φ ≫ detMk (A := B) (B := C) ψ = detMk (ψ ∘ φ) := by
  rw [comp_detMk]; exact hom_ext_apply fun a ↦ StdSimplex.map_single (φ a) ψ

/-- Independent product of two finitely supported probability distributions. -/
def prodDist {X Y : Type u} (p : StdSimplex ℝ X) (q : StdSimplex ℝ Y) : StdSimplex ℝ (X × Y) :=
  stdSimplexBind p (fun x ↦ q.map (x, ·))

/-- Definitional formula for `Dist.prodDist`. -/
theorem prodDist_def {X Y : Type u} (p : StdSimplex ℝ X) (q : StdSimplex ℝ Y) :
    prodDist p q = stdSimplexBind p (fun x ↦ q.map (x, ·)) := rfl

@[simp] theorem weights_prodDist {X Y : Type u} (p : StdSimplex ℝ X) (q : StdSimplex ℝ Y)
    (z : X × Y) : (prodDist p q).weights z = p.weights z.1 * q.weights z.2 :=
  weights_stdSimplexBind_pairMap p (fun _ ↦ q) z.1 z.2
@[simp] theorem prodDist_single_single {X Y : Type u} (x : X) (y : Y) :
    prodDist (StdSimplex.single x) (StdSimplex.single y) = StdSimplex.single (x, y) := by
  simp [prodDist]

/-- Unnormalized finitely supported `Y`-fiber `y ↦ w(x, y)` of a joint weight `w : (X × Y) →₀ ℝ`. -/
def fiberSlice {X Y : Type u} (w : (X × Y) →₀ ℝ) (x : X) : Y →₀ ℝ :=
  let _ := Classical.decEq X
  w.sum (fun z r ↦ if z.1 = x then Finsupp.single z.2 r else 0)

end Dist

/-! ### 2. Symmetric monoidal and Markov category structures on `Dist` -/

/-- Monoidal category structure data on `Dist.{u}` with Cartesian product of underlying types and
independent product of distributions. -/
instance instMonoidalCategoryStructDist : MonoidalCategoryStruct Dist.{u} where
  tensorObj X Y := Dist.of (Kleisli.of X × Kleisli.of Y)
  whiskerLeft _ {_ _} g := Dist.homMk (fun p ↦ (g.of p.2).map (p.1, ·))
  whiskerRight {_ _} f _ := Dist.homMk (fun p ↦ (f.of p.1).map (·, p.2))
  tensorHom f g := Dist.homMk (fun p ↦ Dist.prodDist (f.of p.1) (g.of p.2))
  tensorUnit := Dist.of PUnit
  associator _ _ _ :=
    { hom := Dist.detMk (fun p ↦ (p.1.1, (p.1.2, p.2)))
      inv := Dist.detMk (fun p ↦ ((p.1, p.2.1), p.2.2))
      hom_inv_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl
      inv_hom_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl }
  leftUnitor _ :=
    { hom := Dist.detMk Prod.snd
      inv := Dist.detMk (PUnit.unit, ·)
      hom_inv_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl
      inv_hom_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl }
  rightUnitor _ :=
    { hom := Dist.detMk Prod.fst
      inv := Dist.detMk (·, PUnit.unit)
      hom_inv_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl
      inv_hom_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl }

/-- Kernel formula for monoidal product of morphisms in `Dist.{u}`. -/
theorem tensorHom_dist_eq {X₁ Y₁ X₂ Y₂ : Dist.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g =
      Dist.homMk (fun p : Kleisli.of X₁ × Kleisli.of X₂ ↦ Dist.prodDist (f.of p.1) (g.of p.2)) :=
  rfl

@[simp] theorem prob_tensorHom {X₁ Y₁ X₂ Y₂ : Dist.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : Kleisli.of X₁ × Kleisli.of X₂) (q : Kleisli.of Y₁ × Kleisli.of Y₂) :
    Dist.prob (f ⊗ₘ g) p q = Dist.prob f p.1 q.1 * Dist.prob g p.2 q.2 :=
  Dist.weights_prodDist (f.of p.1) (g.of p.2) q
@[simp] theorem detMk_tensorHom_detMk {X₁ Y₁ X₂ Y₂ : Dist.{u}}
    (φ : Kleisli.of X₁ → Kleisli.of Y₁) (ψ : Kleisli.of X₂ → Kleisli.of Y₂) :
    Dist.detMk (A := X₁) (B := Y₁) φ ⊗ₘ Dist.detMk (A := X₂) (B := Y₂) ψ =
      Dist.detMk (Prod.map φ ψ) :=
  Dist.hom_ext_apply fun p ↦ Dist.prodDist_single_single (φ p.1) (ψ p.2)
@[simp] theorem whiskerLeft_detMk (X : Dist.{u}) {Y₁ Y₂ : Dist.{u}}
    (ψ : Kleisli.of Y₁ → Kleisli.of Y₂) :
    X ◁ Dist.detMk (A := Y₁) (B := Y₂) ψ = Dist.detMk (Prod.map id ψ) :=
  Dist.hom_ext_apply fun p ↦ StdSimplex.map_single (ψ p.2) (p.1, ·)
@[simp] theorem whiskerRight_detMk {X₁ X₂ : Dist.{u}}
    (φ : Kleisli.of X₁ → Kleisli.of X₂) (Y : Dist.{u}) :
    Dist.detMk (A := X₁) (B := X₂) φ ▷ Y = Dist.detMk (Prod.map φ id) :=
  Dist.hom_ext_apply fun p ↦ StdSimplex.map_single (φ p.1) (·, p.2)

/-- `Dist.{u}` is a monoidal category. -/
instance instMonoidalCategoryDist : MonoidalCategory Dist.{u} where
  tensorHom_def f g := Dist.hom_ext_apply fun p ↦ by
    change Dist.prodDist (f.of p.1) (g.of p.2) =
      stdSimplexBind ((f.of p.1).map (·, p.2)) (fun q ↦ (g.of q.2).map (q.1, ·))
    rw [stdSimplexBind_map]; rfl
  id_tensorHom_id _ _ := Dist.hom_ext_apply fun p ↦ Dist.prodDist_single_single p.1 p.2
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Dist.ext_prob fun x z ↦ by
    change (stdSimplexBind (Dist.prodDist (f₁.of x.1) (f₂.of x.2))
      (fun q ↦ Dist.prodDist (g₁.of q.1) (g₂.of q.2))).weights z =
      (Dist.prodDist (stdSimplexBind (f₁.of x.1) g₁.of)
        (stdSimplexBind (f₂.of x.2) g₂.of)).weights z
    rw [Dist.prodDist, stdSimplexBind_assoc]
    simp only [stdSimplexBind_map, Dist.weights_prodDist, weights_stdSimplexBind_apply, Finsupp.sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  whiskerLeft_id _ _ := Dist.hom_ext_apply fun p ↦ StdSimplex.map_single p.2 (p.1, ·)
  id_whiskerRight _ _ := Dist.hom_ext_apply fun p ↦ StdSimplex.map_single p.1 (·, p.2)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    dsimp only [associator]; rw [Dist.comp_detMk, Dist.detMk_comp]
    refine Dist.ext_prob fun x y ↦ ?_
    let αFn : (Kleisli.of Y₁ × Kleisli.of Y₂) × Kleisli.of Y₃ →
        Kleisli.of Y₁ × (Kleisli.of Y₂ × Kleisli.of Y₃) := fun p ↦ (p.1.1, (p.1.2, p.2))
    have hinj : Function.Injective αFn := fun p q h ↦ by
      rcases p with ⟨⟨_, _⟩, _⟩; rcases q with ⟨⟨_, _⟩, _⟩
      simp only [αFn, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    rw [Dist.prob_homMk, Dist.prob_homMk, StdSimplex.weights_map,
      show y = αFn ((y.1, y.2.1), y.2.2) from rfl, Finsupp.mapDomain_apply_of_injective hinj]
    change Dist.prob ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) x ((y.1, y.2.1), y.2.2) =
      Dist.prob (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) (x.1.1, (x.1.2, x.2)) y
    rw [prob_tensorHom, prob_tensorHom, prob_tensorHom, prob_tensorHom, mul_assoc]
  leftUnitor_naturality f := by
    dsimp only [leftUnitor, whiskerLeft]; rw [Dist.comp_detMk, Dist.detMk_comp]
    exact Dist.hom_ext_apply fun p ↦
      (StdSimplex.map_map (f.of p.2) (p.1, ·) Prod.snd).trans (StdSimplex.map_id (f.of p.2))
  rightUnitor_naturality f := by
    dsimp only [rightUnitor, whiskerRight]; rw [Dist.comp_detMk, Dist.detMk_comp]
    exact Dist.hom_ext_apply fun p ↦
      (StdSimplex.map_map (f.of p.1) (·, p.2) Prod.fst).trans (StdSimplex.map_id (f.of p.1))
  pentagon _ _ _ _ := by
    dsimp only [associator]
    simp only [whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  triangle _ _ := by
    dsimp only [associator, leftUnitor, rightUnitor]
    simp only [whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl

/-- Symmetric monoidal structure on `Dist.{u}` via `Prod.swap`. -/
instance instSymmetricCategoryDist : SymmetricCategory Dist.{u} where
  braiding _ _ :=
    { hom := Dist.detMk Prod.swap, inv := Dist.detMk Prod.swap
      hom_inv_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl
      inv_hom_id := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl }
  braiding_naturality_right _ {_ _} f := by
    dsimp only [whiskerLeft, whiskerRight]; rw [Dist.comp_detMk, Dist.detMk_comp]
    exact Dist.hom_ext_apply fun p ↦ StdSimplex.map_map (f.of p.2) (p.1, ·) Prod.swap
  braiding_naturality_left {_ _} f _ := by
    dsimp only [whiskerLeft, whiskerRight]; rw [Dist.comp_detMk, Dist.detMk_comp]
    exact Dist.hom_ext_apply fun p ↦ StdSimplex.map_map (f.of p.1) (·, p.2) Prod.swap
  hexagon_forward _ _ _ := by
    dsimp only [associator]
    simp only [whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  hexagon_reverse _ _ _ := by
    dsimp only [associator]
    simp only [whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  symmetry _ _ := by rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl

/-- Diagonal comonoid structure on an object of `Dist.{u}`. -/
@[instance_reducible]
def Dist.comonObj (X : Dist.{u}) : ComonObj X where
  counit := Dist.detMk (fun _ ↦ PUnit.unit)
  comul := Dist.detMk (fun x ↦ (x, x))
  counit_comul := by
    dsimp only [leftUnitor]; simp only [whiskerRight_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  comul_counit := by
    dsimp only [rightUnitor]; simp only [whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  comul_assoc := by
    dsimp only [associator]
    simp only [whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl

/-- Commutativity of the diagonal comonoid on `Dist.{u}`. -/
theorem Dist.isCommComonObj (X : Dist.{u}) : let _ := Dist.comonObj X; IsCommComonObj X :=
  let _ := Dist.comonObj X
  { comul_comm := by
      change Dist.detMk (fun x ↦ (x, x)) ≫ Dist.detMk Prod.swap = Dist.detMk (fun x ↦ (x, x))
      rw [Dist.detMk_comp_detMk]; exact Dist.hom_ext_apply fun _ ↦ rfl }

/-- `Dist.{u}` is a Markov category with diagonal copy and unit discard. -/
instance instMarkovCategoryDist : MarkovCategory Dist.{u} where
  comonObj := Dist.comonObj
  isCommComonObj := Dist.isCommComonObj
  copy_tensor X Y := by
    change Dist.detMk (fun p ↦ (p, p)) =
      (Dist.detMk (fun x ↦ (x, x)) ⊗ₘ Dist.detMk (fun y ↦ (y, y))) ≫ tensorμ X X Y Y
    dsimp only [tensorμ, associator, braiding]
    simp only [detMk_tensorHom_detMk, whiskerRight_detMk, whiskerLeft_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  discard_tensor _ _ := by
    change Dist.detMk (fun _ ↦ PUnit.unit) =
      (Dist.detMk (fun _ ↦ PUnit.unit) ⊗ₘ Dist.detMk (fun _ ↦ PUnit.unit)) ≫ (λ_ (𝟙_ Dist.{u})).hom
    dsimp only [leftUnitor]; simp only [detMk_tensorHom_detMk, Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  copy_unit := Dist.hom_ext_apply fun _ ↦ rfl
  discard_unit := Dist.hom_ext_apply fun _ ↦ rfl
  discard_natural f := by
    change f ≫ Dist.detMk (fun _ ↦ PUnit.unit) = Dist.detMk (fun _ ↦ PUnit.unit)
    rw [Dist.comp_detMk]; exact Dist.hom_ext_apply fun x ↦ StdSimplex.map_const (f.of x) PUnit.unit

@[simp] theorem copy_dist_eq (X : Dist.{u}) : Δ[X] = Dist.detMk (fun x ↦ (x, x)) := rfl
@[simp] theorem discard_dist_eq (X : Dist.{u}) : ε[X] = Dist.detMk (fun _ ↦ PUnit.unit) := rfl
@[simp] theorem braiding_hom_dist_eq (X Y : Dist.{u}) : (β_ X Y).hom = Dist.detMk Prod.swap := rfl
@[simp] theorem leftUnitor_hom_dist_eq (X : Dist.{u}) : (λ_ X).hom = Dist.detMk Prod.snd := rfl
@[simp] theorem leftUnitor_inv_dist_eq (X : Dist.{u}) : (λ_ X).inv = Dist.detMk (PUnit.unit, ·) :=
  rfl
@[simp] theorem rightUnitor_hom_dist_eq (X : Dist.{u}) : (ρ_ X).hom = Dist.detMk Prod.fst := rfl
@[simp] theorem rightUnitor_inv_dist_eq (X : Dist.{u}) : (ρ_ X).inv = Dist.detMk (·, PUnit.unit) :=
  rfl

/-! ### 3. Marginals, determinism, and conditional determinism in `Dist` -/

@[simp] theorem marginalFst_dist_of {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (a : Kleisli.of A) :
    (marginalFst f).of a = (f.of a).map Prod.fst := by
  have hr : (𝟙 X ⊗ₘ ε[Y]) ≫ (ρ_ X).hom = Dist.detMk Prod.fst := by
    rw [← Dist.detMk_id X, discard_dist_eq, rightUnitor_hom_dist_eq, detMk_tensorHom_detMk,
      Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  rw [marginalFst_def, hr, Dist.comp_detMk]; rfl

@[simp] theorem marginalSnd_dist_of {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (a : Kleisli.of A) :
    (marginalSnd f).of a = (f.of a).map Prod.snd := by
  have hl : (ε[X] ⊗ₘ 𝟙 Y) ≫ (λ_ Y).hom = Dist.detMk Prod.snd := by
    rw [← Dist.detMk_id Y, discard_dist_eq, leftUnitor_hom_dist_eq, detMk_tensorHom_detMk,
      Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl
  rw [marginalSnd_def, hl, Dist.comp_detMk]; rfl

private lemma fiberSlice_apply {X Y : Type u} (w : (X × Y) →₀ ℝ) (x : X) (y : Y) :
    Dist.fiberSlice w x y = w (x, y) := by
  classical
  dsimp [Dist.fiberSlice]; rw [Finsupp.sum_apply, Finsupp.sum]
  by_cases hmem : (x, y) ∈ w.support
  · rw [Finset.sum_eq_single (x, y)]
    · simp
    · rintro ⟨x', y'⟩ _ hz
      by_cases hzx : x' = x
      · subst hzx
        have hne : y' ≠ y := fun hy ↦ hz (congr_arg (x', ·) hy)
        simp [hne.symm]
      · simp [hzx]
    · exact fun hnot ↦ absurd hmem hnot
  · rw [Finsupp.notMem_support_iff] at hmem; rw [hmem]
    refine Finset.sum_eq_zero fun ⟨x', y'⟩ hz ↦ ?_
    by_cases hzx : x' = x
    · subst hzx
      have hne : y' ≠ y := fun hy ↦ Finsupp.mem_support_iff.mp hz (hy ▸ hmem)
      simp [hne.symm]
    · simp [hzx]

private lemma fiberSlice_sum {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y)
    (a : Kleisli.of A) (x : Kleisli.of X) :
    (Dist.fiberSlice (f.of a).weights x).sum (fun _ r ↦ r) = Dist.prob (marginalFst f) a x := by
  classical
  rw [Dist.prob, marginalFst_dist_of, StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
  dsimp [Dist.fiberSlice]; rw [Finsupp.sum_sum_index (by simp) (by intros; rfl)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hzx : z.1 = x <;> simp [hzx]

/-- Each joint transition probability `f(x, y | a)` is bounded above by `f^•(x | a)`. -/
theorem prob_le_prob_marginalFst {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (a : Kleisli.of A)
    (x : Kleisli.of X) (y : Kleisli.of Y) :
    Dist.prob f a (x, y) ≤ Dist.prob (marginalFst f) a x := by
  rw [← fiberSlice_sum, Dist.prob, ← fiberSlice_apply]
  set v := Dist.fiberSlice (f.of a).weights x
  have hv : ∀ y', 0 ≤ v y' := fun y' ↦ by
    rw [fiberSlice_apply]; exact Dist.prob_nonneg f a (x, y')
  by_cases h0 : v y = 0
  · rw [h0]; exact Finsupp.sum_nonneg fun z _ ↦ hv z
  · exact Finset.single_le_sum (fun z _ ↦ hv z) (Finsupp.mem_support_iff.mpr h0)

/-- When the first marginal `f^•(x | a)` vanishes, `f(x, y | a) = 0` for every `y`. -/
theorem prob_eq_zero_of_marginalFst_prob_eq_zero {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y)
    {a : Kleisli.of A} {x : Kleisli.of X} (hx : Dist.prob (marginalFst f) a x = 0)
    (y : Kleisli.of Y) : Dist.prob f a (x, y) = 0 :=
  le_antisymm (hx ▸ prob_le_prob_marginalFst f a x y) (Dist.prob_nonneg f a (x, y))

private lemma eq_single_of_map_diag_eq_prodDist {Y : Type u} {p : StdSimplex ℝ Y}
    (hp : p.map (fun y ↦ (y, y)) = Dist.prodDist p p) : ∃ y : Y, p = StdSimplex.single y := by
  obtain ⟨y, hy⟩ := p.support_weights_nonempty
  have hy_ne : p.weights y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hinj : Function.Injective (fun y' : Y ↦ (y', y')) := fun _ _ h ↦ congr_arg Prod.fst h
  have hw := congr_arg (fun q ↦ q.weights (y, y)) hp
  rw [StdSimplex.weights_map, show (y, y) = (fun y' : Y ↦ (y', y')) y from rfl,
    Finsupp.mapDomain_apply_of_injective hinj, Dist.weights_prodDist] at hw
  have hy1 : p.weights y = 1 := by
    rcases mul_eq_zero.mp (show p.weights y * (p.weights y - 1) = 0 by linarith) with h0 | h1
    · exact absurd h0 hy_ne
    · linarith
  refine ⟨y, StdSimplex.support_weights_eq_singleton.mp ?_⟩
  ext y'; simp only [Finset.mem_singleton]
  refine ⟨fun hy' ↦ ?_, fun hEq ↦ hEq ▸ hy⟩
  by_contra hne; classical
  have hpos : 0 < p.weights y' :=
    lt_of_le_of_ne (p.weights_nonneg y') (Finsupp.mem_support_iff.mp hy').symm
  have hle : p.weights y + p.weights y' ≤ 1 := by
    rw [← p.total, Finsupp.sum, ← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.mpr ⟨hy, Finset.singleton_subset_iff.mpr hy'⟩)
      (fun z _ _ ↦ p.weights_nonneg z)
  linarith

/-- Point-mass morphisms `Dist.detMk φ` are deterministic in `Dist.{u}`. -/
instance instDeterministicDetMk {X Y : Dist.{u}} (φ : Kleisli.of X → Kleisli.of Y) :
    Deterministic (Dist.detMk φ) where
  hom_counit := discard_natural (Dist.detMk φ)
  hom_comul := by
    rw [copy_dist_eq Y, copy_dist_eq X, detMk_tensorHom_detMk, Dist.detMk_comp_detMk,
      Dist.detMk_comp_detMk]
    exact Dist.hom_ext_apply fun _ ↦ rfl

/-- A morphism in `Dist.{u}` is deterministic if and only if every input maps to a Dirac point-mass
distribution. -/
theorem deterministic_dist_iff {X Y : Dist.{u}} (f : X ⟶ Y) :
    Deterministic f ↔ ∀ x : Kleisli.of X, ∃ y : Kleisli.of Y, f.of x = StdSimplex.single y := by
  refine ⟨fun _ x ↦ ?_, fun h ↦ ?_⟩
  · have hcopy := congr_arg (fun m : X ⟶ Y ⊗ Y ↦ m.of x) (Deterministic.copy_natural f)
    rw [copy_dist_eq Y, copy_dist_eq X, Dist.comp_detMk, Dist.detMk_comp, tensorHom_dist_eq]
      at hcopy
    exact eq_single_of_map_diag_eq_prodDist hcopy
  · choose φ hφ using h
    rw [show f = Dist.detMk φ from Dist.hom_ext_apply hφ]; infer_instance

/-- Transition-probability formula for `condSource p ≫ (𝟙 X ⊗ₘ k)` in `Dist.{u}`. -/
theorem prob_condSource_comp {A X W : Dist.{u}} (p : A ⟶ X) (k : X ⊗ A ⟶ W)
    (a : Kleisli.of A) (x : Kleisli.of X) (w : Kleisli.of W) :
    Dist.prob (condSource p ≫ (𝟙 X ⊗ₘ k)) a (x, w) =
      Dist.prob p a x * Dist.prob k (x, a) w := by
  have hcs : (condSource p).of a = (p.of a).map (fun x' ↦ (x', (x', a))) := by
    have hmid : Δ[A] ≫ ((p ≫ Δ[X]) ⊗ₘ 𝟙 A) =
        Dist.homMk (fun a' ↦ (p.of a').map (fun x' ↦ ((x', x'), a'))) := by
      rw [copy_dist_eq A, copy_dist_eq X, Dist.comp_detMk, tensorHom_dist_eq, Dist.detMk_comp]
      refine Dist.hom_ext_apply fun a' ↦ ?_
      change Dist.prodDist ((p.of a').map (fun x' ↦ (x', x'))) (StdSimplex.single a') = _
      simp [Dist.prodDist, StdSimplex.map_map]
    rw [condSource_def, ← Category.assoc, hmid]
    dsimp only [associator]; rw [Dist.comp_detMk]
    exact StdSimplex.map_map (p.of a) _ _
  have hcomp : (condSource p ≫ (𝟙 X ⊗ₘ k)).of a =
      stdSimplexBind (p.of a) (fun x' ↦ (k.of (x', a)).map (x', ·)) := by
    rw [id_tensorHom, Dist.comp_of_apply, hcs, stdSimplexBind_map]; rfl
  change ((condSource p ≫ (𝟙 X ⊗ₘ k)).of a).weights (x, w) = _
  rw [hcomp]; exact weights_stdSimplexBind_pairMap (p.of a) (fun x' ↦ k.of (x', a)) x w

/-- Characterization of `IsGASEq₂ p f g` in `Dist.{u}` on the positive-probability locus. -/
theorem isGASEq₂_dist_iff {A X Y : Dist.{u}} (p : A ⟶ X) (f g : X ⊗ A ⟶ Y) :
    IsGASEq₂ p f g ↔
      ∀ (a : Kleisli.of A) (x : Kleisli.of X), 0 < Dist.prob p a x → f.of (x, a) = g.of (x, a) := by
  rw [isGASEq₂_def]
  refine ⟨fun h a x hpos ↦ StdSimplex.ext <| Finsupp.ext fun y ↦ ?_,
    fun h ↦ Dist.ext_prob fun a z ↦ ?_⟩
  · have hprob := congr_arg (fun m ↦ Dist.prob m a (x, y)) h
    rw [prob_condSource_comp, prob_condSource_comp] at hprob; exact mul_left_cancel₀ hpos.ne' hprob
  · change Dist.prob (condSource p ≫ (𝟙 X ⊗ₘ f)) a (z.1, z.2) =
      Dist.prob (condSource p ≫ (𝟙 X ⊗ₘ g)) a (z.1, z.2)
    rw [prob_condSource_comp, prob_condSource_comp]
    by_cases hpos : 0 < Dist.prob p a z.1
    · simp only [Dist.prob, h a z.1 hpos]
    · rw [le_antisymm (not_lt.mp hpos) (Dist.prob_nonneg p a z.1), zero_mul, zero_mul]

/-- Characterization of `IsConditional f c` in `Dist.{u}` by the product rule. -/
theorem isConditional_dist_iff {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (c : X ⊗ A ⟶ Y) :
    IsConditional f c ↔ ∀ (a : Kleisli.of A) (x : Kleisli.of X) (y : Kleisli.of Y),
      Dist.prob (marginalFst f) a x * Dist.prob c (x, a) y = Dist.prob f a (x, y) := by
  rw [isConditional_def]
  exact ⟨fun h a x y ↦ by conv_rhs => rw [← h, prob_condSource_comp],
    fun h ↦ Dist.ext_prob fun a z ↦ (prob_condSource_comp (marginalFst f) c a z.1 z.2).trans
      (h a z.1 z.2)⟩

/-- Characterization of `IsDeterministicGiven f` in `Dist.{u}` on positive marginal fibers. -/
theorem isDeterministicGiven_dist_iff {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) :
    IsDeterministicGiven f ↔
      ∀ (a : Kleisli.of A) (x : Kleisli.of X), 0 < Dist.prob (marginalFst f) a x →
        ∃ y : Kleisli.of Y, ∀ y' : Kleisli.of Y,
          Dist.prob f a (x, y') = Finsupp.single y (Dist.prob (marginalFst f) a x) y' := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, hc, hd⟩ a x hpos
    rw [isConditionalDeterministic_iff_isGASEq₂, isGASEq₂_dist_iff] at hd
    have hcd := hd a x hpos
    rw [Comon.tensorObj_comul, ← copy_tensor, copy_dist_eq Y, copy_dist_eq (X ⊗ A),
      Dist.comp_detMk, tensorHom_dist_eq, Dist.detMk_comp] at hcd
    exact let ⟨y, hy⟩ := eq_single_of_map_diag_eq_prodDist hcd
      ⟨y, fun y' ↦ by
        rw [← (isConditional_dist_iff f c).mp hc a x y']
        simp only [Dist.prob, hy, StdSimplex.weights_single, Finsupp.single_apply]
        by_cases hEq : y = y' <;> simp [hEq]⟩
  · let φ : Kleisli.of X × Kleisli.of A → Kleisli.of Y := fun p ↦
      if hpos : 0 < Dist.prob (marginalFst f) p.2 p.1 then (h p.2 p.1 hpos).choose
      else (f.of p.2).support_weights_nonempty.choose.2
    have hc : IsConditional f (Dist.detMk φ) := by
      rw [isConditional_dist_iff]; intro a x y'
      by_cases hpos : 0 < Dist.prob (marginalFst f) a x
      · rw [Dist.prob_detMk, show φ (x, a) = (h a x hpos).choose by simp [φ, hpos],
          (h a x hpos).choose_spec y', Finsupp.single_apply, Finsupp.single_apply]
        by_cases hEq : (h a x hpos).choose = y' <;> simp [hEq]
      · have h0 : Dist.prob (marginalFst f) a x = 0 :=
          le_antisymm (not_lt.mp hpos) (Dist.prob_nonneg (marginalFst f) a x)
        rw [h0, zero_mul, prob_eq_zero_of_marginalFst_prob_eq_zero f h0 y']
    exact hc.isDeterministicGiven_of_deterministic

/-- Every conditional of a morphism deterministic given `X` in `Dist.{u}` is
`(marginalFst f)`-generalised-almost-surely equal to a deterministic morphism. -/
theorem exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven
    {A X Y : Dist.{u}} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (hf : IsDeterministicGiven f) (hc : IsConditional f c) :
    ∃ d : X ⊗ A ⟶ Y, Deterministic d ∧ IsGASEq₂ (marginalFst f) c d := by
  classical
  have hd := (isDeterministicGiven_iff_of_isConditional hc).mp hf
  rw [isConditionalDeterministic_iff_isGASEq₂, isGASEq₂_dist_iff] at hd
  have hsingle : ∀ (a : Kleisli.of A) (x : Kleisli.of X),
      0 < Dist.prob (marginalFst f) a x →
        ∃ y : Kleisli.of Y, c.of (x, a) = StdSimplex.single y := by
    intro a x hpos
    have hcd := hd a x hpos
    rw [Comon.tensorObj_comul, ← copy_tensor, copy_dist_eq Y, copy_dist_eq (X ⊗ A),
      Dist.comp_detMk, tensorHom_dist_eq, Dist.detMk_comp] at hcd
    exact eq_single_of_map_diag_eq_prodDist hcd
  let φ : Kleisli.of X × Kleisli.of A → Kleisli.of Y := fun p ↦
    if hpos : 0 < Dist.prob (marginalFst f) p.2 p.1 then (hsingle p.2 p.1 hpos).choose
    else (c.of p).support_weights_nonempty.choose
  refine ⟨Dist.detMk φ, inferInstance,
    (isGASEq₂_dist_iff (marginalFst f) c (Dist.detMk φ)).mpr ?_⟩
  intro a x hpos
  change c.of (x, a) = StdSimplex.single (φ (x, a))
  simp only [φ, hpos, ↓reduceDIte]
  exact (hsingle a x hpos).choose_spec

/-! ### 4. Representable and strongly representable Markov category structures on `Dist` -/

/-- `Dist.{u}` is a representable Markov category (`distObj X = Dist.of (StdSimplex ℝ X.of)`). -/
instance instRepresentableMarkovCategoryDist : RepresentableMarkovCategory Dist.{u} where
  distObj X := Dist.of (StdSimplex ℝ (Kleisli.of X))
  samp _ := Dist.homMk id
  detLift f := Dist.detMk f.of
  det_detLift f := instDeterministicDetMk f.of
  detLift_samp f := by rw [Dist.detMk_comp]; exact Dist.hom_ext_apply fun _ ↦ rfl
  detLift_unique {A X _} g _ hg := Dist.hom_ext_apply fun a ↦ by
    obtain ⟨p, hp⟩ := (deterministic_dist_iff g).mp inferInstance a
    have hsamp := congr_arg (fun m : A ⟶ X ↦ m.of a) hg
    simp only [Dist.comp_of_apply, hp, stdSimplexBind_single] at hsamp
    change p = _ at hsamp; rw [hp, hsamp]; rfl

/-- The distribution object `distObj X` in `Dist.{u}` is `Dist.of (StdSimplex ℝ X.of)`. -/
theorem distObj_dist (X : Dist.{u}) : distObj X = Dist.of (StdSimplex ℝ (Kleisli.of X)) := rfl
@[simp] theorem samp_dist_of (X : Dist.{u}) (p : StdSimplex ℝ (Kleisli.of X)) : (samp X).of p = p :=
  rfl
@[simp] theorem samp_dist_prob (X : Dist.{u}) (p : StdSimplex ℝ (Kleisli.of X)) (x : Kleisli.of X) :
    Dist.prob (samp X) p x = p.weights x := rfl
@[simp] theorem detLift_dist_of {A X : Dist.{u}} (f : A ⟶ X) (a : Kleisli.of A) :
    (detLift f).of a = StdSimplex.single (f.of a) := rfl
@[simp] theorem dirac_dist_of (X : Dist.{u}) (x : Kleisli.of X) :
    (dirac X).of x = StdSimplex.single (StdSimplex.single x) := by
  rw [dirac_def]; rfl
@[simp] theorem distMap_dist_of {X Y : Dist.{u}} (f : X ⟶ Y) (p : StdSimplex ℝ (Kleisli.of X)) :
    (distMap f).of p = StdSimplex.single (stdSimplexBind p f.of) := by
  rw [distMap_def]; rfl

/-- Normalized conditional slice distribution `p_{a,x}(y) = f(x, y | a) / f^•(x | a)` on `Y` when
`f^•(x | a) > 0`, and `(marginalSnd f).of a` otherwise. -/
def distCondSlice {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (a : Kleisli.of A) (x : Kleisli.of X) :
    StdSimplex ℝ (Kleisli.of Y) :=
  if hm : 0 < Dist.prob (marginalFst f) a x then
    { weights := (Dist.prob (marginalFst f) a x)⁻¹ • Dist.fiberSlice (f.of a).weights x
      nonneg y := by
        rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, fiberSlice_apply]
        exact mul_nonneg (inv_nonneg.mpr hm.le) (Dist.prob_nonneg f a (x, y))
      total := by
        have hs := fiberSlice_sum f a x; rw [Finsupp.sum] at hs
        rw [Finsupp.sum_smul_index (by simp), Finsupp.sum, ← Finset.mul_sum, hs,
          inv_mul_cancel₀ hm.ne'] }
  else (marginalSnd f).of a

/-- Pointwise weight formula for `distCondSlice f a x` when `0 < Dist.prob (marginalFst f) a x`. -/
theorem weights_distCondSlice_of_pos {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y)
    {a : Kleisli.of A} {x : Kleisli.of X} (hm : 0 < Dist.prob (marginalFst f) a x)
    (y : Kleisli.of Y) :
    (distCondSlice f a x).weights y = Dist.prob f a (x, y) / Dist.prob (marginalFst f) a x := by
  simp only [distCondSlice, hm, ↓reduceDIte, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    fiberSlice_apply, div_eq_inv_mul]; rfl

/-- The universal conditional-distribution morphism `f^⋄ : A ⟶ X ⊗ distObj Y` in `Dist.{u}`. -/
def distCondDist {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) : A ⟶ X ⊗ distObj Y :=
  Dist.homMk (fun a ↦ ((marginalFst f).of a).map (fun x ↦ (x, distCondSlice f a x)))

/-- Definitional formula for `distCondDist`. -/
theorem distCondDist_def {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) :
    distCondDist f =
      Dist.homMk (fun a ↦ ((marginalFst f).of a).map (fun x ↦ (x, distCondSlice f a x))) := rfl

/-- Explicit transition probabilities of `distCondDist f`. -/
theorem prob_distCondDist {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) (a : Kleisli.of A)
    (x : Kleisli.of X) (p : StdSimplex ℝ (Kleisli.of Y)) :
    Dist.prob (distCondDist f) a (x, p) =
      Finsupp.single (distCondSlice f a x) (Dist.prob (marginalFst f) a x) p := by
  classical
  change (Finsupp.mapDomain (fun x' ↦ (x', distCondSlice f a x'))
    ((marginalFst f).of a).weights) (x, p) = _
  have hinj : Function.Injective (fun x' : Kleisli.of X ↦ (x', distCondSlice f a x')) :=
    fun _ _ h ↦ congr_arg Prod.fst h
  rw [Finsupp.single_apply]
  by_cases hp : distCondSlice f a x = p
  · subst hp; simp only [↓reduceIte]
    rw [show (x, distCondSlice f a x) = (fun x' ↦ (x', distCondSlice f a x')) x from rfl,
      Finsupp.mapDomain_apply_of_injective hinj]; rfl
  · simp only [hp, ↓reduceIte]; refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨x', hx'⟩; cases congr_arg Prod.fst hx'; exact hp (congr_arg Prod.snd hx')

/-- `distCondDist f` is deterministic given `X`. -/
theorem isDeterministicGiven_distCondDist {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) :
    IsDeterministicGiven (distCondDist f) := by
  rw [isDeterministicGiven_dist_iff]; intro a x _
  have hm : marginalFst (distCondDist f) = marginalFst f := Dist.hom_ext_apply fun a' ↦ by
    rw [marginalFst_dist_of, distCondDist]
    change (((marginalFst f).of a').map (fun x' ↦ (x', distCondSlice f a' x'))).map Prod.fst = _
    rw [StdSimplex.map_map]; exact StdSimplex.map_id _
  exact ⟨distCondSlice f a x, fun p ↦ by rw [hm, prob_distCondDist]⟩

/-- Sampling the second factor of `distCondDist f` recovers `f`. -/
theorem distCondDist_comp_samp {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) :
    distCondDist f ≫ (𝟙 X ⊗ₘ samp Y) = f := by
  refine Dist.ext_prob fun a z ↦ ?_
  have hcomp : (distCondDist f ≫ (𝟙 X ⊗ₘ samp Y)).of a =
      stdSimplexBind ((marginalFst f).of a) (fun x' ↦ (distCondSlice f a x').map (x', ·)) := by
    rw [id_tensorHom, Dist.comp_of_apply]
    exact stdSimplexBind_map ((marginalFst f).of a) (fun x' ↦ (x', distCondSlice f a x'))
      (fun xp ↦ xp.2.map (xp.1, ·))
  change ((distCondDist f ≫ (𝟙 X ⊗ₘ samp Y)).of a).weights (z.1, z.2) = Dist.prob f a (z.1, z.2)
  rw [hcomp, weights_stdSimplexBind_pairMap]
  change Dist.prob (marginalFst f) a z.1 * (distCondSlice f a z.1).weights z.2 =
    Dist.prob f a (z.1, z.2)
  by_cases hm : 0 < Dist.prob (marginalFst f) a z.1
  · rw [weights_distCondSlice_of_pos f hm z.2, mul_div_cancel₀ _ hm.ne']
  · have h0 : Dist.prob (marginalFst f) a z.1 = 0 :=
      le_antisymm (not_lt.mp hm) (Dist.prob_nonneg (marginalFst f) a z.1)
    rw [h0, zero_mul, prob_eq_zero_of_marginalFst_prob_eq_zero f h0 z.2]

/-- Any `g : A ⟶ X ⊗ Z` in `Dist.{u}` with `marginalFst g = marginalFst f` vanishes whenever
`Dist.prob (marginalFst f) a x = 0`. -/
theorem dist_eq_zero_outside_marginal_support {A X Y Z : Dist.{u}} (f : A ⟶ X ⊗ Y)
    (g : A ⟶ X ⊗ Z) (hmarg : marginalFst g = marginalFst f) {a : Kleisli.of A}
    {x : Kleisli.of X} (hx : Dist.prob (marginalFst f) a x = 0) (z : Kleisli.of Z) :
    Dist.prob g a (x, z) = 0 :=
  prob_eq_zero_of_marginalFst_prob_eq_zero g (hmarg.symm ▸ hx) z

/-- Special case of `dist_eq_zero_outside_marginal_support` when `g ≫ (𝟙 X ⊗ₘ samp Y) = f`. -/
theorem dist_eq_zero_outside_marginal_support_of_comp_samp {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y)
    (g : A ⟶ X ⊗ distObj Y) (hg : g ≫ (𝟙 X ⊗ₘ samp Y) = f) {a : Kleisli.of A}
    {x : Kleisli.of X} (hx : Dist.prob (marginalFst f) a x = 0)
    (p : StdSimplex ℝ (Kleisli.of Y)) : Dist.prob g a (x, p) = 0 := by
  have h := congr_arg marginalFst hg; rw [marginalFst_comp_tensorHom, Category.comp_id] at h
  exact dist_eq_zero_outside_marginal_support f g h hx p

/-- Uniqueness of `distCondDist f` among morphisms `g : A ⟶ X ⊗ distObj Y` deterministic given `X`
with `g ≫ (𝟙 X ⊗ₘ samp Y) = f`. -/
theorem distCondDist_unique {A X Y : Dist.{u}} {f : A ⟶ X ⊗ Y} (g : A ⟶ X ⊗ distObj Y)
    (hg_det : IsDeterministicGiven g) (hg_samp : g ≫ (𝟙 X ⊗ₘ samp Y) = f) :
    g = distCondDist f := by
  classical
  have hmarg : marginalFst g = marginalFst f := by
    have h := congr_arg marginalFst hg_samp; rwa [marginalFst_comp_tensorHom, Category.comp_id] at h
  refine Dist.ext_prob fun a zp ↦ ?_
  let x := zp.1; let p := zp.2
  change Dist.prob g a (x, p) = Dist.prob (distCondDist f) a (x, p)
  by_cases hm : 0 < Dist.prob (marginalFst f) a x
  · obtain ⟨q, hq⟩ := (isDeterministicGiven_dist_iff g).mp hg_det a x (hmarg.symm ▸ hm)
    rw [hmarg] at hq
    have hqq : Dist.prob g a (x, q) = Dist.prob (marginalFst f) a x := by simpa using hq q
    have hq_eq : q = distCondSlice f a x := by
      refine StdSimplex.ext <| Finsupp.ext fun y ↦ ?_
      have hsamp := congr_arg (fun m ↦ Dist.prob m a (x, y)) hg_samp
      have hcomp : (g ≫ (𝟙 X ⊗ₘ samp Y)).of a =
          stdSimplexBind (g.of a) (fun xp ↦ xp.2.map (xp.1, ·)) := by
        rw [id_tensorHom, Dist.comp_of_apply]; rfl
      change ((g ≫ (𝟙 X ⊗ₘ samp Y)).of a).weights (x, y) = Dist.prob f a (x, y) at hsamp
      rw [hcomp, weights_stdSimplexBind_apply, Finsupp.sum] at hsamp
      let xq : Kleisli.of (X ⊗ distObj Y) := (x, q)
      have hxq : xq ∈ (g.of a).weights.support :=
        Finsupp.mem_support_iff.mpr (show Dist.prob g a xq ≠ 0 from hqq ▸ hm.ne')
      rw [Finset.sum_eq_single xq] at hsamp
      · rw [StdSimplex.weights_map, show (x, y) = (x, ·) y from rfl,
          Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective x)] at hsamp
        change Dist.prob g a (x, q) * q.weights y = Dist.prob f a (x, y) at hsamp
        rw [hqq] at hsamp
        rw [weights_distCondSlice_of_pos f hm y, eq_div_iff hm.ne', mul_comm, hsamp]
      · intro xp _ hne
        by_cases hxp1 : xp.1 = x
        · have hxp2 : q ≠ xp.2 := fun h2 ↦ hne (Prod.ext hxp1 h2.symm)
          change Dist.prob g a (xp.1, xp.2) * _ = 0; rw [hxp1]; simp [hq xp.2, hxp2]
        · have hnot : (x, y) ∉ Set.range (xp.1, ·) := by
            rintro ⟨_, hEq⟩; exact hxp1 (Prod.mk.inj hEq).1
          simp [Finsupp.mapDomain_of_notMem_range _ (x, y) hnot]
      · exact fun hnot ↦ absurd hxq hnot
    subst hq_eq; exact (hq p).trans (prob_distCondDist f a x p).symm
  · have h0 := le_antisymm (not_lt.mp hm) (Dist.prob_nonneg (marginalFst f) a x)
    rw [dist_eq_zero_outside_marginal_support f g hmarg h0 p, prob_distCondDist, h0,
      Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- `Dist.{u}` is a strongly representable Markov category. -/
instance instStronglyRepresentableMarkovCategoryDist :
    StronglyRepresentableMarkovCategory Dist.{u} where
  condDist := distCondDist
  isDeterministicGiven_condDist := isDeterministicGiven_distCondDist
  condDist_comp_samp := distCondDist_comp_samp
  condDist_unique := distCondDist_unique

@[simp] theorem condDist_dist_eq {A X Y : Dist.{u}} (f : A ⟶ X ⊗ Y) :
    condDist f = distCondDist f := rfl

/-- Concrete `Bool` witness showing that no morphism `g : 𝟙_ Dist.{0} ⟶ B ⊗ distObj B` with
`g ≫ (𝟙 B ⊗ₘ samp B) = f` assigns nonzero probability outside the `B`-marginal support of `f`. -/
theorem dist_no_nonzero_outside_marginal_support_bool :
    let B := Dist.of Bool; let f : 𝟙_ Dist.{0} ⟶ B ⊗ B := Dist.detMk (fun _ ↦ (true, true))
    Dist.prob (marginalFst f) PUnit.unit false = 0 ∧
      ¬ ∃ (g : 𝟙_ Dist.{0} ⟶ B ⊗ distObj B) (p : StdSimplex ℝ Bool),
          g ≫ (𝟙 B ⊗ₘ samp B) = f ∧ Dist.prob g PUnit.unit (false, p) ≠ 0 := by
  dsimp only
  let B := Dist.of Bool; let f : 𝟙_ Dist.{0} ⟶ B ⊗ B := Dist.detMk (fun _ ↦ (true, true))
  have hf0 : Dist.prob (marginalFst f) PUnit.unit false = 0 := by
    rw [Dist.prob, marginalFst_dist_of]
    change ((StdSimplex.single (true, true)).map Prod.fst).weights false = 0
    rw [StdSimplex.map_single]; simp
  exact ⟨hf0, fun ⟨g, p, hg, hne⟩ ↦
    hne (dist_eq_zero_outside_marginal_support_of_comp_samp f g hg hf0 p)⟩

end Papers.arxiv_2305_02826
