module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.Parameterized
public import Papers.arxiv_2305_03820.ConvexBifunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Categories of Convex Bifunctions

This module formalizes the category-theoretic background and the strict symmetric monoidal category
$\mathbf{Conv}$ of Rockafellar convex bifunctions over finite-dimensional Euclidean spaces from
Sections 3, 4.1, and 4.2 of Hanks et al. (`arXiv:2305.03820v1`).

Objects of $\mathbf{Conv}$ (`ConvObj`) represent Euclidean spaces $\mathbb{R}^n$, and morphisms
from $\mathbb{R}^m$ to $\mathbb{R}^n$ are jointly convex extended-real bifunctions
$F : \mathbb{R}^m \times \mathbb{R}^n \to \overline{\mathbb{R}}$ composed by inf-multiplication.
Using Moreau upper addition (`EReal.upperAdd`), sequential composition (`≫`) and direct-sum
parallel composition (`⊗ₘ` via `convDirectSum`) make $\mathbf{Conv}$ a strict symmetric monoidal
category without requiring attainability or lower-boundedness side conditions. All results in this
module are proved under standard Lean axioms.

## Main declarations

- `euclideanDirectSumEquiv`, `euclideanCastEquiv`, `euclideanSpace_fin_zero_eq_zero`: linear
  equivalences identifying $\mathbb{R}^m \times \mathbb{R}^p \simeq \mathbb{R}^{m + p}$, casting
  $\mathbb{R}^m$ along dimension equalities, and triviality of $\mathbb{R}^0$.
- `relCat_id_mem_iff`, `relCat_comp_mem_iff`, `relCat_graphFunctor_mem_iff`: relational category
  identities and graph-functor characterizations on `CategoryTheory.RelCat`.
- `EuclideanBifunction`, `euclideanBifunctionOfConvexOn`, `euclideanProgramFeasibleSet`,
  `euclideanProgramBifunction`, `iInf_euclideanProgramBifunction`,
  `bifunction_representation_unique`: Euclidean convex bifunctions, parameterized convex program
  encoding, marginal value recovery, and uniqueness of finite-objective plus hard-constraint
  indicator representations.
- `euclideanLinearIndicator`, `convex_relCat_comp`, `ofConvexRel_relCat_comp`: linear-map
  indicator bifunctions and compatibility of inf-multiplication with relational composition on
  convex relations.
- `ConvObj`, `instCategoryConvObj`, `convDirectSum`, `convDirectSumFunctor`,
  `instMonoidalCategoryConvObj`, `instIsStrictMonoidalConvObj`, `instSymmetricCategoryConvObj`:
  the strict symmetric monoidal category $\mathbf{Conv}$.
- `stringDiagramComposite`, `stringDiagramComposite_apply`: explicit infimal-sum formula for the
  canonical three-box string-diagram composite $h \circ (\mathrm{id}_W \oplus g) \circ f$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.03820v1`,
`\label{sec:background}` and `\label{sec:ConvCat}`):

- `\label{def:cat}`, `\label{def:functor}` (`main.tex:459-551`):
  `relCat_id_mem_iff`, `relCat_comp_mem_iff`, `relCat_graphFunctor_mem_iff`.
- `\label{def:bifunction}` (`main.tex:734-776`): `EuclideanBifunction`,
  `exists_euclideanBifunction_iff_convex_epigraph`, `euclideanBifunctionOfConvexOn`,
  `euclideanProgramFeasibleSet`, `euclideanProgramBifunction`, `iInf_euclideanProgramBifunction`.
- `\label{remark:representation}` (`main.tex:777-781`):
  `bifunction_representation_domain`, `bifunction_representation_convex`,
  `bifunction_representation_objective`, `bifunction_representation_unique`.
- `\label{eq:inf_mult}` and linear/relational embeddings (`main.tex:783-802`):
  `euclideanLinearIndicator`, `euclideanLinearIndicator_id`, `euclideanLinearIndicator_comp`,
  `convex_relCat_comp`, `ofConvexRel_relCat_comp`.
- Theorem `convCategory` (`main.tex:811-839`): `ConvObj`, `instCategoryConvObj`,
  `conv_id_apply`, `conv_comp_apply`, `conv_eqToHom_eq_ofLinear`.
- `\label{def:product}`, `\label{thm:convSMC}` (`main.tex:847-922`):
  `convDirectSum`, `convDirectSum_id`, `convDirectSum_comp`, `convDirectSumFunctor`,
  `instMonoidalCategoryConvObj`, `instIsStrictMonoidalConvObj`, `convSwapEquiv`,
  `convBraidingIso`, `instBraidedCategoryConvObj`, `instSymmetricCategoryConvObj`,
  `conv_tensorObj_assoc`, `conv_tensorObj_tensorUnit`, `conv_tensorUnit_tensorObj`,
  `conv_tensorHom_assoc`, `conv_id_tensorUnit_tensorHom`, `conv_tensorHom_id_tensorUnit`.
- String diagram composite (`main.tex:925-930`): `stringDiagramComposite`,
  `stringDiagramComposite_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

open CategoryTheory MonoidalCategory Optimization

/-! ### Euclidean direct sum and dimension-cast equivalences -/

/-- Direct-sum linear equivalence `(ℝ^m × ℝ^p) ≃ₗ[ℝ] ℝ^(m + p)` concatenating Euclidean coordinate
blocks along `finSumFinEquiv`. -/
noncomputable def euclideanDirectSumEquiv (m p : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin p)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (m + p)) where
  toFun uv := WithLp.toLp 2 (Sum.elim uv.1.ofLp uv.2.ofLp ∘ finSumFinEquiv.symm)
  map_add' u v := by
    ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  map_smul' c u := by
    ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
  invFun w :=
    (WithLp.toLp 2 (fun i : Fin m ↦ w.ofLp (Fin.castAdd p i)),
      WithLp.toLp 2 (fun j : Fin p ↦ w.ofLp (Fin.natAdd m j)))
  left_inv := fun ⟨u, v⟩ ↦ by
    ext i
    · simp [finSumFinEquiv_symm_apply_castAdd]
    · simp [finSumFinEquiv_symm_apply_natAdd]
  right_inv w := by
    ext k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp [finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd]
    · simp [finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd]

/-- Evaluating `euclideanDirectSumEquiv m p (u, v)` at a left block index `Fin.castAdd p i`
recovers `u.ofLp i`. -/
@[simp]
theorem euclideanDirectSumEquiv_apply_castAdd (m p : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    (euclideanDirectSumEquiv m p (u, v)).ofLp (Fin.castAdd p i) = u.ofLp i := by
  simp [euclideanDirectSumEquiv, finSumFinEquiv_symm_apply_castAdd]

/-- Evaluating `euclideanDirectSumEquiv m p (u, v)` at a right block index `Fin.natAdd m j`
recovers `v.ofLp j`. -/
@[simp]
theorem euclideanDirectSumEquiv_apply_natAdd (m p : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (euclideanDirectSumEquiv m p (u, v)).ofLp (Fin.natAdd m j) = v.ofLp j := by
  simp [euclideanDirectSumEquiv, finSumFinEquiv_symm_apply_natAdd]

/-- Coordinate formula for the first projection of `(euclideanDirectSumEquiv m p).symm w`. -/
@[simp]
theorem euclideanDirectSumEquiv_symm_fst_ofLp (m p : ℕ)
    (w : EuclideanSpace ℝ (Fin (m + p))) (i : Fin m) :
    ((euclideanDirectSumEquiv m p).symm w).1.ofLp i = w.ofLp (Fin.castAdd p i) :=
  (rfl)

/-- Coordinate formula for the second projection of `(euclideanDirectSumEquiv m p).symm w`. -/
@[simp]
theorem euclideanDirectSumEquiv_symm_snd_ofLp (m p : ℕ)
    (w : EuclideanSpace ℝ (Fin (m + p))) (j : Fin p) :
    ((euclideanDirectSumEquiv m p).symm w).2.ofLp j = w.ofLp (Fin.natAdd m j) :=
  (rfl)

/-- Every vector in the zero-dimensional Euclidean space `ℝ^0` equals `0`. -/
theorem euclideanSpace_fin_zero_eq_zero (u : EuclideanSpace ℝ (Fin 0)) : u = 0 := by
  ext i
  exact Fin.elim0 i

/-- Linear equivalence `ℝ^m ≃ₗ[ℝ] ℝ^n` induced by an equality of dimensions `h : m = n`. -/
noncomputable def euclideanCastEquiv {m n : ℕ} (h : m = n) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 (fun i : Fin n ↦ u.ofLp (Fin.cast h.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := WithLp.toLp 2 (fun i : Fin m ↦ v.ofLp (Fin.cast h i))
  left_inv u := by ext i; simp
  right_inv v := by ext i; simp

/-- Coordinate evaluation of `euclideanCastEquiv h`. -/
@[simp]
theorem euclideanCastEquiv_apply_ofLp {m n : ℕ} (h : m = n)
    (u : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (euclideanCastEquiv h u).ofLp i = u.ofLp (Fin.cast h.symm i) :=
  (rfl)

/-- Along `rfl : m = m`, `euclideanCastEquiv` is the identity linear equivalence. -/
@[simp]
theorem euclideanCastEquiv_rfl (m : ℕ) :
    euclideanCastEquiv (rfl : m = m) = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)) := by
  ext u i
  rfl

/-- Inverting `euclideanCastEquiv h` gives `euclideanCastEquiv h.symm`. -/
@[simp]
theorem euclideanCastEquiv_symm {m n : ℕ} (h : m = n) :
    (euclideanCastEquiv h).symm = euclideanCastEquiv h.symm := by
  ext v i
  rfl

/-- Composing two dimension-cast equivalences composes the dimension equalities. -/
@[simp]
theorem euclideanCastEquiv_trans {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) :
    (euclideanCastEquiv h₁).trans (euclideanCastEquiv h₂) =
      euclideanCastEquiv (h₁.trans h₂) := by
  ext u i
  rfl

private lemma euclideanCastEquiv_assoc_apply (a b c : ℕ)
    (u : EuclideanSpace ℝ (Fin a)) (v : EuclideanSpace ℝ (Fin b))
    (w : EuclideanSpace ℝ (Fin c)) :
    euclideanCastEquiv (Nat.add_assoc a b c)
      (euclideanDirectSumEquiv (a + b) c (euclideanDirectSumEquiv a b (u, v), w)) =
      euclideanDirectSumEquiv a (b + c) (u, euclideanDirectSumEquiv b c (v, w)) := by
  ext k
  obtain ⟨i | jk, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left]
    have hcast :
        Fin.cast (Nat.add_assoc a b c).symm (Fin.castAdd (b + c) i) =
          Fin.castAdd c (Fin.castAdd b i) := by
      ext; rfl
    simp [hcast]
  · rw [finSumFinEquiv_apply_right]
    obtain ⟨j | k', rfl⟩ := finSumFinEquiv.surjective jk
    · rw [finSumFinEquiv_apply_left]
      have hcast :
          Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c j)) =
            Fin.castAdd c (Fin.natAdd a j) := by
        ext; rfl
      simp [hcast]
    · rw [finSumFinEquiv_apply_right]
      have hcast :
          Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b k')) =
            Fin.natAdd (a + b) k' := by
        ext; exact (Nat.add_assoc a b k').symm
      simp [hcast]

private lemma euclideanCastEquiv_zero_add_apply (a : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin 0)) (v : EuclideanSpace ℝ (Fin a)) :
    euclideanCastEquiv (Nat.zero_add a) (euclideanDirectSumEquiv 0 a (u₀, v)) = v := by
  ext k
  have hcast : Fin.cast (Nat.zero_add a).symm k = Fin.natAdd 0 k := by
    ext; exact (Nat.zero_add k.val).symm
  rw [euclideanCastEquiv_apply_ofLp, hcast, euclideanDirectSumEquiv_apply_natAdd]

private lemma euclideanCastEquiv_add_zero_apply (a : ℕ)
    (u : EuclideanSpace ℝ (Fin a)) (u₀ : EuclideanSpace ℝ (Fin 0)) :
    euclideanCastEquiv (Nat.add_zero a) (euclideanDirectSumEquiv a 0 (u, u₀)) = u := by
  ext k
  have hcast : Fin.cast (Nat.add_zero a).symm k = Fin.castAdd 0 k := by
    ext; rfl
  rw [euclideanCastEquiv_apply_ofLp, hcast, euclideanDirectSumEquiv_apply_castAdd]

/-! ### Relational category background (`RelCat` and `RelCat.graphFunctor`) -/

universe u

/-- A pair `(x, x')` belongs to the identity relation in `RelCat` if and only if `x = x'`. -/
theorem relCat_id_mem_iff {X : RelCat.{u}} (x x' : X) :
    (x, x') ∈ (𝟙 X : X ⟶ X).rel ↔ x = x' :=
  Iff.rfl

/-- A pair `(x, z)` belongs to the relational composite `R ≫ S` in `RelCat` if and only if there
exists an intermediate element `y` with `(x, y) ∈ R.rel` and `(y, z) ∈ S.rel`. -/
theorem relCat_comp_mem_iff {X Y Z : RelCat.{u}} (R : X ⟶ Y) (S : Y ⟶ Z) (x : X) (z : Z) :
    (x, z) ∈ (R ≫ S).rel ↔ ∃ y : Y, (x, y) ∈ R.rel ∧ (y, z) ∈ S.rel :=
  Iff.rfl

/-- The graph functor `RelCat.graphFunctor : Type u ⥤ RelCat.{u}` maps a function `f : X → Y` to
its graph relation `{(x, y) | f x = y}`. -/
theorem relCat_graphFunctor_mem_iff {X Y : Type u} (f : X → Y) (x : X) (y : Y) :
    (x, y) ∈ (RelCat.graphFunctor.map (TypeCat.ofHom f)).rel ↔ f x = y :=
  Iff.rfl

/-! ### Euclidean convex bifunctions and parameterized convex programs -/

/-- A convex bifunction `ℝ^m ⇸ ℝ^n` between finite-dimensional Euclidean spaces. -/
abbrev EuclideanBifunction (m n : ℕ) : Type :=
  ConvexBifunction (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))

/-- An extended-real function `F : ℝ^m × ℝ^n → EReal` arises from a `EuclideanBifunction m n` if
and only if its real epigraph `{((u, x), t) | F (u, x) ≤ t}` is convex. -/
theorem exists_euclideanBifunction_iff_convex_epigraph {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EReal) :
    (∃ B : EuclideanBifunction m n, ⇑B = F) ↔
      Convex ℝ {p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × ℝ |
        F p.1 ≤ (p.2 : EReal)} := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.convex_epigraph
  · intro hF
    exact ⟨⟨F, hF⟩, rfl⟩

/-- Any real-valued function `f : ℝ^m × ℝ^n → ℝ` that is jointly convex on `Set.univ` induces a
`EuclideanBifunction m n` via coercion to `EReal`. -/
def euclideanBifunctionOfConvexOn {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) : EuclideanBifunction m n where
  toFun p := (f p : EReal)
  convex_epigraph := by
    rintro ⟨p₁, t₁⟩ hp₁ ⟨p₂, t₂⟩ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    calc
      f (a • p₁ + b • p₂) ≤ a * f p₁ + b * f p₂ := by
        simpa [smul_eq_mul] using hf.2 (Set.mem_univ p₁) (Set.mem_univ p₂) ha hb hab
      _ ≤ a * t₁ + b * t₂ := add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
        (mul_le_mul_of_nonneg_left hp₂ hb)

/-- Definitional unfolding of `euclideanBifunctionOfConvexOn`. -/
theorem euclideanBifunctionOfConvexOn_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) :
    ⇑(euclideanBifunctionOfConvexOn f hf) = fun p ↦ (f p : EReal) :=
  (rfl)

/-- Pointwise evaluation of `euclideanBifunctionOfConvexOn`. -/
@[simp]
theorem euclideanBifunctionOfConvexOn_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ConvexOn ℝ Set.univ f)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    euclideanBifunctionOfConvexOn f hf p = (f p : EReal) :=
  (rfl)

/-- Perturbed feasible set `S u ⊆ ℝ^n` of a general parameterized convex program `(P)` with `r`
inequality constraints `fIneq i x ≤ u_i` and `s` affine equality constraints `fEq j x = u_{r+j}`
for perturbation vector `u ∈ ℝ^(r + s)`. -/
def euclideanProgramFeasibleSet {n r s : ℕ}
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin (r + s))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin r, fIneq i x ≤ (u.ofLp (Fin.castAdd s i) : EReal)) ∧
    (∀ j : Fin s, fEq j x = u.ofLp (Fin.natAdd r j))}

/-- Definitional unfolding of `euclideanProgramFeasibleSet`. -/
theorem euclideanProgramFeasibleSet_def {n r s : ℕ}
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin (r + s))) :
    euclideanProgramFeasibleSet fIneq fEq u =
      {x | (∀ i : Fin r, fIneq i x ≤ (u.ofLp (Fin.castAdd s i) : EReal)) ∧
        (∀ j : Fin s, fEq j x = u.ofLp (Fin.natAdd r j))} :=
  (rfl)

/-- Membership characterization for `euclideanProgramFeasibleSet`. -/
@[simp]
theorem mem_euclideanProgramFeasibleSet_iff {n r s : ℕ}
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin (r + s))) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ euclideanProgramFeasibleSet fIneq fEq u ↔
      (∀ i : Fin r, fIneq i x ≤ (u.ofLp (Fin.castAdd s i) : EReal)) ∧
        (∀ j : Fin s, fEq j x = u.ofLp (Fin.natAdd r j)) :=
  Iff.rfl

private noncomputable def euclideanPiEquiv (k : ℕ) :
    (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm

/-- Convex bifunction `F : ℝ^(r + s) ⇸ ℝ^n` associated with a general parameterized convex program
with convex objective `f₀`, convex inequality constraints `fIneq`, and affine equality constraints
`fEq`, defined by `F(u, x) = f₀(x) + δ(x | S u)`. -/
noncomputable def euclideanProgramBifunction {n r s : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EReal)
    (hf₀ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)) :
    EuclideanBifunction (r + s) n :=
  (ConvexBifunction.ofConvexProgram f₀ hf₀ fIneq hfIneq fEq).congr
    (((euclideanPiEquiv r).prodCongr (euclideanPiEquiv s)).trans (euclideanDirectSumEquiv r s))
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))

/-- Pointwise formula for `euclideanProgramBifunction`: objective `f₀ x` upper-added to the convex
indicator of `euclideanProgramFeasibleSet fIneq fEq u`. -/
@[simp]
theorem euclideanProgramBifunction_apply {n r s : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EReal)
    (hf₀ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin (r + s))) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProgramBifunction f₀ hf₀ fIneq hfIneq fEq (u, x) =
      EReal.upperAdd (f₀ x)
        (VariationalAnalysis.charIndicator (euclideanProgramFeasibleSet fIneq fEq u) x) := by
  simp only [euclideanProgramBifunction, ConvexBifunction.congr_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  have hset : ConvexBifunction.programFeasibleSet fIneq fEq
      ((((euclideanPiEquiv r).prodCongr (euclideanPiEquiv s)).trans
        (euclideanDirectSumEquiv r s)).symm u).1
      ((((euclideanPiEquiv r).prodCongr (euclideanPiEquiv s)).trans
        (euclideanDirectSumEquiv r s)).symm u).2 =
      euclideanProgramFeasibleSet fIneq fEq u := by
    ext y
    simp [euclideanPiEquiv]
  rw [ConvexBifunction.ofConvexProgram_apply, hset]

/-- Definitional unfolding of `euclideanProgramBifunction` as a function on `ℝ^(r + s) × ℝ^n`. -/
theorem euclideanProgramBifunction_def {n r s : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EReal)
    (hf₀ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)) :
    ⇑(euclideanProgramBifunction f₀ hf₀ fIneq hfIneq fEq) = fun p ↦
      EReal.upperAdd (f₀ p.2)
        (VariationalAnalysis.charIndicator (euclideanProgramFeasibleSet fIneq fEq p.1) p.2) := by
  ext ⟨u, x⟩
  exact euclideanProgramBifunction_apply f₀ hf₀ fIneq hfIneq fEq u x

/-- Marginal infimum recovery for `euclideanProgramBifunction`: minimizing `F(u, x)` over all
`x ∈ ℝ^n` recovers the constrained infimum of `f₀(x)` over `x ∈ S u`. -/
theorem iInf_euclideanProgramBifunction {n r s : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EReal)
    (hf₀ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : Fin r → EuclideanSpace ℝ (Fin n) → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : Fin s → (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (u : EuclideanSpace ℝ (Fin (r + s))) :
    (⨅ x : EuclideanSpace ℝ (Fin n),
        euclideanProgramBifunction f₀ hf₀ fIneq hfIneq fEq (u, x)) =
      ⨅ x ∈ euclideanProgramFeasibleSet fIneq fEq u, f₀ x := by
  refine iInf_congr fun x ↦ ?_
  rw [euclideanProgramBifunction_apply]
  by_cases hx : x ∈ euclideanProgramFeasibleSet fIneq fEq u <;> simp [hx]

/-! ### Uniqueness of convex program representations by bifunctions -/

/-- When a convex bifunction `F : ℝ^m ⇸ ℝ^n` is represented as the upper sum of a real-valued
objective `f₀` and the convex indicator of a hard-constraint set `C`, the set `C` equals the
domain `{p | F p ≠ ⊤}` where `F` is not `+∞`. -/
theorem bifunction_representation_domain {m n : ℕ} (F : EuclideanBifunction m n)
    (f₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ p, F p = EReal.upperAdd (f₀ p : EReal) (VariationalAnalysis.charIndicator C p)) :
    C = {p | F p ≠ ⊤} := by
  ext p
  change p ∈ C ↔ F p ≠ ⊤
  rw [hF p]
  by_cases hp : p ∈ C <;> simp [hp]

/-- For any convex bifunction `F` represented as a finite objective `f₀` plus hard-constraint
indicator `δ_C`, the feasible region `C` is necessarily convex. -/
theorem bifunction_representation_convex {m n : ℕ} (F : EuclideanBifunction m n)
    (f₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ p, F p = EReal.upperAdd (f₀ p : EReal) (VariationalAnalysis.charIndicator C p)) :
    Convex ℝ C := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have h₁ : ((p₁, f₀ p₁) : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × ℝ) ∈
      {q | F.toFun q.1 ≤ (q.2 : EReal)} := by
    simp [hF p₁, hp₁]
  have h₂ : ((p₂, f₀ p₂) : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × ℝ) ∈
      {q | F.toFun q.1 ≤ (q.2 : EReal)} := by
    simp [hF p₂, hp₂]
  have hcomb := F.convex_epigraph h₁ h₂ ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    ConvexBifunction.toFun_eq_coe] at hcomb
  rw [bifunction_representation_domain F f₀ C hF]
  intro htop
  change F (a • p₁ + b • p₂) = ⊤ at htop
  rw [htop] at hcomb
  exact EReal.coe_ne_top _ (top_le_iff.mp hcomb)

/-- When `F(p) = f₀(p) + δ_C(p)` for a real-valued objective `f₀`, the objective values on the
feasible set `C` are uniquely recovered as `(F p).toReal`. -/
theorem bifunction_representation_objective {m n : ℕ} (F : EuclideanBifunction m n)
    (f₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (C : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ p, F p = EReal.upperAdd (f₀ p : EReal) (VariationalAnalysis.charIndicator C p)) :
    ∀ p ∈ C, f₀ p = (F p).toReal := by
  intro p hp
  simp [hF p, hp]

/-- Uniqueness of convex program representation by its associated bifunction: if `(f₀, C)` and
`(f₀', C')` are two representations of `F : EuclideanBifunction m n` as a real-valued objective
plus hard-constraint indicator, then `C = {p | F p ≠ ⊤}` is convex, `C = C'`, and `f₀` agrees
with `f₀'` on `C`. Conversely, matching feasible sets and objectives on `C` yield identical
bifunctions. -/
theorem bifunction_representation_unique {m n : ℕ} (F : EuclideanBifunction m n)
    (f₀ f₀' : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (C C' : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)))
    (hF : ∀ p, F p = EReal.upperAdd (f₀ p : EReal) (VariationalAnalysis.charIndicator C p)) :
    (∀ p, F p = EReal.upperAdd (f₀' p : EReal) (VariationalAnalysis.charIndicator C' p)) ↔
      C = C' ∧ Set.EqOn f₀ f₀' C := by
  constructor
  · intro hF'
    have hCC' : C = C' :=
      (bifunction_representation_domain F f₀ C hF).trans
        (bifunction_representation_domain F f₀' C' hF').symm
    refine ⟨hCC', fun p hp ↦ ?_⟩
    have hp' : p ∈ C' := hCC' ▸ hp
    rw [bifunction_representation_objective F f₀ C hF p hp,
      bifunction_representation_objective F f₀' C' hF' p hp']
  · rintro ⟨rfl, heq⟩ p
    rw [hF p]
    by_cases hp : p ∈ C
    · simp [hp, heq hp]
    · simp [hp]

/-! ### Linear transformation indicators and convex relational composition -/

/-- Convex indicator bifunction `δ_A : ℝ^m ⇸ ℝ^n` of a linear transformation
`A : ℝ^m →ₗ[ℝ] ℝ^n`, taking value `0` on the graph `y = A x` and `⊤` off it. -/
noncomputable def euclideanLinearIndicator {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : EuclideanBifunction m n :=
  ConvexBifunction.ofLinear A

/-- Definitional unfolding of `euclideanLinearIndicator`. -/
theorem euclideanLinearIndicator_def {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    euclideanLinearIndicator A = ConvexBifunction.ofLinear A := by
  rfl

/-- Pointwise evaluation of `euclideanLinearIndicator`: `0` when `y = A x` and `⊤` otherwise. -/
theorem euclideanLinearIndicator_apply {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    euclideanLinearIndicator A (x, y) =
      by classical exact if y = A x then (0 : EReal) else ⊤ := by
  rw [euclideanLinearIndicator_def, ConvexBifunction.ofLinear_apply]
  split_ifs <;> rfl

/-- The linear indicator of the identity linear map on `ℝ^n` is the identity convex bifunction. -/
@[simp]
theorem euclideanLinearIndicator_id (n : ℕ) :
    euclideanLinearIndicator (LinearMap.id :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ConvexBifunction.id (EuclideanSpace ℝ (Fin n)) :=
  ConvexBifunction.ofLinear_id

/-- Bifunction composition generalizes composition of linear maps:
`δ_{A₂} ∘ δ_{A₁} = δ_{A₂ ∘ A₁}`. -/
@[simp]
theorem euclideanLinearIndicator_comp {m n p : ℕ}
    (A₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    (A₁ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (euclideanLinearIndicator A₂).comp (euclideanLinearIndicator A₁) =
      euclideanLinearIndicator (A₂.comp A₁) :=
  ConvexBifunction.ofLinear_comp A₂ A₁

/-- If two morphisms `R` and `S` between Euclidean spaces in `RelCat` have convex underlying
relations, their relational composite `R ≫ S` in `RelCat` also has a convex underlying relation. -/
theorem convex_relCat_comp {m n p : ℕ}
    {R : RelCat.Hom (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))}
    {S : RelCat.Hom (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))}
    (hR : Convex ℝ R.rel) (hS : Convex ℝ S.rel) :
    Convex ℝ (CategoryStruct.comp (obj := RelCat) R S).rel :=
  ConvexBifunction.convex_relComp hR hS

/-- Bifunction composition of convex-relation indicator bifunctions agrees with relational
composition in `RelCat`: `(ofConvexRel hS).comp (ofConvexRel hR) = ofConvexRel (R ≫ S)`. -/
theorem ofConvexRel_relCat_comp {m n p : ℕ}
    {R : RelCat.Hom (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))}
    {S : RelCat.Hom (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))}
    (hR : Convex ℝ R.rel) (hS : Convex ℝ S.rel) :
    (ConvexBifunction.ofConvexRel hS).comp (ConvexBifunction.ofConvexRel hR) =
      ConvexBifunction.ofConvexRel (convex_relCat_comp hR hS) :=
  ConvexBifunction.ofConvexRel_comp hR hS

/-! ### The category `Conv` of convex bifunctions -/

/-- Objects of the category `Conv`, representing finite-dimensional Euclidean spaces `ℝ^n` indexed
by their dimension `dim : ℕ`. -/
@[ext]
structure ConvObj : Type where
  /-- Construct the object of `Conv` representing `ℝ^dim`. -/
  mk ::
  /-- Dimension `n` of the Euclidean space `ℝ^n`. -/
  dim : ℕ
deriving DecidableEq

/-- The underlying Euclidean space `ℝ^(X.dim)` represented by `X : ConvObj`. -/
abbrev ConvObj.space (X : ConvObj) : Type :=
  EuclideanSpace ℝ (Fin X.dim)

/-- Category structure on `ConvObj`: morphisms `X ⟶ Y` are Rockafellar convex bifunctions
`X.space ⇸ Y.space`, identities are diagonal indicator bifunctions, and diagram-order composition
`f ≫ g` is inf-multiplication `g.comp f`. -/
noncomputable instance instCategoryConvObj : Category ConvObj where
  Hom X Y := ConvexBifunction X.space Y.space
  id X := ConvexBifunction.id X.space
  comp f g := ConvexBifunction.comp g f
  id_comp f := ConvexBifunction.comp_id f
  comp_id f := ConvexBifunction.id_comp f
  assoc f g h := (ConvexBifunction.comp_assoc h g f).symm

/-- Function-like coercion for morphisms `X ⟶ Y` in `ConvObj` as extended-real functions on
`X.space × Y.space`. -/
instance instFunLikeConvHom (X Y : ConvObj) :
    FunLike (X ⟶ Y) (X.space × Y.space) EReal :=
  inferInstanceAs (FunLike (ConvexBifunction X.space Y.space) (X.space × Y.space) EReal)

/-- Pointwise extensionality for morphisms `X ⟶ Y` in `ConvObj`. -/
@[ext]
theorem convHom_ext {X Y : ConvObj} {F G : X ⟶ Y}
    (h : ∀ p : X.space × Y.space, F p = G p) : F = G :=
  ConvexBifunction.ext' h

/-- Unapplied identity morphism in `ConvObj` as `ConvexBifunction.id`. -/
theorem conv_id_def (X : ConvObj) :
    (𝟙 X : X ⟶ X) = ConvexBifunction.id X.space :=
  rfl

/-- Pointwise evaluation of the identity morphism in `ConvObj`. -/
@[simp]
theorem conv_id_apply (X : ConvObj) (p : X.space × X.space) :
    (𝟙 X : X ⟶ X) p = ConvexBifunction.id X.space p :=
  rfl

/-- Unapplied composition `f ≫ g` in `ConvObj` equals `g.comp f`. -/
theorem conv_comp_def {X Y Z : ConvObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = ConvexBifunction.comp g f :=
  rfl

/-- Pointwise inf-multiplication formula for composition `f ≫ g` in `ConvObj`. -/
@[simp]
theorem conv_comp_apply {X Y Z : ConvObj} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : X.space) (z : Z.space) :
    (f ≫ g) (u, z) = ⨅ y : Y.space, EReal.upperAdd (f (u, y)) (g (y, z)) :=
  ConvexBifunction.comp_apply g f u z

/-- Any equality-induced morphism `eqToHom h` in `ConvObj` equals the linear indicator bifunction
of `euclideanCastEquiv` along `congrArg ConvObj.dim h`. -/
theorem conv_eqToHom_eq_ofLinear {X Y : ConvObj} (h : X = Y) :
    (eqToHom h : X ⟶ Y) =
      ConvexBifunction.ofLinear (euclideanCastEquiv (congrArg ConvObj.dim h)).toLinearMap := by
  subst h
  simp [conv_id_def]

private lemma comp_ofLinear_equiv_apply {U X Y : ConvObj}
    (F : U ⟶ X) (e : X.space ≃ₗ[ℝ] Y.space) (u : U.space) (y : Y.space) :
    (F ≫ ConvexBifunction.ofLinear e.toLinearMap) (u, y) = F (u, e.symm y) := by
  rw [conv_comp_def, ConvexBifunction.ofLinear_equiv_comp]
  exact ConvexBifunction.congr_apply (LinearEquiv.refl ℝ U.space) e F u y

private lemma ofLinear_equiv_comp_apply {X Y Z : ConvObj}
    (e : X.space ≃ₗ[ℝ] Y.space) (G : Y ⟶ Z) (x : X.space) (z : Z.space) :
    (ConvexBifunction.ofLinear e.toLinearMap ≫ G) (x, z) = G (e x, z) := by
  rw [conv_comp_def, ConvexBifunction.comp_ofLinear_equiv]
  exact ConvexBifunction.congr_apply e.symm (LinearEquiv.refl ℝ Z.space) G x z

/-! ### Direct-sum bifunction functor and strict symmetric monoidal structure on `Conv` -/

/-- Direct sum `F ⊕ G` of two morphisms `F : X₁ ⟶ Y₁` and `G : X₂ ⟶ Y₂` in `ConvObj`, sending
`((u, y), (x, z))` (under `euclideanDirectSumEquiv`) to `EReal.upperAdd (F (u, x)) (G (y, z))`. -/
noncomputable def convDirectSum {X₁ Y₁ X₂ Y₂ : ConvObj} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂) :
    ConvObj.mk (X₁.dim + X₂.dim) ⟶ ConvObj.mk (Y₁.dim + Y₂.dim) :=
  (F.prodSum G).congr (euclideanDirectSumEquiv X₁.dim X₂.dim)
    (euclideanDirectSumEquiv Y₁.dim Y₂.dim)

/-- Definitional unfolding of `convDirectSum`. -/
theorem convDirectSum_def {X₁ Y₁ X₂ Y₂ : ConvObj} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂) :
    convDirectSum F G =
      (F.prodSum G).congr (euclideanDirectSumEquiv X₁.dim X₂.dim)
        (euclideanDirectSumEquiv Y₁.dim Y₂.dim) :=
  (rfl)

/-- Pointwise evaluation of `convDirectSum F G` on concatenated Euclidean blocks `(u, y)` and
`(x, z)`. -/
@[simp]
theorem convDirectSum_apply {X₁ Y₁ X₂ Y₂ : ConvObj} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂)
    (u : X₁.space) (y : X₂.space) (x : Y₁.space) (z : Y₂.space) :
    convDirectSum F G
      (euclideanDirectSumEquiv X₁.dim X₂.dim (u, y),
        euclideanDirectSumEquiv Y₁.dim Y₂.dim (x, z)) =
      EReal.upperAdd (F (u, x)) (G (y, z)) := by
  rw [convDirectSum_def]
  exact (ConvexBifunction.congr_apply (euclideanDirectSumEquiv X₁.dim X₂.dim)
    (euclideanDirectSumEquiv Y₁.dim Y₂.dim) (F.prodSum G) _ _).trans
    (by simp [ConvexBifunction.prodSum_apply])

/-- Direct sum preserves identity morphisms: `id_{X₁} ⊕ id_{X₂} = id_{X₁ ⊕ X₂}`. -/
@[simp]
theorem convDirectSum_id (X₁ X₂ : ConvObj) :
    convDirectSum (𝟙 X₁) (𝟙 X₂) = 𝟙 (ConvObj.mk (X₁.dim + X₂.dim)) := by
  rw [convDirectSum_def, conv_id_def, conv_id_def, ConvexBifunction.prodSum_id,
    ConvexBifunction.congr_id]
  rfl

/-- Interchange law for `convDirectSum`: direct sum of sequential composites equals sequential
composite of direct sums. -/
@[simp]
theorem convDirectSum_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : ConvObj}
    (F₁ : X₁ ⟶ Y₁) (F₂ : Y₁ ⟶ Z₁) (G₁ : X₂ ⟶ Y₂) (G₂ : Y₂ ⟶ Z₂) :
    convDirectSum (F₁ ≫ F₂) (G₁ ≫ G₂) = convDirectSum F₁ G₁ ≫ convDirectSum F₂ G₂ := by
  rw [convDirectSum_def, convDirectSum_def, convDirectSum_def, conv_comp_def, conv_comp_def,
    conv_comp_def, ConvexBifunction.congr_comp, ConvexBifunction.prodSum_comp]

private lemma convDirectSum_eqToHom {X₁ Y₁ X₂ Y₂ : ConvObj} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    convDirectSum (eqToHom h₁) (eqToHom h₂) =
      eqToHom (ConvObj.ext (congrArg₂ (· + ·) (congrArg ConvObj.dim h₁)
        (congrArg ConvObj.dim h₂))) := by
  subst h₁; subst h₂
  simp

/-- The direct-sum bifunctor `⊕ : ConvObj × ConvObj ⥤ ConvObj` mapping `(ℝ^m, ℝ^p)` to
`ℝ^(m + p)` and `(F, G)` to `convDirectSum F G`. -/
@[expose] noncomputable def convDirectSumFunctor : ConvObj × ConvObj ⥤ ConvObj where
  obj P := ⟨P.1.dim + P.2.dim⟩
  map FG := convDirectSum FG.1 FG.2
  map_id P := convDirectSum_id P.1 P.2
  map_comp FG₁ FG₂ := convDirectSum_comp FG₁.1 FG₂.1 FG₁.2 FG₂.2

/-- Action of `convDirectSumFunctor` on object pairs `(X, Y)`. -/
@[simp]
theorem convDirectSumFunctor_obj (X Y : ConvObj) :
    convDirectSumFunctor.obj (X, Y) = ⟨X.dim + Y.dim⟩ :=
  rfl

/-- Action of `convDirectSumFunctor` on morphism pairs `(F, G)`. -/
@[simp]
theorem convDirectSumFunctor_map {X₁ Y₁ X₂ Y₂ : ConvObj} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂) :
    convDirectSumFunctor.map ((F, G) : (X₁, X₂) ⟶ (Y₁, Y₂)) = convDirectSum F G :=
  rfl

/-- Monoidal data on `ConvObj`: direct sum `⟨X.dim + Y.dim⟩` on objects, `⟨0⟩` (`ℝ^0`) as unit,
`convDirectSum` on morphisms, and `eqToIso` coherence isomorphisms. -/
noncomputable instance instMonoidalCategoryStructConvObj :
    MonoidalCategoryStruct ConvObj where
  tensorObj X Y := ⟨X.dim + Y.dim⟩
  whiskerLeft X {_ _} G := convDirectSum (𝟙 X) G
  whiskerRight {_ _} F Y := convDirectSum F (𝟙 Y)
  tensorHom F G := convDirectSum F G
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim))
  leftUnitor X := eqToIso (ConvObj.ext (Nat.zero_add X.dim))
  rightUnitor X := eqToIso (ConvObj.ext (Nat.add_zero X.dim))

/-- Monoidal category structure on `ConvObj` with direct sum `⟨X.dim + Y.dim⟩` as tensor product,
`⟨0⟩` (`ℝ^0`) as monoidal unit, and `convDirectSum` as parallel morphism product. -/
noncomputable instance instMonoidalCategoryConvObj : MonoidalCategory ConvObj where
  toMonoidalCategoryStruct := instMonoidalCategoryStructConvObj
  tensorHom_def F G := by
    change convDirectSum F G = convDirectSum F (𝟙 _) ≫ convDirectSum (𝟙 _) G
    rw [← convDirectSum_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id X₁ X₂ := convDirectSum_id X₁ X₂
  tensorHom_comp_tensorHom F₁ F₂ G₁ G₂ := (convDirectSum_comp F₁ G₁ F₂ G₂).symm
  whiskerLeft_id X Y := convDirectSum_id X Y
  id_whiskerRight X Y := convDirectSum_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    change convDirectSum (convDirectSum f₁ f₂) f₃ ≫
        (eqToIso (ConvObj.ext (Nat.add_assoc Y₁.dim Y₂.dim Y₃.dim))).hom =
      (eqToIso (ConvObj.ext (Nat.add_assoc X₁.dim X₂.dim X₃.dim))).hom ≫
        convDirectSum f₁ (convDirectSum f₂ f₃)
    simp only [eqToIso.hom, conv_eqToHom_eq_ofLinear]
    ext ⟨p, q⟩
    obtain ⟨⟨uv, w⟩, rfl⟩ := (euclideanDirectSumEquiv (X₁.dim + X₂.dim) X₃.dim).surjective p
    obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanDirectSumEquiv X₁.dim X₂.dim).surjective uv
    obtain ⟨⟨x, yz⟩, rfl⟩ := (euclideanDirectSumEquiv Y₁.dim (Y₂.dim + Y₃.dim)).surjective q
    obtain ⟨⟨y, z⟩, rfl⟩ := (euclideanDirectSumEquiv Y₂.dim Y₃.dim).surjective yz
    rw [comp_ofLinear_equiv_apply, ofLinear_equiv_comp_apply]
    have hX : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc X₁.dim X₂.dim X₃.dim)))
        (euclideanDirectSumEquiv (X₁.dim + X₂.dim) X₃.dim
          (euclideanDirectSumEquiv X₁.dim X₂.dim (u, v), w)) =
        euclideanDirectSumEquiv X₁.dim (X₂.dim + X₃.dim)
          (u, euclideanDirectSumEquiv X₂.dim X₃.dim (v, w)) :=
      euclideanCastEquiv_assoc_apply X₁.dim X₂.dim X₃.dim u v w
    have hY : (euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc Y₁.dim Y₂.dim Y₃.dim)))).symm
        (euclideanDirectSumEquiv Y₁.dim (Y₂.dim + Y₃.dim)
          (x, euclideanDirectSumEquiv Y₂.dim Y₃.dim (y, z))) =
        euclideanDirectSumEquiv (Y₁.dim + Y₂.dim) Y₃.dim
          (euclideanDirectSumEquiv Y₁.dim Y₂.dim (x, y), z) :=
      (LinearEquiv.symm_apply_eq _).mpr
        (euclideanCastEquiv_assoc_apply Y₁.dim Y₂.dim Y₃.dim x y z).symm
    rw [hX, hY, convDirectSum_apply, convDirectSum_apply, convDirectSum_apply, convDirectSum_apply,
      EReal.upperAdd_assoc]
  leftUnitor_naturality {X Y} f := by
    change convDirectSum (𝟙 ⟨0⟩) f ≫ (eqToIso (ConvObj.ext (Nat.zero_add Y.dim))).hom =
      (eqToIso (ConvObj.ext (Nat.zero_add X.dim))).hom ≫ f
    simp only [eqToIso.hom, conv_eqToHom_eq_ofLinear]
    ext ⟨p, y⟩
    obtain ⟨⟨u₀, x⟩, rfl⟩ := (euclideanDirectSumEquiv 0 X.dim).surjective p
    rw [comp_ofLinear_equiv_apply, ofLinear_equiv_comp_apply]
    have hX : euclideanCastEquiv (congrArg ConvObj.dim (ConvObj.ext (Nat.zero_add X.dim)))
        (euclideanDirectSumEquiv 0 X.dim (u₀, x)) = x :=
      euclideanCastEquiv_zero_add_apply X.dim u₀ x
    have hY : (euclideanCastEquiv (congrArg ConvObj.dim (ConvObj.ext (Nat.zero_add Y.dim)))).symm
        y = euclideanDirectSumEquiv 0 Y.dim (0, y) :=
      (LinearEquiv.symm_apply_eq _).mpr (euclideanCastEquiv_zero_add_apply Y.dim 0 y).symm
    rw [hX, hY, convDirectSum_apply, euclideanSpace_fin_zero_eq_zero u₀, conv_id_apply,
      ConvexBifunction.id_apply_self, EReal.zero_upperAdd]
  rightUnitor_naturality {X Y} f := by
    change convDirectSum f (𝟙 ⟨0⟩) ≫ (eqToIso (ConvObj.ext (Nat.add_zero Y.dim))).hom =
      (eqToIso (ConvObj.ext (Nat.add_zero X.dim))).hom ≫ f
    simp only [eqToIso.hom, conv_eqToHom_eq_ofLinear]
    ext ⟨p, y⟩
    obtain ⟨⟨x, u₀⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim 0).surjective p
    rw [comp_ofLinear_equiv_apply, ofLinear_equiv_comp_apply]
    have hX : euclideanCastEquiv (congrArg ConvObj.dim (ConvObj.ext (Nat.add_zero X.dim)))
        (euclideanDirectSumEquiv X.dim 0 (x, u₀)) = x :=
      euclideanCastEquiv_add_zero_apply X.dim x u₀
    have hY : (euclideanCastEquiv (congrArg ConvObj.dim (ConvObj.ext (Nat.add_zero Y.dim)))).symm
        y = euclideanDirectSumEquiv Y.dim 0 (y, 0) :=
      (LinearEquiv.symm_apply_eq _).mpr (euclideanCastEquiv_add_zero_apply Y.dim y 0).symm
    rw [hX, hY, convDirectSum_apply, euclideanSpace_fin_zero_eq_zero u₀, conv_id_apply,
      ConvexBifunction.id_apply_self, EReal.upperAdd_zero]
  pentagon W X Y Z := by
    change convDirectSum (eqToIso _).hom (𝟙 Z) ≫ (eqToIso _).hom ≫
        convDirectSum (𝟙 W) (eqToIso _).hom =
      (eqToIso _).hom ≫ (eqToIso _).hom
    simp only [eqToIso.hom, ← eqToHom_refl, convDirectSum_eqToHom, eqToHom_trans]
  triangle X Y := by
    change (eqToIso _).hom ≫ convDirectSum (𝟙 X) (eqToIso _).hom =
      convDirectSum (eqToIso _).hom (𝟙 Y)
    simp only [eqToIso.hom, ← eqToHom_refl, convDirectSum_eqToHom, eqToHom_trans]

/-- Tensor product of objects in `ConvObj` adds dimensions: `(X ⊗ Y).dim = X.dim + Y.dim`. -/
@[simp]
theorem conv_tensorObj_dim (X Y : ConvObj) : (X ⊗ Y).dim = X.dim + Y.dim :=
  rfl

/-- The monoidal unit `𝟙_ ConvObj` has dimension `0`. -/
@[simp]
theorem conv_tensorUnit_dim : (𝟙_ ConvObj).dim = 0 :=
  rfl

/-- Tensor product of morphisms `F ⊗ₘ G` in `ConvObj` equals `convDirectSum F G`. -/
theorem conv_tensorHom_def {X₁ Y₁ X₂ Y₂ : ConvObj} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂) :
    (F ⊗ₘ G) = convDirectSum F G :=
  rfl

/-- Left whiskering `X ◁ G` in `ConvObj` equals `convDirectSum (𝟙 X) G`. -/
theorem conv_whiskerLeft_def (X : ConvObj) {Y₁ Y₂ : ConvObj} (G : Y₁ ⟶ Y₂) :
    (X ◁ G) = convDirectSum (𝟙 X) G :=
  rfl

/-- Right whiskering `F ▷ Y` in `ConvObj` equals `convDirectSum F (𝟙 Y)`. -/
theorem conv_whiskerRight_def {X₁ X₂ : ConvObj} (F : X₁ ⟶ X₂) (Y : ConvObj) :
    (F ▷ Y) = convDirectSum F (𝟙 Y) :=
  rfl

/-- `ConvObj` is a strict monoidal category: direct sum on objects is strictly associative and
unital, and the associator and unitors are given by `eqToIso`. -/
instance instIsStrictMonoidalConvObj : IsStrictMonoidal ConvObj where
  tensorObj_assoc X Y Z := ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim)
  tensorUnit_tensorObj X := ConvObj.ext (Nat.zero_add X.dim)
  tensorObj_tensorUnit X := ConvObj.ext (Nat.add_zero X.dim)
  associator_eq_eqToIso _ _ _ := rfl
  leftUnitor_eq_eqToIso _ := rfl
  rightUnitor_eq_eqToIso _ := rfl

/-- Strict associativity of tensor product on objects in `ConvObj`: `(A ⊗ B) ⊗ C = A ⊗ (B ⊗ C)`. -/
theorem conv_tensorObj_assoc (A B C : ConvObj) : (A ⊗ B) ⊗ C = A ⊗ (B ⊗ C) :=
  IsStrictMonoidal.tensorObj_assoc A B C

/-- Strict right unitality of tensor product on objects in `ConvObj`: `A ⊗ 𝟙_ ConvObj = A`. -/
@[simp]
theorem conv_tensorObj_tensorUnit (A : ConvObj) : A ⊗ 𝟙_ ConvObj = A :=
  rfl

/-- Strict left unitality of tensor product on objects in `ConvObj`: `𝟙_ ConvObj ⊗ A = A`. -/
theorem conv_tensorUnit_tensorObj (A : ConvObj) : 𝟙_ ConvObj ⊗ A = A :=
  IsStrictMonoidal.tensorUnit_tensorObj A

/-- Strict associativity of tensor product on morphisms in `ConvObj` along
`conv_tensorObj_assoc`. -/
theorem conv_tensorHom_assoc {A₁ B₁ C₁ A₂ B₂ C₂ : ConvObj}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (h : C₁ ⟶ C₂) :
    (f ⊗ₘ g) ⊗ₘ h =
      eqToHom (conv_tensorObj_assoc A₁ B₁ C₁) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫
        eqToHom (conv_tensorObj_assoc A₂ B₂ C₂).symm :=
  IsStrictMonoidal.tensorHom_assoc f g h

/-- Strict left unitality of tensor product on morphisms in `ConvObj`: `𝟙 (𝟙_ ConvObj) ⊗ₘ f` agrees
with `f` along `conv_tensorUnit_tensorObj`. -/
theorem conv_id_tensorUnit_tensorHom {A B : ConvObj} (f : A ⟶ B) :
    𝟙 (𝟙_ ConvObj) ⊗ₘ f =
      eqToHom (conv_tensorUnit_tensorObj A) ≫ f ≫
        eqToHom (conv_tensorUnit_tensorObj B).symm :=
  IsStrictMonoidal.id_tensorUnit_tensorHom f

/-- Strict right unitality of tensor product on morphisms in `ConvObj`: since `A ⊗ 𝟙_ ConvObj = A`
holds definitionally, `f ⊗ₘ 𝟙 (𝟙_ ConvObj) = f` holds without casts. -/
theorem conv_tensorHom_id_tensorUnit {A B : ConvObj} (f : A ⟶ B) :
    f ⊗ₘ 𝟙 (𝟙_ ConvObj) = f := by
  simpa using IsStrictMonoidal.tensorHom_id_tensorUnit f

/-! ### Braiding and symmetric monoidal structure on `Conv` -/

/-- Block-transposition linear equivalence `ℝ^(m + n) ≃ₗ[ℝ] ℝ^(n + m)` swapping the two Euclidean
summands `ℝ^m` and `ℝ^n`. -/
noncomputable def convSwapEquiv (m n : ℕ) :
    EuclideanSpace ℝ (Fin (m + n)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
  (euclideanDirectSumEquiv m n).symm.trans
    ((LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))).trans
      (euclideanDirectSumEquiv n m))

/-- Action of `convSwapEquiv m n` on a direct-sum vector `(u, v)`. -/
@[simp]
theorem convSwapEquiv_apply_directSum (m n : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    convSwapEquiv m n (euclideanDirectSumEquiv m n (u, v)) =
      euclideanDirectSumEquiv n m (v, u) := by
  simp [convSwapEquiv]

/-- The inverse of `convSwapEquiv m n` is `convSwapEquiv n m`. -/
@[simp]
theorem convSwapEquiv_symm (m n : ℕ) :
    (convSwapEquiv m n).symm = convSwapEquiv n m := by
  ext w i
  obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanDirectSumEquiv n m).surjective w
  change ((convSwapEquiv m n).symm (euclideanDirectSumEquiv n m (u, v))).ofLp i =
    (convSwapEquiv n m (euclideanDirectSumEquiv n m (u, v))).ofLp i
  have h : (convSwapEquiv m n).symm (euclideanDirectSumEquiv n m (u, v)) =
      euclideanDirectSumEquiv m n (v, u) :=
    (LinearEquiv.symm_apply_eq _).mpr (convSwapEquiv_apply_directSum m n v u).symm
  rw [h, convSwapEquiv_apply_directSum]

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` in `ConvObj` induced by `convSwapEquiv`. -/
noncomputable def convBraidingIso (X Y : ConvObj) : X ⊗ Y ≅ Y ⊗ X where
  hom := ConvexBifunction.ofLinear (convSwapEquiv X.dim Y.dim).toLinearMap
  inv := ConvexBifunction.ofLinear (convSwapEquiv Y.dim X.dim).toLinearMap
  hom_inv_id := by
    rw [conv_comp_def, ConvexBifunction.ofLinear_comp]
    have hid : (convSwapEquiv Y.dim X.dim).toLinearMap.comp
        (convSwapEquiv X.dim Y.dim).toLinearMap = LinearMap.id := by
      ext w i
      obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim Y.dim).surjective w
      simp
    rw [hid, ConvexBifunction.ofLinear_id]
    rfl
  inv_hom_id := by
    rw [conv_comp_def, ConvexBifunction.ofLinear_comp]
    have hid : (convSwapEquiv X.dim Y.dim).toLinearMap.comp
        (convSwapEquiv Y.dim X.dim).toLinearMap = LinearMap.id := by
      ext w i
      obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanDirectSumEquiv Y.dim X.dim).surjective w
      simp
    rw [hid, ConvexBifunction.ofLinear_id]
    rfl

/-- Forward morphism of `convBraidingIso X Y`. -/
theorem convBraidingIso_hom (X Y : ConvObj) :
    (convBraidingIso X Y).hom =
      ConvexBifunction.ofLinear (convSwapEquiv X.dim Y.dim).toLinearMap :=
  (rfl)

/-- Inverse morphism of `convBraidingIso X Y`. -/
theorem convBraidingIso_inv (X Y : ConvObj) :
    (convBraidingIso X Y).inv =
      ConvexBifunction.ofLinear (convSwapEquiv Y.dim X.dim).toLinearMap :=
  (rfl)

private lemma convDirectSum_ofLinear {X₁ Y₁ X₂ Y₂ : ConvObj}
    (A : X₁.space →ₗ[ℝ] Y₁.space) (B : X₂.space →ₗ[ℝ] Y₂.space) :
    convDirectSum (ConvexBifunction.ofLinear A) (ConvexBifunction.ofLinear B) =
      ConvexBifunction.ofLinear
        ((euclideanDirectSumEquiv Y₁.dim Y₂.dim).toLinearMap.comp
          ((A.prodMap B).comp (euclideanDirectSumEquiv X₁.dim X₂.dim).symm.toLinearMap)) := by
  have heX : euclideanDirectSumEquiv X₁.dim X₂.dim =
      (euclideanDirectSumEquiv X₁.dim X₂.dim).symm.symm.trans (LinearEquiv.refl ℝ _) := rfl
  have heY : euclideanDirectSumEquiv Y₁.dim Y₂.dim =
      (LinearEquiv.refl ℝ _).trans (euclideanDirectSumEquiv Y₁.dim Y₂.dim) := rfl
  rw [convDirectSum_def, ConvexBifunction.ofLinear_prodMap, heX, heY,
    ← ConvexBifunction.congr_trans, ← ConvexBifunction.comp_ofLinear_equiv,
    ← ConvexBifunction.ofLinear_equiv_comp, ConvexBifunction.ofLinear_comp,
    ConvexBifunction.ofLinear_comp]
  rfl

/-- Braided monoidal category structure on `ConvObj` with braiding `convBraidingIso`. -/
noncomputable instance instBraidedCategoryConvObj : BraidedCategory ConvObj where
  braiding X Y := convBraidingIso X Y
  braiding_naturality_right X {Y Z} f := by
    rw [conv_whiskerLeft_def, conv_whiskerRight_def, convBraidingIso_hom, convBraidingIso_hom]
    ext ⟨p, q⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim Y.dim).surjective p
    obtain ⟨⟨z, x'⟩, rfl⟩ := (euclideanDirectSumEquiv Z.dim X.dim).surjective q
    rw [comp_ofLinear_equiv_apply, ofLinear_equiv_comp_apply, convSwapEquiv_symm,
      convSwapEquiv_apply_directSum, convSwapEquiv_apply_directSum, convDirectSum_apply,
      convDirectSum_apply, EReal.upperAdd_comm]
  braiding_naturality_left {X Y} f Z := by
    rw [conv_whiskerLeft_def, conv_whiskerRight_def, convBraidingIso_hom, convBraidingIso_hom]
    ext ⟨p, q⟩
    obtain ⟨⟨x, z⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim Z.dim).surjective p
    obtain ⟨⟨z', y⟩, rfl⟩ := (euclideanDirectSumEquiv Z.dim Y.dim).surjective q
    rw [comp_ofLinear_equiv_apply, ofLinear_equiv_comp_apply, convSwapEquiv_symm,
      convSwapEquiv_apply_directSum, convSwapEquiv_apply_directSum, convDirectSum_apply,
      convDirectSum_apply, EReal.upperAdd_comm]
  hexagon_forward X Y Z := by
    change (eqToIso (ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim))).hom ≫
        (convBraidingIso X (Y ⊗ Z)).hom ≫
        (eqToIso (ConvObj.ext (Nat.add_assoc Y.dim Z.dim X.dim))).hom =
      convDirectSum (convBraidingIso X Y).hom (𝟙 Z) ≫
        (eqToIso (ConvObj.ext (Nat.add_assoc Y.dim X.dim Z.dim))).hom ≫
        convDirectSum (𝟙 Y) (convBraidingIso X Z).hom
    simp only [eqToIso.hom, conv_eqToHom_eq_ofLinear, convBraidingIso_hom, conv_id_def,
      ← ConvexBifunction.ofLinear_id]
    rw [convDirectSum_ofLinear, convDirectSum_ofLinear]
    simp only [conv_comp_def, ConvexBifunction.ofLinear_comp]
    congr 1
    apply LinearMap.ext
    intro p
    obtain ⟨⟨uv, w⟩, rfl⟩ := (euclideanDirectSumEquiv (X.dim + Y.dim) Z.dim).surjective p
    obtain ⟨⟨u, v⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim Y.dim).surjective uv
    simp only [conv_tensorObj_dim, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq]
    have h₁ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim)))
        (euclideanDirectSumEquiv (X.dim + Y.dim) Z.dim
          (euclideanDirectSumEquiv X.dim Y.dim (u, v), w)) =
        euclideanDirectSumEquiv X.dim (Y.dim + Z.dim)
          (u, euclideanDirectSumEquiv Y.dim Z.dim (v, w)) :=
      euclideanCastEquiv_assoc_apply X.dim Y.dim Z.dim u v w
    have h₂ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc Y.dim Z.dim X.dim)))
        (euclideanDirectSumEquiv (Y.dim + Z.dim) X.dim
          (euclideanDirectSumEquiv Y.dim Z.dim (v, w), u)) =
        euclideanDirectSumEquiv Y.dim (Z.dim + X.dim)
          (v, euclideanDirectSumEquiv Z.dim X.dim (w, u)) :=
      euclideanCastEquiv_assoc_apply Y.dim Z.dim X.dim v w u
    have h₃ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc Y.dim X.dim Z.dim)))
        (euclideanDirectSumEquiv (Y.dim + X.dim) Z.dim
          (euclideanDirectSumEquiv Y.dim X.dim (v, u), w)) =
        euclideanDirectSumEquiv Y.dim (X.dim + Z.dim)
          (v, euclideanDirectSumEquiv X.dim Z.dim (u, w)) :=
      euclideanCastEquiv_assoc_apply Y.dim X.dim Z.dim v u w
    rw [h₁, convSwapEquiv_apply_directSum, h₂, convSwapEquiv_apply_directSum, h₃,
      LinearEquiv.symm_apply_apply, convSwapEquiv_apply_directSum]
  hexagon_reverse X Y Z := by
    change (eqToIso (ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim))).inv ≫
        (convBraidingIso (X ⊗ Y) Z).hom ≫
        (eqToIso (ConvObj.ext (Nat.add_assoc Z.dim X.dim Y.dim))).inv =
      convDirectSum (𝟙 X) (convBraidingIso Y Z).hom ≫
        (eqToIso (ConvObj.ext (Nat.add_assoc X.dim Z.dim Y.dim))).inv ≫
        convDirectSum (convBraidingIso X Z).hom (𝟙 Y)
    simp only [eqToIso.inv, conv_eqToHom_eq_ofLinear, convBraidingIso_hom, conv_id_def,
      ← ConvexBifunction.ofLinear_id]
    rw [convDirectSum_ofLinear, convDirectSum_ofLinear]
    simp only [conv_comp_def, ConvexBifunction.ofLinear_comp]
    congr 1
    apply LinearMap.ext
    intro p
    obtain ⟨⟨u, vw⟩, rfl⟩ := (euclideanDirectSumEquiv X.dim (Y.dim + Z.dim)).surjective p
    obtain ⟨⟨v, w⟩, rfl⟩ := (euclideanDirectSumEquiv Y.dim Z.dim).surjective vw
    simp only [conv_tensorObj_dim, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq]
    have h₁ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc X.dim Y.dim Z.dim)).symm)
        (euclideanDirectSumEquiv X.dim (Y.dim + Z.dim)
          (u, euclideanDirectSumEquiv Y.dim Z.dim (v, w))) =
        euclideanDirectSumEquiv (X.dim + Y.dim) Z.dim
          (euclideanDirectSumEquiv X.dim Y.dim (u, v), w) := by
      change (euclideanCastEquiv (Nat.add_assoc X.dim Y.dim Z.dim)).symm _ = _
      exact (LinearEquiv.symm_apply_eq _).mpr
        (euclideanCastEquiv_assoc_apply X.dim Y.dim Z.dim u v w).symm
    have h₂ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc Z.dim X.dim Y.dim)).symm)
        (euclideanDirectSumEquiv Z.dim (X.dim + Y.dim)
          (w, euclideanDirectSumEquiv X.dim Y.dim (u, v))) =
        euclideanDirectSumEquiv (Z.dim + X.dim) Y.dim
          (euclideanDirectSumEquiv Z.dim X.dim (w, u), v) := by
      change (euclideanCastEquiv (Nat.add_assoc Z.dim X.dim Y.dim)).symm _ = _
      exact (LinearEquiv.symm_apply_eq _).mpr
        (euclideanCastEquiv_assoc_apply Z.dim X.dim Y.dim w u v).symm
    have h₃ : euclideanCastEquiv (congrArg ConvObj.dim
        (ConvObj.ext (Nat.add_assoc X.dim Z.dim Y.dim)).symm)
        (euclideanDirectSumEquiv X.dim (Z.dim + Y.dim)
          (u, euclideanDirectSumEquiv Z.dim Y.dim (w, v))) =
        euclideanDirectSumEquiv (X.dim + Z.dim) Y.dim
          (euclideanDirectSumEquiv X.dim Z.dim (u, w), v) := by
      change (euclideanCastEquiv (Nat.add_assoc X.dim Z.dim Y.dim)).symm _ = _
      exact (LinearEquiv.symm_apply_eq _).mpr
        (euclideanCastEquiv_assoc_apply X.dim Z.dim Y.dim u w v).symm
    rw [h₁, convSwapEquiv_apply_directSum, h₂, convSwapEquiv_apply_directSum, h₃,
      LinearEquiv.symm_apply_apply, convSwapEquiv_apply_directSum]

/-- Unfolding `(β_ X Y).hom` in `ConvObj` as the linear indicator of `convSwapEquiv`. -/
theorem conv_braiding_hom (X Y : ConvObj) :
    (β_ X Y).hom = ConvexBifunction.ofLinear (convSwapEquiv X.dim Y.dim).toLinearMap := by
  rfl

/-- Symmetric monoidal category structure on `ConvObj`: `(ConvObj, ⊕, ℝ^0)` is a strict symmetric
monoidal category. -/
noncomputable instance instSymmetricCategoryConvObj : SymmetricCategory ConvObj where
  symmetry X Y := by
    rw [conv_braiding_hom, conv_braiding_hom, ← convBraidingIso_hom, ← convBraidingIso_inv]
    exact (convBraidingIso X Y).hom_inv_id

/-- Pointwise action of postcomposing with `(β_ X Y).hom` in `ConvObj`. -/
theorem conv_comp_braiding_hom_apply {U X Y : ConvObj}
    (F : U ⟶ X ⊗ Y) (u : U.space) (y : Y.space) (x : X.space) :
    (F ≫ (β_ X Y).hom) (u, euclideanDirectSumEquiv Y.dim X.dim (y, x)) =
      F (u, euclideanDirectSumEquiv X.dim Y.dim (x, y)) := by
  rw [conv_braiding_hom, comp_ofLinear_equiv_apply, convSwapEquiv_symm,
    convSwapEquiv_apply_directSum]

/-- Pointwise action of precomposing with `(β_ X Y).hom` in `ConvObj`. -/
theorem conv_braiding_hom_comp_apply {X Y Z : ConvObj}
    (G : Y ⊗ X ⟶ Z) (x : X.space) (y : Y.space) (z : Z.space) :
    ((β_ X Y).hom ≫ G) (euclideanDirectSumEquiv X.dim Y.dim (x, y), z) =
      G (euclideanDirectSumEquiv Y.dim X.dim (y, x), z) := by
  rw [conv_braiding_hom, ofLinear_equiv_comp_apply, convSwapEquiv_apply_directSum]

/-! ### Three-box string diagram composite in `Conv` -/

/-- The composite morphism `f ≫ (𝟙 W ⊗ₘ g) ≫ h : U ⟶ Z` represented by the three-box string
diagram in `ConvObj`, where `f : U ⟶ W ⊗ X` passes its `W`-output directly to `h : W ⊗ Y ⟶ Z`
and its `X`-output through `g : X ⟶ Y` into `h`. -/
noncomputable def stringDiagramComposite {U W X Y Z : ConvObj}
    (f : U ⟶ W ⊗ X) (g : X ⟶ Y) (h : W ⊗ Y ⟶ Z) : U ⟶ Z :=
  f ≫ (𝟙 W ⊗ₘ g) ≫ h

/-- Definitional unfolding of `stringDiagramComposite`. -/
theorem stringDiagramComposite_def {U W X Y Z : ConvObj}
    (f : U ⟶ W ⊗ X) (g : X ⟶ Y) (h : W ⊗ Y ⟶ Z) :
    stringDiagramComposite f g h = f ≫ (𝟙 W ⊗ₘ g) ≫ h := by
  rfl

/-- Explicit infimal-sum formula for `stringDiagramComposite f g h (u, z)` minimizing jointly over
the intermediate wire variables `(w, x, y) ∈ W × X × Y`. -/
theorem stringDiagramComposite_apply {U W X Y Z : ConvObj}
    (f : U ⟶ W ⊗ X) (g : X ⟶ Y) (h : W ⊗ Y ⟶ Z) (u : U.space) (z : Z.space) :
    stringDiagramComposite f g h (u, z) =
      ⨅ (w : W.space) (x : X.space) (y : Y.space),
        EReal.upperAdd
          (EReal.upperAdd (f (u, euclideanDirectSumEquiv W.dim X.dim (w, x))) (g (x, y)))
          (h (euclideanDirectSumEquiv W.dim Y.dim (w, y), z)) := by
  rw [stringDiagramComposite_def, conv_comp_apply,
    ← (euclideanDirectSumEquiv W.dim X.dim).toEquiv.iInf_comp
      (g := fun p ↦ EReal.upperAdd (f (u, p)) (((𝟙 W ⊗ₘ g) ≫ h) (p, z))),
    iInf_prod]
  refine iInf_congr fun w ↦ iInf_congr fun x ↦ ?_
  simp only [LinearEquiv.coe_toEquiv]
  rw [conv_comp_apply,
    ← (euclideanDirectSumEquiv W.dim Y.dim).toEquiv.iInf_comp
      (g := fun p ↦ EReal.upperAdd ((𝟙 W ⊗ₘ g)
        (euclideanDirectSumEquiv W.dim X.dim (w, x), p)) (h (p, z))),
    iInf_prod]
  simp only [LinearEquiv.coe_toEquiv]
  have hinner :
      (⨅ (w' : W.space) (y : Y.space),
        EReal.upperAdd
          ((𝟙 W ⊗ₘ g) (euclideanDirectSumEquiv W.dim X.dim (w, x),
            euclideanDirectSumEquiv W.dim Y.dim (w', y)))
          (h (euclideanDirectSumEquiv W.dim Y.dim (w', y), z))) =
      ⨅ y : Y.space,
        EReal.upperAdd (g (x, y)) (h (euclideanDirectSumEquiv W.dim Y.dim (w, y), z)) := by
    refine le_antisymm ?_ ?_
    · refine (iInf_le _ w).trans ?_
      refine iInf_mono fun y ↦ ?_
      rw [conv_tensorHom_def, convDirectSum_apply, conv_id_apply,
        ConvexBifunction.id_apply_self, EReal.zero_upperAdd]
    · refine le_iInf fun w' ↦ ?_
      by_cases hw' : w = w'
      · subst hw'
        refine iInf_mono fun y ↦ ?_
        rw [conv_tensorHom_def, convDirectSum_apply, conv_id_apply,
          ConvexBifunction.id_apply_self, EReal.zero_upperAdd]
      · refine le_iInf fun y ↦ ?_
        rw [conv_tensorHom_def, convDirectSum_apply, conv_id_apply,
          ConvexBifunction.id_apply_of_ne hw', EReal.top_upperAdd, EReal.top_upperAdd]
        exact le_top
  rw [hinner, EReal.upperAdd_iInf]
  exact iInf_congr fun y ↦ (EReal.upperAdd_assoc _ _ _).symm

end Papers.arxiv_2305_03820
