module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Corradetti, David Chester,
   Raymond Aschheim, and Klee Irwin, "Three Fibonacci-Chain Aperiodic Algebras", arXiv:2302.04044
   (DOI: 10.2989/16073606.2023.2178984), https://arxiv.org/abs/2302.04044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Invertible
public import Papers.arxiv_2302_04044.FibonacciChain

/-!
# A Fibonacci-Chain Jordan Algebra and Its Integer-Indexed Realization

Formalization of Sections 5.1 and 5.2 (and Table 8) of Daniele Corradetti, David Chester,
Raymond Aschheim, and Klee Irwin, *Three Fibonacci-Chain Aperiodic Algebras* (`arXiv:2302.04044`,
`Final-3.2-Aperiodic-Algebras.tex`, lines 626–736, Table 8).

## Main declarations

- **Model-set algebra**: `QuasicrystalJordan.ofFinsupp_def`,
  `QuasicrystalJordan.nontrivial_of_nonempty`, `quasicrystalJordanTable_symm`,
  `quasicrystalJordanTable_self`, `QuasicrystalJordan.gen_mul_gen`,
  `QuasicrystalJordan.gen_mul_self`, `QuasicrystalJordan.gen_mul_gen_mul_sq`.
- **Integer-indexed algebra and Table 8**: `explicitJordanLeftIdx_self`,
  `explicitJordanRightIdx_self`, `explicitJordanLeftIdx_add_right`,
  `dirichletQuasiAdd_fibExplicit_eq_leftIdx`, `ExplicitQuasicrystalJordan.instNontrivial`,
  `explicitJordanTable_symm`, `explicitJordanTable_self`,
  `ExplicitQuasicrystalJordan.gen_mul_gen`, `ExplicitQuasicrystalJordan.gen_mul_self`,
  `ExplicitQuasicrystalJordan.gen_mul_gen_mul_sq`, `quasicrystalJordanEquivExplicit`,
  `quasicrystalJordanEquivExplicit_map_mul`, `quasicrystalJordanToExplicitHom`,
  `explicitToQuasicrystalJordanHom`, `explicitQuasicrystalJordan_one_zero_table8`.

## Source correspondence

Corresponds to `Final-3.2-Aperiodic-Algebras.tex`, Sections 5.1–5.2:
- Eq. `\eqref{eq:definizione Jordan}` (Eq. `(5.1)`, lines 626–665) — `QuasicrystalJordan` algebraic
  instances, `quasicrystalJordanTable_symm`, `quasicrystalJordanTable_self`, `gen_mul_gen`,
  `gen_mul_self`, `gen_mul_gen_mul_sq`.
- Eqs. `\eqref{eq:Jordan product nm}` (Eq. `(5.12)`) and `\eqref{eq:x+y=00003Dn+m}` (Eq. `(5.14)`,
  lines 667–702) — `explicitJordanLeftIdx_add_right`, `dirichletQuasiAdd_fibExplicit_eq_leftIdx`,
  `ExplicitQuasicrystalJordan` algebraic instances, `quasicrystalJordanEquivExplicit`,
  `quasicrystalJordanToExplicitHom`, `explicitToQuasicrystalJordanHom`.
- Table `\ref{tab:Mult-table-F10-1}` (lines 706–736) — `explicitQuasicrystalJordan_one_zero_table8`.
-/

namespace Papers.arxiv_2302_04044

public section

open PaperLib

section Helpers

private lemma basisTableMul_comm {I R : Type*} [CommRing R] (m : I → I → (I →₀ R))
    (hm : ∀ i j, m i j = m j i) (x y : I →₀ R) :
    Finsupp.basisTableMul m x y = Finsupp.basisTableMul m y x := by
  have hl : Finsupp.basisTableMul m = (Finsupp.basisTableMul m).flip := by
    refine Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun j ↦ LinearMap.ext_ring ?_
    simp [hm i j]
  exact DFunLike.congr_fun (DFunLike.congr_fun hl x) y

private lemma basisTableMul_gen_mul_gen_mul_sq {A : Type*} [NonUnitalNonAssocCommRing A]
    (g y : A) (hg : g * g = g) : (g * y) * (g * g) = g * (y * (g * g)) := by
  rw [hg, mul_comm (g * y) g, mul_comm g y]

private lemma invOf_two_smul_add_self {R M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (x : M) : (⅟(2 : R)) • (x + x) = x := by
  rw [smul_add, ← add_smul, invOf_two_add_invOf_two, one_smul]

end Helpers

/-!
## Section 5.1: Model-Set Jordan Algebra $\mathfrak{J}(\mathcal{F}(\Omega))$
-/

namespace QuasicrystalJordan

section Linear
variable {R : Type*} {Ω : Set ℝ} {hΩ : Convex ℝ Ω}

/-- Definitional unfolding of `QuasicrystalJordan.ofFinsupp`. -/
theorem ofFinsupp_def [Zero R] (f : fibModelSet Ω →₀ R) :
    (ofFinsupp f : QuasicrystalJordan R hΩ) = ⟨f⟩ :=
  rfl

/-- Applying `toFinsupp` after `ofFinsupp` recovers the coordinate vector. -/
@[simp] theorem toFinsupp_ofFinsupp [Zero R] (f : fibModelSet Ω →₀ R) :
    (ofFinsupp f : QuasicrystalJordan R hΩ).toFinsupp = f :=
  rfl

/-- Applying `ofFinsupp` after `toFinsupp` recovers the element. -/
@[simp] theorem ofFinsupp_toFinsupp [Zero R] (x : QuasicrystalJordan R hΩ) :
    ofFinsupp x.toFinsupp = x :=
  rfl

/-- `QuasicrystalJordan.toFinsupp` is injective. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective (toFinsupp : QuasicrystalJordan R hΩ → fibModelSet Ω →₀ R) :=
  fun _ _ h ↦ QuasicrystalJordan.ext h

variable (R hΩ) in
/-- Equivalence between `fibModelSet Ω →₀ R` and `QuasicrystalJordan R hΩ`. -/
@[expose] def ofFinsuppEquiv [Zero R] : (fibModelSet Ω →₀ R) ≃ QuasicrystalJordan R hΩ :=
  ⟨ofFinsupp, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward application of `QuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_apply [Zero R] (f : fibModelSet Ω →₀ R) :
    ofFinsuppEquiv R hΩ f = ofFinsupp f :=
  rfl

/-- Inverse application of `QuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_symm_apply [Zero R] (x : QuasicrystalJordan R hΩ) :
    (ofFinsuppEquiv R hΩ).symm x = x.toFinsupp :=
  rfl

/-- `QuasicrystalJordan R hΩ` is nontrivial when `R` is nontrivial and `fibModelSet Ω` is
nonempty. -/
theorem nontrivial_of_nonempty [Zero R] [Nontrivial R] (hne : (fibModelSet Ω).Nonempty) :
    Nontrivial (QuasicrystalJordan R hΩ) :=
  let ⟨x, hx⟩ := hne
  have : Nonempty (fibModelSet Ω) := ⟨⟨x, hx⟩⟩
  (ofFinsuppEquiv R hΩ).injective.nontrivial

/-- Coordinate vector of `0 : QuasicrystalJordan R hΩ` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero [Zero R] : (0 : QuasicrystalJordan R hΩ).toFinsupp = 0 :=
  rfl

/-- Wrapping `0` yields `0 : QuasicrystalJordan R hΩ`. -/
@[simp, grind =] theorem ofFinsupp_zero [Zero R] : (ofFinsupp 0 : QuasicrystalJordan R hΩ) = 0 :=
  rfl

/-- Coordinate vector of `x + y`. -/
@[simp, grind =] theorem toFinsupp_add [AddCommGroup R] (x y : QuasicrystalJordan R hΩ) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  rfl

/-- Coordinate vector of `-x`. -/
@[simp, grind =] theorem toFinsupp_neg [AddCommGroup R] (x : QuasicrystalJordan R hΩ) :
    (-x).toFinsupp = -x.toFinsupp :=
  rfl

/-- Coordinate vector of `x - y`. -/
@[simp, grind =] theorem toFinsupp_sub [AddCommGroup R] (x y : QuasicrystalJordan R hΩ) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  rfl

/-- Coordinate vector of `c • x`. -/
@[simp, grind =] theorem toFinsupp_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    (x : QuasicrystalJordan R hΩ) : (c • x).toFinsupp = c • x.toFinsupp :=
  rfl

/-- Coordinate vector of `QuasicrystalJordan.gen x`. -/
@[simp, grind =] theorem toFinsupp_gen [Zero R] [One R] (x : fibModelSet Ω) :
    (gen x : QuasicrystalJordan R hΩ).toFinsupp = Finsupp.single x 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]

end Linear
end QuasicrystalJordan

/-- Symmetry of `quasicrystalJordanTable` in its basis-element arguments. -/
theorem quasicrystalJordanTable_symm (R : Type*) [CommRing R] [Invertible (2 : R)]
    {Ω : Set ℝ} (hΩ : Convex ℝ Ω) (x y : fibModelSet Ω) :
    quasicrystalJordanTable R hΩ x y = quasicrystalJordanTable R hΩ y x := by
  simp only [quasicrystalJordanTable_def, add_comm]

/-- Diagonal entries of `quasicrystalJordanTable` evaluate to `Finsupp.single x 1`. -/
@[simp, grind =] theorem quasicrystalJordanTable_self (R : Type*) [CommRing R]
    [Invertible (2 : R)] {Ω : Set ℝ} (hΩ : Convex ℝ Ω) (x : fibModelSet Ω) :
    quasicrystalJordanTable R hΩ x x = Finsupp.single x 1 := by
  rw [quasicrystalJordanTable_def]
  have hdiag : (⟨dirichletQuasiAdd x.1 x.1,
      GoldenRatioExpansion.dirichletQuasiAdd_mem_fibModelSet hΩ x.2 x.2⟩ :
      fibModelSet Ω) = x :=
    Subtype.ext (dirichletQuasiAdd_self x.1)
  rw [hdiag, invOf_two_smul_add_self]

namespace QuasicrystalJordan

section Algebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)] {Ω : Set ℝ} {hΩ : Convex ℝ Ω}

/-- Coordinate vector of `x * y` via `Finsupp.basisTableMul`. -/
@[simp, grind =] theorem toFinsupp_mul (x y : QuasicrystalJordan R hΩ) :
    (x * y).toFinsupp =
      Finsupp.basisTableMul (quasicrystalJordanTable R hΩ) x.toFinsupp y.toFinsupp := by
  rw [mul_def, toFinsupp_ofFinsupp]

/-- Commutative non-unital non-associative ring structure on `QuasicrystalJordan R hΩ`. -/
noncomputable instance : NonUnitalNonAssocCommRing (QuasicrystalJordan R hΩ) where
  left_distrib x y z := by ext1; simp [map_add]
  right_distrib x y z := by ext1; simp [map_add]
  zero_mul x := by ext1; simp
  mul_zero x := by ext1; simp
  mul_comm x y := by
    ext1; exact basisTableMul_comm _ (quasicrystalJordanTable_symm R hΩ) x.toFinsupp y.toFinsupp

/-- Left scalar compatibility `SMulCommClass` for `QuasicrystalJordan R hΩ`. -/
instance : SMulCommClass R (QuasicrystalJordan R hΩ) (QuasicrystalJordan R hΩ) where
  smul_comm c x y := by ext1; simp

/-- Scalar associativity `IsScalarTower` for `QuasicrystalJordan R hΩ`. -/
instance : IsScalarTower R (QuasicrystalJordan R hΩ) (QuasicrystalJordan R hΩ) where
  smul_assoc c x y := by ext1; simp

/-- Basis multiplication formula:
$L_x \circ L_y = \frac{1}{2}(L_{x \vdash y} + L_{y \vdash x})$. -/
theorem gen_mul_gen (x y : fibModelSet Ω) :
    (gen x : QuasicrystalJordan R hΩ) * gen y =
      (⅟(2 : R)) • (gen ⟨dirichletQuasiAdd x.1 y.1, dirichletQuasiAdd_mem_fibModelSet hΩ x.2 y.2⟩ +
        gen ⟨dirichletQuasiAdd y.1 x.1, dirichletQuasiAdd_mem_fibModelSet hΩ y.2 x.2⟩) := by
  ext1; simp [quasicrystalJordanTable_def, gen_def]

/-- Every basis element `QuasicrystalJordan.gen x` is idempotent. -/
@[simp, grind =] theorem gen_mul_self (x : fibModelSet Ω) :
    (gen x : QuasicrystalJordan R hΩ) * gen x = gen x := by
  ext1; simp [gen_def]

/-- Every basis element `QuasicrystalJordan.gen x` satisfies the Jordan identity against `y`. -/
theorem gen_mul_gen_mul_sq (x : fibModelSet Ω) (y : QuasicrystalJordan R hΩ) :
    (gen x * y) * (gen x * gen x) = gen x * (y * (gen x * gen x)) :=
  basisTableMul_gen_mul_gen_mul_sq (gen x) y (gen_mul_self x)

end Algebra
end QuasicrystalJordan

/-!
## Section 5.2: Integer-Indexed Realization $\mathfrak{J}(\mathcal{F}_{\alpha,\beta})$
-/

/-- Diagonal evaluation of `explicitJordanLeftIdx`. -/
@[simp, grind =] theorem explicitJordanLeftIdx_self (α : ℝ) (β n : ℤ) :
    explicitJordanLeftIdx α β n n = n := by
  rw [explicitJordanLeftIdx_def]; ring

/-- Diagonal evaluation of `explicitJordanRightIdx`. -/
@[simp, grind =] theorem explicitJordanRightIdx_self (α : ℝ) (β n : ℤ) :
    explicitJordanRightIdx α β n n = n := by
  rw [explicitJordanRightIdx_def, explicitJordanLeftIdx_self]

/-- Index-sum conservation:
`explicitJordanLeftIdx α β n m + explicitJordanRightIdx α β n m = n + m`. -/
theorem explicitJordanLeftIdx_add_right (α : ℝ) (β n m : ℤ) :
    explicitJordanLeftIdx α β n m + explicitJordanRightIdx α β n m = n + m := by
  rw [explicitJordanLeftIdx_def, explicitJordanRightIdx_def, explicitJordanLeftIdx_def]; ring

/-- Compatibility of `dirichletQuasiAdd` on `fibExplicit α β` with `explicitJordanLeftIdx`. -/
theorem dirichletQuasiAdd_fibExplicit_eq_leftIdx (α : ℝ) (β n m : ℤ) :
    dirichletQuasiAdd (fibExplicit α β n) (fibExplicit α β m) =
      fibExplicit α β (explicitJordanLeftIdx α β n m) :=
  dirichletQuasiAdd_fibExplicit α β n m

namespace ExplicitQuasicrystalJordan

section Linear
variable {R : Type*} {α : ℝ} {β : ℤ}

/-- Definitional unfolding of `ExplicitQuasicrystalJordan.ofFinsupp`. -/
theorem ofFinsupp_def [Zero R] (f : ℤ →₀ R) :
    (ofFinsupp f : ExplicitQuasicrystalJordan R α β) = ⟨f⟩ :=
  rfl

/-- Applying `toFinsupp` after `ofFinsupp` recovers the coordinate vector. -/
@[simp] theorem toFinsupp_ofFinsupp [Zero R] (f : ℤ →₀ R) :
    (ofFinsupp f : ExplicitQuasicrystalJordan R α β).toFinsupp = f :=
  rfl

/-- Applying `ofFinsupp` after `toFinsupp` recovers the element. -/
@[simp] theorem ofFinsupp_toFinsupp [Zero R] (x : ExplicitQuasicrystalJordan R α β) :
    ofFinsupp x.toFinsupp = x :=
  rfl

/-- `ExplicitQuasicrystalJordan.toFinsupp` is injective. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective (toFinsupp : ExplicitQuasicrystalJordan R α β → ℤ →₀ R) :=
  fun _ _ h ↦ ExplicitQuasicrystalJordan.ext h

variable (R α β) in
/-- Equivalence between `ℤ →₀ R` and `ExplicitQuasicrystalJordan R α β`. -/
@[expose] def ofFinsuppEquiv [Zero R] : (ℤ →₀ R) ≃ ExplicitQuasicrystalJordan R α β :=
  ⟨ofFinsupp, toFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward application of `ExplicitQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_apply [Zero R] (f : ℤ →₀ R) :
    ofFinsuppEquiv R α β f = ofFinsupp f :=
  rfl

/-- Inverse application of `ExplicitQuasicrystalJordan.ofFinsuppEquiv`. -/
@[simp, grind =] theorem ofFinsuppEquiv_symm_apply [Zero R]
    (x : ExplicitQuasicrystalJordan R α β) :
    (ofFinsuppEquiv R α β).symm x = x.toFinsupp :=
  rfl

/-- `ExplicitQuasicrystalJordan R α β` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Zero R] [Nontrivial R] : Nontrivial (ExplicitQuasicrystalJordan R α β) :=
  (ofFinsuppEquiv R α β).injective.nontrivial

/-- Coordinate vector of `0 : ExplicitQuasicrystalJordan R α β` is `0`. -/
@[simp, grind =] theorem toFinsupp_zero [Zero R] :
    (0 : ExplicitQuasicrystalJordan R α β).toFinsupp = 0 :=
  rfl

/-- Wrapping `0` yields `0 : ExplicitQuasicrystalJordan R α β`. -/
@[simp, grind =] theorem ofFinsupp_zero [Zero R] :
    (ofFinsupp 0 : ExplicitQuasicrystalJordan R α β) = 0 :=
  rfl

/-- Coordinate vector of `x + y`. -/
@[simp, grind =] theorem toFinsupp_add [AddCommGroup R] (x y : ExplicitQuasicrystalJordan R α β) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp :=
  rfl

/-- Coordinate vector of `-x`. -/
@[simp, grind =] theorem toFinsupp_neg [AddCommGroup R] (x : ExplicitQuasicrystalJordan R α β) :
    (-x).toFinsupp = -x.toFinsupp :=
  rfl

/-- Coordinate vector of `x - y`. -/
@[simp, grind =] theorem toFinsupp_sub [AddCommGroup R] (x y : ExplicitQuasicrystalJordan R α β) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp :=
  rfl

/-- Coordinate vector of `c • x`. -/
@[simp, grind =] theorem toFinsupp_smul {M : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    (x : ExplicitQuasicrystalJordan R α β) : (c • x).toFinsupp = c • x.toFinsupp :=
  rfl

/-- Coordinate vector of `ExplicitQuasicrystalJordan.gen n`. -/
@[simp, grind =] theorem toFinsupp_gen [Zero R] [One R] (n : ℤ) :
    (gen n : ExplicitQuasicrystalJordan R α β).toFinsupp = Finsupp.single n 1 := by
  rw [gen_def, toFinsupp_ofFinsupp]

end Linear
end ExplicitQuasicrystalJordan

/-- Symmetry of `explicitJordanTable` in its integer indices. -/
theorem explicitJordanTable_symm (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β n m : ℤ) :
    explicitJordanTable R α β n m = explicitJordanTable R α β m n := by
  simp only [explicitJordanTable_def, explicitJordanRightIdx_def, add_comm]

/-- Diagonal entries of `explicitJordanTable` evaluate to `Finsupp.single n 1`. -/
@[simp, grind =] theorem explicitJordanTable_self (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β n : ℤ) : explicitJordanTable R α β n n = Finsupp.single n 1 := by
  rw [explicitJordanTable_def, explicitJordanLeftIdx_self, explicitJordanRightIdx_self,
    invOf_two_smul_add_self]

namespace ExplicitQuasicrystalJordan
section Algebra
variable {R : Type*} [CommRing R] [Invertible (2 : R)] {α : ℝ} {β : ℤ}

/-- Coordinate vector of `x * y` via `Finsupp.basisTableMul`. -/
@[simp, grind =] theorem toFinsupp_mul (x y : ExplicitQuasicrystalJordan R α β) :
    (x * y).toFinsupp =
      Finsupp.basisTableMul (explicitJordanTable R α β) x.toFinsupp y.toFinsupp := by
  rw [mul_def, toFinsupp_ofFinsupp]

/-- Commutative non-unital non-associative ring structure on `ExplicitQuasicrystalJordan R α β`. -/
noncomputable instance : NonUnitalNonAssocCommRing (ExplicitQuasicrystalJordan R α β) where
  left_distrib x y z := by ext1; simp [map_add]
  right_distrib x y z := by ext1; simp [map_add]
  zero_mul x := by ext1; simp
  mul_zero x := by ext1; simp
  mul_comm x y := by
    ext1; exact basisTableMul_comm _ (explicitJordanTable_symm R α β) x.toFinsupp y.toFinsupp

/-- Left scalar compatibility `SMulCommClass` for `ExplicitQuasicrystalJordan R α β`. -/
instance : SMulCommClass R (ExplicitQuasicrystalJordan R α β)
    (ExplicitQuasicrystalJordan R α β) where
  smul_comm c x y := by ext1; simp

/-- Scalar associativity `IsScalarTower` for `ExplicitQuasicrystalJordan R α β`. -/
instance : IsScalarTower R (ExplicitQuasicrystalJordan R α β)
    (ExplicitQuasicrystalJordan R α β) where
  smul_assoc c x y := by ext1; simp

/-- Basis multiplication formula:
$L_n \circ L_m = \frac{1}{2}(L_{\mathrm{left}(n, m)} + L_{\mathrm{right}(n, m)})$. -/
theorem gen_mul_gen (n m : ℤ) :
    (gen n : ExplicitQuasicrystalJordan R α β) * gen m =
      (⅟(2 : R)) • (gen (explicitJordanLeftIdx α β n m) +
        gen (explicitJordanRightIdx α β n m)) := by
  ext1; simp [explicitJordanTable_def, gen_def]

/-- Every basis element `ExplicitQuasicrystalJordan.gen n` is idempotent. -/
@[simp, grind =] theorem gen_mul_self (n : ℤ) :
    (gen n : ExplicitQuasicrystalJordan R α β) * gen n = gen n := by
  ext1; simp [gen_def]

/-- Every basis element `ExplicitQuasicrystalJordan.gen n` satisfies the Jordan identity. -/
theorem gen_mul_gen_mul_sq (n : ℤ) (y : ExplicitQuasicrystalJordan R α β) :
    (gen n * y) * (gen n * gen n) = gen n * (y * (gen n * gen n)) :=
  basisTableMul_gen_mul_gen_mul_sq (gen n) y (gen_mul_self n)

end Algebra
end ExplicitQuasicrystalJordan

section Isomorphism

/-- $R$-linear equivalence between `QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β))` and
`ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def quasicrystalJordanEquivExplicit (R : Type*) [Ring R] (α : ℝ) (β : ℤ) :
    QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β)) ≃ₗ[R]
      ExplicitQuasicrystalJordan R α β :=
  (QuasicrystalJordan.ofFinsuppLinearEquiv R _).symm.trans <|
    (Finsupp.domLCongr (fibExplicitEquiv α β).symm).trans
      (ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv R α β)

/-- Definitional unfolding of `quasicrystalJordanEquivExplicit`. -/
theorem quasicrystalJordanEquivExplicit_def (R : Type*) [Ring R] (α : ℝ) (β : ℤ) :
    quasicrystalJordanEquivExplicit R α β =
      (QuasicrystalJordan.ofFinsuppLinearEquiv R _).symm.trans
        ((Finsupp.domLCongr (fibExplicitEquiv α β).symm).trans
          (ExplicitQuasicrystalJordan.ofFinsuppLinearEquiv R α β)) :=
  rfl

/-- Image of a basis generator `QuasicrystalJordan.gen x` under
`quasicrystalJordanEquivExplicit`. -/
@[simp, grind =] theorem quasicrystalJordanEquivExplicit_gen (R : Type*) [Ring R] (α : ℝ) (β : ℤ)
    (x : fibModelSet (Set.Ioc (-1 + α + β) (α + β))) :
    quasicrystalJordanEquivExplicit R α β (QuasicrystalJordan.gen x) =
      ExplicitQuasicrystalJordan.gen ((fibExplicitEquiv α β).symm x) := by
  simp [quasicrystalJordanEquivExplicit_def, QuasicrystalJordan.gen_def,
    ExplicitQuasicrystalJordan.gen_def]

/-- Inverse image of a basis generator `ExplicitQuasicrystalJordan.gen n` under
`quasicrystalJordanEquivExplicit`. -/
@[simp, grind =] theorem quasicrystalJordanEquivExplicit_symm_gen (R : Type*) [Ring R] (α : ℝ)
    (β : ℤ) (n : ℤ) :
    (quasicrystalJordanEquivExplicit R α β).symm (ExplicitQuasicrystalJordan.gen n) =
      QuasicrystalJordan.gen (fibExplicitEquiv α β n) := by
  simp [quasicrystalJordanEquivExplicit_def, QuasicrystalJordan.gen_def,
    ExplicitQuasicrystalJordan.gen_def]

private lemma fibExplicitEquiv_quasiAdd (α : ℝ) (β : ℤ)
    (x y : fibModelSet (Set.Ioc (-1 + α + β) (α + β))) :
    (⟨dirichletQuasiAdd x.1 y.1,
        dirichletQuasiAdd_mem_fibModelSet (convex_Ioc _ _) x.2 y.2⟩ :
        fibModelSet (Set.Ioc (-1 + α + β) (α + β))) =
      fibExplicitEquiv α β
        (explicitJordanLeftIdx α β
          ((fibExplicitEquiv α β).symm x) ((fibExplicitEquiv α β).symm y)) := by
  apply Subtype.ext
  have hx : (fibExplicitEquiv α β ((fibExplicitEquiv α β).symm x) : DirichletInt) = x.1 :=
    congr_arg Subtype.val ((fibExplicitEquiv α β).apply_symm_apply x)
  have hy : (fibExplicitEquiv α β ((fibExplicitEquiv α β).symm y) : DirichletInt) = y.1 :=
    congr_arg Subtype.val ((fibExplicitEquiv α β).apply_symm_apply y)
  rw [fibExplicitEquiv_apply, ← dirichletQuasiAdd_fibExplicit_eq_leftIdx,
    ← fibExplicitEquiv_apply α β, hx, ← fibExplicitEquiv_apply α β, hy]

/-- `quasicrystalJordanEquivExplicit` preserves the symmetrized quasiaddition product. -/
theorem quasicrystalJordanEquivExplicit_map_mul (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β : ℤ) (x y : QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β))) :
    quasicrystalJordanEquivExplicit R α β (x * y) =
      quasicrystalJordanEquivExplicit R α β x * quasicrystalJordanEquivExplicit R α β y := by
  set e := quasicrystalJordanEquivExplicit R α β
  set φ := (QuasicrystalJordan.ofFinsuppLinearEquiv R
    (convex_Ioc (-1 + α + β) (α + β))).toLinearMap
  let mulL := (((LinearMap.mul R _).compr₂ e.toLinearMap).comp φ).compl₂ φ
  let mulR := ((LinearMap.mul R (ExplicitQuasicrystalJordan R α β)).comp
    (e.toLinearMap.comp φ)).compl₂ (e.toLinearMap.comp φ)
  have heq : mulL = mulR := by
    refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring <|
      Finsupp.lhom_ext' fun b ↦ LinearMap.ext_ring ?_
    simp only [mulL, mulR, φ, LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, QuasicrystalJordan.ofFinsuppLinearEquiv_apply, Finsupp.lsingle_apply,
      LinearMap.mul_apply', e]
    change quasicrystalJordanEquivExplicit R α β
        (QuasicrystalJordan.gen a * QuasicrystalJordan.gen b) =
      quasicrystalJordanEquivExplicit R α β (QuasicrystalJordan.gen a) *
        quasicrystalJordanEquivExplicit R α β (QuasicrystalJordan.gen b)
    rw [QuasicrystalJordan.gen_mul_gen, map_smul, map_add,
      quasicrystalJordanEquivExplicit_gen, quasicrystalJordanEquivExplicit_gen,
      quasicrystalJordanEquivExplicit_gen, quasicrystalJordanEquivExplicit_gen,
      fibExplicitEquiv_quasiAdd α β a b, fibExplicitEquiv_quasiAdd α β b a,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ExplicitQuasicrystalJordan.gen_mul_gen, explicitJordanRightIdx_def]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x.toFinsupp) y.toFinsupp

/-- Forward non-unital $R$-algebra isomorphism from `QuasicrystalJordan` on
`(-1 + α + β, α + β]` to `ExplicitQuasicrystalJordan R α β`. -/
@[expose] noncomputable def quasicrystalJordanToExplicitHom (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ) :
    QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β)) →ₙₐ[R]
      ExplicitQuasicrystalJordan R α β where
  toFun := quasicrystalJordanEquivExplicit R α β
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' := quasicrystalJordanEquivExplicit_map_mul R α β

/-- Definitional unfolding of `quasicrystalJordanToExplicitHom`. -/
theorem quasicrystalJordanToExplicitHom_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β : ℤ) :
    quasicrystalJordanToExplicitHom R α β =
      { toFun := quasicrystalJordanEquivExplicit R α β, map_zero' := map_zero _,
        map_add' := map_add _, map_smul' := map_smul _,
        map_mul' := quasicrystalJordanEquivExplicit_map_mul R α β } :=
  rfl

/-- Application formula for `quasicrystalJordanToExplicitHom`. -/
@[simp, grind =] theorem quasicrystalJordanToExplicitHom_apply (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ)
    (x : QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β))) :
    quasicrystalJordanToExplicitHom R α β x = quasicrystalJordanEquivExplicit R α β x :=
  rfl

/-- Inverse non-unital $R$-algebra isomorphism from `ExplicitQuasicrystalJordan R α β` to
`QuasicrystalJordan` on `(-1 + α + β, α + β]`. -/
@[expose] noncomputable def explicitToQuasicrystalJordanHom (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ) :
    ExplicitQuasicrystalJordan R α β →ₙₐ[R]
      QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β)) where
  toFun := (quasicrystalJordanEquivExplicit R α β).symm
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' := map_smul _
  map_mul' x y := (quasicrystalJordanEquivExplicit R α β).injective <| by
    simp [quasicrystalJordanEquivExplicit_map_mul]

/-- Definitional unfolding of `explicitToQuasicrystalJordanHom`. -/
theorem explicitToQuasicrystalJordanHom_def (R : Type*) [CommRing R] [Invertible (2 : R)]
    (α : ℝ) (β : ℤ) :
    explicitToQuasicrystalJordanHom R α β =
      { toFun := (quasicrystalJordanEquivExplicit R α β).symm, map_zero' := map_zero _,
        map_add' := map_add _, map_smul' := map_smul _,
        map_mul' := fun x y ↦ (quasicrystalJordanEquivExplicit R α β).injective <| by
          simp [quasicrystalJordanEquivExplicit_map_mul] } :=
  rfl

/-- Application formula for `explicitToQuasicrystalJordanHom`. -/
@[simp, grind =] theorem explicitToQuasicrystalJordanHom_apply (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ) (x : ExplicitQuasicrystalJordan R α β) :
    explicitToQuasicrystalJordanHom R α β x = (quasicrystalJordanEquivExplicit R α β).symm x :=
  rfl

/-- Left-inverse law for `explicitToQuasicrystalJordanHom` and
`quasicrystalJordanToExplicitHom`. -/
@[grind =] theorem explicitToQuasicrystalJordanHom_left_inv (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ)
    (x : QuasicrystalJordan R (convex_Ioc (-1 + α + β) (α + β))) :
    explicitToQuasicrystalJordanHom R α β (quasicrystalJordanToExplicitHom R α β x) = x :=
  (quasicrystalJordanEquivExplicit R α β).symm_apply_apply x

/-- Right-inverse law for `quasicrystalJordanToExplicitHom` and
`explicitToQuasicrystalJordanHom`. -/
@[grind =] theorem quasicrystalJordanToExplicitHom_right_inv (R : Type*) [CommRing R]
    [Invertible (2 : R)] (α : ℝ) (β : ℤ) (x : ExplicitQuasicrystalJordan R α β) :
    quasicrystalJordanToExplicitHom R α β (explicitToQuasicrystalJordanHom R α β x) = x :=
  (quasicrystalJordanEquivExplicit R α β).apply_symm_apply x

end Isomorphism

section Table8AndBounds

/-- Rational-interval characterization of `(fibExplicit α 0 m).re`. -/
theorem re_eq_of_bounds {α : ℝ} {m k : ℤ}
    (hlo : (k : ℝ) ≤ (m : ℝ) * (if 0 ≤ m then 618 / 1000 else 619 / 1000) + α)
    (hhi : (m : ℝ) * (if 0 ≤ m then 619 / 1000 else 618 / 1000) + α < (k : ℝ) + 1) :
    (fibExplicit α 0 m).re = k := by
  have hb1 : (618 / 1000 : ℝ) < (Real.goldenRatio)⁻¹ := by
    have h1 : (2236 / 1000 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [Real.inv_goldenRatio, Real.goldenConj]; linarith
  have hb2 : (Real.goldenRatio)⁻¹ < (619 / 1000 : ℝ) := by
    have h2 : Real.sqrt 5 < (2237 / 1000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [Real.inv_goldenRatio, Real.goldenConj]; linarith
  have hm_bounds : (m : ℝ) * (if 0 ≤ m then (618 / 1000 : ℝ) else 619 / 1000) ≤
        (m : ℝ) / Real.goldenRatio ∧
      (m : ℝ) / Real.goldenRatio ≤
        (m : ℝ) * (if 0 ≤ m then (619 / 1000 : ℝ) else 618 / 1000) := by
    rw [div_eq_mul_inv]
    by_cases hm : 0 ≤ m
    · simp only [hm, ↓reduceIte]
      exact ⟨mul_le_mul_of_nonneg_left hb1.le (by exact_mod_cast hm),
        mul_le_mul_of_nonneg_left hb2.le (by exact_mod_cast hm)⟩
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hm
      simp only [hm, ↓reduceIte]
      exact ⟨mul_le_mul_of_nonpos_left hb2.le hmR, mul_le_mul_of_nonpos_left hb1.le hmR⟩
  rw [fibExplicit_re, add_zero, Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩

/-- Explicit values of `(fibExplicit 1 0 m).re` for `m ∈ [-4, 4]`. -/
theorem fibExplicit_one_zero_re_values :
    (fibExplicit 1 0 (-4)).re = -2 ∧ (fibExplicit 1 0 (-3)).re = -1 ∧
    (fibExplicit 1 0 (-2)).re = -1 ∧ (fibExplicit 1 0 (-1)).re = 0 ∧
    (fibExplicit 1 0 0).re = 1 ∧ (fibExplicit 1 0 1).re = 1 ∧
    (fibExplicit 1 0 2).re = 2 ∧ (fibExplicit 1 0 3).re = 2 ∧
    (fibExplicit 1 0 4).re = 3 := by
  have h := congr_arg (List.map QuadraticAlgebra.re) fibExplicit_one_zero_table1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Generator product formula in `ExplicitQuasicrystalJordan ℝ α 0` from `.re` values. -/
theorem explicit_mul_eq {α : ℝ} {a b a' b' p q : ℤ}
    (ha : (fibExplicit α 0 a).re = a') (hb : (fibExplicit α 0 b).re = b')
    (hp : a' - b' + 2 * a - b = p) (hq : b' - a' + 2 * b - a = q) :
    (ExplicitQuasicrystalJordan.gen a : ExplicitQuasicrystalJordan ℝ α 0) *
        ExplicitQuasicrystalJordan.gen b =
      (1 / 2 : ℝ) • (ExplicitQuasicrystalJordan.gen p + ExplicitQuasicrystalJordan.gen q) := by
  rw [ExplicitQuasicrystalJordan.gen_mul_gen, explicitJordanLeftIdx_def,
    explicitJordanRightIdx_def, explicitJordanLeftIdx_def, ha, hb, hp, hq, invOf_eq_inv]
  norm_num

private lemma table8_half_eq {a b p q : ℤ}
    (hp : explicitJordanLeftIdx 1 0 a b = p) (hq : explicitJordanRightIdx 1 0 a b = q) :
    (ExplicitQuasicrystalJordan.gen a : ExplicitQuasicrystalJordan ℝ 1 0) *
        ExplicitQuasicrystalJordan.gen b =
      (1 / 2 : ℝ) • (ExplicitQuasicrystalJordan.gen p + ExplicitQuasicrystalJordan.gen q) := by
  rw [ExplicitQuasicrystalJordan.gen_mul_gen, hp, hq, invOf_eq_inv]; norm_num

private lemma table8_half_swap {a b p q : ℤ}
    (hp : explicitJordanLeftIdx 1 0 a b = p) (hq : explicitJordanRightIdx 1 0 a b = q) :
    (ExplicitQuasicrystalJordan.gen a : ExplicitQuasicrystalJordan ℝ 1 0) *
        ExplicitQuasicrystalJordan.gen b =
      (1 / 2 : ℝ) • (ExplicitQuasicrystalJordan.gen q + ExplicitQuasicrystalJordan.gen p) := by
  rw [table8_half_eq hp hq, add_comm]

/-- Verification of all 45 sample generator products in $\mathfrak{J}(\mathcal{F}_{1,0})$
over `ℝ`. -/
theorem explicitQuasicrystalJordan_one_zero_table8 :
    let rows : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
    let cols : List ℤ := [-2, -1, 0, 1, 2]
    let g : ℤ → ExplicitQuasicrystalJordan ℝ 1 0 := ExplicitQuasicrystalJordan.gen
    let h (p q : ℤ) : ExplicitQuasicrystalJordan ℝ 1 0 := (1 / 2 : ℝ) • (g p + g q)
    rows.map (fun a ↦ cols.map (fun b ↦ g a * g b)) =
      [ [h 1 (-7), h 4 (-9), h 7 (-11), h 9 (-12), h 12 (-14)],
        [h (-1) (-4), h 2 (-6), h 5 (-8), h 7 (-9), h 10 (-11)],
        [g (-2), h 1 (-4), h 4 (-6), h 6 (-7), h 9 (-9)],
        [h 1 (-4), g (-1), h (-3) 2, h 4 (-4), h 7 (-6)],
        [h 4 (-6), h (-3) 2, g 0, h 2 (-1), h 5 (-3)],
        [h 6 (-7), h 4 (-4), h 2 (-1), g 1, h 4 (-1)],
        [h 9 (-9), h 7 (-6), h 5 (-3), h 4 (-1), g 2],
        [h 11 (-10), h 9 (-7), h 7 (-4), h 6 (-2), h 4 1],
        [h 14 (-12), h 12 (-9), h 10 (-6), h 9 (-4), h 7 (-1)] ] := by
  rcases fibExplicit_one_zero_re_values with ⟨hm4, hm3, hm2, hm1, h0, h1, h2, h3, h4⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    first
    | exact ExplicitQuasicrystalJordan.gen_mul_self _
    | solve | (refine table8_half_eq ?_ ?_ <;>
        (simp only [explicitJordanLeftIdx_def, explicitJordanRightIdx_def,
          hm4, hm3, hm2, hm1, h0, h1, h2, h3, h4]; norm_num))
    | solve | (refine table8_half_swap ?_ ?_ <;>
        (simp only [explicitJordanLeftIdx_def, explicitJordanRightIdx_def,
          hm4, hm3, hm2, hm1, h0, h1, h2]; norm_num))

end Table8AndBounds

end

end Papers.arxiv_2302_04044
