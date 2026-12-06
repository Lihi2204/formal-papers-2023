module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulderico Dardano, Bruno Dinis, Giuseppina
   Terzo, "Assemblies as Semigroups", arXiv:2309.11078, https://arxiv.org/abs/2309.11078.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
public import Papers.arxiv_2309_11078.SubassembliesAndHom
public import TauCeti.Algebra.Order.Group.ConvexSubgroup

/-!
# Concrete Assembly Examples, Coset Assemblies, and Rees Matrix Counterexamples

Formalization of the concrete semigroup examples and counterexamples in Sections 2 and 3 of
*Assemblies as Semigroups* (`arXiv:2309.11078v1`, Ulderico Dardano, Bruno Dinis, Giuseppina Terzo):

- **Examples 2.2(1)–(4), (6)**:
  - Every group (`[Group G]`) is an assembly with constant `e x = 1`.
  - `WithZero G` (`G ∪ {0}`) and the multiplicative semigroup of any `[DivisionRing R]` are
    assemblies, whereas `(ℤ, ·)` is not (`¬ IsAssembly ℤ`).
  - Every nonempty band (`Semigroup.IsBand S`) is an assembly (`e x = x = s x`), whereas a
    nontrivial group is not a band; `(Set α, ∩)` and `(Set α, ∪)` are semilattices.
  - Every nonempty linear order (`LinearOrder α`) forms a strong assembly under `inf`/`min`
    (`InfSemigroup`), and the ordinals `< α` (`0 < α`) form a strong assembly under `⊔`.
  - Pointwise families `(i : ι) → A i` of assemblies form an assembly, while `InfSemigroup Bool ×
    InfSemigroup Bool` is not strong.
  - Quotient class `convexCosetSet` of cosets of convex subgroups of a linearly ordered abelian
    group (in particular an ordered field) forms a subassembly of `NormalCosetSemigroup` and a
    strong assembly (`isStrongAssembly_convexCosetSet`).
- **Example 2.4 (`{0, A, M, AM}` matrix subsemigroup)**: explicit `Matrix (Fin 2) (Fin 2) ℚ`
  subsemigroup whose idempotents `{0, A, M}` are not closed under multiplication (`M * A = 0`,
  `A * M ∉ {0, A, M}`).
- **Example 2.8 (`LeftZeroSemigroup`)**: any nonempty left-zero band (in particular `Bool`) is a
  noncommutative assembly whose distinct idempotents do not commute.
- **Example 2.9 (`NormalCosetSemigroup G`) & Example 3.2(7)**: `𝒜(G)` as a subsemigroup of
  `PowerSemigroup G` consisting of cosets `gN` of normal subgroups `N ⊴ G`, partitioned into
  `G ⧸ N`, with cyclic prime-power cardinalities, the epimorphism `G × N(G) →ₙ* 𝒜(G)`
  (Example 4.2(7)), the trivial-homomorphism property into any group `H` (Example 4.7), and the
  subgroup-coset subassembly `normalCosetSubgroupSet` for `H ≤ G`.
- **Counterexample 2.10**: the `8`-element Rees `2 × 2` matrix semigroup over any field
  `F` of characteristic `≠ 2` (`X ⋆ Y = X * P * Y` with `P = !![1, -1; 1, 1]`), forming a union
  of `4` nontrivial copies of `ℤ/2` (`(A₁)` and `(A₂)`) yet failing `(A₃)` (`e(B ⋆ C) = A ≠ -A`).
- **Example 2.14 (`S × G`)**: product of an arbitrary semilattice `S` (commutative band) and a
  group `G` is a semilattice of groups.
-/

public section

namespace Papers.arxiv_2309_11078

open Semigroup

section GroupsAndDivisionRings

/-- Helper constructor for commutative/central assemblies where we specify `e` and `s`
explicitly. -/
private theorem isAssembly_of_e_s {S : Type*} [Semigroup S] [Nonempty S]
    (e s : S → S)
    (he_mul : ∀ x, x * e x = x ∧ e x * x = x)
    (he_abs : ∀ x f, x * f = x → f * x = x → e x * f = e x ∧ f * e x = e x)
    (hs_law : ∀ x, x * s x = e x ∧ s x * x = e x ∧ e (s x) = e x)
    (he_hom : ∀ x y, e (x * y) = e x * e y) :
    IsAssembly S := by
  have ha1 : HasAssemblyA1 S := fun x ↦
    ⟨e x, (he_mul x).1, (he_mul x).2, fun f hxf hfx ↦ he_abs x f hxf hfx⟩
  have he_eq : ∀ x, a1Id ha1 x = e x := fun x ↦
    (a1Id_unique ha1 (he_mul x).1 (he_mul x).2 fun f hxf hfx ↦ he_abs x f hxf hfx).symm
  refine ⟨‹Nonempty S›, ha1, fun x ↦ ⟨s x, ?_, ?_, ?_⟩, fun x y ↦ ?_⟩
  · rw [he_eq x]; exact (hs_law x).1
  · rw [he_eq x]; exact (hs_law x).2.1
  · rw [he_eq (s x), he_eq x]; exact (hs_law x).2.2
  · rw [he_eq (x * y), he_eq x, he_eq y]; exact he_hom x y

/-- Example `examples`(1a): every group `[Group G]` is an assembly with constant `e x = 1` and
`s x = x⁻¹`. -/
instance isAssembly_of_group (G : Type*) [Group G] : IsAssembly G :=
  isAssembly_of_e_s (fun _ ↦ (1 : G)) Inv.inv
    (fun x ↦ ⟨mul_one x, one_mul x⟩)
    (fun x f hxf _ ↦ by
      have hf : f = 1 := mul_left_cancel (hxf.trans (mul_one x).symm)
      subst hf; exact ⟨mul_one 1, mul_one 1⟩)
    (fun x ↦ ⟨mul_inv_cancel x, inv_mul_cancel x, rfl⟩)
    (fun _ _ ↦ (mul_one 1).symm)

@[simp]
theorem group_e_eq_one {G : Type*} [Group G] (x : G) : Assembly.e x = (1 : G) :=
  (Assembly.e_unique (mul_one x) (one_mul x) fun f hxf _ ↦ by
    have hf : f = 1 := mul_left_cancel (hxf.trans (mul_one x).symm)
    subst hf; exact ⟨mul_one 1, mul_one 1⟩).symm

@[simp]
theorem group_s_eq_inv {G : Type*} [Group G] (x : G) : Assembly.s x = x⁻¹ :=
  (Assembly.s_unique (by simp) (by simp) (by simp)).symm

/-- Example `examples`(1b): `WithZero G` (`G ∪ {0}`) is an assembly for any group `G` (`e 0 = 0`,
`e (x : G) = 1`, `s 0 = 0`, `s (x : G) = x⁻¹`). -/
instance isAssembly_withZero {G : Type*} [Group G] : IsAssembly (WithZero G) := by
  classical
  let e : WithZero G → WithZero G := fun x ↦ if x = 0 then 0 else 1
  let s : WithZero G → WithZero G := Inv.inv
  refine isAssembly_of_e_s e s ?_ ?_ ?_ ?_
  · intro x
    induction x using WithZero.recZeroCoe with
    | zero => simp [e]
    | coe g => simp [e]
  · intro x f hxf _
    induction x using WithZero.recZeroCoe with
    | zero => simp [e]
    | coe g =>
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hxf
        exact WithZero.coe_ne_zero hxf.symm
      induction f using WithZero.recZeroCoe with
      | zero => exact absurd rfl hf0
      | coe h =>
        have hgh : g * h = g := WithZero.coe_inj.mp hxf
        have hh : h = 1 := mul_left_cancel (hgh.trans (mul_one g).symm)
        subst hh
        simp [e]
  · intro x
    induction x using WithZero.recZeroCoe with
    | zero => simp [e, s]
    | coe g =>
      simp only [e, s, WithZero.coe_ne_zero, ↓reduceIte]
      refine ⟨?_, ?_, by simp⟩
      · change (g : WithZero G) * (g⁻¹ : G) = (1 : G)
        rw [← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one]
      · change ((g⁻¹ : G) : WithZero G) * g = (1 : G)
        rw [← WithZero.coe_mul, inv_mul_cancel, WithZero.coe_one]
  · intro x y
    induction x using WithZero.recZeroCoe with
    | zero => simp [e]
    | coe g =>
      induction y using WithZero.recZeroCoe with
      | zero => simp [e]
      | coe h => simp [e, ← WithZero.coe_mul]

/-- Example `examples`(1c): the multiplicative semigroup of any division ring `[DivisionRing R]`
(in particular any field) is an assembly (`e x = if x = 0 then 0 else 1`). -/
theorem isAssembly_of_divisionRing (R : Type*) [DivisionRing R] : IsAssembly R := by
  classical
  let e : R → R := fun x ↦ if x = 0 then 0 else 1
  refine isAssembly_of_e_s e Inv.inv ?_ ?_ ?_ ?_
  · intro x
    by_cases hx : x = 0 <;> simp [e, hx]
  · intro x f hxf _
    by_cases hx : x = 0
    · simp [e, hx]
    · have hf : f = 1 := by
        have h1 : x⁻¹ * (x * f) = x⁻¹ * x := congrArg (x⁻¹ * ·) hxf
        simpa [← mul_assoc, inv_mul_cancel₀ hx] using h1
      subst hf
      simp [e, hx]
  · intro x
    by_cases hx : x = 0
    · simp [e, hx]
    · have hxinv : x⁻¹ ≠ 0 := inv_ne_zero hx
      simp [e, hx, hxinv]
  · intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [e, hx, hy]

/-- Example `examples`(1d): `(ℤ, ·)` is NOT an assembly (`HasAssemblyA2` fails at `2`). -/
theorem not_isAssembly_int : ¬ IsAssembly ℤ := by
  rintro ⟨_, h1, h2, _⟩
  obtain ⟨s, h2s, _, _⟩ := h2 (2 : ℤ)
  have he2 : a1Id h1 (2 : ℤ) = 1 :=
    (a1Id_unique h1 (mul_one 2) (one_mul 2) fun f h2f _ ↦ by
      have hf : f = 1 := by omega
      subst hf
      exact ⟨mul_one 1, mul_one 1⟩).symm
  rw [he2] at h2s
  omega

end GroupsAndDivisionRings

section BandsAndLattices

/-- Example `examples`(2a): every nonempty band (`Semigroup.IsBand S`) is an assembly with
`e x = x` and `s x = x`. -/
theorem isAssembly_of_isBand {S : Type*} [Semigroup S] [Nonempty S] (hB : IsBand S) :
    IsAssembly S :=
  isAssembly_of_e_s id id
    (fun x ↦ ⟨hB x, hB x⟩)
    (fun _ _ hxf hfx ↦ ⟨hxf, hfx⟩)
    (fun x ↦ ⟨hB x, hB x, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Example `examples`(2b): a nontrivial group is NOT a band. -/
theorem not_isBand_of_nontrivial_group (G : Type*) [Group G] [Nontrivial G] : ¬ IsBand G := by
  intro hB
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (mul_left_cancel (hB g |>.trans (mul_one g).symm))

/-- Example `examples`(2c): `(Set α, ∩)` wrapped via `SetCapSemigroup` (`∩` multiplication) is a
commutative band (semilattice), hence an assembly. -/
@[ext]
structure SetCapSemigroup (α : Type*) where
  /-- Underlying subset of `α`. -/
  carrier : Set α

namespace SetCapSemigroup

instance {α : Type*} : Semigroup (SetCapSemigroup α) where
  mul A B := ⟨A.carrier ∩ B.carrier⟩
  mul_assoc A B C := SetCapSemigroup.ext (Set.inter_assoc A.carrier B.carrier C.carrier)

instance {α : Type*} : CommSemigroup (SetCapSemigroup α) where
  mul_comm A B := SetCapSemigroup.ext (Set.inter_comm A.carrier B.carrier)

instance {α : Type*} : Nonempty (SetCapSemigroup α) := ⟨⟨∅⟩⟩

theorem isBand (α : Type*) : IsBand (SetCapSemigroup α) :=
  fun A ↦ SetCapSemigroup.ext (Set.inter_self A.carrier)

instance {α : Type*} : IsAssembly (SetCapSemigroup α) :=
  isAssembly_of_isBand (isBand α)

end SetCapSemigroup

/-- Example `examples`(2d): `(Set α, ∪)` wrapped via `SetCupSemigroup` (`∪` multiplication) is a
commutative band (semilattice), hence an assembly. -/
@[ext]
structure SetCupSemigroup (α : Type*) where
  /-- Underlying subset of `α`. -/
  carrier : Set α

namespace SetCupSemigroup

instance {α : Type*} : Semigroup (SetCupSemigroup α) where
  mul A B := ⟨A.carrier ∪ B.carrier⟩
  mul_assoc A B C := SetCupSemigroup.ext (Set.union_assoc A.carrier B.carrier C.carrier)

instance {α : Type*} : CommSemigroup (SetCupSemigroup α) where
  mul_comm A B := SetCupSemigroup.ext (Set.union_comm A.carrier B.carrier)

instance {α : Type*} : Nonempty (SetCupSemigroup α) := ⟨⟨∅⟩⟩

theorem isBand (α : Type*) : IsBand (SetCupSemigroup α) :=
  fun A ↦ SetCupSemigroup.ext (Set.union_self A.carrier)

instance {α : Type*} : IsAssembly (SetCupSemigroup α) :=
  isAssembly_of_isBand (isBand α)

end SetCupSemigroup

/-- Wrapper equipping any `LinearOrder α` with `min`/`inf` multiplication `x * y = min x y`. -/
@[ext]
structure InfSemigroup (α : Type*) where
  /-- Underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace InfSemigroup

instance {α : Type*} [LinearOrder α] : Semigroup (InfSemigroup α) where
  mul x y := ⟨min x.val y.val⟩
  mul_assoc x y z := InfSemigroup.ext (min_assoc x.val y.val z.val)

instance {α : Type*} [LinearOrder α] : CommSemigroup (InfSemigroup α) where
  mul_comm x y := InfSemigroup.ext (min_comm x.val y.val)

instance {α : Type*} [Nonempty α] : Nonempty (InfSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

instance {α : Type*} [Nontrivial α] : Nontrivial (InfSemigroup α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg val h)⟩⟩

/-- Example `examples`(3a): any nonempty linearly ordered type equipped with `min` is a strong
assembly with `e(x) = x = s(x)`. -/
theorem isBand {α : Type*} [LinearOrder α] : IsBand (InfSemigroup α) :=
  fun x ↦ InfSemigroup.ext (min_self x.val)

instance instIsAssembly {α : Type*} [LinearOrder α] [Nonempty α] :
    IsAssembly (InfSemigroup α) :=
  isAssembly_of_isBand isBand

@[simp]
theorem e_eq {α : Type*} [LinearOrder α] [Nonempty α] (x : InfSemigroup α) :
    Assembly.e x = x :=
  Assembly.e_eq_self_of_idem (isBand x)

@[simp]
theorem s_eq {α : Type*} [LinearOrder α] [Nonempty α] (x : InfSemigroup α) :
    Assembly.s x = x :=
  (Assembly.s_unique (by rw [e_eq]; exact isBand x) (by rw [e_eq]; exact isBand x)
    (by simp)).symm

theorem isStrongAssembly {α : Type*} [LinearOrder α] [Nonempty α] :
    Assembly.IsStrongAssembly (InfSemigroup α) := by
  intro x y
  simp only [e_eq]
  rcases min_choice x.val y.val with h | h
  · left; exact InfSemigroup.ext h
  · right; exact InfSemigroup.ext h

end InfSemigroup

/-- Wrapper equipping any `LinearOrder α` with `max`/`sup` multiplication `x * y = max x y`, used
for ordinals `< α` under `∪` (`⊔`) in Example `examples`(3b). -/
@[ext]
structure SupSemigroup (α : Type*) where
  /-- Underlying element of `α`. -/
  val : α
  deriving DecidableEq

namespace SupSemigroup

instance {α : Type*} [LinearOrder α] : Semigroup (SupSemigroup α) where
  mul x y := ⟨max x.val y.val⟩
  mul_assoc x y z := SupSemigroup.ext (max_assoc x.val y.val z.val)

instance {α : Type*} [Nonempty α] : Nonempty (SupSemigroup α) :=
  Nonempty.map mk ‹Nonempty α›

theorem isBand {α : Type*} [LinearOrder α] : IsBand (SupSemigroup α) :=
  fun x ↦ SupSemigroup.ext (max_self x.val)

instance instIsAssembly {α : Type*} [LinearOrder α] [Nonempty α] :
    IsAssembly (SupSemigroup α) :=
  isAssembly_of_isBand isBand

@[simp]
theorem e_eq {α : Type*} [LinearOrder α] [Nonempty α] (x : SupSemigroup α) :
    Assembly.e x = x :=
  Assembly.e_eq_self_of_idem (isBand x)

theorem isStrongAssembly {α : Type*} [LinearOrder α] [Nonempty α] :
    Assembly.IsStrongAssembly (SupSemigroup α) := by
  intro x y
  simp only [e_eq]
  rcases max_choice x.val y.val with h | h
  · left; exact SupSemigroup.ext h
  · right; exact SupSemigroup.ext h

end SupSemigroup

/-- Example `examples`(3b): for any ordinal `α > 0`, `{β : Ordinal // β < α}` under `max` (`∪`)
is a strong assembly. -/
theorem isStrongAssembly_ordinalIio {α : Ordinal} (hα : 0 < α) :
    let _ : Nonempty {β : Ordinal // β < α} := ⟨⟨0, hα⟩⟩
    Assembly.IsStrongAssembly (SupSemigroup {β : Ordinal // β < α}) := by
  let _ : Nonempty {β : Ordinal // β < α} := ⟨⟨0, hα⟩⟩
  exact SupSemigroup.isStrongAssembly

/-- Example `examples`(4a): the Cartesian product `(i : ι) → A i` of any family of assemblies is an
assembly under pointwise multiplication. -/
instance instPiAssembly {ι : Type*} {A : ι → Type*}
    [∀ i, Semigroup (A i)] [∀ i, IsAssembly (A i)] :
    IsAssembly (∀ i, A i) := by
  have hne : Nonempty (∀ i, A i) := ⟨fun i ↦ (Assembly.nonempty (A i)).some⟩
  let e : (∀ i, A i) → (∀ i, A i) := fun f i ↦ Assembly.e (f i)
  let s : (∀ i, A i) → (∀ i, A i) := fun f i ↦ Assembly.s (f i)
  refine @isAssembly_of_e_s (∀ i, A i) _ hne e s ?_ ?_ ?_ ?_
  · intro x
    exact ⟨funext fun i ↦ Assembly.mul_e (x i), funext fun i ↦ Assembly.e_mul (x i)⟩
  · intro x f hxf hfx
    exact ⟨funext fun i ↦ (Assembly.e_absorb (congrFun hxf i) (congrFun hfx i)).1,
      funext fun i ↦ (Assembly.e_absorb (congrFun hxf i) (congrFun hfx i)).2⟩
  · intro x
    exact ⟨funext fun i ↦ Assembly.mul_s (x i), funext fun i ↦ Assembly.s_mul (x i),
      funext fun i ↦ Assembly.e_s (x i)⟩
  · intro x y
    exact funext fun i ↦ Assembly.e_mul_eq (x i) (y i)

/-- Example `examples`(4b): `InfSemigroup Bool × InfSemigroup Bool` is an assembly (product of
strong assemblies) which is NOT strong. -/
theorem not_isStrongAssembly_prod_bool :
    ¬ Assembly.IsStrongAssembly (InfSemigroup Bool × InfSemigroup Bool) := by
  intro hS
  have h := hS (⟨false⟩, ⟨true⟩) (⟨true⟩, ⟨false⟩)
  simp only [prod_e, InfSemigroup.e_eq] at h
  rcases h with h | h
  · have := congrArg (fun p : InfSemigroup Bool × InfSemigroup Bool ↦ p.2.val) h
    simp only at this
    change min true false = true at this
    revert this; decide
  · have := congrArg (fun p : InfSemigroup Bool × InfSemigroup Bool ↦ p.1.val) h
    simp only at this
    change min false true = true at this
    revert this; decide

end BandsAndLattices

section Example24AndLeftZero

/-- Matrix `A = !![1, 0; 0, 0]` over `ℚ` for Example 2.4. -/
def matA : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

/-- Matrix `M = !![0, 1; 0, 1]` over `ℚ` for Example 2.4. -/
def matM : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 1]

/-- Example 2.4: matrices `A = !![1, 0; 0, 0]` and `M = !![0, 1; 0, 1]` over `ℚ` satisfy
`A^2 = A`, `M^2 = M`, `MA = 0`, and `S = {0, A, M, AM}` is a `4`-element subsemigroup whose
idempotents `{0, A, M}` are not closed under multiplication (`AM ∉ {0, A, M}`). -/
theorem example24_matrix_idempotents_not_closed :
    matA * matA = matA ∧ matM * matM = matM ∧ matM * matA = 0 ∧
      (matA * matM) * (matA * matM) ≠ matA * matM ∧
      ∀ X ∈ ({0, matA, matM, matA * matM} : Set (Matrix (Fin 2) (Fin 2) ℚ)),
        ∀ Y ∈ ({0, matA, matM, matA * matM} : Set (Matrix (Fin 2) (Fin 2) ℚ)),
          X * Y ∈ ({0, matA, matM, matA * matM} : Set (Matrix (Fin 2) (Fin 2) ℚ)) := by
  have hAA : matA * matA = matA := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA, Matrix.mul_apply]
  have hMM : matM * matM = matM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matM, Matrix.mul_apply]
  have hMA : matM * matA = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matA, matM, Matrix.mul_apply]
  have hAM_not_idem : (matA * matM) * (matA * matM) ≠ matA * matM := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [matA, matM, Matrix.mul_apply, Fin.sum_univ_two] at this
  have hAMA : (matA * matM) * matA = 0 := by rw [mul_assoc, hMA, mul_zero]
  have hAMM : (matA * matM) * matM = matA * matM := by rw [mul_assoc, hMM]
  refine ⟨hAA, hMM, hMA, hAM_not_idem, ?_⟩
  intro X hX Y hY
  rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
    simp [hAA, hMM, hMA, hAMA, hAMM, ← mul_assoc]

/-- Example 2.8: any nonempty left-zero semigroup `LeftZeroSemigroup α` is a band, hence an
assembly (`e x = x = s x`). When `[Nontrivial α]`, it has distinct idempotents that do not
commute (`x * y ≠ y * x`). -/
instance instIsAssembly_leftZeroSemigroup (α : Type*) [Nonempty α] :
    IsAssembly (LeftZeroSemigroup α) :=
  isAssembly_of_isBand (fun x ↦ (LeftZeroSemigroup.isLeftZeroSemigroup α x x))

@[simp]
theorem leftZeroSemigroup_e {α : Type*} [Nonempty α] (x : LeftZeroSemigroup α) :
    Assembly.e x = x :=
  Assembly.e_eq_self_of_idem (LeftZeroSemigroup.mul_eq x x)

theorem leftZeroSemigroup_bool_noncomm_idem :
    (⟨false⟩ : LeftZeroSemigroup Bool) ∈ idempotents (LeftZeroSemigroup Bool) ∧
      (⟨true⟩ : LeftZeroSemigroup Bool) ∈ idempotents (LeftZeroSemigroup Bool) ∧
      (⟨false⟩ : LeftZeroSemigroup Bool) * ⟨true⟩ ≠ ⟨true⟩ * ⟨false⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  decide

end Example24AndLeftZero

section NormalCosetAssembly

open scoped Pointwise

/-- A coset element in `PowerSemigroup G` belonging to the normal coset assembly `𝒜(G)`
(Example 2.9): a subset of the form `(g • (N : Set G))` for some `g : G` and normal subgroup
`N ⊴ G`. -/
@[expose]
def IsNormalCoset {G : Type*} [Group G] (X : PowerSemigroup G) : Prop :=
  ∃ (g : G) (N : Subgroup G), N.Normal ∧ (X : Set G) = g • (N : Set G)

lemma isNormalCoset_def {G : Type*} [Group G] (X : PowerSemigroup G) :
    IsNormalCoset X = ∃ (g : G) (N : Subgroup G), N.Normal ∧ (X : Set G) = g • (N : Set G) := rfl

@[simp]
theorem mem_isNormalCoset_iff {G : Type*} [Group G] {X : PowerSemigroup G} :
    IsNormalCoset X ↔ ∃ (g : G) (N : Subgroup G), N.Normal ∧ (X : Set G) = g • (N : Set G) :=
  Iff.rfl

/-- Canonical element `gN` in `PowerSemigroup G`. -/
@[expose]
def normalCosetElem {G : Type*} [Group G] (g : G) (N : Subgroup G) : PowerSemigroup G :=
  ⟨g • (N : Set G), ⟨g, 1, N.one_mem, mul_one g⟩⟩

@[simp]
theorem coe_normalCosetElem {G : Type*} [Group G] (g : G) (N : Subgroup G) :
    (normalCosetElem g N : Set G) = g • (N : Set G) := rfl

theorem isNormalCoset_normalCosetElem {G : Type*} [Group G] (g : G) (N : Subgroup G)
    [N.Normal] : IsNormalCoset (normalCosetElem g N) :=
  ⟨g, N, inferInstance, rfl⟩

/-- Key formula in Example 2.9: `(g₁ • N₁) * (g₂ • N₂) = (g₁ * g₂) • (N₁ ⊔ N₂)` in
`PowerSemigroup G` when `N₁, N₂ ⊴ G` (since `N₁ * N₂ = (N₁ ⊔ N₂ : Subgroup G)` for normal
subgroups, and `g₂⁻¹ * N₁ * g₂ = N₁`). -/
theorem normalCosetElem_mul {G : Type*} [Group G] (g₁ g₂ : G) (N₁ N₂ : Subgroup G)
    [hN1 : N₁.Normal] [N₂.Normal] :
    normalCosetElem g₁ N₁ * normalCosetElem g₂ N₂ = normalCosetElem (g₁ * g₂) (N₁ ⊔ N₂) := by
  ext z
  simp only [PowerSemigroup.mem_mul]
  change (∃ x ∈ g₁ • (N₁ : Set G), ∃ y ∈ g₂ • (N₂ : Set G), x * y = z) ↔
    z ∈ (g₁ * g₂) • ((N₁ ⊔ N₂ : Subgroup G) : Set G)
  constructor
  · rintro ⟨_, ⟨n₁, hn1, rfl⟩, _, ⟨n₂, hn2, rfl⟩, rfl⟩
    refine ⟨(g₂⁻¹ * n₁ * g₂) * n₂, Subgroup.mul_mem _
      (Subgroup.mem_sup_left (hN1.conj_mem' n₁ hn1 g₂)) (Subgroup.mem_sup_right hn2), ?_⟩
    simp only [smul_eq_mul]
    group
  · rintro ⟨n, hn, rfl⟩
    have hn' : n ∈ ((N₁ : Set G) * (N₂ : Set G)) := by
      change n ∈ (↑(N₁ ⊔ N₂) : Set G) at hn
      rwa [Subgroup.mul_normal N₁ N₂] at hn
    rcases Set.mem_mul.mp hn' with ⟨n₁, hn1, n₂, hn2, rfl⟩
    refine ⟨g₁ * (g₂ * n₁ * g₂⁻¹), ⟨g₂ * n₁ * g₂⁻¹, hN1.conj_mem n₁ hn1 g₂, rfl⟩,
      g₂ * n₂, ⟨n₂, hn2, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    group

/-- Normal cosets form a `Subsemigroup (PowerSemigroup G)` (hence `NormalCosetSemigroup G` as its
carrier subtype). -/
def normalCosetSubsemigroup (G : Type*) [Group G] : Subsemigroup (PowerSemigroup G) where
  carrier := {X : PowerSemigroup G | IsNormalCoset X}
  mul_mem' := by
    rintro X Y ⟨g₁, N₁, hN1, hX⟩ ⟨g₂, N₂, hN2, hY⟩
    have hX' : X = normalCosetElem g₁ N₁ := SetLike.coe_injective hX
    have hY' : Y = normalCosetElem g₂ N₂ := SetLike.coe_injective hY
    rw [hX', hY', normalCosetElem_mul]
    exact ⟨g₁ * g₂, N₁ ⊔ N₂, inferInstance, rfl⟩

/-- The normal coset semigroup `𝒜(G)` of Example 2.9
(`{X : PowerSemigroup G // IsNormalCoset X}`). -/
abbrev NormalCosetSemigroup (G : Type*) [Group G] : Type _ :=
  normalCosetSubsemigroup G

namespace NormalCosetSemigroup

/-- Constructor for `NormalCosetSemigroup G` from `g : G` and `[N.Normal]`. -/
def mkCoset {G : Type*} [Group G] (g : G) (N : Subgroup G) [N.Normal] :
    NormalCosetSemigroup G :=
  ⟨normalCosetElem g N, ⟨g, N, inferInstance, rfl⟩⟩

theorem mkCoset_eq_of_eq {G : Type*} [Group G] {g : G} {N₁ N₂ : Subgroup G}
    [N₁.Normal] [N₂.Normal] (hN : N₁ = N₂) :
    mkCoset g N₁ = mkCoset g N₂ := by
  subst hN; rfl

@[simp]
theorem mkCoset_mul {G : Type*} [Group G] (g₁ g₂ : G) (N₁ N₂ : Subgroup G)
    [N₁.Normal] [N₂.Normal] :
    mkCoset g₁ N₁ * mkCoset g₂ N₂ = mkCoset (g₁ * g₂) (N₁ ⊔ N₂) :=
  Subtype.ext (normalCosetElem_mul g₁ g₂ N₁ N₂)

/-- Auxiliary: if `g₁ • N₁ = g₂ • N₂`, then `N₁ = N₂`. -/
theorem subgroup_eq_of_smul_eq {G : Type*} [Group G] {g₁ g₂ : G} {N₁ N₂ : Subgroup G}
    (h : g₁ • (N₁ : Set G) = g₂ • (N₂ : Set G)) : N₁ = N₂ := by
  have hg₁ : g₁ ∈ g₂ • (N₂ : Set G) := h ▸ ⟨1, N₁.one_mem, mul_one g₁⟩
  rcases Set.mem_smul_set.mp hg₁ with ⟨n₂, hn₂, hn₂_eq⟩
  have hg₂ : g₂ ∈ g₁ • (N₁ : Set G) := h.symm ▸ ⟨1, N₂.one_mem, mul_one g₂⟩
  rcases Set.mem_smul_set.mp hg₂ with ⟨n₁, hn₁, hn₁_eq⟩
  change g₂ * n₂ = g₁ at hn₂_eq
  change g₁ * n₁ = g₂ at hn₁_eq
  ext x
  constructor
  · intro hx
    have hxg : g₁ * x ∈ g₂ • (N₂ : Set G) := h ▸ Set.smul_mem_smul_set hx
    rcases Set.mem_smul_set.mp hxg with ⟨m, hm, hm_eq⟩
    change g₂ * m = g₁ * x at hm_eq
    have hx' : x = n₂⁻¹ * m := by
      calc
        x = g₁⁻¹ * (g₁ * x) := (inv_mul_cancel_left g₁ x).symm
        _ = g₁⁻¹ * (g₂ * m) := by rw [hm_eq]
        _ = (g₂ * n₂)⁻¹ * (g₂ * m) := by rw [← hn₂_eq]
        _ = n₂⁻¹ * m := by group
    rw [hx']
    exact N₂.mul_mem (N₂.inv_mem hn₂) hm
  · intro hx
    have hxg : g₂ * x ∈ g₁ • (N₁ : Set G) := h.symm ▸ Set.smul_mem_smul_set hx
    rcases Set.mem_smul_set.mp hxg with ⟨m, hm, hm_eq⟩
    change g₁ * m = g₂ * x at hm_eq
    have hx' : x = n₁⁻¹ * m := by
      calc
        x = g₂⁻¹ * (g₂ * x) := (inv_mul_cancel_left g₂ x).symm
        _ = g₂⁻¹ * (g₁ * m) := by rw [hm_eq]
        _ = (g₁ * n₁)⁻¹ * (g₁ * m) := by rw [← hn₁_eq]
        _ = n₁⁻¹ * m := by group
    rw [hx']
    exact N₁.mul_mem (N₁.inv_mem hn₁) hm

/-- Every element of `NormalCosetSemigroup G` admits a canonical normal subgroup representative
and group element. -/
theorem exists_rep {G : Type*} [Group G] (X : NormalCosetSemigroup G) :
    ∃ (g : G) (N : Subgroup G) (_ : N.Normal), X = mkCoset g N := by
  rcases X with ⟨X', g, N, hN, hX⟩
  exact ⟨g, N, hN, Subtype.ext (SetLike.coe_injective hX)⟩

/-- Helper lemma extracting coset set equality from equality in `NormalCosetSemigroup`. -/
private lemma smul_eq_of_mkCoset_eq {G : Type*} [Group G] {g₁ g₂ : G} {N₁ N₂ : Subgroup G}
    [N₁.Normal] [N₂.Normal] (h : mkCoset g₁ N₁ = mkCoset g₂ N₂) :
    g₁ • (N₁ : Set G) = g₂ • (N₂ : Set G) := by
  have := congrArg (fun Y : NormalCosetSemigroup G ↦ (Y.1 : Set G)) h
  simpa [mkCoset] using this

/-- Helper lemma: if `f ∈ N`, then `f • (N : Set G) = (1 : G) • (N : Set G)`. -/
private lemma smul_eq_one_smul_of_mem {G : Type*} [Group G] {f : G} {N : Subgroup G}
    (hf : f ∈ N) : f • (N : Set G) = (1 : G) • (N : Set G) := by
  ext z
  simp only [Set.mem_smul_set, smul_eq_mul, one_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨f * k, N.mul_mem hf hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨f⁻¹ * k, N.mul_mem (N.inv_mem hf) hk, by group⟩

/-- In `NormalCosetSemigroup G`, `(mkCoset g N)` has `mkCoset 1 N` as local identity and
`mkCoset g⁻¹ N` as local inverse, making `NormalCosetSemigroup G` an assembly whose idempotents
commute. -/
instance instIsAssembly {G : Type*} [Group G] : IsAssembly (NormalCosetSemigroup G) := by
  have hne : Nonempty (NormalCosetSemigroup G) := ⟨mkCoset 1 ⊥⟩
  let efn : NormalCosetSemigroup G → NormalCosetSemigroup G := fun X ↦
    let N := Classical.choose (Classical.choose_spec (exists_rep X))
    have hN := Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_rep X)))
    ⟨normalCosetElem 1 N, ⟨1, N, hN, rfl⟩⟩
  let sfn : NormalCosetSemigroup G → NormalCosetSemigroup G := fun X ↦
    let g := Classical.choose (exists_rep X)
    let N := Classical.choose (Classical.choose_spec (exists_rep X))
    have hN := Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_rep X)))
    ⟨normalCosetElem g⁻¹ N, ⟨g⁻¹, N, hN, rfl⟩⟩
  have hefn_eq : ∀ (g : G) (N : Subgroup G) [N.Normal], efn (mkCoset g N) = mkCoset 1 N := by
    intro g N hN
    dsimp [efn]
    have heq := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_rep (mkCoset g N))))
    have hset : g • (N : Set G) =
        Classical.choose (exists_rep (mkCoset g N)) •
          ((Classical.choose (Classical.choose_spec (exists_rep (mkCoset g N))) : Subgroup G) :
            Set G) := by
      have := congrArg (fun Y : NormalCosetSemigroup G ↦ (Y.1 : Set G)) heq
      simpa [mkCoset] using this
    have hNeq : N = Classical.choose (Classical.choose_spec (exists_rep (mkCoset g N))) :=
      subgroup_eq_of_smul_eq hset
    apply Subtype.ext; apply SetLike.coe_injective
    simp only [coe_normalCosetElem, ← hNeq]
    rfl
  have hsfn_eq : ∀ (g : G) (N : Subgroup G) [N.Normal], sfn (mkCoset g N) = mkCoset g⁻¹ N := by
    intro g N hN
    dsimp [sfn]
    let g' := Classical.choose (exists_rep (mkCoset g N))
    let N' := Classical.choose (Classical.choose_spec (exists_rep (mkCoset g N)))
    have hN' : N'.Normal :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_rep (mkCoset g N))))
    have heq : mkCoset g N = mkCoset g' N' := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (exists_rep (mkCoset g N))))
    have hset : g • (N : Set G) = g' • (N' : Set G) := smul_eq_of_mkCoset_eq heq
    have hNeq : N = N' := subgroup_eq_of_smul_eq hset
    have hginv : g⁻¹ • (N : Set G) = g'⁻¹ • (N' : Set G) := by
      rw [← hNeq]
      have hg1 : g' ∈ g • (N : Set G) := by
        rw [hset]
        exact ⟨1, N'.one_mem, mul_one g'⟩
      rcases Set.mem_smul_set.mp hg1 with ⟨n, hn, hn_eq⟩
      change g * n = g' at hn_eq
      ext z
      simp only [Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe]
      constructor
      · rintro ⟨m, hm, rfl⟩
        refine ⟨(g * n * g⁻¹) * m, N.mul_mem (hN.conj_mem n hn g) hm, ?_⟩
        rw [← hn_eq]; group
      · rintro ⟨m, hm, rfl⟩
        refine ⟨(g * n * g⁻¹)⁻¹ * m, N.mul_mem (N.inv_mem (hN.conj_mem n hn g)) hm, ?_⟩
        rw [← hn_eq]; group
    exact Subtype.ext (SetLike.coe_injective hginv.symm)
  refine @isAssembly_of_e_s (NormalCosetSemigroup G) _ hne efn sfn ?_ ?_ ?_ ?_
  · intro X
    rcases exists_rep X with ⟨g, N, hN, rfl⟩
    rw [hefn_eq g N, mkCoset_mul, mkCoset_mul, mul_one, one_mul]
    exact ⟨mkCoset_eq_of_eq (sup_idem N), mkCoset_eq_of_eq (sup_idem N)⟩
  · intro X F hXF hFX
    rcases exists_rep X with ⟨g, N, hN, rfl⟩
    rcases exists_rep F with ⟨f, K, hK, rfl⟩
    rw [hefn_eq g N]
    rw [mkCoset_mul] at hXF
    have hset : (g * f) • ((N ⊔ K : Subgroup G) : Set G) = g • (N : Set G) :=
      smul_eq_of_mkCoset_eq hXF
    have hN_eq : N = N ⊔ K := (subgroup_eq_of_smul_eq hset).symm
    have hK_le : K ≤ N := by rw [hN_eq]; exact le_sup_right
    have hf_mem : f ∈ N := by
      have h1 : g * f ∈ g • (N : Set G) := by
        have hg_mem : g * f ∈ (g * f) • ((N ⊔ K : Subgroup G) : Set G) :=
          ⟨1, (N ⊔ K).one_mem, mul_one _⟩
        exact hset ▸ hg_mem
      rcases Set.mem_smul_set.mp h1 with ⟨n, hn, hgn⟩
      change g * n = g * f at hgn
      exact (mul_left_cancel hgn) ▸ hn
    have hKf_eq : mkCoset 1 N * mkCoset f K = mkCoset 1 N := by
      rw [mkCoset_mul, one_mul, mkCoset_eq_of_eq (sup_of_le_left hK_le)]
      exact Subtype.ext (SetLike.coe_injective (smul_eq_one_smul_of_mem hf_mem))
    have hfK_eq : mkCoset f K * mkCoset 1 N = mkCoset 1 N := by
      rw [mkCoset_mul, mul_one, mkCoset_eq_of_eq (sup_of_le_right hK_le)]
      exact Subtype.ext (SetLike.coe_injective (smul_eq_one_smul_of_mem hf_mem))
    exact ⟨hKf_eq, hfK_eq⟩
  · intro X
    rcases exists_rep X with ⟨g, N, hN, rfl⟩
    rw [hsfn_eq g N, hefn_eq g N, hefn_eq g⁻¹ N, mkCoset_mul, mkCoset_mul,
      mul_inv_cancel, inv_mul_cancel]
    exact ⟨mkCoset_eq_of_eq (sup_idem N), mkCoset_eq_of_eq (sup_idem N), rfl⟩
  · intro X Y
    rcases exists_rep X with ⟨g₁, N₁, hN1, rfl⟩
    rcases exists_rep Y with ⟨g₂, N₂, hN2, rfl⟩
    rw [mkCoset_mul, hefn_eq (g₁ * g₂) (N₁ ⊔ N₂), hefn_eq g₁ N₁, hefn_eq g₂ N₂,
      mkCoset_mul, one_mul]

@[simp]
theorem e_mkCoset {G : Type*} [Group G] (g : G) (N : Subgroup G) [N.Normal] :
    Assembly.e (mkCoset g N) = mkCoset 1 N := by
  refine (Assembly.e_unique (by rw [mkCoset_mul, mul_one]; exact mkCoset_eq_of_eq (sup_idem N))
    (by rw [mkCoset_mul, one_mul]; exact mkCoset_eq_of_eq (sup_idem N)) fun F hXF _ ↦ ?_).symm
  rcases exists_rep F with ⟨f, K, hK, rfl⟩
  rw [mkCoset_mul] at hXF
  have hset : (g * f) • ((N ⊔ K : Subgroup G) : Set G) = g • (N : Set G) :=
    smul_eq_of_mkCoset_eq hXF
  have hN_eq : N = N ⊔ K := (subgroup_eq_of_smul_eq hset).symm
  have hK_le : K ≤ N := by rw [hN_eq]; exact le_sup_right
  have hf_mem : f ∈ N := by
    have h1 : g * f ∈ g • (N : Set G) := by
      have hg_mem : g * f ∈ (g * f) • ((N ⊔ K : Subgroup G) : Set G) :=
        ⟨1, (N ⊔ K).one_mem, mul_one _⟩
      exact hset ▸ hg_mem
    rcases Set.mem_smul_set.mp h1 with ⟨n, hn, hgn⟩
    change g * n = g * f at hgn
    exact (mul_left_cancel hgn) ▸ hn
  have hL : mkCoset 1 N * mkCoset f K = mkCoset 1 N := by
    rw [mkCoset_mul, one_mul, mkCoset_eq_of_eq (sup_of_le_left hK_le)]
    exact Subtype.ext (SetLike.coe_injective (smul_eq_one_smul_of_mem hf_mem))
  have hR : mkCoset f K * mkCoset 1 N = mkCoset 1 N := by
    rw [mkCoset_mul, mul_one, mkCoset_eq_of_eq (sup_of_le_right hK_le)]
    exact Subtype.ext (SetLike.coe_injective (smul_eq_one_smul_of_mem hf_mem))
  exact ⟨hL, hR⟩

@[simp]
theorem s_mkCoset {G : Type*} [Group G] (g : G) (N : Subgroup G) [N.Normal] :
    Assembly.s (mkCoset g N) = mkCoset g⁻¹ N := by
  refine (Assembly.s_unique ?_ ?_ ?_).symm
  · rw [e_mkCoset, mkCoset_mul, mul_inv_cancel]; exact mkCoset_eq_of_eq (sup_idem N)
  · rw [e_mkCoset, mkCoset_mul, inv_mul_cancel]; exact mkCoset_eq_of_eq (sup_idem N)
  · rw [e_mkCoset, e_mkCoset]

/-- Idempotents in `NormalCosetSemigroup G` commute: `e₁ * e₂ = e₂ * e₁`. -/
theorem idem_comm {G : Type*} [Group G] (e₁ e₂ : NormalCosetSemigroup G)
    (he₁ : e₁ ∈ idempotents (NormalCosetSemigroup G))
    (he₂ : e₂ ∈ idempotents (NormalCosetSemigroup G)) : e₁ * e₂ = e₂ * e₁ := by
  rw [← Assembly.e_eq_self_of_idem he₁, ← Assembly.e_eq_self_of_idem he₂]
  rcases exists_rep e₁ with ⟨g₁, N₁, hN1, rfl⟩
  rcases exists_rep e₂ with ⟨g₂, N₂, hN2, rfl⟩
  rw [e_mkCoset, e_mkCoset, mkCoset_mul, mkCoset_mul]
  exact mkCoset_eq_of_eq (sup_comm N₁ N₂)

/-- Lattice of normal subgroups `N(G)` equipped with `⊔` (join), forming the semilattice of
idempotents of `𝒜(G)` (Example 2.9 & Example 4.2(7)). -/
@[ext]
structure NormalSubgroupJoin (G : Type*) [Group G] where
  /-- Underlying normal subgroup of `G`. -/
  sub : Subgroup G
  normal : sub.Normal

attribute [instance] NormalSubgroupJoin.normal

namespace NormalSubgroupJoin

instance {G : Type*} [Group G] : Semigroup (NormalSubgroupJoin G) where
  mul N₁ N₂ := ⟨N₁.sub ⊔ N₂.sub, inferInstance⟩
  mul_assoc N₁ N₂ N₃ := NormalSubgroupJoin.ext (sup_assoc N₁.sub N₂.sub N₃.sub)

instance {G : Type*} [Group G] : CommSemigroup (NormalSubgroupJoin G) where
  mul_comm N₁ N₂ := NormalSubgroupJoin.ext (sup_comm N₁.sub N₂.sub)

instance {G : Type*} [Group G] : Nonempty (NormalSubgroupJoin G) :=
  ⟨⟨⊥, inferInstance⟩⟩

theorem isBand (G : Type*) [Group G] : IsBand (NormalSubgroupJoin G) :=
  fun N ↦ NormalSubgroupJoin.ext (sup_idem N.sub)

instance {G : Type*} [Group G] : IsAssembly (NormalSubgroupJoin G) :=
  isAssembly_of_isBand (isBand G)

end NormalSubgroupJoin

/-- Example 4.2(7): the natural map `(g, N) ↦ gN` from `G × NormalSubgroupJoin G` to
`NormalCosetSemigroup G` is a surjective semigroup homomorphism (not injective when `G ≠ 1`). -/
def prodToNormalCosetHom (G : Type*) [Group G] :
    G × NormalSubgroupJoin G →ₙ* NormalCosetSemigroup G where
  toFun p := mkCoset p.1 p.2.sub
  map_mul' p q := by rw [Prod.mul_def]; exact (mkCoset_mul p.1 q.1 p.2.sub q.2.sub).symm

theorem prodToNormalCosetHom_surjective (G : Type*) [Group G] :
    Function.Surjective (prodToNormalCosetHom G) := by
  intro X
  rcases exists_rep X with ⟨g, N, hN, rfl⟩
  exact ⟨(g, ⟨N, hN⟩), rfl⟩

/-- Example 4.7 applied to `𝒜(G)`: `mkCoset 1 ⊤` is the top idempotent of `𝒜(G)` with trivial
Clifford component `{mkCoset 1 ⊤}`, so every homomorphism `𝒜(G) →ₙ* H` into a group `H` is
trivial. -/
theorem hom_to_group_trivial {G H : Type*} [Group G] [Group H]
    (φ : NormalCosetSemigroup G →ₙ* H) (X : NormalCosetSemigroup G) :
    φ X = 1 := by
  refine trivial_hom_to_group_of_top_trivial φ (m := mkCoset 1 ⊤) ?_ ?_ ?_ X
  · change mkCoset 1 (⊤ : Subgroup G) * mkCoset 1 ⊤ = mkCoset 1 ⊤
    rw [mkCoset_mul, mul_one]; exact mkCoset_eq_of_eq (sup_idem (⊤ : Subgroup G))
  · intro E hE
    rcases exists_rep E with ⟨g, N, hN, rfl⟩
    have hE' : mkCoset g N = mkCoset 1 N :=
      (Assembly.e_eq_self_of_idem hE).symm.trans (e_mkCoset g N)
    rw [hE', mkCoset_mul, mkCoset_mul, one_mul]
    exact ⟨mkCoset_eq_of_eq (sup_of_le_right le_top),
      mkCoset_eq_of_eq (sup_of_le_left le_top)⟩
  · intro Y hY
    change Assembly.e Y = mkCoset 1 (⊤ : Subgroup G) at hY
    rcases exists_rep Y with ⟨g, N, hN, rfl⟩
    rw [e_mkCoset] at hY
    have hNeq : N = ⊤ := subgroup_eq_of_smul_eq (smul_eq_of_mkCoset_eq hY)
    subst hNeq
    apply Subtype.ext; apply SetLike.coe_injective
    change g • ((⊤ : Subgroup G) : Set G) = (1 : G) • ((⊤ : Subgroup G) : Set G)
    ext z
    simp

/-- Auxiliary bijection between subgroups of a finite cyclic group `G` and divisors of
`Fintype.card G`. -/
private noncomputable def cyclicSubgroupEquivDivisors {G : Type*} [Group G] [Fintype G]
    (hcyc : IsCyclic G) : Subgroup G ≃ {d : ℕ // d ∣ Fintype.card G} := by
  classical
  have hg : ∃ g : G, Subgroup.zpowers g = ⊤ :=
    isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  let g := Classical.choose hg
  have hgen : Subgroup.zpowers g = ⊤ := Classical.choose_spec hg
  have hord : orderOf g = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.card_top, ← hgen, Nat.card_zpowers]
  let f : Subgroup G → {d : ℕ // d ∣ Fintype.card G} := fun N ↦
    ⟨Nat.card N, Nat.card_eq_fintype_card (α := G) ▸ Subgroup.card_subgroup_dvd_card N⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro N₁ N₂ hN
    have hcard : Nat.card N₁ = Nat.card N₂ := congrArg Subtype.val hN
    exact hcyc.subgroup_eq_iff_card_eq.mpr hcard
  · rintro ⟨d, hd⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
    have hdiv_pos : 0 < Fintype.card G / d := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hd) hd_pos
    refine ⟨Subgroup.zpowers (g ^ (Fintype.card G / d)), Subtype.ext ?_⟩
    dsimp [f]
    rw [Nat.card_zpowers, orderOf_pow, hord]
    have hgcd : (Fintype.card G).gcd (Fintype.card G / d) = Fintype.card G / d :=
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)
    rw [hgcd, Nat.div_div_self hd (Fintype.card_pos.ne')]

/-- Example 2.9 cardinality formula when `G` is cyclic of prime-power order `p^n`:
`Nat.card (G × NormalSubgroupJoin G) = (n + 1) * p^n`. -/
theorem nat_card_prod_cyclic_primePow {G : Type*} [Group G] [Fintype G]
    (hcyc : IsCyclic G) {p n : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card G = p ^ n) :
    Nat.card (G × NormalSubgroupJoin G) = (n + 1) * p ^ n := by
  classical
  have hnorm : ∀ N : Subgroup G, N.Normal := fun N ↦
    ⟨fun n hn g ↦ by
      have hm : g * n = n * g := hcyc.commGroup.mul_comm g n
      rw [hm, mul_inv_cancel_right]
      exact hn⟩
  let eSub : Subgroup G ≃ {d : ℕ // d ∣ p ^ n} :=
    (cyclicSubgroupEquivDivisors hcyc).trans (Equiv.subtypeEquivRight (by simp [hcard]))
  have heq : Nonempty (NormalSubgroupJoin G ≃ {d : ℕ // d ∣ p ^ n}) := by
    refine ⟨?_⟩
    let f : NormalSubgroupJoin G → Subgroup G := fun N ↦ N.sub
    have hf_bij : Function.Bijective f :=
      ⟨fun a b h ↦ NormalSubgroupJoin.ext h, fun N ↦ ⟨⟨N, hnorm N⟩, rfl⟩⟩
    exact (Equiv.ofBijective f hf_bij).trans eSub
  rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard]
  have hN_card : Nat.card (NormalSubgroupJoin G) = n + 1 := by
    obtain ⟨e⟩ := heq
    have : Finite {d : ℕ // d ∣ p ^ n} :=
      Finite.of_equiv (Nat.divisors (p ^ n))
        ⟨fun d ↦ ⟨d.1, Nat.dvd_of_mem_divisors d.2⟩,
         fun d ↦ ⟨d.1, Nat.mem_divisors.mpr ⟨d.2, pow_ne_zero n hp.ne_zero⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    let : Fintype {d : ℕ // d ∣ p ^ n} := Fintype.ofFinite _
    have eDiv : {d : ℕ // d ∣ p ^ n} ≃ Nat.divisors (p ^ n) :=
      ⟨fun d ↦ ⟨d.1, Nat.mem_divisors.mpr ⟨d.2, pow_ne_zero n hp.ne_zero⟩⟩,
       fun d ↦ ⟨d.1, Nat.dvd_of_mem_divisors d.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr (e.trans eDiv), Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  rw [hN_card, mul_comm]

/-- Example 2.9 cardinality formula when `G` is cyclic of prime-power order `p^n`:
`Nat.card (NormalCosetSemigroup G) = ∑ k ∈ Finset.range (n + 1), p ^ k`. -/
theorem nat_card_normalCosetSemigroup_cyclic_primePow {G : Type*} [Group G] [Fintype G]
    (hcyc : IsCyclic G) {p n : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card G = p ^ n) :
    Nat.card (NormalCosetSemigroup G) = ∑ k ∈ Finset.range (n + 1), p ^ k := by
  classical
  have hnorm : ∀ N : Subgroup G, N.Normal := fun N ↦
    ⟨fun n hn g ↦ by
      have hm : g * n = n * g := hcyc.commGroup.mul_comm g n
      rw [hm, mul_inv_cancel_right]
      exact hn⟩
  let _ := hnorm
  let σ : (Σ N : Subgroup G, G ⧸ N) → NormalCosetSemigroup G := fun ⟨N, q⟩ ↦
    Quotient.liftOn' q (fun g ↦ mkCoset g N) fun g₁ g₂ hrel ↦ by
      apply Subtype.ext; apply SetLike.coe_injective
      change g₁ • (N : Set G) = g₂ • (N : Set G)
      ext z
      simp only [Set.mem_smul_set, smul_eq_mul]
      rw [QuotientGroup.leftRel_apply] at hrel
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(g₁⁻¹ * g₂)⁻¹ * m, N.mul_mem (N.inv_mem hrel) hm, by group⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨(g₁⁻¹ * g₂) * m, N.mul_mem hrel hm, by group⟩
  have hbij : Function.Bijective σ := by
    constructor
    · rintro ⟨N₁, q₁⟩ ⟨N₂, q₂⟩ h
      rcases Quotient.exists_rep q₁ with ⟨g₁, rfl⟩
      rcases Quotient.exists_rep q₂ with ⟨g₂, rfl⟩
      have hset : g₁ • (N₁ : Set G) = g₂ • (N₂ : Set G) := by
        have := congrArg (fun Y : NormalCosetSemigroup G ↦ (Y.1 : Set G)) h
        simpa [σ, mkCoset] using this
      have hNeq : N₁ = N₂ := subgroup_eq_of_smul_eq hset
      subst hNeq
      have hg₂ : g₂ ∈ g₁ • (N₁ : Set G) := by
        rw [hset]
        exact ⟨1, SetLike.mem_coe.mpr N₁.one_mem, mul_one g₂⟩
      rcases Set.mem_smul_set.mp hg₂ with ⟨m, hm, hm_eq⟩
      change g₁ * m = g₂ at hm_eq
      have hq : (QuotientGroup.mk g₁ : G ⧸ N₁) = QuotientGroup.mk g₂ := by
        rw [QuotientGroup.eq]
        have hinv : g₁⁻¹ * g₂ = m := by rw [← hm_eq, inv_mul_cancel_left]
        rw [hinv]
        exact hm
      exact Sigma.ext rfl (heq_of_eq hq)
    · intro X
      rcases exists_rep X with ⟨g, N, _, rfl⟩
      exact ⟨⟨N, QuotientGroup.mk g⟩, rfl⟩
  let eSub : Subgroup G ≃ {d : ℕ // d ∣ p ^ n} :=
    (cyclicSubgroupEquivDivisors hcyc).trans (Equiv.subtypeEquivRight (by simp [hcard]))
  let eDiv : {d : ℕ // d ∣ p ^ n} ≃ Nat.divisors (p ^ n) :=
    ⟨fun d ↦ ⟨d.1, Nat.mem_divisors.mpr ⟨d.2, pow_ne_zero n hp.ne_zero⟩⟩,
     fun d ↦ ⟨d.1, Nat.dvd_of_mem_divisors d.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eSubDiv : Subgroup G ≃ Nat.divisors (p ^ n) := eSub.trans eDiv
  have : Fintype (Subgroup G) := Fintype.ofEquiv _ eSubDiv.symm
  have : ∀ N : Subgroup G, Fintype (G ⧸ N) := fun N ↦ Fintype.ofFinite _
  have heqv : NormalCosetSemigroup G ≃ Σ N : Subgroup G, G ⧸ N := (Equiv.ofBijective σ hbij).symm
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard_quot : ∀ N : Subgroup G, Fintype.card (G ⧸ N) = p ^ n / (eSubDiv N).1 := by
    intro N
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hmul
    have hN : Nat.card N = (eSubDiv N).1 := rfl
    rw [hN] at hmul
    exact Nat.eq_div_of_mul_eq_left
      (fun h0 ↦ by rw [h0, mul_zero] at hmul; exact (pow_ne_zero n hp.ne_zero) hmul) hmul.symm
  calc
    (∑ N : Subgroup G, Fintype.card (G ⧸ N))
      = ∑ N : Subgroup G, p ^ n / (eSubDiv N).1 := Finset.sum_congr rfl fun N _ ↦ hcard_quot N
    _ = ∑ d : Nat.divisors (p ^ n), p ^ n / d.1 :=
      Equiv.sum_comp eSubDiv (fun d : Nat.divisors (p ^ n) ↦ p ^ n / d.1)
    _ = ∑ d ∈ Nat.divisors (p ^ n), p ^ n / d := Finset.sum_coe_sort (Nat.divisors (p ^ n)) _
    _ = ∑ d ∈ Nat.divisors (p ^ n), d := Nat.sum_div_divisors (p ^ n) (fun x ↦ x)
    _ = ∑ k ∈ Finset.range (n + 1), p ^ k := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp

/-- Example 2.2(6): the quotient class `𝒬` of all cosets of convex subgroups of a linearly
ordered abelian group `F` (in particular an ordered field) inside
`NormalCosetSemigroup (Multiplicative F)`. -/
@[expose]
def convexCosetSet (F : Type*) [AddCommGroup F] [LinearOrder F] :
    Set (NormalCosetSemigroup (Multiplicative F)) :=
  {X | ∃ (g : Multiplicative F) (H : TauCeti.ConvexSubgroup (Multiplicative F)),
    X = mkCoset g H.toSubgroup}

lemma convexCosetSet_def (F : Type*) [AddCommGroup F] [LinearOrder F] :
    convexCosetSet F =
      {X | ∃ (g : Multiplicative F) (H : TauCeti.ConvexSubgroup (Multiplicative F)),
        X = mkCoset g H.toSubgroup} := rfl

@[simp]
theorem mem_convexCosetSet_iff {F : Type*} [AddCommGroup F] [LinearOrder F]
    {X : NormalCosetSemigroup (Multiplicative F)} :
    X ∈ convexCosetSet F ↔
      ∃ (g : Multiplicative F) (H : TauCeti.ConvexSubgroup (Multiplicative F)),
        X = mkCoset g H.toSubgroup :=
  Iff.rfl

/-- Example 2.2(6) (subassembly property): `convexCosetSet F` is a subassembly of
`NormalCosetSemigroup (Multiplicative F)` because convex subgroups are linearly ordered by
inclusion (`TauCeti.ConvexSubgroup.le_total`). -/
theorem isSubassembly_convexCosetSet (F : Type*) [AddCommGroup F] [LinearOrder F]
    [IsOrderedAddMonoid F] :
    IsSubassembly (convexCosetSet F) := by
  refine ⟨⟨mkCoset 1 (⊥ : TauCeti.ConvexSubgroup (Multiplicative F)).toSubgroup,
    1, ⊥, rfl⟩, ?_⟩
  rintro _ ⟨g₁, H₁, rfl⟩ _ ⟨g₂, H₂, rfl⟩
  rw [s_mkCoset, mkCoset_mul]
  rcases TauCeti.ConvexSubgroup.le_total H₁ H₂ with h12 | h21
  · have hsup : H₁.toSubgroup ⊔ H₂.toSubgroup = H₂.toSubgroup :=
      sup_of_le_right h12
    exact ⟨g₁ * g₂⁻¹, H₂, mkCoset_eq_of_eq hsup⟩
  · have hsup : H₁.toSubgroup ⊔ H₂.toSubgroup = H₁.toSubgroup :=
      sup_of_le_left h21
    exact ⟨g₁ * g₂⁻¹, H₁, mkCoset_eq_of_eq hsup⟩

/-- Example 2.2(6) (strong assembly property): equipped with its induced subassembly structure,
the quotient class `(isSubassembly_convexCosetSet F).toSubsemigroup` of cosets of convex
subgroups of `F` is a strong assembly. -/
theorem isStrongAssembly_convexCosetSet (F : Type*) [AddCommGroup F] [LinearOrder F]
    [IsOrderedAddMonoid F] :
    let _ := (isSubassembly_convexCosetSet F).isAssembly
    Assembly.IsStrongAssembly (isSubassembly_convexCosetSet F).toSubsemigroup := by
  let hB := isSubassembly_convexCosetSet F
  intro _ X Y
  rcases X.2 with ⟨g₁, H₁, hX⟩
  rcases Y.2 with ⟨g₂, H₂, hY⟩
  have hXY : (X * Y).1 = mkCoset (g₁ * g₂) (H₁.toSubgroup ⊔ H₂.toSubgroup) := by
    change X.1 * Y.1 = _
    rw [hX, hY, mkCoset_mul]
  rcases TauCeti.ConvexSubgroup.le_total H₁ H₂ with h12 | h21
  · right
    apply Subtype.ext
    rw [hB.e_coe, hB.e_coe]
    dsimp only
    rw [congrArg Assembly.e hXY, hY, e_mkCoset, e_mkCoset]
    exact mkCoset_eq_of_eq (sup_of_le_right h12)
  · left
    apply Subtype.ext
    rw [hB.e_coe, hB.e_coe]
    dsimp only
    rw [congrArg Assembly.e hXY, hX, e_mkCoset, e_mkCoset]
    exact mkCoset_eq_of_eq (sup_of_le_left h21)

/-- Repaired Example 3.2(7): for any subgroup `H ≤ G`, the set of cosets `hN` in `𝒜(G)` with
`h ∈ H` and `N ≤ H` (`N ⊴ G`) forms a subassembly of `𝒜(G)`. -/
@[expose]
def normalCosetSubgroupSet {G : Type*} [Group G] (H : Subgroup G) :
    Set (NormalCosetSemigroup G) :=
  {X | ∃ (h : G) (N : Subgroup G) (hN : N.Normal), h ∈ H ∧ N ≤ H ∧ X = @mkCoset G _ h N hN}

lemma normalCosetSubgroupSet_def {G : Type*} [Group G] (H : Subgroup G) :
    normalCosetSubgroupSet H =
      {X | ∃ (h : G) (N : Subgroup G) (hN : N.Normal), h ∈ H ∧ N ≤ H ∧ X = @mkCoset G _ h N hN} :=
  rfl

@[simp]
theorem mem_normalCosetSubgroupSet_iff {G : Type*} [Group G] {H : Subgroup G}
    {X : NormalCosetSemigroup G} :
    X ∈ normalCosetSubgroupSet H ↔
      ∃ (h : G) (N : Subgroup G) (hN : N.Normal), h ∈ H ∧ N ≤ H ∧ X = @mkCoset G _ h N hN :=
  Iff.rfl

theorem isSubassembly_normalCosetSubgroupSet {G : Type*} [Group G] (H : Subgroup G) :
    IsSubassembly (normalCosetSubgroupSet H) := by
  refine ⟨⟨mkCoset 1 (⊥ : Subgroup G), 1, ⊥, inferInstance, H.one_mem, bot_le, rfl⟩, ?_⟩
  rintro _ ⟨h₁, N₁, hN1, hh1, hN1_le, rfl⟩ _ ⟨h₂, N₂, hN2, hh2, hN2_le, rfl⟩
  rw [s_mkCoset, mkCoset_mul]
  exact ⟨h₁ * h₂⁻¹, N₁ ⊔ N₂, inferInstance, H.mul_mem hh1 (H.inv_mem hh2),
    sup_le hN1_le hN2_le, rfl⟩

end NormalCosetSemigroup

end NormalCosetAssembly

section CounterexampleREES

/-- Carrier for Counterexample `REES`: the 8-element Rees `2 × 2` matrix
semigroup over a field `F` with `2 ≠ (0 : F)`, formed by `{±A, ±B, ±C, ±D}` under `X * Y =
X * P * Y` where `P = !![1, -1; 1, 1]`. -/
@[ext]
structure Rees2x2Elem (F : Type*) where
  /-- Index `0, 1, 2, 3` representing matrix basis elements `A, B, C, D`. -/
  slot : Fin 4
  /-- Sign `±1` (`false ↦ 1`, `true ↦ -1`). -/
  neg : Bool

namespace Rees2x2Elem

instance {F : Type*} : DecidableEq (Rees2x2Elem F) :=
  fun a b ↦ decidable_of_iff (a.slot = b.slot ∧ a.neg = b.neg)
    ⟨fun ⟨h1, h2⟩ ↦ Rees2x2Elem.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance {F : Type*} : Fintype (Rees2x2Elem F) :=
  Fintype.ofEquiv (Fin 4 × Bool)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.slot, x.neg), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Sandwich matrix `P = !![1, -1; 1, 1]`. -/
def sandwichP (F : Type*) [Field F] : Matrix (Fin 2) (Fin 2) F :=
  !![1, -1; 1, 1]

/-- Embed `Rees2x2Elem F` into `Matrix (Fin 2) (Fin 2) F`:
`slot 0 ↦ E₀₀` (`A`), `1 ↦ E₀₁` (`B`), `2 ↦ E₁₀` (`C`), `3 ↦ E₁₁` (`D`), scaled by `±1`. -/
def toMatrix {F : Type*} [Field F] (x : Rees2x2Elem F) : Matrix (Fin 2) (Fin 2) F :=
  let s : F := if x.neg then -1 else 1
  match x.slot with
  | 0 => !![s, 0; 0, 0]
  | 1 => !![0, s; 0, 0]
  | 2 => !![0, 0; s, 0]
  | 3 => !![0, 0; 0, s]

/-- Concrete multiplication table matching `toMatrix x * sandwichP F * toMatrix y`. -/
instance {F : Type*} : Semigroup (Rees2x2Elem F) where
  mul x y :=
    let resSlot : Fin 4 :=
      match x.slot, y.slot with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 3
      | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 3
    let pNeg : Bool := (x.slot == 0 || x.slot == 2) && (y.slot == 2 || y.slot == 3)
    ⟨resSlot, xor (xor x.neg y.neg) pNeg⟩
  mul_assoc x y z := by
    rcases x with ⟨sx, nx⟩; rcases y with ⟨sy, ny⟩; rcases z with ⟨sz, nz⟩
    fin_cases sx <;> fin_cases sy <;> fin_cases sz <;> cases nx <;> cases ny <;> cases nz <;> rfl

private lemma mul_def_eq {F : Type*} (x y : Rees2x2Elem F) :
    x * y = ⟨match x.slot, y.slot with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
      | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 3
      | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 3,
      xor (xor x.neg y.neg) ((x.slot == 0 || x.slot == 2) && (y.slot == 2 || y.slot == 3))⟩ :=
  rfl

private def basisMat (F : Type*) [Field F] : Fin 4 → Matrix (Fin 2) (Fin 2) F
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 1, 0]
  | 3 => !![0, 0; 0, 1]

private lemma toMatrix_eq_smul {F : Type*} [Field F] (x : Rees2x2Elem F) :
    toMatrix x = (if x.neg then (-1 : F) else 1) • basisMat F x.slot := by
  rcases x with ⟨s, n⟩
  fin_cases s <;> cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toMatrix, basisMat]

private lemma basisMat_mul_basisMat {F : Type*} [Field F] (s₁ s₂ : Fin 4) :
    basisMat F s₁ * sandwichP F * basisMat F s₂ =
      (if ((s₁ == 0 || s₁ == 2) && (s₂ == 2 || s₂ == 3)) then (-1 : F) else 1) •
        basisMat F (match s₁, s₂ with
          | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
          | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1
          | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 3
          | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 3) := by
  fin_cases s₁ <;> fin_cases s₂ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [basisMat, sandwichP, Matrix.mul_apply, Fin.sum_univ_two]

theorem toMatrix_mul {F : Type*} [Field F] (x y : Rees2x2Elem F) :
    toMatrix (x * y) = toMatrix x * sandwichP F * toMatrix y := by
  rw [toMatrix_eq_smul, toMatrix_eq_smul, toMatrix_eq_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, basisMat_mul_basisMat x.slot y.slot, smul_smul, mul_def_eq]
  rcases x with ⟨sx, nx⟩; rcases y with ⟨sy, ny⟩
  dsimp only
  rw [smul_smul]
  cases nx <;> cases ny <;> cases ((sx == 0 || sx == 2) && (sy == 2 || sy == 3)) <;>
    simp

/-- Over a field `F` of characteristic `≠ 2`, `toMatrix : Rees2x2Elem F → Matrix (Fin 2) (Fin 2) F`
is injective (the `8` matrices `±A, ±B, ±C, ±D` are pairwise distinct). -/
theorem toMatrix_injective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Function.Injective (toMatrix (F := F)) := by
  have h1 : (1 : F) ≠ -1 := by
    intro h
    apply h2
    calc
      (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  have hm1 : (-1 : F) ≠ 1 := h1.symm
  rintro ⟨s₁, n₁⟩ ⟨s₂, n₂⟩ h
  fin_cases s₁ <;> fin_cases s₂ <;> cases n₁ <;> cases n₂
  all_goals dsimp only [toMatrix] at h
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h
  any_goals rfl
  all_goals
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [h1, hm1] at h00 h01 h10 h11

instance {F : Type*} : Nonempty (Rees2x2Elem F) := ⟨⟨0, false⟩⟩

/-- Counterexample `REES` (part 1): `Rees2x2Elem F` is a union of groups (`(A₁)` and `(A₂)` hold),
with the `4` Clifford components `{±A}`, `{±B}`, `{∓C}`, `{±D}` having identities `A, B, -C, D`. -/
theorem isUnionOfGroups {F : Type*} : IsUnionOfGroups (Rees2x2Elem F) := by
  intro x
  rcases x with ⟨sx, nx⟩
  fin_cases sx
  · refine ⟨{⟨0, false⟩, ⟨0, true⟩}, ?_, by cases nx <;> simp⟩
    refine ⟨⟨0, false⟩, by simp, rfl, fun g hg ↦ ?_, fun a ha b hb ↦ ?_, fun g hg ↦ ?_⟩
    · rcases hg with rfl | rfl <;> simp [mul_def_eq]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mul_def_eq]
    · rcases hg with rfl | rfl
      · exact ⟨⟨0, false⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
      · exact ⟨⟨0, true⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
  · refine ⟨{⟨1, false⟩, ⟨1, true⟩}, ?_, by cases nx <;> simp⟩
    refine ⟨⟨1, false⟩, by simp, rfl, fun g hg ↦ ?_, fun a ha b hb ↦ ?_, fun g hg ↦ ?_⟩
    · rcases hg with rfl | rfl <;> simp [mul_def_eq]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mul_def_eq]
    · rcases hg with rfl | rfl
      · exact ⟨⟨1, false⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
      · exact ⟨⟨1, true⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
  · refine ⟨{⟨2, true⟩, ⟨2, false⟩}, ?_, by cases nx <;> simp⟩
    refine ⟨⟨2, true⟩, by simp, rfl, fun g hg ↦ ?_, fun a ha b hb ↦ ?_, fun g hg ↦ ?_⟩
    · rcases hg with rfl | rfl <;> simp [mul_def_eq]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mul_def_eq]
    · rcases hg with rfl | rfl
      · exact ⟨⟨2, true⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
      · exact ⟨⟨2, false⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
  · refine ⟨{⟨3, false⟩, ⟨3, true⟩}, ?_, by cases nx <;> simp⟩
    refine ⟨⟨3, false⟩, by simp, rfl, fun g hg ↦ ?_, fun a ha b hb ↦ ?_, fun g hg ↦ ?_⟩
    · rcases hg with rfl | rfl <;> simp [mul_def_eq]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mul_def_eq]
    · rcases hg with rfl | rfl
      · exact ⟨⟨3, false⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩
      · exact ⟨⟨3, true⟩, by simp, by simp [mul_def_eq], by simp [mul_def_eq]⟩

/-- Counterexample `REES` (part 2): `Rees2x2Elem F` is NOT an assembly (`(A₃)` fails on
`B = ⟨1, false⟩` and `C = ⟨2, false⟩`, because `e(B * C) = A`, whereas `e(B) * e(C) = -A`). -/
theorem not_isAssembly {F : Type*} : ¬ IsAssembly (Rees2x2Elem F) := by
  intro hA
  have heB : Assembly.e (⟨1, false⟩ : Rees2x2Elem F) = ⟨1, false⟩ :=
    Assembly.e_eq_self_of_idem rfl
  have heC : Assembly.e (⟨2, false⟩ : Rees2x2Elem F) = ⟨2, true⟩ := by
    have hmul : (⟨2, false⟩ : Rees2x2Elem F) * ⟨2, true⟩ = ⟨2, false⟩ := rfl
    have hmul' : (⟨2, true⟩ : Rees2x2Elem F) * ⟨2, false⟩ = ⟨2, false⟩ := rfl
    refine (Assembly.e_unique hmul hmul' fun f hf1 hf2 ↦ ?_).symm
    rcases f with ⟨sf, nf⟩
    fin_cases sf <;> cases nf <;> simp [mul_def_eq] at hf1 hf2 ⊢
  have heBC : Assembly.e ((⟨1, false⟩ : Rees2x2Elem F) * ⟨2, false⟩) = ⟨0, false⟩ :=
    Assembly.e_eq_self_of_idem rfl
  have h3 := Assembly.e_mul_eq (⟨1, false⟩ : Rees2x2Elem F) ⟨2, false⟩
  rw [heBC, heB, heC] at h3
  simp [mul_def_eq] at h3

end Rees2x2Elem

end CounterexampleREES

section Example214

universe u v

/-- Example 2.14: for any semilattice `S` (commutative band, `[CommSemigroup S]` with `IsBand S`)
and any group `G`, the product `S × G` is a semilattice of groups. -/
theorem example214_prod_semilattice_group {S : Type u} {G : Type v}
    [CommSemigroup S] (hS : IsBand S) [Group G] :
    IsSemilatticeOfGroups (S × G) := by
  let instB : CommSemigroup (ULift.{v, u} S) :=
    { mul := fun x y ↦ ⟨x.down * y.down⟩
      mul_assoc := fun x y z ↦ congrArg ULift.up (mul_assoc x.down y.down z.down)
      mul_comm := fun x y ↦ congrArg ULift.up (mul_comm x.down y.down) }
  let φ : S × G →ₙ* ULift.{v, u} S :=
    { toFun := fun p ↦ ⟨p.1⟩
      map_mul' := fun _ _ ↦ rfl }
  refine ⟨ULift.{v, u} S, instB, φ, fun b ↦ congrArg ULift.up (hS b.down), fun b ↦ ?_⟩
  refine ⟨(b.down, 1), rfl, Prod.ext (hS b.down) (mul_one 1), ?_, ?_, ?_⟩
  · rintro ⟨s, g⟩ hs
    have hsb : s = b.down := congrArg ULift.down hs
    subst hsb
    exact ⟨Prod.ext (hS b.down) (one_mul g), Prod.ext (hS b.down) (mul_one g)⟩
  · rintro ⟨s₁, g₁⟩ hs₁ ⟨s₂, g₂⟩ hs₂
    have hs1 : s₁ = b.down := congrArg ULift.down hs₁
    have hs2 : s₂ = b.down := congrArg ULift.down hs₂
    subst hs1; subst hs2
    exact congrArg ULift.up (hS b.down)
  · rintro ⟨s, g⟩ hs
    have hsb : s = b.down := congrArg ULift.down hs
    subst hsb
    exact ⟨(b.down, g⁻¹), rfl, Prod.ext (hS b.down) (mul_inv_cancel g),
      Prod.ext (hS b.down) (inv_mul_cancel g)⟩

end Example214

end Papers.arxiv_2309_11078
