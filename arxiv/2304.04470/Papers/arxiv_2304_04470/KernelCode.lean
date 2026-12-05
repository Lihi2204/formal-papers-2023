module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: NallappaBhavithran G, Selvakumar R, "Kernel
   Code for DNA Digital Data Storage", arXiv:2304.04470 (v1), https://arxiv.org/abs/2304.04470.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2304_04470.Defs
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Kernel Codes and Concatenated Kernel Codes

Formalizes Definition 1 (kernel codes of product group homomorphisms), Example 4.1 over
`ZMod 2 × ZMod 4 × ZMod 2`, the double-layer concatenated kernel code construction, and
Example 4.2 over `(ZMod 3)^3 → (ZMod 3)^5` from Section 4 of NallappaBhavithran and
Selvakumar (`arXiv:2304.04470v1`), under standard Lean axioms.

## Main declarations

- `productHom`, `kernelCode`, `kernelCode_normal`
- `addProductHom`, `addKernelCode`, `addKernelCode_normal`, `addKernelCodeAsAdditive`
- `example1Hom`, `example1KernelFinset`, `example1KernelFinset_card`, `mem_example1KernelFinset_iff`
- `concatOuterHom`, `concatOuterHom_injective`, `concatenatedKernelCode`,
  `concatenatedKernelCodeEquiv`, `natCard_concatenatedKernelCode`
- `example2InnerHom`, `example2Check1`, `example2Check2`, `example2Checks`, `example2_eval`,
  `example2InnerFinset`, `example2InnerFinset_card`, `mem_example2InnerFinset_iff`,
  `example2ConcatFinset`, `example2ConcatFinset_card`, `mem_example2ConcatFinset_iff`

## Source correspondence

- `bhavithran_DNA_Paper.tex`:
  - Section 4, Definition 1 (line 148): `productHom`, `kernelCode`, `kernelCode_normal`,
    `addProductHom`, `addKernelCode`, `addKernelCode_normal`, `addKernelCodeAsAdditive`.
  - Section 4, Example 4.1 (line 149): `example1Hom`, `mem_example1Kernel_iff`,
    `example1KernelFinset`, `example1KernelFinset_card`, `mem_example1KernelFinset_iff`.
  - Section 4.1, Concatenated Kernel Code (lines 150–153): `concatOuterHom`,
    `concatOuterHom_injective`, `concatenatedKernelCode`, `concatenatedKernelCodeEquiv`,
    `natCard_concatenatedKernelCode`.
  - Section 4.1, Example 4.2 (lines 154–157): `example2InnerHom`, `example2Check1`,
    `example2Check2`, `example2Checks`, `example2_eval`, `example2InnerFinset`,
    `example2InnerFinset_card`, `mem_example2InnerFinset_iff`, `example2ConcatFinset`,
    `example2ConcatFinset_card`, `mem_example2ConcatFinset_iff`.
-/

public section

namespace Papers.arxiv_2304_04470

/-! ### Definition 1: Kernel Codes of Product Homomorphisms -/

section ProductKernelCode

variable {ι : Type*} [Fintype ι] {G : ι → Type*} {S : Type*}

/-- Product homomorphism `μ : (∏ i, G i) →* S` sending `g ↦ ∏ i, μ i (g i)` for a family of
homomorphisms `μ i : G i →* S` into an abelian group `S` (Section 4, Definition 1). -/
def productHom [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S) : (∀ i, G i) →* S where
  toFun g := ∏ i, μ i (g i)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [Finset.prod_mul_distrib]

theorem productHom_def [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S) :
    (productHom μ : (∀ i, G i) → S) = fun g => ∏ i, μ i (g i) := by
  ext g
  rfl

@[simp] theorem productHom_apply [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S)
    (g : ∀ i, G i) : productHom μ g = ∏ i, μ i (g i) := by
  simp [productHom]

/-- The kernel code `K = ker(productHom μ)` in `∏ i, G i` (Section 4, Definition 1). -/
def kernelCode [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S) : Subgroup (∀ i, G i) :=
  (productHom μ).ker

theorem kernelCode_def [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S) :
    kernelCode μ = (productHom μ).ker := by
  simp [kernelCode]

@[simp] theorem mem_kernelCode_iff [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S)
    (g : ∀ i, G i) : g ∈ kernelCode μ ↔ ∏ i, μ i (g i) = 1 := Iff.rfl

/-- Every kernel code `kernelCode μ` is a normal subgroup of `∏ i, G i`. -/
theorem kernelCode_normal [∀ i, Group (G i)] [CommGroup S] (μ : ∀ i, G i →* S) :
    (kernelCode μ).Normal :=
  (productHom μ).normal_ker

/-- Additive product homomorphism `μ : (∏ i, G i) →+ S` sending `g ↦ ∑ i, μ i (g i)` into an
additive abelian group `S` (Section 4, Definition 1, additive notation). -/
def addProductHom [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S) :
    (∀ i, G i) →+ S where
  toFun g := ∑ i, μ i (g i)
  map_zero' := by simp
  map_add' g₁ g₂ := by simp [Finset.sum_add_distrib]

theorem addProductHom_def [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S) :
    (addProductHom μ : (∀ i, G i) → S) = fun g => ∑ i, μ i (g i) := by
  ext g
  rfl

@[simp] theorem addProductHom_apply [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S)
    (g : ∀ i, G i) : addProductHom μ g = ∑ i, μ i (g i) := by
  simp [addProductHom]

/-- The additive kernel code `K = ker(addProductHom μ)` in `∏ i, G i`
(Section 4, Definition 1). -/
def addKernelCode [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S) :
    AddSubgroup (∀ i, G i) :=
  (addProductHom μ).ker

theorem addKernelCode_def [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S) :
    addKernelCode μ = (addProductHom μ).ker := by
  simp [addKernelCode]

@[simp] theorem mem_addKernelCode_iff [∀ i, AddGroup (G i)] [AddCommGroup S]
    (μ : ∀ i, G i →+ S) (g : ∀ i, G i) : g ∈ addKernelCode μ ↔ ∑ i, μ i (g i) = 0 := Iff.rfl

/-- Every additive kernel code `addKernelCode μ` is a normal additive subgroup of `∏ i, G i`. -/
theorem addKernelCode_normal [∀ i, AddGroup (G i)] [AddCommGroup S] (μ : ∀ i, G i →+ S) :
    (addKernelCode μ).Normal :=
  (addProductHom μ).normal_ker

end ProductKernelCode

/-! ### Example 4.1: Kernel Code on `ZMod 2 × ZMod 4 × ZMod 2` -/

section Example1

/-- Product homomorphism `μ : ZMod 2 × ZMod 4 × ZMod 2 →+ ZMod 2` sending
`(x, y, z) ↦ x + (y mod 2) + z` (Section 4, Example 4.1). -/
def example1Hom : (ZMod 2 × ZMod 4 × ZMod 2) →+ ZMod 2 where
  toFun p := p.1 + ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) p.2.1 + p.2.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring

@[simp] theorem example1Hom_apply (x : ZMod 2) (y : ZMod 4) (z : ZMod 2) :
    example1Hom (x, y, z) = x + ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y + z := by
  simp [example1Hom]

/-- Membership characterization for the kernel code of `example1Hom` (Section 4, Example 4.1). -/
theorem mem_example1Kernel_iff (x : ZMod 2) (y : ZMod 4) (z : ZMod 2) :
    (x, y, z) ∈ example1Hom.ker ↔
      x + ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y + z = 0 := Iff.rfl

/-- Explicit 8-element enumeration `{000, 020, 110, 130, 101, 121, 011, 031}` of the kernel code
in Section 4, Example 4.1. -/
def example1KernelFinset : Finset (ZMod 2 × ZMod 4 × ZMod 2) :=
  {(0, 0, 0), (0, 2, 0), (1, 1, 0), (1, 3, 0),
   (1, 0, 1), (1, 2, 1), (0, 1, 1), (0, 3, 1)}

/-- The kernel code in Section 4, Example 4.1 has cardinality `8`. -/
theorem example1KernelFinset_card : example1KernelFinset.card = 8 := by
  decide

/-- Exact membership equivalence between `example1KernelFinset` and `example1Hom.ker`
(Section 4, Example 4.1). -/
theorem mem_example1KernelFinset_iff (p : ZMod 2 × ZMod 4 × ZMod 2) :
    p ∈ example1KernelFinset ↔ p ∈ example1Hom.ker := by
  decide +revert

end Example1

/-! ### Section 4.1: Concatenated Kernel Code -/

section ConcatenatedKernelCode

variable {G S : Type*} [AddCommGroup G] [AddCommGroup S]

/-- Outer encoding homomorphism `μ' : G^k →+ G^n` appending `n - k` parity-check symbols
`h_0(g), ..., h_{n - k - 1}(g)` to `g ∈ G^k` (Section 4.1). -/
def concatOuterHom {k n : ℕ} (hk : k ≤ n) (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    (Fin k → G) →+ (Fin n → G) where
  toFun g i := if hi : i.1 < k then g ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩ g
  map_zero' := by
    ext i
    simp only [Pi.zero_apply]
    split_ifs with hi
    · rfl
    · simp
  map_add' g₁ g₂ := by
    ext i
    simp only [Pi.add_apply]
    split_ifs with hi
    · rfl
    · simp

theorem concatOuterHom_def {k n : ℕ} (hk : k ≤ n) (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    (concatOuterHom hk h : (Fin k → G) → (Fin n → G)) =
      fun g i => if hi : i.1 < k then g ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩ g := by
  ext g i
  rfl

@[simp] theorem concatOuterHom_apply {k n : ℕ} (hk : k ≤ n)
    (h : Fin (n - k) → ((Fin k → G) →+ G)) (g : Fin k → G) (i : Fin n) :
    concatOuterHom hk h g i =
      if hi : i.1 < k then g ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩ g := by
  simp [concatOuterHom]

/-- The outer encoding map `concatOuterHom hk h` is injective because the first `k` coordinates
recover the input word `g ∈ G^k`. -/
theorem concatOuterHom_injective {k n : ℕ} (hk : k ≤ n)
    (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    Function.Injective (concatOuterHom hk h) := by
  intro g₁ g₂ hEq
  ext j
  have hj : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n).1 < k := j.2
  have hAt := congrFun hEq ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  simpa [concatOuterHom_apply, hj] using hAt

/-- The concatenated kernel code `μ'(ker μ) ≤ G^n` obtained as the image of the inner kernel
code `addKernelCode μ ≤ G^k` under `concatOuterHom hk h` (Section 4.1). -/
def concatenatedKernelCode {k n : ℕ} (hk : k ≤ n) (μ : Fin k → (G →+ S))
    (h : Fin (n - k) → ((Fin k → G) →+ G)) : AddSubgroup (Fin n → G) :=
  (addKernelCode μ).map (concatOuterHom hk h)

theorem concatenatedKernelCode_def {k n : ℕ} (hk : k ≤ n) (μ : Fin k → (G →+ S))
    (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    concatenatedKernelCode hk μ h = (addKernelCode μ).map (concatOuterHom hk h) := by
  simp [concatenatedKernelCode]

@[simp] theorem mem_concatenatedKernelCode_iff {k n : ℕ} (hk : k ≤ n)
    (μ : Fin k → (G →+ S)) (h : Fin (n - k) → ((Fin k → G) →+ G)) (y : Fin n → G) :
    y ∈ concatenatedKernelCode hk μ h ↔
      ∃ g ∈ addKernelCode μ, concatOuterHom hk h g = y :=
  AddSubgroup.mem_map

/-- Additive isomorphism between the concatenated kernel code `concatenatedKernelCode hk μ h`
and the inner kernel code `addKernelCode μ`, induced by injectivity of `concatOuterHom hk h`. -/
noncomputable def concatenatedKernelCodeEquiv {k n : ℕ} (hk : k ≤ n)
    (μ : Fin k → (G →+ S)) (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    concatenatedKernelCode hk μ h ≃+ addKernelCode μ :=
  (AddSubgroup.equivMapOfInjective (addKernelCode μ) (concatOuterHom hk h)
    (concatOuterHom_injective hk h)).symm

/-- The concatenated kernel code has the same cardinality as the inner kernel code. -/
theorem natCard_concatenatedKernelCode {k n : ℕ} (hk : k ≤ n)
    (μ : Fin k → (G →+ S)) (h : Fin (n - k) → ((Fin k → G) →+ G)) :
    Nat.card (concatenatedKernelCode hk μ h) = Nat.card (addKernelCode μ) :=
  Nat.card_congr (concatenatedKernelCodeEquiv hk μ h).toEquiv

/-- An additive kernel code over a uniform alphabet `G` is a `TauCeti.AdditiveCode G ι`. -/
def addKernelCodeAsAdditive {ι : Type*} [Fintype ι] (μ : ι → (G →+ S)) :
    TauCeti.AdditiveCode G ι :=
  addKernelCode μ

theorem addKernelCodeAsAdditive_def {ι : Type*} [Fintype ι] (μ : ι → (G →+ S)) :
    addKernelCodeAsAdditive μ = addKernelCode μ := by
  unfold addKernelCodeAsAdditive; rfl

end ConcatenatedKernelCode

/-! ### Example 4.2: Concatenated Kernel Code over `ZMod 3` (`k = 3`, `n = 5`) -/

section Example2

/-- Inner identity homomorphisms `μ_i = id : ZMod 3 →+ ZMod 3` (`i = 1, 2, 3`) for
Section 4.1, Example 4.2. -/
def example2InnerHom : Fin 3 → (ZMod 3 →+ ZMod 3) :=
  fun _ => AddMonoidHom.id (ZMod 3)

/-- First outer check homomorphism `h_1(g_1, g_2, g_3) = g_1 + g_3` on `(ZMod 3)^3`
(Section 4.1, Example 4.2). -/
def example2Check1 : (Fin 3 → ZMod 3) →+ ZMod 3 where
  toFun g := g 0 + g 2
  map_zero' := by simp
  map_add' g₁ g₂ := by simp only [Pi.add_apply]; ring

/-- Second outer check homomorphism `h_2(g_1, g_2, g_3) = g_2 + g_3` on `(ZMod 3)^3`
(Section 4.1, Example 4.2). -/
def example2Check2 : (Fin 3 → ZMod 3) →+ ZMod 3 where
  toFun g := g 1 + g 2
  map_zero' := by simp
  map_add' g₁ g₂ := by simp only [Pi.add_apply]; ring

/-- Outer parity-check homomorphism family `(h_1, h_2)` for Section 4.1, Example 4.2. -/
def example2Checks : Fin (5 - 3) → ((Fin 3 → ZMod 3) →+ ZMod 3)
  | ⟨0, _⟩ => example2Check1
  | ⟨1, _⟩ => example2Check2

/-- Evaluation on `(1, 0, 2)`: `μ'(1, 0, 2) = (1, 0, 2, 1 + 2, 0 + 2) = (1, 0, 2, 0, 2)`
(Section 4.1, Example 4.2, line 156). -/
theorem example2_eval :
    concatOuterHom (by omega : 3 ≤ 5) example2Checks ![1, 0, 2] = ![1, 0, 2, 0, 2] := by
  ext i
  fin_cases i <;> decide

/-- Explicit 9-element enumeration `{000, 012, 021, 102, 111, 120, 201, 210, 222}` of the inner
kernel code in Section 4.1, Example 4.2 (line 155). -/
def example2InnerFinset : Finset (Fin 3 → ZMod 3) :=
  {![0, 0, 0], ![0, 1, 2], ![0, 2, 1],
   ![1, 0, 2], ![1, 1, 1], ![1, 2, 0],
   ![2, 0, 1], ![2, 1, 0], ![2, 2, 2]}

/-- The inner kernel code in Section 4.1, Example 4.2 has cardinality `9`. -/
theorem example2InnerFinset_card : example2InnerFinset.card = 9 := by
  decide

/-- Exact membership equivalence for the inner kernel code in Section 4.1, Example 4.2. -/
theorem mem_example2InnerFinset_iff (g : Fin 3 → ZMod 3) :
    g ∈ example2InnerFinset ↔ g ∈ addKernelCode example2InnerHom := by
  rw [mem_addKernelCode_iff]
  decide +revert

/-- Explicit 9-element enumeration `{00000, 01220, 02110, 10202, 11122, 12012, 20101, 21021, 22211}`
of the concatenated kernel code in Section 4.1, Example 4.2 (line 157). -/
def example2ConcatFinset : Finset (Fin 5 → ZMod 3) :=
  {![0, 0, 0, 0, 0], ![0, 1, 2, 2, 0], ![0, 2, 1, 1, 0],
   ![1, 0, 2, 0, 2], ![1, 1, 1, 2, 2], ![1, 2, 0, 1, 2],
   ![2, 0, 1, 0, 1], ![2, 1, 0, 2, 1], ![2, 2, 2, 1, 1]}

/-- The concatenated kernel code in Section 4.1, Example 4.2 has cardinality `9`. -/
theorem example2ConcatFinset_card : example2ConcatFinset.card = 9 := by
  decide

/-- Exact membership equivalence for the concatenated kernel code in Section 4.1, Example 4.2. -/
theorem mem_example2ConcatFinset_iff (y : Fin 5 → ZMod 3) :
    y ∈ example2ConcatFinset ↔
      y ∈ concatenatedKernelCode (by omega : 3 ≤ 5) example2InnerHom example2Checks := by
  rw [mem_concatenatedKernelCode_iff]
  simp only [mem_addKernelCode_iff]
  constructor
  · intro hy
    let g0 : Fin 3 → ZMod 3 := fun j => y ⟨j.1, by omega⟩
    simp only [example2ConcatFinset, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨g0, by decide, by ext i; fin_cases i <;> decide⟩
  · rintro ⟨g, hg, rfl⟩
    revert g hg
    decide

end Example2

end Papers.arxiv_2304_04470
