module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahico Saito, Emanuele Zappala,
   "Yang-Baxter Hochschild Cohomology", arXiv:2305.04173v5, https://arxiv.org/abs/2305.04173v5.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04173.CoalgebraHelpers
public import Mathlib.Algebra.Quandle
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Multiple Conjugation Quandles and Group Heap Braided Algebras

This module formalizes the quandle- and rack-based examples and constructions of braided algebras
in Section 2.1 of Masahico Saito and Emanuele Zappala, *Yang-Baxter Hochschild Cohomology*
(`arXiv:2305.04173v5`), under standard Lean axioms:

1. **Multiple conjugation quandles (`MCQ`) and tensorization** (Section 2.1):
   `MultipleConjugationQuandle`, its induced `Quandle` instance
   (`MultipleConjugationQuandle.toQuandle`), the linearized braided algebra `mcqBraidedAlgebra` on
   `(Σ i, G i) →₀ k`, and a concrete non-trivial instantiation `s3TwoCopyBraidedAlgebra` on
   `Bool × Equiv.Perm (Fin 3)`.
2. **Group heap racks and braided algebras** (Section 2.1): `groupHeapTernary`, `groupHeapAct`,
   the rack structure `groupHeapRack` on `G × G`, and the linearized braided algebra
   `groupHeapBraidedAlgebra` on `(G × G) →₀ k`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 2.1:
  - Multiple conjugation quandles: `MultipleConjugationQuandle`,
    `MultipleConjugationQuandle.toQuandle`, `mcqMul`, `mcqYB`, `mcqYBInv`, `mcqBraidedAlgebra`,
    `s3TwoCopyMCQ`, `s3TwoCopyBraidedAlgebra`, `exists_nontrivial_mcqBraidedAlgebra`
  - Group heap racks and braided algebras: `groupHeapTernary`, `groupHeapAct`, `groupHeapRack`,
    `groupHeapMul`, `groupHeapYB`, `groupHeapYBInv`, `groupHeapBraidedAlgebra`,
    `exists_nontrivial_groupHeapBraidedAlgebra`

## Formalization Notes

- In `YBHoch_arXiv_v3.tex` (Section 2.1, line 383), when expanding
  `R((x, y) ⊗ (u, v)) := (u, v) ⊗ [(x, y) * (u, v)]`, the rightmost coordinate formula omits the
  trailing factor `v` in the first component, writing `(u, v) ⊗ (x u⁻¹, y u⁻¹ v)` instead of
  `(u, v) ⊗ (x u⁻¹ v, y u⁻¹ v)`. Here `groupHeapYB` uses `(u, v) ⊗ [(x, y) * (u, v)] =
  (u, v) ⊗ (x u⁻¹ v, y u⁻¹ v)` in accordance with line 363 and the Yang–Baxter and `YI` laws
  (see `ErrataCounterexamples.lean` for a counterexample to the literal formula).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section MultipleConjugationQuandles

/-- A multiple conjugation quandle (MCQ) on a family of groups `(G i)_{i ∈ Λ}`:
a binary operation `act` on `Σ i, G i` satisfying intra-component conjugation,
right group action per component, right self-distributivity, and component-wise
homomorphism under right multiplication. -/
class MultipleConjugationQuandle (Λ : Type*) (G : Λ → Type*) [∀ i, Group (G i)] where
  /-- The binary MCQ operation `(x, y) ↦ act x y`. -/
  act : (Σ i, G i) → (Σ i, G i) → (Σ i, G i)
  /-- Intra-component conjugation: `⟨i, a⟩ * ⟨i, b⟩ = ⟨i, b⁻¹ * a * b⟩`. -/
  act_self_comp : ∀ (i : Λ) (a b : G i), act ⟨i, a⟩ ⟨i, b⟩ = ⟨i, b⁻¹ * a * b⟩
  /-- Right identity per component: `x * ⟨i, 1⟩ = x`. -/
  act_one : ∀ (x : Σ i, G i) (i : Λ), act x ⟨i, 1⟩ = x
  /-- Right group action compatibility: `x * ⟨i, a * b⟩ = (x * ⟨i, a⟩) * ⟨i, b⟩`. -/
  act_mul_right : ∀ (x : Σ i, G i) (i : Λ) (a b : G i),
    act x ⟨i, a * b⟩ = act (act x ⟨i, a⟩) ⟨i, b⟩
  /-- Right self-distributivity: `(x * y) * z = (x * z) * (y * z)`. -/
  right_self_distrib : ∀ x y z : Σ i, G i, act (act x y) z = act (act x z) (act y z)
  /-- Component-wise group homomorphism under right multiplication by any element `x`. -/
  act_mul_left : ∀ (i : Λ) (x : Σ i, G i) (a b : G i),
    ∃ (j : Λ) (u v : G j),
      act ⟨i, a⟩ x = ⟨j, u⟩ ∧ act ⟨i, b⟩ x = ⟨j, v⟩ ∧ act ⟨i, a * b⟩ x = ⟨j, u * v⟩

namespace MultipleConjugationQuandle

section Lemmas

@[simp]
theorem act_inv_cancel {Λ : Type*} {G : Λ → Type*} (x : Σ i, G i) (i : Λ) (a : G i)
    [∀ j, Group (G j)] [M : MultipleConjugationQuandle Λ G] :
    M.act (M.act x ⟨i, a⟩) ⟨i, a⁻¹⟩ = x := by
  rw [← M.act_mul_right, mul_inv_cancel, M.act_one]

@[simp]
theorem inv_act_cancel {Λ : Type*} {G : Λ → Type*} (x : Σ i, G i) (i : Λ) (a : G i)
    [∀ j, Group (G j)] [M : MultipleConjugationQuandle Λ G] :
    M.act (M.act x ⟨i, a⁻¹⟩) ⟨i, a⟩ = x := by
  rw [← M.act_mul_right, inv_mul_cancel, M.act_one]

theorem fst_act_eq_of_fst_eq {Λ : Type*} {G : Λ → Type*} {x y : Σ i, G i} (h : x.1 = y.1)
    (z : Σ i, G i) [∀ j, Group (G j)] [M : MultipleConjugationQuandle Λ G] :
    (M.act x z).1 = (M.act y z).1 := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨i', b⟩
  dsimp only at h
  subst h
  rcases M.act_mul_left i z a b with ⟨j, u, v, ha, hb, _⟩
  rw [ha, hb]

theorem fst_act_eq_iff {Λ : Type*} {G : Λ → Type*} (x y z : Σ i, G i)
    [∀ j, Group (G j)] [M : MultipleConjugationQuandle Λ G] :
    (M.act x z).1 = (M.act y z).1 ↔ x.1 = y.1 := by
  constructor
  · intro h
    rcases z with ⟨j, c⟩
    have h1 := fst_act_eq_of_fst_eq h ⟨j, c⁻¹⟩
    simpa only [act_inv_cancel] using h1
  · intro h
    exact fst_act_eq_of_fst_eq h z

end Lemmas

/-- Every multiple conjugation quandle induces a Mathlib `Quandle` on `Σ i, G i` via the
left action `x ◃ y = act y x` corresponding to the right quandle operation `y * x`. -/
@[instance_reducible]
def toQuandle (Λ : Type*) (G : Λ → Type*) [∀ i, Group (G i)]
    [M : MultipleConjugationQuandle Λ G] : Quandle (Σ i, G i) where
  act x y := M.act y x
  self_distrib {x y z} := M.right_self_distrib z y x
  invAct x y := M.act y ⟨x.1, x.2⁻¹⟩
  left_inv x y := by
    rcases x with ⟨i, a⟩
    exact act_inv_cancel y i a
  right_inv x y := by
    rcases x with ⟨i, a⟩
    exact inv_act_cancel y i a
  fix {x} := by
    rcases x with ⟨i, a⟩
    rw [M.act_self_comp, inv_mul_cancel, one_mul]

/-- Scoped `Quandle` instance on `Σ i, G i` induced by a multiple conjugation quandle. -/
scoped instance instQuandleSigma (Λ : Type*) (G : Λ → Type*)
    [∀ i, Group (G i)] [MultipleConjugationQuandle Λ G] : Quandle (Σ i, G i) :=
  toQuandle Λ G

end MultipleConjugationQuandle

/-- Generator multiplication for `mcqMul`: product within the same component, `0` otherwise. -/
noncomputable def mcqMulGen (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] :
    (Σ i, G i) → (Σ i, G i) → ((Σ i, G i) →₀ k)
  | ⟨i₁, a⟩, ⟨i₂, b⟩ =>
      @dite _ (i₁ = i₂) (Classical.propDecidable _)
        (fun h ↦ Finsupp.single ⟨i₂, (h ▸ a) * b⟩ 1)
        (fun _ ↦ 0)

@[simp]
theorem mcqMulGen_same (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] (i : Λ) (a b : G i) :
    mcqMulGen k Λ G ⟨i, a⟩ ⟨i, b⟩ = Finsupp.single ⟨i, a * b⟩ 1 := by
  simp [mcqMulGen]

@[simp]
theorem mcqMulGen_ne (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] {i₁ i₂ : Λ} (h : i₁ ≠ i₂) (a : G i₁) (b : G i₂) :
    mcqMulGen k Λ G ⟨i₁, a⟩ ⟨i₂, b⟩ = 0 := by
  simp [mcqMulGen, h]

/-- Multiplication on the free `k`-module `(Σ i, G i) →₀ k` of a multiple conjugation quandle:
`δ_{⟨i, a⟩} ⊗ δ_{⟨i, b⟩} ↦ δ_{⟨i, a * b⟩}` within the same component, and `0` across distinct
components. -/
noncomputable def mcqMul (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] :
    T2 k ((Σ i, G i) →₀ k) →ₗ[k] ((Σ i, G i) →₀ k) :=
  finsuppTensorLift (mcqMulGen k Λ G)

@[simp]
theorem mcqMul_single_same (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] (i : Λ) (a b : G i) :
    mcqMul k Λ G (Finsupp.single ⟨i, a⟩ 1 ⊗ₜ[k] Finsupp.single ⟨i, b⟩ 1) =
      Finsupp.single ⟨i, a * b⟩ 1 := by
  simp [mcqMul]

@[simp]
theorem mcqMul_single_ne (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] {i₁ i₂ : Λ} (h : i₁ ≠ i₂) (a : G i₁) (b : G i₂) :
    mcqMul k Λ G (Finsupp.single ⟨i₁, a⟩ 1 ⊗ₜ[k] Finsupp.single ⟨i₂, b⟩ 1) = 0 := by
  simp [mcqMul, h]

/-- The Yang–Baxter operator on `(Σ i, G i) →₀ k` associated with a multiple conjugation quandle:
`δ_x ⊗ δ_y ↦ δ_y ⊗ δ_{act x y}`. -/
noncomputable def mcqYB (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    T2 k ((Σ i, G i) →₀ k) →ₗ[k] T2 k ((Σ i, G i) →₀ k) :=
  finsuppTensorLift (fun x y ↦ Finsupp.single y 1 ⊗ₜ[k] Finsupp.single (M.act x y) 1)

@[simp]
theorem mcqYB_single (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] (x y : Σ i, G i) :
    mcqYB k Λ G (Finsupp.single x 1 ⊗ₜ[k] Finsupp.single y 1) =
      Finsupp.single y 1 ⊗ₜ[k] Finsupp.single (M.act x y) 1 := by
  simp [mcqYB]

/-- The inverse Yang–Baxter operator on `(Σ i, G i) →₀ k` associated with a multiple conjugation
quandle: `δ_u ⊗ δ_v ↦ δ_{act v ⟨u.1, u.2⁻¹⟩} ⊗ δ_u`. -/
noncomputable def mcqYBInv (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    T2 k ((Σ i, G i) →₀ k) →ₗ[k] T2 k ((Σ i, G i) →₀ k) :=
  finsuppTensorLift (fun u v ↦
    Finsupp.single (M.act v ⟨u.1, u.2⁻¹⟩) 1 ⊗ₜ[k] Finsupp.single u 1)

@[simp]
theorem mcqYBInv_single (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] (u v : Σ i, G i) :
    mcqYBInv k Λ G (Finsupp.single u 1 ⊗ₜ[k] Finsupp.single v 1) =
      Finsupp.single (M.act v ⟨u.1, u.2⁻¹⟩) 1 ⊗ₜ[k] Finsupp.single u 1 := by
  simp [mcqYBInv]

theorem mcqYB_comp_inv (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    mcqYB k Λ G ∘ₗ mcqYBInv k Λ G = LinearMap.id := by
  apply finsupp_tensor_ext
  intro u v
  rcases u with ⟨i, a⟩
  simp

theorem mcqYBInv_comp (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    mcqYBInv k Λ G ∘ₗ mcqYB k Λ G = LinearMap.id := by
  apply finsupp_tensor_ext
  intro x y
  rcases y with ⟨i, a⟩
  simp

theorem isAssociativeMul_mcqMul (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] :
    IsAssociativeMul (mcqMul k Λ G) := by
  rw [isAssociativeMul_iff]
  apply finsupp_tensor3_ext
  rintro ⟨i₁, a⟩ ⟨i₂, b⟩ ⟨i₃, c⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, mul12_tmul, mul23_tmul]
  by_cases h12 : i₁ = i₂
  · subst h12
    by_cases h23 : i₁ = i₃
    · subst h23
      simp [mul_assoc]
    · simp [h23]
  · simp only [mcqMul_single_ne k Λ G h12, TensorProduct.zero_tmul, map_zero]
    by_cases h23 : i₂ = i₃
    · subst h23
      simp [h12]
    · simp [h23]

theorem isYangBaxter_mcqYB (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    IsYangBaxter (mcqYB k Λ G) := by
  rw [isYangBaxter_iff]
  apply finsupp_tensor3_ext
  intro x y z
  simp [M.right_self_distrib x y z]

theorem isYICond_mcq (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    IsYICond (mcqMul k Λ G) (mcqYB k Λ G) := by
  rw [isYICond_iff]
  apply finsupp_tensor3_ext
  rintro x ⟨i₂, b⟩ ⟨i₃, c⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, mcqYB_single]
  by_cases h23 : i₂ = i₃
  · subst h23
    simp [M.act_mul_right]
  · simp [h23]

theorem isIYCond_mcq (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [M : MultipleConjugationQuandle Λ G] :
    IsIYCond (mcqMul k Λ G) (mcqYB k Λ G) := by
  rw [isIYCond_iff]
  apply finsupp_tensor3_ext
  rintro ⟨i₁, a⟩ ⟨i₂, b⟩ z
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, mcqYB_single]
  by_cases h12 : i₁ = i₂
  · subst h12
    rcases M.act_mul_left i₁ z a b with ⟨j, u, v, ha, hb, hab⟩
    simp [ha, hb, hab]
  · have hne : (M.act ⟨i₁, a⟩ z).1 ≠ (M.act ⟨i₂, b⟩ z).1 :=
      mt (M.fst_act_eq_iff ⟨i₁, a⟩ ⟨i₂, b⟩ z).mp h12
    rcases hx : M.act ⟨i₁, a⟩ z with ⟨j₁, u⟩
    rcases hy : M.act ⟨i₂, b⟩ z with ⟨j₂, v⟩
    rw [hx, hy] at hne
    dsimp only at hne
    simp [h12, hne]

/-- The braided algebra `(Σ i, G i) →₀ k` associated with a multiple conjugation quandle. -/
noncomputable def mcqBraidedAlgebra (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [MultipleConjugationQuandle Λ G] :
    BraidedAlgebra k ((Σ i, G i) →₀ k) where
  mul := mcqMul k Λ G
  yb := mcqYB k Λ G
  ybInv := mcqYBInv k Λ G
  yb_comp_ybInv := mcqYB_comp_inv k Λ G
  ybInv_comp_yb := mcqYBInv_comp k Λ G
  mul_assoc := isAssociativeMul_mcqMul k Λ G
  yb_eq := isYangBaxter_mcqYB k Λ G
  yi_cond := isYICond_mcq k Λ G
  iy_cond := isIYCond_mcq k Λ G

@[simp]
theorem mcqBraidedAlgebra_mul (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [MultipleConjugationQuandle Λ G] :
    (mcqBraidedAlgebra k Λ G).mul = mcqMul k Λ G :=
  rfl

@[simp]
theorem mcqBraidedAlgebra_yb (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [MultipleConjugationQuandle Λ G] :
    (mcqBraidedAlgebra k Λ G).yb = mcqYB k Λ G :=
  rfl

@[simp]
theorem mcqBraidedAlgebra_ybInv (k Λ : Type*) (G : Λ → Type*)
    [CommRing k] [∀ i, Group (G i)] [MultipleConjugationQuandle Λ G] :
    (mcqBraidedAlgebra k Λ G).ybInv = mcqYBInv k Λ G :=
  rfl

/-- Constant-fiber multiple conjugation quandle on `Λ × G₀` for any group `G₀`, acting by
conjugation `⟨i, a⟩ * ⟨j, b⟩ = ⟨i, b⁻¹ * a * b⟩`. -/
@[instance_reducible]
def constMCQ (Λ G₀ : Type*) [Group G₀] : MultipleConjugationQuandle Λ (fun _ ↦ G₀) where
  act x y := ⟨x.1, y.2⁻¹ * x.2 * y.2⟩
  act_self_comp _ _ _ := rfl
  act_one x _ := by simp
  act_mul_right x _ a b := by
    ext
    · rfl
    · simp [mul_assoc]
  right_self_distrib x y z := by
    ext
    · rfl
    · simp [mul_assoc]
  act_mul_left i x a b := ⟨i, x.2⁻¹ * a * x.2, x.2⁻¹ * b * x.2, rfl, rfl, by
    ext
    · rfl
    · simp [mul_assoc]⟩

/-- Concrete two-component multiple conjugation quandle on `Bool × Equiv.Perm (Fin 3)`. -/
@[instance_reducible]
def s3TwoCopyMCQ : MultipleConjugationQuandle Bool (fun _ ↦ Equiv.Perm (Fin 3)) :=
  constMCQ Bool (Equiv.Perm (Fin 3))

/-- Concrete braided algebra on the free `k`-module over `Σ _ : Bool, Equiv.Perm (Fin 3)`. -/
noncomputable def s3TwoCopyBraidedAlgebra (k : Type*) [CommRing k] :
    BraidedAlgebra k ((Σ _ : Bool, Equiv.Perm (Fin 3)) →₀ k) :=
  @mcqBraidedAlgebra k Bool (fun _ ↦ Equiv.Perm (Fin 3)) _ _ s3TwoCopyMCQ

/-- Non-degeneracy witness for `mcqBraidedAlgebra`: over any nontrivial commutative ring `k`,
the two-copy `S₃` multiple conjugation quandle yields a braided algebra with non-zero multiplication
and a Yang–Baxter operator distinct from both the identity and the tensor flip. -/
theorem exists_nontrivial_mcqBraidedAlgebra (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ (Λ : Type) (G : Λ → Type) (_ : ∀ i, Group (G i)) (_ : MultipleConjugationQuandle Λ G),
      (mcqBraidedAlgebra k Λ G).mul ≠ 0 ∧
      (mcqBraidedAlgebra k Λ G).yb ≠ LinearMap.id ∧
      (mcqBraidedAlgebra k Λ G).yb ≠ (TensorProduct.comm k _ _).toLinearMap := by
  refine ⟨Bool, (fun _ ↦ Equiv.Perm (Fin 3)), inferInstance, s3TwoCopyMCQ, ?_, ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h
      (Finsupp.single ⟨true, (1 : Equiv.Perm (Fin 3))⟩ (1 : k) ⊗ₜ[k]
        Finsupp.single ⟨true, (1 : Equiv.Perm (Fin 3))⟩ (1 : k))
    simp only [mcqBraidedAlgebra_mul, mcqMul_single_same, mul_one, LinearMap.zero_apply] at h1
    have h2 := congr_arg (fun f : (Σ _ : Bool, Equiv.Perm (Fin 3)) →₀ k ↦ f ⟨true, 1⟩) h1
    simp at h2
  · intro h
    have h1 := LinearMap.congr_fun h
      (Finsupp.single ⟨true, (1 : Equiv.Perm (Fin 3))⟩ (1 : k) ⊗ₜ[k]
        Finsupp.single ⟨false, (1 : Equiv.Perm (Fin 3))⟩ (1 : k))
    simp only [mcqBraidedAlgebra_yb, mcqYB_single, LinearMap.id_apply] at h1
    have h2 := (single_tmul_single_inj h1).1
    have h3 := congr_arg Sigma.fst h2
    exact Bool.false_ne_true h3
  · intro h
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have h1 := LinearMap.congr_fun h
      (Finsupp.single ⟨true, σ⟩ (1 : k) ⊗ₜ[k] Finsupp.single ⟨true, τ⟩ (1 : k))
    simp only [mcqBraidedAlgebra_yb, mcqYB_single, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul] at h1
    have h2 := (single_tmul_single_inj h1).2
    have h3 : (⟨true, τ⁻¹ * σ * τ⟩ : Σ _ : Bool, Equiv.Perm (Fin 3)) = ⟨true, σ⟩ := h2
    have h4 : τ⁻¹ * σ * τ = σ := eq_of_heq (Sigma.ext_iff.mp h3).2
    have h5 : (τ⁻¹ * σ * τ) 1 = σ 1 := congr_arg (fun p : Equiv.Perm (Fin 3) ↦ p 1) h4
    have h6 : (τ⁻¹ * σ * τ) 1 = (2 : Fin 3) := by decide
    have h7 : σ 1 = (0 : Fin 3) := by decide
    rw [h6, h7] at h5
    exact absurd h5 (by decide)

end MultipleConjugationQuandles

section GroupHeapBraidedAlgebra

/-- The group heap ternary operation `T(x, y, z) = x * y⁻¹ * z`. -/
def groupHeapTernary {G : Type*} [Group G] (x y z : G) : G :=
  x * y⁻¹ * z

@[simp]
theorem groupHeapTernary_def {G : Type*} [Group G] (x y z : G) :
    groupHeapTernary x y z = x * y⁻¹ * z :=
  rfl

theorem groupHeapTernary_self_distrib {G : Type*} [Group G] (x y z u v : G) :
    groupHeapTernary (groupHeapTernary x y z) u v =
      groupHeapTernary (groupHeapTernary x u v) (groupHeapTernary y u v)
        (groupHeapTernary z u v) := by
  simp only [groupHeapTernary, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel_left]

/-- The binary rack operation `(x, y) * (u, v) = (x * u⁻¹ * v, y * u⁻¹ * v)` on `G × G`. -/
def groupHeapAct {G : Type*} [Group G] (p q : G × G) : G × G :=
  (groupHeapTernary p.1 q.1 q.2, groupHeapTernary p.2 q.1 q.2)

theorem groupHeapAct_def {G : Type*} [Group G] (p q : G × G) :
    groupHeapAct p q = (p.1 * q.1⁻¹ * q.2, p.2 * q.1⁻¹ * q.2) :=
  rfl

theorem groupHeapAct_self_distrib {G : Type*} [Group G] (p q r : G × G) :
    groupHeapAct (groupHeapAct p q) r =
      groupHeapAct (groupHeapAct p r) (groupHeapAct q r) := by
  ext <;> exact groupHeapTernary_self_distrib _ _ _ _ _

@[simp]
theorem groupHeapAct_inv_cancel {G : Type*} [Group G] (p q : G × G) :
    groupHeapAct (groupHeapAct p q) (q.2, q.1) = p := by
  ext <;> simp [groupHeapAct_def, mul_assoc]

@[simp]
theorem groupHeapAct_cancel_inv {G : Type*} [Group G] (p q : G × G) :
    groupHeapAct (groupHeapAct p (q.2, q.1)) q = p := by
  ext <;> simp [groupHeapAct_def, mul_assoc]

/-- The Mathlib `Rack` structure on `G × G` induced by `groupHeapAct` via
`q ◃ p = groupHeapAct p q`. -/
@[instance_reducible]
def groupHeapRack (G : Type*) [Group G] : Rack (G × G) where
  act q p := groupHeapAct p q
  self_distrib {x y z} := groupHeapAct_self_distrib z y x
  invAct q p := groupHeapAct p (q.2, q.1)
  left_inv q p := groupHeapAct_inv_cancel p q
  right_inv q p := groupHeapAct_cancel_inv p q

/-- Scoped `Rack` instance on `G × G` induced by the group-heap action `groupHeapAct`. -/
scoped instance instRackGroupHeap (G : Type*) [Group G] : Rack (G × G) :=
  groupHeapRack G

/-- Generator multiplication for `groupHeapMul`: `(x, y) * (u, v) = (x, v)` if `y = u`, else `0`. -/
noncomputable def groupHeapMulGen (k G : Type*) [CommRing k] :
    (G × G) → (G × G) → ((G × G) →₀ k)
  | (x, y), (u, v) =>
      @ite _ (y = u) (Classical.propDecidable _) (Finsupp.single (x, v) 1) 0

@[simp]
theorem groupHeapMulGen_same (k G : Type*) [CommRing k] (x y v : G) :
    groupHeapMulGen k G (x, y) (y, v) = Finsupp.single (x, v) 1 := by
  simp [groupHeapMulGen]

@[simp]
theorem groupHeapMulGen_ne (k G : Type*) [CommRing k]
    {x y u v : G} (h : y ≠ u) :
    groupHeapMulGen k G (x, y) (u, v) = 0 := by
  simp [groupHeapMulGen, h]

/-- Multiplication on `(G × G) →₀ k`: `δ_{(x, y)} ⊗ δ_{(u, v)} ↦ δ_{y, u} δ_{(x, v)}`. -/
noncomputable def groupHeapMul (k G : Type*) [CommRing k] :
    T2 k ((G × G) →₀ k) →ₗ[k] ((G × G) →₀ k) :=
  finsuppTensorLift (groupHeapMulGen k G)

@[simp]
theorem groupHeapMul_single_same (k G : Type*) [CommRing k] (x y v : G) :
    groupHeapMul k G (Finsupp.single (x, y) 1 ⊗ₜ[k] Finsupp.single (y, v) 1) =
      Finsupp.single (x, v) 1 := by
  simp [groupHeapMul]

@[simp]
theorem groupHeapMul_single_ne (k G : Type*) [CommRing k]
    {x y u v : G} (h : y ≠ u) :
    groupHeapMul k G (Finsupp.single (x, y) 1 ⊗ₜ[k] Finsupp.single (u, v) 1) = 0 := by
  simp [groupHeapMul, h]

/-- Yang–Baxter operator on `(G × G) →₀ k`:
`δ_{(x, y)} ⊗ δ_{(u, v)} ↦ δ_{(u, v)} ⊗ δ_{(x * u⁻¹ * v, y * u⁻¹ * v)}`. -/
noncomputable def groupHeapYB (k G : Type*) [CommRing k] [Group G] :
    T2 k ((G × G) →₀ k) →ₗ[k] T2 k ((G × G) →₀ k) :=
  finsuppTensorLift (fun p q ↦ Finsupp.single q 1 ⊗ₜ[k] Finsupp.single (groupHeapAct p q) 1)

@[simp]
theorem groupHeapYB_single (k G : Type*) [CommRing k] [Group G] (p q : G × G) :
    groupHeapYB k G (Finsupp.single p 1 ⊗ₜ[k] Finsupp.single q 1) =
      Finsupp.single q 1 ⊗ₜ[k] Finsupp.single (groupHeapAct p q) 1 := by
  simp [groupHeapYB]

/-- Inverse Yang–Baxter operator on `(G × G) →₀ k`:
`δ_{(u, v)} ⊗ δ_{(p, q)} ↦ δ_{(p * v⁻¹ * u, q * v⁻¹ * u)} ⊗ δ_{(u, v)}`. -/
noncomputable def groupHeapYBInv (k G : Type*) [CommRing k] [Group G] :
    T2 k ((G × G) →₀ k) →ₗ[k] T2 k ((G × G) →₀ k) :=
  finsuppTensorLift (fun q r ↦
    Finsupp.single (groupHeapAct r (q.2, q.1)) 1 ⊗ₜ[k] Finsupp.single q 1)

@[simp]
theorem groupHeapYBInv_single (k G : Type*) [CommRing k] [Group G] (q r : G × G) :
    groupHeapYBInv k G (Finsupp.single q 1 ⊗ₜ[k] Finsupp.single r 1) =
      Finsupp.single (groupHeapAct r (q.2, q.1)) 1 ⊗ₜ[k] Finsupp.single q 1 := by
  simp [groupHeapYBInv]

theorem groupHeapYB_comp_inv (k G : Type*) [CommRing k] [Group G] :
    groupHeapYB k G ∘ₗ groupHeapYBInv k G = LinearMap.id := by
  apply finsupp_tensor_ext
  intro q r
  simp

theorem groupHeapYBInv_comp (k G : Type*) [CommRing k] [Group G] :
    groupHeapYBInv k G ∘ₗ groupHeapYB k G = LinearMap.id := by
  apply finsupp_tensor_ext
  intro p q
  simp

theorem isAssociativeMul_groupHeapMul (k G : Type*) [CommRing k] :
    IsAssociativeMul (groupHeapMul k G) := by
  rw [isAssociativeMul_iff]
  apply finsupp_tensor3_ext
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨r, s⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, mul12_tmul, mul23_tmul]
  by_cases hyu : y = u
  · subst hyu
    by_cases hvr : v = r
    · subst hvr
      simp
    · simp [hvr]
  · simp only [groupHeapMul_single_ne k G hyu, TensorProduct.zero_tmul, map_zero]
    by_cases hvr : v = r
    · subst hvr
      simp [hyu]
    · simp [hvr]

theorem isYangBaxter_groupHeapYB (k G : Type*) [CommRing k] [Group G] :
    IsYangBaxter (groupHeapYB k G) := by
  rw [isYangBaxter_iff]
  apply finsupp_tensor3_ext
  intro p q r
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, groupHeapYB_single]
  rw [groupHeapAct_self_distrib p q r]

theorem isYICond_groupHeap (k G : Type*) [CommRing k] [Group G] :
    IsYICond (groupHeapMul k G) (groupHeapYB k G) := by
  rw [isYICond_iff]
  apply finsupp_tensor3_ext
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨r, s⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, groupHeapYB_single]
  by_cases hvr : v = r
  · subst hvr
    simp [groupHeapAct_def, mul_assoc]
  · simp [hvr]

theorem isIYCond_groupHeap (k G : Type*) [CommRing k] [Group G] :
    IsIYCond (groupHeapMul k G) (groupHeapYB k G) := by
  rw [isIYCond_iff]
  apply finsupp_tensor3_ext
  rintro ⟨x, y⟩ ⟨u, v⟩ ⟨r, s⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, groupHeapYB_single]
  by_cases hyu : y = u
  · subst hyu
    simp [groupHeapAct_def]
  · have hne : y * r⁻¹ * s ≠ u * r⁻¹ * s := by
      intro heq
      exact hyu (mul_right_cancel (mul_right_cancel heq))
    simp [groupHeapAct_def, hyu, hne]

/-- The braided algebra `(G × G) →₀ k` associated with the group heap rack of a group `G`. -/
noncomputable def groupHeapBraidedAlgebra (k G : Type*) [CommRing k] [Group G] :
    BraidedAlgebra k ((G × G) →₀ k) where
  mul := groupHeapMul k G
  yb := groupHeapYB k G
  ybInv := groupHeapYBInv k G
  yb_comp_ybInv := groupHeapYB_comp_inv k G
  ybInv_comp_yb := groupHeapYBInv_comp k G
  mul_assoc := isAssociativeMul_groupHeapMul k G
  yb_eq := isYangBaxter_groupHeapYB k G
  yi_cond := isYICond_groupHeap k G
  iy_cond := isIYCond_groupHeap k G

@[simp]
theorem groupHeapBraidedAlgebra_mul (k G : Type*) [CommRing k] [Group G] :
    (groupHeapBraidedAlgebra k G).mul = groupHeapMul k G :=
  rfl

@[simp]
theorem groupHeapBraidedAlgebra_yb (k G : Type*) [CommRing k] [Group G] :
    (groupHeapBraidedAlgebra k G).yb = groupHeapYB k G :=
  rfl

@[simp]
theorem groupHeapBraidedAlgebra_ybInv (k G : Type*) [CommRing k] [Group G] :
    (groupHeapBraidedAlgebra k G).ybInv = groupHeapYBInv k G :=
  rfl

/-- Non-degeneracy witness for `groupHeapBraidedAlgebra` on `Multiplicative ℤ`: non-zero
multiplication and non-identity, non-flip Yang–Baxter operator. -/
theorem exists_nontrivial_groupHeapBraidedAlgebra (k : Type*) [CommRing k] [Nontrivial k] :
    ∃ A : BraidedAlgebra k ((Multiplicative ℤ × Multiplicative ℤ) →₀ k),
      A.mul ≠ 0 ∧ A.yb ≠ LinearMap.id ∧ A.yb ≠ (TensorProduct.comm k _ _).toLinearMap := by
  let g0 : Multiplicative ℤ := Multiplicative.ofAdd 0
  let g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
  let g2 : Multiplicative ℤ := Multiplicative.ofAdd 2
  refine ⟨groupHeapBraidedAlgebra k (Multiplicative ℤ), ?_, ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h
      (Finsupp.single (g0, g0) (1 : k) ⊗ₜ[k] Finsupp.single (g0, g0) (1 : k))
    rw [groupHeapBraidedAlgebra_mul, groupHeapMul_single_same, LinearMap.zero_apply] at h1
    have h2 := congr_arg (fun f : (Multiplicative ℤ × Multiplicative ℤ) →₀ k ↦ f (g0, g0)) h1
    simp at h2
  · intro h
    have h1 := LinearMap.congr_fun h
      (Finsupp.single (g0, g0) (1 : k) ⊗ₜ[k] Finsupp.single (g1, g1) (1 : k))
    rw [groupHeapBraidedAlgebra_yb, groupHeapYB_single, LinearMap.id_apply] at h1
    have h2 := congr_arg Prod.fst (single_tmul_single_inj h1).1
    exact absurd h2 (by decide)
  · intro h
    have h1 := LinearMap.congr_fun h
      (Finsupp.single (g0, g0) (1 : k) ⊗ₜ[k] Finsupp.single (g1, g2) (1 : k))
    rw [groupHeapBraidedAlgebra_yb, groupHeapYB_single, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul] at h1
    have h2 := congr_arg Prod.fst (single_tmul_single_inj h1).2
    simp only [groupHeapAct_def] at h2
    exact absurd h2 (by decide)

end GroupHeapBraidedAlgebra

end Papers.arxiv_2305_04173
