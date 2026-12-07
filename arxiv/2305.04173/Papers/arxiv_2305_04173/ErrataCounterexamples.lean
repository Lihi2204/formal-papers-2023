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

public import Papers.arxiv_2305_04173.BraidedAlgebra
public import Papers.arxiv_2305_04173.BraidedExamples
public import Papers.arxiv_2305_04173.Cohomology2
public import Papers.arxiv_2305_04173.ThirdCohomologyDefs

/-!
# Counterexamples for Source Discrepancies in `arXiv:2305.04173v5`

This module formalizes self-contained counterexamples on concrete mathematical carriers satisfying
all standing and local assumptions of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology* (`arXiv:2305.04173v5`), under standard Lean axioms, paired
with the corresponding repaired statements:

1. **Section 2.1, line 383 (group-heap Yang–Baxter coordinate expansion)**:
   When expanding `R((x, y) ⊗ (u, v)) := (u, v) ⊗ [(x, y) * (u, v)]`, the rightmost coordinate
   expression omits the trailing factor `v` in the first component, writing `(x u⁻¹, y u⁻¹ v)`
   instead of `(x u⁻¹ v, y u⁻¹ v)`. On `G = Multiplicative ℤ` over `ℤ`, `groupHeapYBLiteral` fails
   both the Yang–Baxter equation (`not_isYangBaxter_groupHeapYBLiteral`) and the `YI`/`IY`
   compatibility conditions (`not_isYICond_groupHeapYBLiteral`, `not_isIYCond_groupHeapYBLiteral`),
   whereas `groupHeapYB` from `BraidedExamples.lean` satisfies all braided algebra axioms.
2. **Section 3.3, lines 728–738 (swapped `YI` and `IY` labels on `δ²_YI` and `δ²_IY`)**:
   The display formulas printed under `\delta^2_{\rm YI}` (lines 728–732) and `\delta^2_{\rm IY}`
   (lines 733–737) interchange the `YI` and `IY` compatibility equations relative to Definition 2.1
   (`\eqref{eqn:YI}`, `\eqref{eqn:IY}`) and Lemma 3.6. On a concrete `BraidedAlgebra ℤ (ℤ × ℤ)`
   (`errataItem2BraidedAlgebra ℤ`) and `YIAlgebra ℤ (ℤ × ℤ)` (`errataItem2YIAlgebra ℤ`), the formula
   printed under `\delta^2_{\rm YI}` (`d2YIPrinted`) fails to vanish both on an associative `YI`
   deformation cocycle (`d2YI_zero_and_d2YIPrinted_ne_zero_errataItem2`) and on a `1`-coboundary
   `δ¹_YBH(g)` of the `YI`-algebra (`d2YIPrinted_comp_d1YBH_ne_zero_errataItem2YIAlgebra`), whereas
   the aligned `d2YI` vanishes in both cases.
3. **Section 6.1, lines 1300–1314 (printed 7-term formula for `δ^{3,1}_YI`)**:
   The display formula `d3YI1Printed` printed under `\delta^{3,1}_{\rm YI}` uses `IY`-type tensor
   legs with transposed `(1 ⊗ R)(R ⊗ 1)` in its sixth summand instead of `(R ⊗ 1)(1 ⊗ R)`. On the
   commutative braided algebra `flipBraidedAlgebra ℤ (ℤ × ℤ)` and the explicit 2-cochain
   `errataItem3Cochain = ⟨id, 0⟩`, `d3YI1Printed` fails Proposition 6.1 whether fed the `.yi`
   component (`d3YI1Printed_d2YBH_yi_ne_zero`) or the `.iy` component
   (`d3YI1Printed_d2YBH_iy_ne_zero`), whereas both repaired differentials `d3YI1` and `d3IY1`
   vanish (`d3YI1_d2YBH_yi_eq_zero`, `d3IY1_d2YBH_iy_eq_zero`).
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

/-! ## Item 1: Section 2.1, line 383 — Group-Heap Yang–Baxter Formula -/

section ErrataItem1

/-- The literal coordinate formula `(x, y), (u, v) ↦ (x * u⁻¹, y * u⁻¹ * v)` printed on the
right-hand side of `arXiv:2305.04173v5`, Section 2.1, line 383. -/
def groupHeapActLiteral {G : Type*} [Group G] (p q : G × G) : G × G :=
  (p.1 * q.1⁻¹, p.2 * q.1⁻¹ * q.2)

@[simp]
theorem groupHeapActLiteral_def {G : Type*} [Group G] (p q : G × G) :
    groupHeapActLiteral p q = (p.1 * q.1⁻¹, p.2 * q.1⁻¹ * q.2) :=
  rfl

/-- On `G = Multiplicative ℤ`, `groupHeapActLiteral` fails right self-distributivity. -/
theorem not_self_distrib_groupHeapActLiteral :
    ¬ ∀ p q r : Multiplicative ℤ × Multiplicative ℤ,
      groupHeapActLiteral (groupHeapActLiteral p q) r =
        groupHeapActLiteral (groupHeapActLiteral p r) (groupHeapActLiteral q r) := by
  intro h
  let g0 : Multiplicative ℤ := Multiplicative.ofAdd 0
  let g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
  have h1 := congr_arg Prod.snd (h (g0, g0) (g0, g0) (g0, g1))
  simp only [groupHeapActLiteral_def] at h1
  exact absurd h1 (by decide)

/-- The `k`-linear operator `R_lit` on `(G × G) →₀ k` induced by the literal coordinate formula
`δ_{(x, y)} ⊗ δ_{(u, v)} ↦ δ_{(u, v)} ⊗ δ_{(x * u⁻¹, y * u⁻¹ * v)}` from `arXiv:2305.04173v5`,
Section 2.1, line 383. -/
noncomputable def groupHeapYBLiteral (k G : Type*) [CommRing k] [Group G] :
    T2 k ((G × G) →₀ k) →ₗ[k] T2 k ((G × G) →₀ k) :=
  finsuppTensorLift (fun (p q : G × G) ↦
    Finsupp.single q (1 : k) ⊗ₜ[k] Finsupp.single (groupHeapActLiteral p q) (1 : k))

@[simp]
theorem groupHeapYBLiteral_single (k G : Type*) [CommRing k] [Group G] (p q : G × G) :
    groupHeapYBLiteral k G (Finsupp.single p (1 : k) ⊗ₜ[k] Finsupp.single q (1 : k)) =
      Finsupp.single q (1 : k) ⊗ₜ[k] Finsupp.single (groupHeapActLiteral p q) (1 : k) := by
  simp only [groupHeapYBLiteral, finsuppTensorLift_single]

private noncomputable def tripleBasisCoeff {k α : Type*} [CommRing k] (a₀ b₀ c₀ : α) :
    T3 k (α →₀ k) →ₗ[k] k :=
  TensorProduct.lift
    (TensorProduct.lift
      (mkTrilinear (fun f g h ↦ f a₀ * g b₀ * h c₀)
        (fun _ _ _ _ ↦ by simp [add_mul])
        (fun _ _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ _ ↦ by simp [mul_add, add_mul])
        (fun _ _ _ _ ↦ by simp [mul_left_comm, mul_assoc])
        (fun _ _ _ _ ↦ by simp [mul_add])
        (fun _ _ _ _ ↦ by simp [mul_left_comm])))

@[simp]
private theorem tripleBasisCoeff_tmul {k α : Type*} [CommRing k] (a₀ b₀ c₀ : α)
    (f g h : α →₀ k) :
    tripleBasisCoeff a₀ b₀ c₀ ((f ⊗ₜ[k] g) ⊗ₜ[k] h) = f a₀ * g b₀ * h c₀ :=
  rfl

private noncomputable def pairBasisCoeff {k α : Type*} [CommRing k] (a₀ b₀ : α) :
    T2 k (α →₀ k) →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun f g ↦ f a₀ * g b₀)
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]))

@[simp]
private theorem pairBasisCoeff_tmul {k α : Type*} [CommRing k] (a₀ b₀ : α) (f g : α →₀ k) :
    pairBasisCoeff a₀ b₀ (f ⊗ₜ[k] g) = f a₀ * g b₀ :=
  rfl

/-- Counterexample for Errata Item 1 (Yang–Baxter equation): on `k = ℤ` and
`G = Multiplicative ℤ`, the literal formula `groupHeapYBLiteral` does not satisfy `IsYangBaxter`. -/
theorem not_isYangBaxter_groupHeapYBLiteral :
    ¬ IsYangBaxter (groupHeapYBLiteral ℤ (Multiplicative ℤ)) := by
  rw [isYangBaxter_iff]
  intro h
  let G := Multiplicative ℤ
  let g0 : G := Multiplicative.ofAdd 0
  let g1 : G := Multiplicative.ofAdd 1
  let g2 : G := Multiplicative.ofAdd 2
  let p00 : G × G := (g0, g0)
  let p01 : G × G := (g0, g1)
  let p02 : G × G := (g0, g2)
  have heval := LinearMap.congr_fun h
    ((Finsupp.single p00 (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single p00 (1 : ℤ)) ⊗ₜ[ℤ]
      Finsupp.single p01 (1 : ℤ))
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, groupHeapYBLiteral_single] at heval
  have hp1 : groupHeapActLiteral p00 p00 = p00 := by decide
  have hp2 : groupHeapActLiteral p00 p01 = p01 := by decide
  have hp3 : groupHeapActLiteral p01 p01 = p02 := by decide
  simp only [hp1, hp2, hp3] at heval
  have hproj := congr_arg (tripleBasisCoeff p01 p01 p01) heval
  have hne : p01 ≠ p02 := by decide
  simp only [tripleBasisCoeff_tmul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    mul_one, mul_zero] at hproj
  exact one_ne_zero hproj

/-- Counterexample for Errata Item 1 (`YI` condition): on `k = ℤ` and `G = Multiplicative ℤ`,
`groupHeapMul` and `groupHeapYBLiteral` fail `IsYICond`. -/
theorem not_isYICond_groupHeapYBLiteral :
    ¬ IsYICond (groupHeapMul ℤ (Multiplicative ℤ))
        (groupHeapYBLiteral ℤ (Multiplicative ℤ)) := by
  rw [isYICond_iff]
  intro h
  let G := Multiplicative ℤ
  let g0 : G := Multiplicative.ofAdd 0
  let g1 : G := Multiplicative.ofAdd 1
  let gm1 : G := Multiplicative.ofAdd (-1)
  have heval := LinearMap.congr_fun h
    ((Finsupp.single (g0, g0) (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single (g0, g1) (1 : ℤ)) ⊗ₜ[ℤ]
      Finsupp.single (g1, g0) (1 : ℤ))
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, groupHeapYBLiteral_single,
    groupHeapMul_single_same] at heval
  have ha1 : groupHeapActLiteral (g0, g0) (g0, g1) = (g0, g1) := by decide
  have ha2 : groupHeapActLiteral (g0, g1) (g1, g0) = (gm1, g0) := by decide
  have ha3 : groupHeapActLiteral (g0, g0) (g0, g0) = (g0, g0) := by decide
  simp only [ha1, ha2, ha3] at heval
  have hinj := (single_tmul_single_inj heval).2
  exact absurd (congr_arg Prod.fst hinj) (by decide)

/-- Counterexample for Errata Item 1 (`IY` condition): on `k = ℤ` and `G = Multiplicative ℤ`,
`groupHeapMul` and `groupHeapYBLiteral` fail `IsIYCond`. -/
theorem not_isIYCond_groupHeapYBLiteral :
    ¬ IsIYCond (groupHeapMul ℤ (Multiplicative ℤ))
        (groupHeapYBLiteral ℤ (Multiplicative ℤ)) := by
  rw [isIYCond_iff]
  intro h
  let G := Multiplicative ℤ
  let g0 : G := Multiplicative.ofAdd 0
  let g1 : G := Multiplicative.ofAdd 1
  have heval := LinearMap.congr_fun h
    ((Finsupp.single (g0, g0) (1 : ℤ) ⊗ₜ[ℤ] Finsupp.single (g0, g0) (1 : ℤ)) ⊗ₜ[ℤ]
      Finsupp.single (g0, g1) (1 : ℤ))
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, leg23_tmul,
    TensorProduct.assoc_symm_tmul, mul12_tmul, mul23_tmul, groupHeapYBLiteral_single,
    groupHeapMul_single_same] at heval
  have ha1 : groupHeapActLiteral (g0, g0) (g0, g1) = (g0, g1) := by decide
  have hne : g1 ≠ g0 := by decide
  rw [ha1, groupHeapMul_single_ne ℤ G hne, TensorProduct.tmul_zero] at heval
  have hproj := congr_arg (pairBasisCoeff (g0, g1) (g0, g1)) heval
  simp only [map_zero, pairBasisCoeff_tmul, Finsupp.single_eq_same, mul_one] at hproj
  exact zero_ne_one hproj

/-- Repaired statement for Errata Item 1: restoring the factor `v` in the first component
(`groupHeapYB`) yields a `BraidedAlgebra` satisfying `IsYangBaxter`, `IsYICond`, and `IsIYCond`. -/
theorem groupHeapYB_repaired_laws (k G : Type*) [CommRing k] [Group G] :
    IsYangBaxter (groupHeapYB k G) ∧
      IsYICond (groupHeapMul k G) (groupHeapYB k G) ∧
      IsIYCond (groupHeapMul k G) (groupHeapYB k G) :=
  ⟨isYangBaxter_groupHeapYB k G, isYICond_groupHeap k G, isIYCond_groupHeap k G⟩

end ErrataItem1

/-! ## Item 2: Section 3.3, lines 728–738 — Swapped `δ²_YI` and `δ²_IY` Labels -/

section ErrataItem2

/-- The differential expression printed under the label `\delta^2_{\rm YI}(\phi \oplus \psi)` in
`arXiv:2305.04173v5`, Section 3.3, lines 728–732:
`(1 ⊗ ψ)(R ⊗ 1)(1 ⊗ R) + (1 ⊗ μ)(φ ⊗ 1)(1 ⊗ R) + (1 ⊗ μ)(R ⊗ 1)(1 ⊗ φ) - R(ψ ⊗ 1) - φ(μ ⊗ 1)`. -/
def d2YIPrinted {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHTwoCochain k V →ₗ[k] (T3 k V →ₗ[k] T2 k V) where
  toFun c :=
    mul23 c.mul ∘ₗ leg12 R ∘ₗ leg23 R +
    mul23 μ ∘ₗ leg12 c.yb ∘ₗ leg23 R +
    mul23 μ ∘ₗ leg12 R ∘ₗ leg23 c.yb -
    R ∘ₗ mul12 c.mul -
    c.yb ∘ₗ mul12 μ
  map_add' c₁ c₂ := by
    simp only [YBHTwoCochain.add_yb, YBHTwoCochain.add_mul, mul12_add, mul23_add,
      leg12_add, leg23_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r c := by
    simp only [YBHTwoCochain.smul_yb, YBHTwoCochain.smul_mul, mul12_smul, mul23_smul,
      leg12_smul, leg23_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub, smul_add]

/-- The differential expression printed under the label `\delta^2_{\rm IY}(\phi \oplus \psi)` in
`arXiv:2305.04173v5`, Section 3.3, lines 733–737:
`(ψ ⊗ 1)(1 ⊗ R)(R ⊗ 1) + (μ ⊗ 1)(1 ⊗ φ)(R ⊗ 1) + (μ ⊗ 1)(1 ⊗ R)(φ ⊗ 1) - R(1 ⊗ ψ) - φ(1 ⊗ μ)`. -/
def d2IYPrinted {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHTwoCochain k V →ₗ[k] (T3 k V →ₗ[k] T2 k V) where
  toFun c :=
    mul12 c.mul ∘ₗ leg23 R ∘ₗ leg12 R +
    mul12 μ ∘ₗ leg23 c.yb ∘ₗ leg12 R +
    mul12 μ ∘ₗ leg23 R ∘ₗ leg12 c.yb -
    R ∘ₗ mul23 c.mul -
    c.yb ∘ₗ mul23 μ
  map_add' c₁ c₂ := by
    simp only [YBHTwoCochain.add_yb, YBHTwoCochain.add_mul, mul12_add, mul23_add,
      leg12_add, leg23_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r c := by
    simp only [YBHTwoCochain.smul_yb, YBHTwoCochain.smul_mul, mul12_smul, mul23_smul,
      leg12_smul, leg23_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub, smul_add]

theorem d2YIPrinted_eq_d2IY {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    d2YIPrinted μ R = d2IY μ R :=
  rfl

theorem d2IYPrinted_eq_d2YI {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    d2IYPrinted μ R = d2YI μ R :=
  rfl

/-- Involutory sign-flip endomorphism `(a, b) ↦ (a, -b)` on `k × k`. -/
def errata2SignFlip (k : Type*) [CommRing k] : (k × k) →ₗ[k] (k × k) :=
  LinearMap.prod (LinearMap.fst k k k) (-LinearMap.snd k k k)

@[simp]
theorem errata2SignFlip_apply (k : Type*) [CommRing k] (p : k × k) :
    errata2SignFlip k p = (p.1, -p.2) :=
  rfl

theorem errata2SignFlip_idem (k : Type*) [CommRing k] (p : k × k) :
    errata2SignFlip k (errata2SignFlip k p) = p := by
  ext <;> simp

/-- Invertible Yang–Baxter operator `x ⊗ y ↦ (y.1, -y.2) ⊗ x` on `k × k`. -/
def errata2YB (k : Type*) [CommRing k] : T2 k (k × k) →ₗ[k] T2 k (k × k) :=
  (errata2SignFlip k).rTensor (k × k) ∘ₗ (TensorProduct.comm k (k × k) (k × k)).toLinearMap

@[simp]
theorem errata2YB_tmul (k : Type*) [CommRing k] (x y : k × k) :
    errata2YB k (x ⊗ₜ[k] y) = errata2SignFlip k y ⊗ₜ[k] x :=
  rfl

/-- Two-sided inverse `u ⊗ v ↦ v ⊗ (u.1, -u.2)` of `errata2YB k`. -/
def errata2YBInv (k : Type*) [CommRing k] : T2 k (k × k) →ₗ[k] T2 k (k × k) :=
  (TensorProduct.comm k (k × k) (k × k)).toLinearMap ∘ₗ (errata2SignFlip k).rTensor (k × k)

@[simp]
theorem errata2YBInv_tmul (k : Type*) [CommRing k] (u v : k × k) :
    errata2YBInv k (u ⊗ₜ[k] v) = v ⊗ₜ[k] errata2SignFlip k u :=
  rfl

theorem errata2YB_comp_inv (k : Type*) [CommRing k] :
    errata2YB k ∘ₗ errata2YBInv k = LinearMap.id := by
  apply ext2
  intro u v
  simp only [LinearMap.coe_comp, Function.comp_apply, errata2YBInv_tmul, errata2YB_tmul,
    errata2SignFlip_idem, LinearMap.id_apply]

theorem errata2YBInv_comp (k : Type*) [CommRing k] :
    errata2YBInv k ∘ₗ errata2YB k = LinearMap.id := by
  apply ext2
  intro x y
  simp only [LinearMap.coe_comp, Function.comp_apply, errata2YB_tmul, errata2YBInv_tmul,
    errata2SignFlip_idem, LinearMap.id_apply]

theorem isYangBaxter_errata2YB (k : Type*) [CommRing k] :
    IsYangBaxter (errata2YB k) := by
  rw [isYangBaxter_iff]
  apply TensorProduct.ext'
  intro xy z
  induction xy using TensorProduct.inductionOn with
  | tmul x y => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

/-- Concrete braided algebra on `k × k` with zero multiplication and Yang–Baxter operator
`errata2YB k`. -/
def errataItem2BraidedAlgebra (k : Type*) [CommRing k] : BraidedAlgebra k (k × k) where
  mul := 0
  yb := errata2YB k
  ybInv := errata2YBInv k
  yb_comp_ybInv := errata2YB_comp_inv k
  ybInv_comp_yb := errata2YBInv_comp k
  mul_assoc := by simp
  yb_eq := isYangBaxter_errata2YB k
  yi_cond := by simp
  iy_cond := by simp

@[simp]
theorem errataItem2BraidedAlgebra_mul (k : Type*) [CommRing k] :
    (errataItem2BraidedAlgebra k).mul = 0 :=
  rfl

@[simp]
theorem errataItem2BraidedAlgebra_yb (k : Type*) [CommRing k] :
    (errataItem2BraidedAlgebra k).yb = errata2YB k :=
  rfl

/-- Associative binary multiplication `(a₁, b₁) ⊗ (a₂, b₂) ↦ (a₁ * a₂, 0)` on `k × k`. -/
def errata2AssocMul (k : Type*) [CommRing k] : T2 k (k × k) →ₗ[k] (k × k) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun x y ↦ (x.1 * y.1, (0 : k)))
      (fun _ _ _ ↦ by ext <;> simp [add_mul])
      (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
      (fun _ _ _ ↦ by ext <;> simp [mul_add])
      (fun _ _ _ ↦ by ext <;> simp [mul_left_comm]))

@[simp]
theorem errata2AssocMul_tmul (k : Type*) [CommRing k] (x y : k × k) :
    errata2AssocMul k (x ⊗ₜ[k] y) = (x.1 * y.1, 0) :=
  rfl

theorem isAssociativeMul_errata2AssocMul (k : Type*) [CommRing k] :
    IsAssociativeMul (errata2AssocMul k) := by
  rw [isAssociativeMul_iff]
  apply ext3
  intro x y z
  simp [mul_assoc]

theorem isYICond_errata2AssocMul (k : Type*) [CommRing k] :
    IsYICond (errata2AssocMul k) (errata2YB k) := by
  rw [isYICond_iff]
  apply ext3
  intro x y z
  simp

private def sndFstPairing (k : Type*) [CommRing k] : T2 k (k × k) →ₗ[k] k :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun u v ↦ u.2 * v.1)
      (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]))

@[simp]
private theorem sndFstPairing_tmul (k : Type*) [CommRing k] (u v : k × k) :
    sndFstPairing k (u ⊗ₜ[k] v) = u.2 * v.1 :=
  rfl

theorem not_isIYCond_errata2AssocMul : ¬ IsIYCond (errata2AssocMul ℤ) (errata2YB ℤ) := by
  rw [isIYCond_iff]
  intro h
  have heval := congr_arg (sndFstPairing ℤ)
    (LinearMap.congr_fun h ((((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) ⊗ₜ[ℤ]
      ((0 : ℤ), (1 : ℤ))))
  simp at heval

private theorem d2YI_zero_errata2 (k : Type*) [CommRing k] :
    d2YI (errataItem2BraidedAlgebra k).mul (errataItem2BraidedAlgebra k).yb
        ⟨0, errata2AssocMul k⟩ = 0 := by
  apply ext3
  intro x y z
  simp [d2YI_mk]

private theorem eval_d2IY_errata2 (k : Type*) [CommRing k] :
    sndFstPairing k
        (d2IY (errataItem2BraidedAlgebra k).mul (errataItem2BraidedAlgebra k).yb
          ⟨0, errata2AssocMul k⟩
          ((((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k))) ⊗ₜ[k] ((0 : k), (1 : k)))) =
      (2 : k) := by
  simp [d2IY_mk]
  ring

/-- Counterexample 2(a) on `errataItem2BraidedAlgebra ℤ`: the 2-cochain `c = ⟨0, errata2AssocMul ℤ⟩`
defines a genuine associative `YI` deformation (`d2YI = 0`), whereas the formula `d2YIPrinted`
printed under `\delta^2_{\rm YI}` on line 728 is non-zero. -/
theorem d2YI_zero_and_d2YIPrinted_ne_zero_errataItem2 :
    let A := errataItem2BraidedAlgebra ℤ
    let c : YBHTwoCochain ℤ (ℤ × ℤ) := ⟨0, errata2AssocMul ℤ⟩
    d2YI A.mul A.yb c = 0 ∧ d2YIPrinted A.mul A.yb c ≠ 0 ∧ d2IY A.mul A.yb c ≠ 0 := by
  intro A c
  have hYI : d2YI A.mul A.yb c = 0 := d2YI_zero_errata2 ℤ
  have hIY : d2IY A.mul A.yb c ≠ 0 := by
    intro h
    have h1 := eval_d2IY_errata2 ℤ
    change sndFstPairing ℤ ((d2IY A.mul A.yb c) _) = 2 at h1
    rw [h, LinearMap.zero_apply, map_zero] at h1
    exact absurd h1 (by decide)
  exact ⟨hYI, by rwa [d2YIPrinted_eq_d2IY], hIY⟩

/-- Concrete `YIAlgebra k (k × k)` formed by `(errata2AssocMul k, errata2YB k)`. -/
def errataItem2YIAlgebra (k : Type*) [CommRing k] : YIAlgebra k (k × k) where
  mul := errata2AssocMul k
  yb := errata2YB k
  ybInv := errata2YBInv k
  yb_comp_ybInv := errata2YB_comp_inv k
  ybInv_comp_yb := errata2YBInv_comp k
  mul_assoc := isAssociativeMul_errata2AssocMul k
  yb_eq := isYangBaxter_errata2YB k
  yi_cond := isYICond_errata2AssocMul k

@[simp]
theorem errataItem2YIAlgebra_mul (k : Type*) [CommRing k] :
    (errataItem2YIAlgebra k).mul = errata2AssocMul k :=
  rfl

@[simp]
theorem errataItem2YIAlgebra_yb (k : Type*) [CommRing k] :
    (errataItem2YIAlgebra k).yb = errata2YB k :=
  rfl

/-- Coordinate-swap 1-cochain `(a, b) ↦ (b, a)` on `k × k`. -/
def errata2CoordSwap (k : Type*) [CommRing k] : (k × k) →ₗ[k] (k × k) :=
  LinearMap.prod (LinearMap.snd k k k) (LinearMap.fst k k k)

@[simp]
theorem errata2CoordSwap_apply (k : Type*) [CommRing k] (p : k × k) :
    errata2CoordSwap k p = (p.2, p.1) :=
  rfl

private theorem eval_d2IY_d1YBH_errata2 :
    sndFstPairing ℤ
        (d2IY (errataItem2YIAlgebra ℤ).mul (errataItem2YIAlgebra ℤ).yb
          (d1YBH (errataItem2YIAlgebra ℤ).mul (errataItem2YIAlgebra ℤ).yb (errata2CoordSwap ℤ))
          ((((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ))) ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)))) =
      (2 : ℤ) := by
  simp only [errataItem2YIAlgebra_mul, errataItem2YIAlgebra_yb, d2IY_apply, d1YBH_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    leg23_tmul, mul12_tmul]
  simp [d1YB_apply, TensorProduct.tmul_add, TensorProduct.tmul_sub]

/-- Counterexample 2(b) on `errataItem2YIAlgebra ℤ`: on a genuine `YI`-algebra, the `YI`
differential satisfies `δ²_YI ∘ δ¹_YBH = 0` (`d2YI_comp_d1YBH`), whereas the swapped formula
`d2YIPrinted` printed under `\delta^2_{\rm YI}` fails Proposition 3.3 on `errata2CoordSwap ℤ`. -/
theorem d2YIPrinted_comp_d1YBH_ne_zero_errataItem2YIAlgebra :
    let Y := errataItem2YIAlgebra ℤ
    let g := errata2CoordSwap ℤ
    d2YI Y.mul Y.yb (d1YBH Y.mul Y.yb g) = 0 ∧
      d2YIPrinted Y.mul Y.yb (d1YBH Y.mul Y.yb g) ≠ 0 ∧
      d2IY Y.mul Y.yb (d1YBH Y.mul Y.yb g) ≠ 0 := by
  intro Y g
  have hYI : d2YI Y.mul Y.yb (d1YBH Y.mul Y.yb g) = 0 :=
    LinearMap.congr_fun (d2YI_comp_d1YBH ((isYICond_iff _ _).mpr Y.yi_cond)) g
  have hIY : d2IY Y.mul Y.yb (d1YBH Y.mul Y.yb g) ≠ 0 := by
    intro h
    have h1 := eval_d2IY_d1YBH_errata2
    change sndFstPairing ℤ ((d2IY Y.mul Y.yb (d1YBH Y.mul Y.yb g)) _) = 2 at h1
    rw [h, LinearMap.zero_apply, map_zero] at h1
    exact absurd h1 (by decide)
  exact ⟨hYI, by rwa [d2YIPrinted_eq_d2IY], hIY⟩

end ErrataItem2

/-! ## Item 3: Section 6.1, lines 1300–1314 — Printed 7-Term `δ^{3,1}_YI` Operator -/

section ErrataItem3

/-- The literal 7-term operator printed under `\delta^{3,1}_{\rm YI}(\beta \oplus \alpha)` in
`arXiv:2305.04173v5`, Section 6.1, lines 1300–1314:
`(1 ⊗ B)(α ⊗ 1)(1^{\otimes 2} ⊗ B) + (1 ⊗ α)(B ⊗ 1^{\otimes 2})(1 ⊗ B ⊗ 1)(1^{\otimes 2} ⊗ B)`
`+ (1^{\otimes 2} ⊗ M)(1 ⊗ B ⊗ 1)(B ⊗ 1^{\otimes 2})(1 ⊗ β)`
`+ (1^{\otimes 2} ⊗ M)(β ⊗ 1)(1^{\otimes 2} ⊗ B)(1 ⊗ B ⊗ 1)`
`- β(M ⊗ 1^{\otimes 2}) - (1 ⊗ B)(B ⊗ 1)(α ⊗ 1)`
`- (B ⊗ 1)(1 ⊗ α)(B ⊗ 1^{\otimes 2})(1 ⊗ B ⊗ 1)`. -/
def d3YI1Printed {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) : T4 k V →ₗ[k] T3 k V :=
  leg23 B ∘ₗ map12_4 α ∘ₗ leg34_4 B +
  map23_4 α ∘ₗ leg12_4 B ∘ₗ leg23_4 B ∘ₗ leg34_4 B +
  mul34_4 M ∘ₗ leg23_4 B ∘ₗ leg12_4 B ∘ₗ end234_4 β +
  mul34_4 M ∘ₗ end123_4 β ∘ₗ leg34_4 B ∘ₗ leg23_4 B -
  β ∘ₗ mul12_4 M -
  leg23 B ∘ₗ leg12 B ∘ₗ map12_4 α -
  leg12 B ∘ₗ map23_4 α ∘ₗ leg12_4 B ∘ₗ leg23_4 B

/-- Exact algebraic difference between `d3YI1Printed` and the `IY` operator `d3IY1`:
6 of the 7 summands coincide with `d3IY1`, while the sixth summand swaps `(B ⊗ 1)(1 ⊗ B)` to
`(1 ⊗ B)(B ⊗ 1)`. -/
theorem d3YI1Printed_sub_d3IY1 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (M : T2 k V →ₗ[k] V) (B : T2 k V →ₗ[k] T2 k V)
    (β : T3 k V →ₗ[k] T3 k V) (α : T3 k V →ₗ[k] T2 k V) :
    d3YI1Printed M B β α - d3IY1 M B β α =
      (leg12 B ∘ₗ leg23 B - leg23 B ∘ₗ leg12 B) ∘ₗ map12_4 α := by
  rw [d3YI1Printed, d3IY1_def]
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
  abel

/-- Canonical commutative braided algebra on `ℤ × ℤ` with componentwise multiplication and tensor
flip braiding, used as the genuine carrier for Errata Item 3. -/
def errataItem3BraidedAlgebra : BraidedAlgebra ℤ (ℤ × ℤ) :=
  flipBraidedAlgebra ℤ (ℤ × ℤ)

@[simp]
theorem errataItem3BraidedAlgebra_mul :
    errataItem3BraidedAlgebra.mul = LinearMap.mul' ℤ (ℤ × ℤ) :=
  rfl

@[simp]
theorem errataItem3BraidedAlgebra_yb :
    errataItem3BraidedAlgebra.yb = (TensorProduct.comm ℤ (ℤ × ℤ) (ℤ × ℤ)).toLinearMap :=
  rfl

/-- Explicit 2-cochain `c = ⟨id, 0⟩` on `ℤ × ℤ` witnessing `d3YI1Printed ∘ d2YBH ≠ 0`. -/
def errataItem3Cochain : YBHTwoCochain ℤ (ℤ × ℤ) :=
  ⟨LinearMap.id, 0⟩

@[simp]
theorem errataItem3Cochain_yb : errataItem3Cochain.yb = LinearMap.id := rfl

@[simp]
theorem errataItem3Cochain_mul : errataItem3Cochain.mul = 0 := rfl

private theorem d2YB_comm_id :
    d2YB (TensorProduct.comm ℤ (ℤ × ℤ) (ℤ × ℤ)).toLinearMap LinearMap.id = 0 := by
  apply ext3
  intro x y z
  simp [d2YB_apply]

private def fstFstSndProj : T3 ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  TensorProduct.lift
    (TensorProduct.lift
      (mkTrilinear (fun a b c ↦ a.1 * b.1 * c.2)
        (fun _ _ _ _ ↦ by simp [add_mul])
        (fun _ _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ _ ↦ by simp [mul_add, add_mul])
        (fun _ _ _ _ ↦ by simp [mul_left_comm, mul_assoc])
        (fun _ _ _ _ ↦ by simp [mul_add])
        (fun _ _ _ _ ↦ by simp [mul_left_comm])))

@[simp]
private theorem fstFstSndProj_tmul (a b c : ℤ × ℤ) :
    fstFstSndProj ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) = a.1 * b.1 * c.2 :=
  rfl

/-- Counterexample 3(a): on `errataItem3BraidedAlgebra = flipBraidedAlgebra ℤ (ℤ × ℤ)` and
`errataItem3Cochain = ⟨id, 0⟩`, `d3YI1Printed` applied to `(.yb, .yi)` of `d2YBH c` is non-zero. -/
theorem d3YI1Printed_d2YBH_yi_ne_zero :
    let A := errataItem3BraidedAlgebra
    let d := d2YBH A.mul A.yb errataItem3Cochain
    d3YI1Printed A.mul A.yb d.yb d.yi ≠ 0 := by
  intro A d h
  have hβ : d.yb = 0 := by
    simp [d, A, d2YB_comm_id]
  have heval := congr_arg fstFstSndProj
    (LinearMap.congr_fun h ((((1, 0) ⊗ₜ[ℤ] (1, 0)) ⊗ₜ[ℤ] (0, 1)) ⊗ₜ[ℤ] (1, 0)))
  rw [hβ] at heval
  simp [d3YI1Printed, d, A, d2YI_apply] at heval

/-- Counterexample 3(b): on `errataItem3BraidedAlgebra = flipBraidedAlgebra ℤ (ℤ × ℤ)` and
`errataItem3Cochain = ⟨id, 0⟩`, `d3YI1Printed` applied to `(.yb, .iy)` of `d2YBH c` is also
non-zero. -/
theorem d3YI1Printed_d2YBH_iy_ne_zero :
    let A := errataItem3BraidedAlgebra
    let d := d2YBH A.mul A.yb errataItem3Cochain
    d3YI1Printed A.mul A.yb d.yb d.iy ≠ 0 := by
  intro A d h
  have hβ : d.yb = 0 := by
    simp [d, A, d2YB_comm_id]
  have heval := congr_arg fstFstSndProj
    (LinearMap.congr_fun h ((((1, 0) ⊗ₜ[ℤ] (1, 0)) ⊗ₜ[ℤ] (0, 1)) ⊗ₜ[ℤ] (1, 0)))
  rw [hβ] at heval
  simp [d3YI1Printed, d, A, d2IY_apply] at heval

/-- Repaired Proposition 6.1 witness (`YI` component): the corrected operator `d3YI1` vanishes on
`((d2YBH c).yb, (d2YBH c).yi)` for `errataItem3Cochain`. -/
theorem d3YI1_d2YBH_yi_eq_zero :
    let A := errataItem3BraidedAlgebra
    let d := d2YBH A.mul A.yb errataItem3Cochain
    d3YI1 A.mul A.yb d.yb d.yi = 0 := by
  intro A d
  have hβ : d.yb = 0 := by
    simp [d, A, d2YB_comm_id]
  rw [hβ]
  apply ext4
  intro x y z w
  simp only [d3YI1_def, d, A, errataItem3BraidedAlgebra_mul, errataItem3BraidedAlgebra_yb,
    d2YBH_yi, d2YI_apply, errataItem3Cochain_yb, errataItem3Cochain_mul,
    mul12_zero, mul23_zero, leg12_id, leg23_id, end123_4_zero, end234_4_zero,
    LinearMap.zero_comp, LinearMap.comp_zero, zero_add, sub_zero, add_zero]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, leg12_4_tmul, leg23_4_tmul, leg34_4_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, map12_4_tmul, map23_4_tmul,
    mul12_tmul, mul23_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    map_add, map_sub, leg12_tmul, leg23_tmul, mul_comm]
  abel

/-- Repaired Proposition 6.1 witness (`IY` component): the corrected operator `d3IY1` vanishes on
`((d2YBH c).yb, (d2YBH c).iy)` for `errataItem3Cochain`. -/
theorem d3IY1_d2YBH_iy_eq_zero :
    let A := errataItem3BraidedAlgebra
    let d := d2YBH A.mul A.yb errataItem3Cochain
    d3IY1 A.mul A.yb d.yb d.iy = 0 := by
  intro A d
  have hβ : d.yb = 0 := by
    simp [d, A, d2YB_comm_id]
  rw [hβ]
  apply ext4
  intro x y z w
  simp only [d3IY1_def, d, A, errataItem3BraidedAlgebra_mul, errataItem3BraidedAlgebra_yb,
    d2YBH_iy, d2IY_apply, errataItem3Cochain_yb, errataItem3Cochain_mul,
    mul12_zero, mul23_zero, leg12_id, leg23_id, end123_4_zero, end234_4_zero,
    LinearMap.zero_comp, LinearMap.comp_zero, zero_add, sub_zero, add_zero]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.zero_apply, leg12_4_tmul, leg23_4_tmul, leg34_4_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, map12_4_tmul, map23_4_tmul,
    mul12_tmul, mul23_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    map_add, map_sub, leg12_tmul, leg23_tmul, mul_comm]
  abel

end ErrataItem3

end Papers.arxiv_2305_04173
