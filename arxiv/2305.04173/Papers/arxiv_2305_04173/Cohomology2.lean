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
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Low-Dimensional Yang–Baxter Hochschild Cohomology

This module formalizes low-dimensional Hochschild, Yang–Baxter, and Yang–Baxter Hochschild (`YBH`)
cohomology up to dimension 3 (Sections 3.1–3.3 of Masahico Saito and Emanuele Zappala,
*Yang-Baxter Hochschild Cohomology*, `arXiv:2305.04173v5`), under standard Lean axioms:

1. **Hochschild cohomology up to dimension 3** (Section 3.1): cochain spaces `C0H`, `C1H`, `C2H`,
   `C3H`, differentials `d0H`, `d1H`, `d2H`, cochain-complex identities `d1H_comp_d0H` and
   `d2H_comp_d1H` for associative multiplications, 2-cocycles `hochschildTwoCocycles`,
   1-coboundaries `hochschildTwoCoboundaries`, and `HochschildH2`.
2. **Yang–Baxter cohomology up to dimension 3** (Section 3.2): cochain spaces `C0YB`, `C1YB`,
   `C2YB`, `C3YB`, differentials `d0YB`, `d1YB`, `d2YB`, the cochain-complex identities
   `d1YB_comp_d0YB` and `d2YB_comp_d1YB` (Lemma 3.1), 2-cocycles `ybTwoCocycles`, 1-coboundaries
   `ybTwoCoboundaries`, and `YBH2`.
3. **Yang–Baxter Hochschild (`YBH`) cohomology up to dimension 3** (Section 3.3): cochain spaces
   `C0YBH`, `C1YBH`, `YBHTwoCochain` (`C2YBH`), and `YBHThreeCochain` (`C3YBH`), differentials
   `d0YBH`, `d1YBH`, `d2YI`, `d2IY`, `d2YBH`, cochain-complex identities `d1YBH_comp_d0YBH`,
   `d2YI_comp_d1YBH`, `d2IY_comp_d1YBH`, and `d2YBH_comp_d1YBH` (Proposition 3.3), 2-cocycles
   `ybhTwoCocycles`, 1-coboundaries `ybhTwoCoboundaries`, and `H2YBH`.

## Source correspondence

- `YBHoch_arXiv_v3.tex`, Section 3.1: `C0H`, `C1H`, `C2H`, `C3H`, `d0H`, `d1H`, `d2H`,
  `d1H_comp_d0H`, `d2H_comp_d1H`, `IsHochschildTwoCocycle`, `hochschildTwoCocycles`,
  `hochschildTwoCoboundaries`, `HochschildH2`
- `YBHoch_arXiv_v3.tex`, Section 3.2, Lemma 3.1: `C0YB`, `C1YB`, `C2YB`, `C3YB`,
  `d0YB`, `d1YB`, `d2YB`, `d1YB_comp_d0YB`, `d2YB_comp_d1YB`, `IsYBTwoCocycle`, `ybTwoCocycles`,
  `ybTwoCoboundaries`, `YBH2`
- `YBHoch_arXiv_v3.tex`, Section 3.3, Proposition 3.3: `C0YBH`, `C1YBH`,
  `YBHTwoCochain`, `C2YBH`, `YBHThreeCochain`, `C3YBH`, `d1YBH`, `d2YI`, `d2IY`, `d2YBH`,
  `d2YI_comp_d1YBH`, `d2IY_comp_d1YBH`, `d2YBH_comp_d1YBH`, `IsYBHTwoCocycle`,
  `ybhTwoCocycles`, `ybhTwoCoboundaries`, `H2YBH`

## Formalization Notes

- In `YBHoch_arXiv_v3.tex` (Section 3.3, lines 728–738, and echoed in Section 6, lines 1568–1570),
  the `YI` and `IY` subscript labels on the two middle differentials $\delta^2_{\mathrm{YI}}$ and
  $\delta^2_{\mathrm{IY}}$ were swapped relative to Equations `\eqref{eqn:YI}` and `\eqref{eqn:IY}`,
  the caption on line 739, and Lemma 3.6. Here `d2YI` and `d2IY` follow
  Equations `\eqref{eqn:YI}` and `\eqref{eqn:IY}` consistently.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2305_04173

section TensorLegHelpers

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

@[simp]
theorem leg12_neg (R : T2 k V →ₗ[k] T2 k V) : leg12 (-R) = -leg12 R := by
  apply ext3
  intro x y z
  simp [TensorProduct.neg_tmul]

@[simp]
theorem leg12_sub (R S : T2 k V →ₗ[k] T2 k V) : leg12 (R - S) = leg12 R - leg12 S := by
  rw [sub_eq_add_neg, leg12_add, leg12_neg, ← sub_eq_add_neg]

@[simp]
theorem leg23_neg (R : T2 k V →ₗ[k] T2 k V) : leg23 (-R) = -leg23 R := by
  apply ext3
  intro x y z
  simp [TensorProduct.tmul_neg]

@[simp]
theorem leg23_sub (R S : T2 k V →ₗ[k] T2 k V) : leg23 (R - S) = leg23 R - leg23 S := by
  rw [sub_eq_add_neg, leg23_add, leg23_neg, ← sub_eq_add_neg]

@[simp]
theorem mul12_neg (μ : T2 k V →ₗ[k] V) : mul12 (-μ) = -mul12 μ := by
  apply ext3
  intro x y z
  simp [TensorProduct.neg_tmul]

@[simp]
theorem mul12_sub (μ ν : T2 k V →ₗ[k] V) : mul12 (μ - ν) = mul12 μ - mul12 ν := by
  rw [sub_eq_add_neg, mul12_add, mul12_neg, ← sub_eq_add_neg]

@[simp]
theorem mul23_neg (μ : T2 k V →ₗ[k] V) : mul23 (-μ) = -mul23 μ := by
  apply ext3
  intro x y z
  simp [TensorProduct.tmul_neg]

@[simp]
theorem mul23_sub (μ ν : T2 k V →ₗ[k] V) : mul23 (μ - ν) = mul23 μ - mul23 ν := by
  rw [sub_eq_add_neg, mul23_add, mul23_neg, ← sub_eq_add_neg]

private theorem leg23_rTensor_eq_leg12_lTensor (f : V →ₗ[k] V) :
    leg23 (f.rTensor V) = leg12 (f.lTensor V) := by
  apply ext3
  intro x y z
  simp

private theorem leg12_rTensor_comm_leg23 (R : T2 k V →ₗ[k] T2 k V) (f : V →ₗ[k] V) :
    leg12 (f.rTensor V) ∘ₗ leg23 R = leg23 R ∘ₗ leg12 (f.rTensor V) := by
  apply ext3
  intro x y z
  simp only [LinearMap.coe_comp, Function.comp_apply, leg12_tmul, LinearMap.rTensor_tmul,
    leg23_tmul]
  induction R (y ⊗ₜ[k] z) using TensorProduct.inductionOn with
  | tmul u v => rfl
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

private theorem leg12_rTensor_comm_leg23_right (R : T2 k V →ₗ[k] T2 k V) (f : V →ₗ[k] V)
    (g : T3 k V →ₗ[k] T3 k V) :
    leg12 (f.rTensor V) ∘ₗ leg23 R ∘ₗ g = leg23 R ∘ₗ leg12 (f.rTensor V) ∘ₗ g := by
  rw [← LinearMap.comp_assoc, leg12_rTensor_comm_leg23, LinearMap.comp_assoc]

private theorem leg23_lTensor_comm_leg12 (R : T2 k V →ₗ[k] T2 k V) (f : V →ₗ[k] V) :
    leg23 (f.lTensor V) ∘ₗ leg12 R = leg12 R ∘ₗ leg23 (f.lTensor V) := by
  apply ext3
  intro x y z
  have h : ∀ t : T2 k V, leg23 (f.lTensor V) (t ⊗ₜ[k] z) = t ⊗ₜ[k] f z := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  calc (leg23 (f.lTensor V) ∘ₗ leg12 R) ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
      = leg23 (f.lTensor V) (R (x ⊗ₜ[k] y) ⊗ₜ[k] z) := rfl
    _ = R (x ⊗ₜ[k] y) ⊗ₜ[k] f z := h (R (x ⊗ₜ[k] y))
    _ = (leg12 R ∘ₗ leg23 (f.lTensor V)) ((x ⊗ₜ[k] y) ⊗ₜ[k] z) := by simp

private theorem leg23_lTensor_comm_leg12_right (R : T2 k V →ₗ[k] T2 k V) (f : V →ₗ[k] V)
    (g : T3 k V →ₗ[k] T3 k V) :
    leg23 (f.lTensor V) ∘ₗ leg12 R ∘ₗ g = leg12 R ∘ₗ leg23 (f.lTensor V) ∘ₗ g := by
  rw [← LinearMap.comp_assoc, leg23_lTensor_comm_leg12, LinearMap.comp_assoc]

private theorem mul12_comp_rTensor (f : V →ₗ[k] V) (μ : T2 k V →ₗ[k] V) :
    mul12 (f ∘ₗ μ) = f.rTensor V ∘ₗ mul12 μ := by
  apply ext3
  intro x y z
  simp

private theorem mul23_comp_lTensor (f : V →ₗ[k] V) (μ : T2 k V →ₗ[k] V) :
    mul23 (f ∘ₗ μ) = f.lTensor V ∘ₗ mul23 μ := by
  apply ext3
  intro x y z
  simp

private theorem mul12_comp_leg23_lTensor (μ : T2 k V →ₗ[k] V) (f : V →ₗ[k] V) :
    mul12 μ ∘ₗ leg23 (f.lTensor V) = f.lTensor V ∘ₗ mul12 μ := by
  apply ext3
  intro x y z
  simp

private theorem mul12_comp_leg23_lTensor_right (μ : T2 k V →ₗ[k] V) (f : V →ₗ[k] V)
    (g : T3 k V →ₗ[k] T3 k V) :
    mul12 μ ∘ₗ leg23 (f.lTensor V) ∘ₗ g = f.lTensor V ∘ₗ mul12 μ ∘ₗ g := by
  rw [← LinearMap.comp_assoc, mul12_comp_leg23_lTensor, LinearMap.comp_assoc]

private theorem mul23_comp_leg12_rTensor (μ : T2 k V →ₗ[k] V) (f : V →ₗ[k] V) :
    mul23 μ ∘ₗ leg12 (f.rTensor V) = f.rTensor V ∘ₗ mul23 μ := by
  apply ext3
  intro x y z
  simp

private theorem mul23_comp_leg12_rTensor_right (μ : T2 k V →ₗ[k] V) (f : V →ₗ[k] V)
    (g : T3 k V →ₗ[k] T3 k V) :
    mul23 μ ∘ₗ leg12 (f.rTensor V) ∘ₗ g = f.rTensor V ∘ₗ mul23 μ ∘ₗ g := by
  rw [← LinearMap.comp_assoc, mul23_comp_leg12_rTensor, LinearMap.comp_assoc]

end TensorLegHelpers

section HochschildCohomology

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]

/-- Hochschild $0$-cochain space $C^0_{\mathrm{H}}(V, V) = \mathrm{Hom}_k(k, V)$. -/
abbrev C0H := k →ₗ[k] V

/-- Hochschild $1$-cochain space $C^1_{\mathrm{H}}(V, V) = \mathrm{Hom}_k(V, V)$. -/
abbrev C1H := V →ₗ[k] V

/-- Hochschild $2$-cochain space $C^2_{\mathrm{H}}(V, V) = \mathrm{Hom}_k(V^{\otimes 2}, V)$. -/
abbrev C2H := T2 k V →ₗ[k] V

/-- Hochschild $3$-cochain space $C^3_{\mathrm{H}}(V, V) = \mathrm{Hom}_k(V^{\otimes 3}, V)$. -/
abbrev C3H := T3 k V →ₗ[k] V

variable {k V}

/-- Degree-zero Hochschild differential $\delta^0_{\mathrm{H}}(s)(v) = \mu(v \otimes s(1)) -
\mu(s(1) \otimes v)$. -/
def d0H (μ : T2 k V →ₗ[k] V) : C0H k V →ₗ[k] C1H k V where
  toFun s :=
    { toFun := fun v ↦ μ (v ⊗ₜ[k] s 1) - μ (s 1 ⊗ₜ[k] v)
      map_add' := fun v₁ v₂ ↦ by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
        abel
      map_smul' := fun c v ↦ by
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, RingHom.id_apply,
          smul_sub] }
  map_add' s₁ s₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, TensorProduct.tmul_add,
      TensorProduct.add_tmul, map_add]
    abel
  map_smul' c s := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul, map_smul, RingHom.id_apply, smul_sub]

theorem d0H_def (μ : T2 k V →ₗ[k] V) (s : C0H k V) (v : V) :
    d0H μ s v = μ (v ⊗ₜ[k] s 1) - μ (s 1 ⊗ₜ[k] v) :=
  rfl

@[simp]
theorem d0H_apply (μ : T2 k V →ₗ[k] V) (s : C0H k V) (v : V) :
    d0H μ s v = μ (v ⊗ₜ[k] s 1) - μ (s 1 ⊗ₜ[k] v) :=
  rfl

/-- Degree-one Hochschild differential
$\delta^1_{\mathrm{H}}(f) = \mu \circ (f \otimes \mathbb{1}) + \mu \circ (\mathbb{1} \otimes f) -
f \circ \mu$. -/
def d1H (μ : T2 k V →ₗ[k] V) : C1H k V →ₗ[k] C2H k V where
  toFun f := μ ∘ₗ f.rTensor V + μ ∘ₗ f.lTensor V - f ∘ₗ μ
  map_add' f₁ f₂ := by
    simp only [LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.comp_add,
      LinearMap.add_comp]
    abel
  map_smul' c f := by
    simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.comp_smul,
      LinearMap.smul_comp, RingHom.id_apply, smul_sub, smul_add]

theorem d1H_def (μ : T2 k V →ₗ[k] V) (f : C1H k V) :
    d1H μ f = μ ∘ₗ f.rTensor V + μ ∘ₗ f.lTensor V - f ∘ₗ μ :=
  rfl

theorem d1H_apply (μ : T2 k V →ₗ[k] V) (f : C1H k V) :
    d1H μ f = μ ∘ₗ f.rTensor V + μ ∘ₗ f.lTensor V - f ∘ₗ μ :=
  rfl

@[simp]
theorem d1H_apply_tmul (μ : T2 k V →ₗ[k] V) (f : C1H k V) (x y : V) :
    d1H μ f (x ⊗ₜ[k] y) = μ (f x ⊗ₜ[k] y) + μ (x ⊗ₜ[k] f y) - f (μ (x ⊗ₜ[k] y)) :=
  rfl

/-- Degree-two Hochschild differential
$\delta^2_{\mathrm{H}}(\psi) = \mu \circ (\psi \otimes \mathbb{1}) +
\psi \circ (\mu \otimes \mathbb{1}) - \mu \circ (\mathbb{1} \otimes \psi) -
\psi \circ (\mathbb{1} \otimes \mu)$. -/
def d2H (μ : T2 k V →ₗ[k] V) : C2H k V →ₗ[k] C3H k V where
  toFun ψ := μ ∘ₗ mul12 ψ + ψ ∘ₗ mul12 μ - μ ∘ₗ mul23 ψ - ψ ∘ₗ mul23 μ
  map_add' ψ₁ ψ₂ := by
    simp only [mul12_add, mul23_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' c ψ := by
    simp only [mul12_smul, mul23_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub, smul_add]

theorem d2H_def (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    d2H μ ψ = μ ∘ₗ mul12 ψ + ψ ∘ₗ mul12 μ - μ ∘ₗ mul23 ψ - ψ ∘ₗ mul23 μ :=
  rfl

theorem d2H_apply (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    d2H μ ψ = μ ∘ₗ mul12 ψ + ψ ∘ₗ mul12 μ - μ ∘ₗ mul23 ψ - ψ ∘ₗ mul23 μ :=
  rfl

@[simp]
theorem d2H_apply_tmul (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) (x y z : V) :
    d2H μ ψ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      μ (ψ (x ⊗ₜ[k] y) ⊗ₜ[k] z) + ψ (μ (x ⊗ₜ[k] y) ⊗ₜ[k] z) -
        μ (x ⊗ₜ[k] ψ (y ⊗ₜ[k] z)) - ψ (x ⊗ₜ[k] μ (y ⊗ₜ[k] z)) :=
  rfl

/-- Cochain complex identity $\delta^1_{\mathrm{H}} \circ \delta^0_{\mathrm{H}} = 0$ for an
associative multiplication $\mu$. -/
theorem d1H_comp_d0H {μ : T2 k V →ₗ[k] V} (hμ : IsAssociativeMul μ) :
    d1H μ ∘ₗ d0H μ = 0 := by
  rw [isAssociativeMul_iff_tmul] at hμ
  refine LinearMap.ext fun s ↦ ext2 fun x y ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d1H_apply_tmul, d0H_apply,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub, LinearMap.zero_apply]
  rw [hμ x (s 1) y, hμ (s 1) x y, hμ x y (s 1)]
  abel

/-- Cochain complex identity $\delta^2_{\mathrm{H}} \circ \delta^1_{\mathrm{H}} = 0$ for an
associative multiplication $\mu$. -/
theorem d2H_comp_d1H {μ : T2 k V →ₗ[k] V} (hμ : IsAssociativeMul μ) :
    d2H μ ∘ₗ d1H μ = 0 := by
  rw [isAssociativeMul_iff_tmul] at hμ
  refine LinearMap.ext fun f ↦ ext3 fun x y z ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d2H_apply_tmul, d1H_apply_tmul,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub, map_add, map_sub, LinearMap.zero_apply]
  rw [hμ (f x) y z, hμ x (f y) z, hμ x y (f z), hμ x y z]
  abel

/-- Predicate asserting that $\psi : V^{\otimes 2} \to_k V$ is a Hochschild $2$-cocycle. -/
def IsHochschildTwoCocycle (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) : Prop :=
  d2H μ ψ = 0

theorem isHochschildTwoCocycle_def (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    IsHochschildTwoCocycle μ ψ ↔ d2H μ ψ = 0 :=
  Iff.rfl

@[grind =]
theorem isHochschildTwoCocycle_iff (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    IsHochschildTwoCocycle μ ψ ↔ d2H μ ψ = 0 :=
  Iff.rfl

/-- Submodule of Hochschild $2$-cocycles $Z^2_{\mathrm{H}}(V, V) = \ker \delta^2_{\mathrm{H}}$. -/
def hochschildTwoCocycles (μ : T2 k V →ₗ[k] V) : Submodule k (C2H k V) :=
  LinearMap.ker (d2H μ)

theorem hochschildTwoCocycles_def (μ : T2 k V →ₗ[k] V) :
    hochschildTwoCocycles μ = LinearMap.ker (d2H μ) :=
  rfl

@[simp]
theorem mem_hochschildTwoCocycles_iff (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    ψ ∈ hochschildTwoCocycles μ ↔ IsHochschildTwoCocycle μ ψ :=
  Iff.rfl

/-- Submodule of Hochschild $2$-coboundaries
$B^2_{\mathrm{H}}(V, V) = \mathrm{im}\,\delta^1_{\mathrm{H}}$. -/
def hochschildTwoCoboundaries (μ : T2 k V →ₗ[k] V) : Submodule k (C2H k V) :=
  LinearMap.range (d1H μ)

theorem hochschildTwoCoboundaries_def (μ : T2 k V →ₗ[k] V) :
    hochschildTwoCoboundaries μ = LinearMap.range (d1H μ) :=
  rfl

@[simp]
theorem mem_hochschildTwoCoboundaries_iff (μ : T2 k V →ₗ[k] V) (ψ : C2H k V) :
    ψ ∈ hochschildTwoCoboundaries μ ↔ ∃ f : C1H k V, d1H μ f = ψ :=
  Iff.rfl

/-- Every Hochschild $2$-coboundary is a Hochschild $2$-cocycle when $\mu$ is associative. -/
theorem hochschildTwoCoboundaries_le {μ : T2 k V →ₗ[k] V} (hμ : IsAssociativeMul μ) :
    hochschildTwoCoboundaries μ ≤ hochschildTwoCocycles μ := by
  rintro _ ⟨f, rfl⟩
  exact LinearMap.congr_fun (d2H_comp_d1H hμ) f

/-- Second Hochschild cohomology group
$H^2_{\mathrm{H}}(V, V) = Z^2_{\mathrm{H}}(V, V) / B^2_{\mathrm{H}}(V, V)$. -/
abbrev HochschildH2 (μ : T2 k V →ₗ[k] V) :=
  hochschildTwoCocycles μ ⧸
    (hochschildTwoCoboundaries μ).comap (hochschildTwoCocycles μ).subtype

end HochschildCohomology

section YangBaxterCohomology

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]

/-- Yang–Baxter $0$-cochain space $C^0_{\mathrm{YB}}(V, V) = 0$, realized as the zero
$k$-submodule of $C^0_{\mathrm{H}}(V, V)$. -/
abbrev C0YB := (⊥ : Submodule k (C0H k V))

/-- Yang–Baxter $1$-cochain space $C^1_{\mathrm{YB}}(V, V) = \mathrm{Hom}_k(V, V)$. -/
abbrev C1YB := V →ₗ[k] V

/-- Yang–Baxter $2$-cochain space
$C^2_{\mathrm{YB}}(V, V) = \mathrm{Hom}_k(V^{\otimes 2}, V^{\otimes 2})$. -/
abbrev C2YB := T2 k V →ₗ[k] T2 k V

/-- Yang–Baxter $3$-cochain space
$C^3_{\mathrm{YB}}(V, V) = \mathrm{Hom}_k(V^{\otimes 3}, V^{\otimes 3})$. -/
abbrev C3YB := T3 k V →ₗ[k] T3 k V

/-- Degree-zero Yang–Baxter differential $\delta^0_{\mathrm{YB}} = 0$. -/
def d0YB : C0YB k V →ₗ[k] C1YB k V := 0

theorem d0YB_def : d0YB k V = 0 := rfl

variable {k V}

/-- Degree-one Yang–Baxter differential
$\delta^1_{\mathrm{YB}}(f) = R \circ (f \otimes \mathbb{1}) + R \circ (\mathbb{1} \otimes f) -
(f \otimes \mathbb{1}) \circ R - (\mathbb{1} \otimes f) \circ R$. -/
def d1YB (R : T2 k V →ₗ[k] T2 k V) : C1YB k V →ₗ[k] C2YB k V where
  toFun f := R ∘ₗ f.rTensor V + R ∘ₗ f.lTensor V - f.rTensor V ∘ₗ R - f.lTensor V ∘ₗ R
  map_add' f₁ f₂ := by
    simp only [LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.comp_add,
      LinearMap.add_comp]
    abel
  map_smul' c f := by
    simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, LinearMap.comp_smul,
      LinearMap.smul_comp, RingHom.id_apply, smul_sub, smul_add]

theorem d1YB_def (R : T2 k V →ₗ[k] T2 k V) (f : C1YB k V) :
    d1YB R f = R ∘ₗ f.rTensor V + R ∘ₗ f.lTensor V - f.rTensor V ∘ₗ R - f.lTensor V ∘ₗ R :=
  rfl

theorem d1YB_apply (R : T2 k V →ₗ[k] T2 k V) (f : C1YB k V) :
    d1YB R f = R ∘ₗ f.rTensor V + R ∘ₗ f.lTensor V - f.rTensor V ∘ₗ R - f.lTensor V ∘ₗ R :=
  rfl

/-- Cochain complex identity $\delta^1_{\mathrm{YB}} \circ \delta^0_{\mathrm{YB}} = 0$. -/
theorem d1YB_comp_d0YB (R : T2 k V →ₗ[k] T2 k V) :
    d1YB R ∘ₗ d0YB k V = 0 := by
  rw [d0YB_def, LinearMap.comp_zero]

/-- Degree-two Yang–Baxter differential $\delta^2_{\mathrm{YB}}(\varphi)$ on
$\varphi : V^{\otimes 2} \to_k V^{\otimes 2}$. -/
def d2YB (R : T2 k V →ₗ[k] T2 k V) : C2YB k V →ₗ[k] C3YB k V where
  toFun φ :=
    leg12 R ∘ₗ leg23 R ∘ₗ leg12 φ +
    leg12 R ∘ₗ leg23 φ ∘ₗ leg12 R +
    leg12 φ ∘ₗ leg23 R ∘ₗ leg12 R -
    leg23 R ∘ₗ leg12 R ∘ₗ leg23 φ -
    leg23 R ∘ₗ leg12 φ ∘ₗ leg23 R -
    leg23 φ ∘ₗ leg12 R ∘ₗ leg23 R
  map_add' φ₁ φ₂ := by
    simp only [leg12_add, leg23_add, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' c φ := by
    simp only [leg12_smul, leg23_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply,
      smul_sub, smul_add]

theorem d2YB_def (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    d2YB R φ =
      leg12 R ∘ₗ leg23 R ∘ₗ leg12 φ +
      leg12 R ∘ₗ leg23 φ ∘ₗ leg12 R +
      leg12 φ ∘ₗ leg23 R ∘ₗ leg12 R -
      leg23 R ∘ₗ leg12 R ∘ₗ leg23 φ -
      leg23 R ∘ₗ leg12 φ ∘ₗ leg23 R -
      leg23 φ ∘ₗ leg12 R ∘ₗ leg23 R :=
  rfl

theorem d2YB_apply (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    d2YB R φ =
      leg12 R ∘ₗ leg23 R ∘ₗ leg12 φ +
      leg12 R ∘ₗ leg23 φ ∘ₗ leg12 R +
      leg12 φ ∘ₗ leg23 R ∘ₗ leg12 R -
      leg23 R ∘ₗ leg12 R ∘ₗ leg23 φ -
      leg23 R ∘ₗ leg12 φ ∘ₗ leg23 R -
      leg23 φ ∘ₗ leg12 R ∘ₗ leg23 R :=
  rfl

/-- Cochain complex identity $\delta^2_{\mathrm{YB}} \circ \delta^1_{\mathrm{YB}} = 0$ for any
Yang–Baxter operator $R$. -/
theorem d2YB_comp_d1YB {R : T2 k V →ₗ[k] T2 k V} (hR : IsYangBaxter R) :
    d2YB R ∘ₗ d1YB R = 0 := by
  rw [isYangBaxter_iff] at hR
  have hR_right : ∀ g : T3 k V →ₗ[k] T3 k V,
      leg12 R ∘ₗ leg23 R ∘ₗ leg12 R ∘ₗ g = leg23 R ∘ₗ leg12 R ∘ₗ leg23 R ∘ₗ g := fun g ↦ by
    calc leg12 R ∘ₗ leg23 R ∘ₗ leg12 R ∘ₗ g
        = (leg12 R ∘ₗ leg23 R ∘ₗ leg12 R) ∘ₗ g := by simp only [LinearMap.comp_assoc]
      _ = (leg23 R ∘ₗ leg12 R ∘ₗ leg23 R) ∘ₗ g := by rw [hR]
      _ = leg23 R ∘ₗ leg12 R ∘ₗ leg23 R ∘ₗ g := by simp only [LinearMap.comp_assoc]
  have h_RN : ∀ f : C1YB k V,
      leg12 R ∘ₗ leg23 (f.lTensor V) ∘ₗ leg23 R ∘ₗ leg12 R =
        leg23 (f.lTensor V) ∘ₗ leg23 R ∘ₗ leg12 R ∘ₗ leg23 R := fun f ↦ by
    rw [← leg23_lTensor_comm_leg12_right, hR]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d2YB_apply, d1YB_apply,
    leg12_sub, leg12_add, leg12_comp, leg23_sub, leg23_add, leg23_comp,
    leg23_rTensor_eq_leg12_lTensor, LinearMap.comp_sub, LinearMap.comp_add,
    LinearMap.sub_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.zero_apply]
  simp only [leg12_rTensor_comm_leg23, leg12_rTensor_comm_leg23_right,
    leg23_lTensor_comm_leg12, leg23_lTensor_comm_leg12_right, hR, hR_right, h_RN]
  abel

/-- Predicate asserting that $\varphi : V^{\otimes 2} \to_k V^{\otimes 2}$ is a Yang–Baxter
$2$-cocycle. -/
def IsYBTwoCocycle (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) : Prop :=
  d2YB R φ = 0

theorem isYBTwoCocycle_def (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    IsYBTwoCocycle R φ ↔ d2YB R φ = 0 :=
  Iff.rfl

@[grind =]
theorem isYBTwoCocycle_iff (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    IsYBTwoCocycle R φ ↔ d2YB R φ = 0 :=
  Iff.rfl

/-- Submodule of Yang–Baxter $2$-cocycles
$Z^2_{\mathrm{YB}}(V, V) = \ker \delta^2_{\mathrm{YB}}$. -/
def ybTwoCocycles (R : T2 k V →ₗ[k] T2 k V) : Submodule k (C2YB k V) :=
  LinearMap.ker (d2YB R)

theorem ybTwoCocycles_def (R : T2 k V →ₗ[k] T2 k V) :
    ybTwoCocycles R = LinearMap.ker (d2YB R) :=
  rfl

@[simp]
theorem mem_ybTwoCocycles_iff (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    φ ∈ ybTwoCocycles R ↔ IsYBTwoCocycle R φ :=
  Iff.rfl

/-- Submodule of Yang–Baxter $2$-coboundaries
$B^2_{\mathrm{YB}}(V, V) = \mathrm{im}\,\delta^1_{\mathrm{YB}}$. -/
def ybTwoCoboundaries (R : T2 k V →ₗ[k] T2 k V) : Submodule k (C2YB k V) :=
  LinearMap.range (d1YB R)

theorem ybTwoCoboundaries_def (R : T2 k V →ₗ[k] T2 k V) :
    ybTwoCoboundaries R = LinearMap.range (d1YB R) :=
  rfl

@[simp]
theorem mem_ybTwoCoboundaries_iff (R : T2 k V →ₗ[k] T2 k V) (φ : C2YB k V) :
    φ ∈ ybTwoCoboundaries R ↔ ∃ f : C1YB k V, d1YB R f = φ :=
  Iff.rfl

/-- Every Yang–Baxter $2$-coboundary is a Yang–Baxter $2$-cocycle when $R$ satisfies the
Yang–Baxter equation. -/
theorem ybTwoCoboundaries_le {R : T2 k V →ₗ[k] T2 k V} (hR : IsYangBaxter R) :
    ybTwoCoboundaries R ≤ ybTwoCocycles R := by
  rintro _ ⟨f, rfl⟩
  exact LinearMap.congr_fun (d2YB_comp_d1YB hR) f

/-- Second Yang–Baxter cohomology group
$H^2_{\mathrm{YB}}(V, V) = Z^2_{\mathrm{YB}}(V, V) / B^2_{\mathrm{YB}}(V, V)$. -/
abbrev YBH2 (R : T2 k V →ₗ[k] T2 k V) :=
  ybTwoCocycles R ⧸ (ybTwoCoboundaries R).comap (ybTwoCocycles R).subtype

end YangBaxterCohomology

section YangBaxterHochschildCohomology

/-- Yang–Baxter Hochschild $0$-cochain space $C^0_{\mathrm{YBH}}(V, V) = 0$, realized as the zero
$k$-submodule of $C^0_{\mathrm{H}}(V, V)$. -/
abbrev C0YBH (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :=
  (⊥ : Submodule k (C0H k V))

/-- Yang–Baxter Hochschild $1$-cochain space $C^1_{\mathrm{YBH}}(V, V) = \mathrm{Hom}_k(V, V)$. -/
abbrev C1YBH (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] := V →ₗ[k] V

/-- Yang–Baxter Hochschild $2$-cochain space
$C^2_{\mathrm{YBH}}(V, V) = C^2_{\mathrm{YB}}(V, V) \oplus C^2_{\mathrm{H}}(V, V)$,
consisting of a Yang–Baxter $2$-cochain $\varphi$ and a Hochschild $2$-cochain $\psi$. -/
@[ext]
structure YBHTwoCochain (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The Yang–Baxter $2$-cochain component $\varphi : V^{\otimes 2} \to_k V^{\otimes 2}$. -/
  yb : C2YB k V
  /-- The Hochschild $2$-cochain component $\psi : V^{\otimes 2} \to_k V$. -/
  mul : C2H k V

/-- Alias for the Yang–Baxter Hochschild $2$-cochain space $C^2_{\mathrm{YBH}}(V, V)$. -/
abbrev C2YBH := YBHTwoCochain

/-- Yang–Baxter Hochschild $3$-cochain space
$C^3_{\mathrm{YBH}}(V, V) = C^3_{\mathrm{YB}}(V, V) \oplus C^{3,2}_{\mathrm{YI}}(V, V) \oplus
C^{3,2}_{\mathrm{IY}}(V, V) \oplus C^3_{\mathrm{H}}(V, V)$. -/
@[ext]
structure YBHThreeCochain (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] where
  /-- The Yang–Baxter $3$-cochain component $\beta : V^{\otimes 3} \to_k V^{\otimes 3}$. -/
  yb : C3YB k V
  /-- The mixed $\mathrm{YI}$ $3$-cochain component
  $\alpha : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
  yi : T3 k V →ₗ[k] T2 k V
  /-- The mixed $\mathrm{IY}$ $3$-cochain component
  $\alpha' : V^{\otimes 3} \to_k V^{\otimes 2}$. -/
  iy : T3 k V →ₗ[k] T2 k V
  /-- The Hochschild $3$-cochain component $\gamma : V^{\otimes 3} \to_k V$. -/
  mul : C3H k V

/-- Alias for the Yang–Baxter Hochschild $3$-cochain space $C^3_{\mathrm{YBH}}(V, V)$. -/
abbrev C3YBH := YBHThreeCochain

/-- Degree-zero Yang–Baxter Hochschild differential $\delta^0_{\mathrm{YBH}} = 0$. -/
def d0YBH (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    C0YBH k V →ₗ[k] C1YBH k V :=
  0

theorem d0YBH_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] :
    d0YBH k V = 0 :=
  rfl

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

namespace YBHTwoCochain

instance : Zero (YBHTwoCochain k V) := ⟨⟨0, 0⟩⟩
instance : Add (YBHTwoCochain k V) := ⟨fun c d ↦ ⟨c.yb + d.yb, c.mul + d.mul⟩⟩
instance : Neg (YBHTwoCochain k V) := ⟨fun c ↦ ⟨-c.yb, -c.mul⟩⟩
instance : Sub (YBHTwoCochain k V) := ⟨fun c d ↦ ⟨c.yb - d.yb, c.mul - d.mul⟩⟩
instance : SMul ℕ (YBHTwoCochain k V) := ⟨fun n c ↦ ⟨n • c.yb, n • c.mul⟩⟩
instance : SMul ℤ (YBHTwoCochain k V) := ⟨fun z c ↦ ⟨z • c.yb, z • c.mul⟩⟩
instance : SMul k (YBHTwoCochain k V) := ⟨fun r c ↦ ⟨r • c.yb, r • c.mul⟩⟩

@[simp] theorem zero_yb : (0 : YBHTwoCochain k V).yb = 0 := rfl
@[simp] theorem zero_mul : (0 : YBHTwoCochain k V).mul = 0 := rfl
@[simp] theorem add_yb (c d : YBHTwoCochain k V) : (c + d).yb = c.yb + d.yb := rfl
@[simp] theorem add_mul (c d : YBHTwoCochain k V) : (c + d).mul = c.mul + d.mul := rfl
@[simp] theorem neg_yb (c : YBHTwoCochain k V) : (-c).yb = -c.yb := rfl
@[simp] theorem neg_mul (c : YBHTwoCochain k V) : (-c).mul = -c.mul := rfl
@[simp] theorem sub_yb (c d : YBHTwoCochain k V) : (c - d).yb = c.yb - d.yb := rfl
@[simp] theorem sub_mul (c d : YBHTwoCochain k V) : (c - d).mul = c.mul - d.mul := rfl
@[simp] theorem nsmul_yb (n : ℕ) (c : YBHTwoCochain k V) : (n • c).yb = n • c.yb := rfl
@[simp] theorem nsmul_mul (n : ℕ) (c : YBHTwoCochain k V) : (n • c).mul = n • c.mul := rfl
@[simp] theorem zsmul_yb (z : ℤ) (c : YBHTwoCochain k V) : (z • c).yb = z • c.yb := rfl
@[simp] theorem zsmul_mul (z : ℤ) (c : YBHTwoCochain k V) : (z • c).mul = z • c.mul := rfl
@[simp] theorem smul_yb (r : k) (c : YBHTwoCochain k V) : (r • c).yb = r • c.yb := rfl
@[simp] theorem smul_mul (r : k) (c : YBHTwoCochain k V) : (r • c).mul = r • c.mul := rfl

instance : AddCommGroup (YBHTwoCochain k V) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_zsmul]
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, add_smul]

instance : Module k (YBHTwoCochain k V) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end YBHTwoCochain

namespace YBHThreeCochain

instance : Zero (YBHThreeCochain k V) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (YBHThreeCochain k V) :=
  ⟨fun c d ↦ ⟨c.yb + d.yb, c.yi + d.yi, c.iy + d.iy, c.mul + d.mul⟩⟩
instance : Neg (YBHThreeCochain k V) := ⟨fun c ↦ ⟨-c.yb, -c.yi, -c.iy, -c.mul⟩⟩
instance : Sub (YBHThreeCochain k V) :=
  ⟨fun c d ↦ ⟨c.yb - d.yb, c.yi - d.yi, c.iy - d.iy, c.mul - d.mul⟩⟩
instance : SMul ℕ (YBHThreeCochain k V) :=
  ⟨fun n c ↦ ⟨n • c.yb, n • c.yi, n • c.iy, n • c.mul⟩⟩
instance : SMul ℤ (YBHThreeCochain k V) :=
  ⟨fun z c ↦ ⟨z • c.yb, z • c.yi, z • c.iy, z • c.mul⟩⟩
instance : SMul k (YBHThreeCochain k V) :=
  ⟨fun r c ↦ ⟨r • c.yb, r • c.yi, r • c.iy, r • c.mul⟩⟩

@[simp] theorem zero_yb : (0 : YBHThreeCochain k V).yb = 0 := rfl
@[simp] theorem zero_yi : (0 : YBHThreeCochain k V).yi = 0 := rfl
@[simp] theorem zero_iy : (0 : YBHThreeCochain k V).iy = 0 := rfl
@[simp] theorem zero_mul : (0 : YBHThreeCochain k V).mul = 0 := rfl
@[simp] theorem add_yb (c d : YBHThreeCochain k V) : (c + d).yb = c.yb + d.yb := rfl
@[simp] theorem add_yi (c d : YBHThreeCochain k V) : (c + d).yi = c.yi + d.yi := rfl
@[simp] theorem add_iy (c d : YBHThreeCochain k V) : (c + d).iy = c.iy + d.iy := rfl
@[simp] theorem add_mul (c d : YBHThreeCochain k V) : (c + d).mul = c.mul + d.mul := rfl
@[simp] theorem neg_yb (c : YBHThreeCochain k V) : (-c).yb = -c.yb := rfl
@[simp] theorem neg_yi (c : YBHThreeCochain k V) : (-c).yi = -c.yi := rfl
@[simp] theorem neg_iy (c : YBHThreeCochain k V) : (-c).iy = -c.iy := rfl
@[simp] theorem neg_mul (c : YBHThreeCochain k V) : (-c).mul = -c.mul := rfl
@[simp] theorem sub_yb (c d : YBHThreeCochain k V) : (c - d).yb = c.yb - d.yb := rfl
@[simp] theorem sub_yi (c d : YBHThreeCochain k V) : (c - d).yi = c.yi - d.yi := rfl
@[simp] theorem sub_iy (c d : YBHThreeCochain k V) : (c - d).iy = c.iy - d.iy := rfl
@[simp] theorem sub_mul (c d : YBHThreeCochain k V) : (c - d).mul = c.mul - d.mul := rfl
@[simp] theorem nsmul_yb (n : ℕ) (c : YBHThreeCochain k V) : (n • c).yb = n • c.yb := rfl
@[simp] theorem nsmul_yi (n : ℕ) (c : YBHThreeCochain k V) : (n • c).yi = n • c.yi := rfl
@[simp] theorem nsmul_iy (n : ℕ) (c : YBHThreeCochain k V) : (n • c).iy = n • c.iy := rfl
@[simp] theorem nsmul_mul (n : ℕ) (c : YBHThreeCochain k V) : (n • c).mul = n • c.mul := rfl
@[simp] theorem zsmul_yb (z : ℤ) (c : YBHThreeCochain k V) : (z • c).yb = z • c.yb := rfl
@[simp] theorem zsmul_yi (z : ℤ) (c : YBHThreeCochain k V) : (z • c).yi = z • c.yi := rfl
@[simp] theorem zsmul_iy (z : ℤ) (c : YBHThreeCochain k V) : (z • c).iy = z • c.iy := rfl
@[simp] theorem zsmul_mul (z : ℤ) (c : YBHThreeCochain k V) : (z • c).mul = z • c.mul := rfl
@[simp] theorem smul_yb (r : k) (c : YBHThreeCochain k V) : (r • c).yb = r • c.yb := rfl
@[simp] theorem smul_yi (r : k) (c : YBHThreeCochain k V) : (r • c).yi = r • c.yi := rfl
@[simp] theorem smul_iy (r : k) (c : YBHThreeCochain k V) : (r • c).iy = r • c.iy := rfl
@[simp] theorem smul_mul (r : k) (c : YBHThreeCochain k V) : (r • c).mul = r • c.mul := rfl

instance : AddCommGroup (YBHThreeCochain k V) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_zsmul]
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, add_smul]

instance : Module k (YBHThreeCochain k V) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

end YBHThreeCochain

/-- Degree-one Yang–Baxter Hochschild differential
$\delta^1_{\mathrm{YBH}}(f) = (\delta^1_{\mathrm{YB}}(f), \delta^1_{\mathrm{H}}(f))$. -/
def d1YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    C1YBH k V →ₗ[k] YBHTwoCochain k V where
  toFun f := ⟨d1YB R f, d1H μ f⟩
  map_add' f₁ f₂ := by ext <;> simp
  map_smul' r f := by ext <;> simp

theorem d1YBH_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (f : C1YBH k V) :
    d1YBH μ R f = ⟨d1YB R f, d1H μ f⟩ :=
  rfl

theorem d1YBH_apply (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (f : C1YBH k V) :
    d1YBH μ R f = ⟨d1YB R f, d1H μ f⟩ :=
  rfl

@[simp]
theorem d1YBH_yb (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (f : C1YBH k V) :
    (d1YBH μ R f).yb = d1YB R f :=
  rfl

@[simp]
theorem d1YBH_mul (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (f : C1YBH k V) :
    (d1YBH μ R f).mul = d1H μ f :=
  rfl

/-- Mixed $\mathrm{YI}$ component $\delta^2_{\mathrm{YI}}(\varphi, \psi)$ of the degree-two
Yang–Baxter Hochschild differential, matching the $\mathrm{YI}$ compatibility condition. -/
def d2YI (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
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

theorem d2YI_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2YI μ R c =
      mul12 c.mul ∘ₗ leg23 R ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 c.yb ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 R ∘ₗ leg12 c.yb -
      R ∘ₗ mul23 c.mul -
      c.yb ∘ₗ mul23 μ :=
  rfl

theorem d2YI_apply (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2YI μ R c =
      mul12 c.mul ∘ₗ leg23 R ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 c.yb ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 R ∘ₗ leg12 c.yb -
      R ∘ₗ mul23 c.mul -
      c.yb ∘ₗ mul23 μ :=
  rfl

theorem d2YI_mk (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (φ : C2YB k V) (ψ : C2H k V) :
    d2YI μ R ⟨φ, ψ⟩ =
      mul12 ψ ∘ₗ leg23 R ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 φ ∘ₗ leg12 R +
      mul12 μ ∘ₗ leg23 R ∘ₗ leg12 φ -
      R ∘ₗ mul23 ψ -
      φ ∘ₗ mul23 μ :=
  rfl

/-- Mixed $\mathrm{IY}$ component $\delta^2_{\mathrm{IY}}(\varphi, \psi)$ of the degree-two
Yang–Baxter Hochschild differential, matching the $\mathrm{IY}$ compatibility condition. -/
def d2IY (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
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

theorem d2IY_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2IY μ R c =
      mul23 c.mul ∘ₗ leg12 R ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 c.yb ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 R ∘ₗ leg23 c.yb -
      R ∘ₗ mul12 c.mul -
      c.yb ∘ₗ mul12 μ :=
  rfl

theorem d2IY_apply (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2IY μ R c =
      mul23 c.mul ∘ₗ leg12 R ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 c.yb ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 R ∘ₗ leg23 c.yb -
      R ∘ₗ mul12 c.mul -
      c.yb ∘ₗ mul12 μ :=
  rfl

theorem d2IY_mk (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (φ : C2YB k V) (ψ : C2H k V) :
    d2IY μ R ⟨φ, ψ⟩ =
      mul23 ψ ∘ₗ leg12 R ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 φ ∘ₗ leg23 R +
      mul23 μ ∘ₗ leg12 R ∘ₗ leg23 φ -
      R ∘ₗ mul12 ψ -
      φ ∘ₗ mul12 μ :=
  rfl

/-- Degree-two Yang–Baxter Hochschild differential
$\delta^2_{\mathrm{YBH}}(\varphi, \psi) =
(\delta^2_{\mathrm{YB}}(\varphi), \delta^2_{\mathrm{YI}}(\varphi, \psi),
\delta^2_{\mathrm{IY}}(\varphi, \psi), \delta^2_{\mathrm{H}}(\psi))$. -/
def d2YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    YBHTwoCochain k V →ₗ[k] YBHThreeCochain k V where
  toFun c := ⟨d2YB R c.yb, d2YI μ R c, d2IY μ R c, d2H μ c.mul⟩
  map_add' c₁ c₂ := by ext <;> simp
  map_smul' r c := by ext <;> simp

theorem d2YBH_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2YBH μ R c = ⟨d2YB R c.yb, d2YI μ R c, d2IY μ R c, d2H μ c.mul⟩ :=
  rfl

theorem d2YBH_apply (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    d2YBH μ R c = ⟨d2YB R c.yb, d2YI μ R c, d2IY μ R c, d2H μ c.mul⟩ :=
  rfl

@[simp]
theorem d2YBH_yb (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    (d2YBH μ R c).yb = d2YB R c.yb :=
  rfl

@[simp]
theorem d2YBH_yi (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    (d2YBH μ R c).yi = d2YI μ R c :=
  rfl

@[simp]
theorem d2YBH_iy (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    (d2YBH μ R c).iy = d2IY μ R c :=
  rfl

@[simp]
theorem d2YBH_mul (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) (c : YBHTwoCochain k V) :
    (d2YBH μ R c).mul = d2H μ c.mul :=
  rfl

/-- Cochain complex identity $\delta^1_{\mathrm{YBH}} \circ \delta^0_{\mathrm{YBH}} = 0$. -/
theorem d1YBH_comp_d0YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    d1YBH μ R ∘ₗ d0YBH k V = 0 := by
  rw [d0YBH_def, LinearMap.comp_zero]

/-- Mixed $\mathrm{YI}$ cochain complex identity
$\delta^2_{\mathrm{YI}} \circ \delta^1_{\mathrm{YBH}} = 0$ under the $\mathrm{YI}$ condition. -/
theorem d2YI_comp_d1YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hYI : IsYICond μ R) :
    d2YI μ R ∘ₗ d1YBH μ R = 0 := by
  rw [isYICond_iff] at hYI
  have hYI_right : ∀ g : T3 k V →ₗ[k] T3 k V,
      mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R ∘ₗ g = R ∘ₗ mul23 μ ∘ₗ g := fun g ↦ by
    calc mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R ∘ₗ g
        = (mul12 μ ∘ₗ leg23 R ∘ₗ leg12 R) ∘ₗ g := by simp only [LinearMap.comp_assoc]
      _ = (R ∘ₗ mul23 μ) ∘ₗ g := by rw [hYI]
      _ = R ∘ₗ mul23 μ ∘ₗ g := by simp only [LinearMap.comp_assoc]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d2YI_apply, d1YBH_yb, d1YBH_mul,
    d1YB_apply, d1H_apply, mul12_sub, mul12_add, ← mul12_comp_leg12, mul12_comp_rTensor,
    mul23_sub, mul23_add, ← mul23_comp_leg23, mul23_comp_lTensor,
    leg12_sub, leg12_add, leg12_comp, leg23_sub, leg23_add, leg23_comp,
    leg23_rTensor_eq_leg12_lTensor, LinearMap.comp_sub, LinearMap.comp_add,
    LinearMap.sub_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.zero_apply]
  simp only [leg12_rTensor_comm_leg23_right, leg23_lTensor_comm_leg12,
    mul12_comp_leg23_lTensor_right, hYI, hYI_right, mul23_comp_leg12_rTensor]
  abel

/-- Mixed $\mathrm{IY}$ cochain complex identity
$\delta^2_{\mathrm{IY}} \circ \delta^1_{\mathrm{YBH}} = 0$ under the $\mathrm{IY}$ condition. -/
theorem d2IY_comp_d1YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hIY : IsIYCond μ R) :
    d2IY μ R ∘ₗ d1YBH μ R = 0 := by
  rw [isIYCond_iff] at hIY
  have hIY_right : ∀ g : T3 k V →ₗ[k] T3 k V,
      mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R ∘ₗ g = R ∘ₗ mul12 μ ∘ₗ g := fun g ↦ by
    calc mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R ∘ₗ g
        = (mul23 μ ∘ₗ leg12 R ∘ₗ leg23 R) ∘ₗ g := by simp only [LinearMap.comp_assoc]
      _ = (R ∘ₗ mul12 μ) ∘ₗ g := by rw [hIY]
      _ = R ∘ₗ mul12 μ ∘ₗ g := by simp only [LinearMap.comp_assoc]
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, d2IY_apply, d1YBH_yb, d1YBH_mul,
    d1YB_apply, d1H_apply, mul23_sub, mul23_add, ← mul23_comp_leg23, mul23_comp_lTensor,
    mul12_sub, mul12_add, ← mul12_comp_leg12, mul12_comp_rTensor,
    leg12_sub, leg12_add, leg12_comp, leg23_sub, leg23_add, leg23_comp,
    leg23_rTensor_eq_leg12_lTensor, LinearMap.comp_sub, LinearMap.comp_add,
    LinearMap.sub_comp, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.zero_apply]
  simp only [leg23_lTensor_comm_leg12_right, leg12_rTensor_comm_leg23,
    mul23_comp_leg12_rTensor_right, hIY, hIY_right, mul12_comp_leg23_lTensor]
  abel

/-- Cochain complex identity $\delta^2_{\mathrm{YBH}} \circ \delta^1_{\mathrm{YBH}} = 0$ for any
compatible pair $(\mu, R)$ satisfying associativity, the Yang–Baxter equation, and the
$\mathrm{YI}$ and $\mathrm{IY}$ conditions. -/
theorem d2YBH_comp_d1YBH {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) :
    d2YBH μ R ∘ₗ d1YBH μ R = 0 := by
  refine LinearMap.ext fun f ↦ YBHThreeCochain.ext ?_ ?_ ?_ ?_
  · exact LinearMap.congr_fun (d2YB_comp_d1YB hYB) f
  · exact LinearMap.congr_fun (d2YI_comp_d1YBH hYI) f
  · exact LinearMap.congr_fun (d2IY_comp_d1YBH hIY) f
  · exact LinearMap.congr_fun (d2H_comp_d1H hAssoc) f

/-- Cochain complex identity $\delta^2_{\mathrm{YBH}} \circ \delta^1_{\mathrm{YBH}} = 0$ for any
braided algebra $(V, \mu, R)$. -/
theorem BraidedAlgebra.d2YBH_comp_d1YBH (V_alg : BraidedAlgebra k V) :
    d2YBH V_alg.mul V_alg.yb ∘ₗ d1YBH V_alg.mul V_alg.yb = 0 :=
  Papers.arxiv_2305_04173.d2YBH_comp_d1YBH
    ((isAssociativeMul_iff V_alg.mul).mpr V_alg.mul_assoc)
    ((isYangBaxter_iff V_alg.yb).mpr V_alg.yb_eq)
    ((isYICond_iff V_alg.mul V_alg.yb).mpr V_alg.yi_cond)
    ((isIYCond_iff V_alg.mul V_alg.yb).mpr V_alg.iy_cond)

/-- Predicate asserting that a Yang–Baxter Hochschild $2$-cochain $c = (\varphi, \psi)$ is a
$2$-cocycle: $\delta^2_{\mathrm{YBH}}(c) = 0$. -/
def IsYBHTwoCocycle (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) : Prop :=
  d2YBH μ R c = 0

theorem isYBHTwoCocycle_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    IsYBHTwoCocycle μ R c ↔ d2YBH μ R c = 0 :=
  Iff.rfl

@[grind =]
theorem isYBHTwoCocycle_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    IsYBHTwoCocycle μ R c ↔ d2YBH μ R c = 0 :=
  Iff.rfl

/-- Componentwise characterization of Yang–Baxter Hochschild $2$-cocycles. -/
theorem isYBHTwoCocycle_iff_components (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    IsYBHTwoCocycle μ R c ↔
      d2YB R c.yb = 0 ∧ d2YI μ R c = 0 ∧ d2IY μ R c = 0 ∧ d2H μ c.mul = 0 := by
  rw [isYBHTwoCocycle_def, YBHThreeCochain.ext_iff]
  simp

/-- Submodule of Yang–Baxter Hochschild $2$-cocycles
$Z^2_{\mathrm{YBH}}(V, V) = \ker \delta^2_{\mathrm{YBH}}$. -/
def ybhTwoCocycles (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (YBHTwoCochain k V) :=
  LinearMap.ker (d2YBH μ R)

theorem ybhTwoCocycles_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhTwoCocycles μ R = LinearMap.ker (d2YBH μ R) :=
  rfl

@[simp]
theorem mem_ybhTwoCocycles_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    c ∈ ybhTwoCocycles μ R ↔ IsYBHTwoCocycle μ R c :=
  Iff.rfl

/-- Submodule of Yang–Baxter Hochschild $2$-coboundaries
$B^2_{\mathrm{YBH}}(V, V) = \mathrm{im}\,\delta^1_{\mathrm{YBH}}$. -/
def ybhTwoCoboundaries (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (YBHTwoCochain k V) :=
  LinearMap.range (d1YBH μ R)

theorem ybhTwoCoboundaries_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhTwoCoboundaries μ R = LinearMap.range (d1YBH μ R) :=
  rfl

@[simp]
theorem mem_ybhTwoCoboundaries_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : YBHTwoCochain k V) :
    c ∈ ybhTwoCoboundaries μ R ↔ ∃ f : C1YBH k V, d1YBH μ R f = c :=
  Iff.rfl

/-- Every Yang–Baxter Hochschild $2$-coboundary is a $2$-cocycle when $(\mu, R)$ satisfies
associativity, the Yang–Baxter equation, and the $\mathrm{YI}$ and $\mathrm{IY}$ conditions. -/
theorem ybhTwoCoboundaries_le {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (hAssoc : IsAssociativeMul μ) (hYB : IsYangBaxter R)
    (hYI : IsYICond μ R) (hIY : IsIYCond μ R) :
    ybhTwoCoboundaries μ R ≤ ybhTwoCocycles μ R := by
  rintro _ ⟨f, rfl⟩
  exact LinearMap.congr_fun (d2YBH_comp_d1YBH hAssoc hYB hYI hIY) f

/-- Every Yang–Baxter Hochschild $2$-coboundary is a $2$-cocycle for a braided algebra. -/
theorem BraidedAlgebra.ybhTwoCoboundaries_le (V_alg : BraidedAlgebra k V) :
    ybhTwoCoboundaries V_alg.mul V_alg.yb ≤ ybhTwoCocycles V_alg.mul V_alg.yb :=
  Papers.arxiv_2305_04173.ybhTwoCoboundaries_le
    ((isAssociativeMul_iff V_alg.mul).mpr V_alg.mul_assoc)
    ((isYangBaxter_iff V_alg.yb).mpr V_alg.yb_eq)
    ((isYICond_iff V_alg.mul V_alg.yb).mpr V_alg.yi_cond)
    ((isIYCond_iff V_alg.mul V_alg.yb).mpr V_alg.iy_cond)

/-- Submodule of Yang–Baxter Hochschild $2$-coboundaries viewed inside $2$-cocycles. -/
def ybhTwoCoboundariesSub (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    Submodule k (ybhTwoCocycles μ R) :=
  (ybhTwoCoboundaries μ R).comap (ybhTwoCocycles μ R).subtype

theorem ybhTwoCoboundariesSub_def (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :
    ybhTwoCoboundariesSub μ R =
      (ybhTwoCoboundaries μ R).comap (ybhTwoCocycles μ R).subtype :=
  rfl

@[simp]
theorem mem_ybhTwoCoboundariesSub_iff (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V)
    (c : ybhTwoCocycles μ R) :
    c ∈ ybhTwoCoboundariesSub μ R ↔ ∃ f : C1YBH k V, d1YBH μ R f = c :=
  Iff.rfl

/-- Second Yang–Baxter Hochschild cohomology group
$H^2_{\mathrm{YBH}}(V, V) = Z^2_{\mathrm{YBH}}(V, V) / B^2_{\mathrm{YBH}}(V, V)$. -/
abbrev H2YBH (μ : T2 k V →ₗ[k] V) (R : T2 k V →ₗ[k] T2 k V) :=
  ybhTwoCocycles μ R ⧸ ybhTwoCoboundariesSub μ R

/-- Cohomology class in $H^2_{\mathrm{YBH}}(V, V)$ of a Yang–Baxter Hochschild $2$-cocycle. -/
abbrev H2YBH.mk {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (c : ybhTwoCocycles μ R) : H2YBH μ R :=
  Submodule.Quotient.mk c

theorem H2YBH.mk_eq_mk_iff {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (c₁ c₂ : ybhTwoCocycles μ R) :
    H2YBH.mk c₁ = H2YBH.mk c₂ ↔
      ∃ f : C1YBH k V, d1YBH μ R f = (c₁ : YBHTwoCochain k V) - c₂ := by
  rw [Submodule.Quotient.eq, mem_ybhTwoCoboundariesSub_iff]
  rfl

theorem H2YBH.mk_eq_zero_iff {μ : T2 k V →ₗ[k] V} {R : T2 k V →ₗ[k] T2 k V}
    (c : ybhTwoCocycles μ R) :
    H2YBH.mk c = 0 ↔ ∃ f : C1YBH k V, d1YBH μ R f = c := by
  rw [Submodule.Quotient.mk_eq_zero, mem_ybhTwoCoboundariesSub_iff]

end YangBaxterHochschildCohomology

end Papers.arxiv_2305_04173
