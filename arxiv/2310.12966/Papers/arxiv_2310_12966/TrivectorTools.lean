module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12966.WeightSpaces
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trivector Dual Pairings and Reconstruction

This module provides the dual-pairing, coordinate-reconstruction, and three-weight annihilation
infrastructure on `⋀^3 g` supporting Proposition 2.6 of Amine Bahayou, *Bialgebra Structures on
Flat Lie Algebras and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`, Section 2), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.coordDual`: dual basis functional associated to each `FlatLieIndex`.

## Main results

* `Papers.arxiv_2310_12966.pairWedge3_adWedge3`: duality formula pairing `adWedge3 x t` with
  three `1`-forms.
* `Papers.arxiv_2310_12966.wedge3_reconstruct`: canonical basis reconstruction of any trivector
  in `⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)` from its `coordDual` pairings.
* `Papers.arxiv_2310_12966.three_weight_system_zero`: vanishing criterion for triple-weight
  rotation systems on three weight planes.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 4. Dual Pairing Infrastructure for `⋀^3 g` -/

section TrivectorTools

/-- Dual pairing identity for `adWedge3`. -/
theorem pairWedge3_adWedge3 {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α β γ : Module.Dual R L) (x : L) (t : ⋀[R]^3 L) :
    pairWedge3 α β γ (adWedge3 (R := R) x t) =
      pairWedge3 (α ∘ₗ LieModule.toEnd R L L x) β γ t +
      pairWedge3 α (β ∘ₗ LieModule.toEnd R L L x) γ t +
      pairWedge3 α β (γ ∘ₗ LieModule.toEnd R L L x) t := by
  have h : (pairWedge3 α β γ).comp (adWedge3 (R := R) x) =
      pairWedge3 (α ∘ₗ LieModule.toEnd R L L x) β γ +
      pairWedge3 α (β ∘ₗ LieModule.toEnd R L L x) γ +
      pairWedge3 α β (γ ∘ₗ LieModule.toEnd R L L x) := by
    apply linearMap_wedge3_ext; intro u v w
    simp only [LinearMap.comp_apply, LinearMap.add_apply, adWedge3_wedge3, map_add,
      pairWedge3_wedge3, LieModule.toEnd_apply_apply]; ring
  exact congrArg (fun f : ⋀[R]^3 L →ₗ[R] R ↦ f t) h

/-- Helper lemma `wedge3_zero_left` for trivector pairings. -/
theorem wedge3_zero_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (y z : M) : wedge3 (R := R) (0 : M) y z = 0 := by
  simpa using wedge3_smul_left (R := R) (0 : R) (0 : M) y z

/-- Helper lemma `wedge3_zero_mid` for trivector pairings. -/
theorem wedge3_zero_mid {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x z : M) : wedge3 (R := R) x (0 : M) z = 0 := by
  simpa using wedge3_smul_mid (R := R) (0 : R) x (0 : M) z

/-- Helper lemma `wedge3_zero_right` for trivector pairings. -/
theorem wedge3_zero_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : M) : wedge3 (R := R) x y (0 : M) = 0 := by
  simpa using wedge3_smul_right (R := R) (0 : R) x y (0 : M)

/-- Helper lemma `wedge3_neg_right` for trivector pairings. -/
theorem wedge3_neg_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y z : M) : wedge3 (R := R) x y (-z) = -wedge3 (R := R) x y z := by
  rw [← neg_one_smul R z, wedge3_smul_right, neg_one_smul R]

/-- Helper lemma `pairWedge3_swap_left` for trivector pairings. -/
theorem pairWedge3_swap_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β γ : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 β α γ t = -pairWedge3 α β γ t := by
  have h : pairWedge3 β α γ = -pairWedge3 α β γ :=
    linearMap_wedge3_ext fun _ _ _ ↦ by simp; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_swap_right` for trivector pairings. -/
theorem pairWedge3_swap_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β γ : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 α γ β t = -pairWedge3 α β γ t := by
  have h : pairWedge3 α γ β = -pairWedge3 α β γ :=
    linearMap_wedge3_ext fun _ _ _ ↦ by simp; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_self_left` for trivector pairings. -/
theorem pairWedge3_self_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α γ : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 α α γ t = 0 := by
  have h : pairWedge3 α α γ = 0 := linearMap_wedge3_ext fun _ _ _ ↦ by simp; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_self_right` for trivector pairings. -/
theorem pairWedge3_self_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 α β β t = 0 := by
  have h : pairWedge3 α β β = 0 := linearMap_wedge3_ext fun _ _ _ ↦ by simp; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_zero_left` for trivector pairings. -/
theorem pairWedge3_zero_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (β γ : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 0 β γ t = 0 := by
  have h : pairWedge3 (0 : Module.Dual R M) β γ = 0 := linearMap_wedge3_ext fun _ _ _ ↦ by simp
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_zero_mid` for trivector pairings. -/
theorem pairWedge3_zero_mid {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α γ : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 α 0 γ t = 0 := by
  have h : pairWedge3 α (0 : Module.Dual R M) γ = 0 := linearMap_wedge3_ext fun _ _ _ ↦ by simp
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_zero_right` for trivector pairings. -/
theorem pairWedge3_zero_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : Module.Dual R M) (t : ⋀[R]^3 M) : pairWedge3 α β 0 t = 0 := by
  have h : pairWedge3 α β (0 : Module.Dual R M) = 0 := linearMap_wedge3_ext fun _ _ _ ↦ by simp
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_smul_left` for trivector pairings. -/
theorem pairWedge3_smul_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (α β γ : Module.Dual R M) (t : ⋀[R]^3 M) :
    pairWedge3 (c • α) β γ t = c * pairWedge3 α β γ t := by
  have h : pairWedge3 (c • α) β γ = c • pairWedge3 α β γ :=
    linearMap_wedge3_ext fun _ _ _ ↦ by simp [LinearMap.smul_apply]; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_smul_mid` for trivector pairings. -/
theorem pairWedge3_smul_mid {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (α β γ : Module.Dual R M) (t : ⋀[R]^3 M) :
    pairWedge3 α (c • β) γ t = c * pairWedge3 α β γ t := by
  have h : pairWedge3 α (c • β) γ = c • pairWedge3 α β γ :=
    linearMap_wedge3_ext fun _ _ _ ↦ by simp [LinearMap.smul_apply]; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_smul_right` for trivector pairings. -/
theorem pairWedge3_smul_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (α β γ : Module.Dual R M) (t : ⋀[R]^3 M) :
    pairWedge3 α β (c • γ) t = c * pairWedge3 α β γ t := by
  have h : pairWedge3 α β (c • γ) = c • pairWedge3 α β γ :=
    linearMap_wedge3_ext fun _ _ _ ↦ by simp [LinearMap.smul_apply]; ring
  exact congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_sum_left` for trivector pairings. -/
theorem pairWedge3_sum_left {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (α : ι → Module.Dual R M) (β γ : Module.Dual R M) (t : ⋀[R]^3 M) :
    pairWedge3 (∑ i ∈ s, α i) β γ t = ∑ i ∈ s, pairWedge3 (α i) β γ t := by
  have h : pairWedge3 (∑ i ∈ s, α i) β γ = ∑ i ∈ s, pairWedge3 (α i) β γ := by
    apply linearMap_wedge3_ext; intro x y z
    simp [Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simpa [LinearMap.sum_apply] using congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Helper lemma `pairWedge3_sum_right` for trivector pairings. -/
theorem pairWedge3_sum_right {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : Module.Dual R M) (s : Finset ι) (γ : ι → Module.Dual R M) (t : ⋀[R]^3 M) :
    pairWedge3 α β (∑ i ∈ s, γ i) t = ∑ i ∈ s, pairWedge3 α β (γ i) t := by
  have h : pairWedge3 α β (∑ i ∈ s, γ i) = ∑ i ∈ s, pairWedge3 α β (γ i) := by
    apply linearMap_wedge3_ext; intro x y z
    simp only [pairWedge3_wedge3, LinearMap.sum_apply, mul_sub, Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simpa [LinearMap.sum_apply] using congrArg (fun f : ⋀[R]^3 M →ₗ[R] R ↦ f t) h

/-- Coordinate dual functional `e_idx^*` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] def coordDual (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (idx : FlatLieIndex k₀ l₀ m) : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := x idx
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `coordDual` on a vector returns the corresponding basis coordinate. -/
@[simp] theorem coordDual_apply (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (idx : FlatLieIndex k₀ l₀ m) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    coordDual k₀ l₀ m Λ idx x = x idx := by rfl

/-- Helper lemma `wedge3_reconstruct` for trivector pairings. -/
theorem wedge3_reconstruct {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :
    (1 / 6 : ℝ) •
      ∑ a : FlatLieIndex k₀ l₀ m, ∑ b : FlatLieIndex k₀ l₀ m, ∑ c : FlatLieIndex k₀ l₀ m,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Θ •
          wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ a)
            (flatLieBasis k₀ l₀ m Λ b) (flatLieBasis k₀ l₀ m Λ c) = Θ := by
  let rec3 : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ] ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ) :=
    { toFun := fun t ↦ (1 / 6 : ℝ) • ∑ a, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) t •
          wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ a)
            (flatLieBasis k₀ l₀ m Λ b) (flatLieBasis k₀ l₀ m Λ c)
      map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun r _ ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
          smul_comm (1 / 6 : ℝ) r] }
  have hdelta : ∀ u v w : FlatLieIndex k₀ l₀ m,
      (∑ a : FlatLieIndex k₀ l₀ m, ∑ b : FlatLieIndex k₀ l₀ m, ∑ c : FlatLieIndex k₀ l₀ m,
        ((if u = a then (1 : ℝ) else 0) *
          ((if v = b then 1 else 0) * (if w = c then 1 else 0))) •
          wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ a)
            (flatLieBasis k₀ l₀ m Λ b) (flatLieBasis k₀ l₀ m Λ c)) =
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ u)
        (flatLieBasis k₀ l₀ m Λ v) (flatLieBasis k₀ l₀ m Λ w) := by
    intro u v w
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
      one_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hbasis : ∀ x y z : FlatLieIndex k₀ l₀ m,
      rec3 (wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x)
        (flatLieBasis k₀ l₀ m Λ y) (flatLieBasis k₀ l₀ m Λ z)) =
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x)
        (flatLieBasis k₀ l₀ m Λ y) (flatLieBasis k₀ l₀ m Λ z) := by
    intro x y z
    dsimp only [rec3, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [pairWedge3_wedge3, coordDual_apply, flatLieBasis_apply,
      mul_sub, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, hdelta]
    set ex := flatLieBasis k₀ l₀ m Λ x; set ey := flatLieBasis k₀ l₀ m Λ y
    set ez := flatLieBasis k₀ l₀ m Λ z
    rw [wedge3_swap_right ex ey ez, wedge3_swap_left ex ey ez,
      show wedge3 (R := ℝ) ey ez ex = wedge3 (R := ℝ) ex ey ez by
        rw [wedge3_swap_right ey ex ez, wedge3_swap_left ex ey ez, neg_neg],
      show wedge3 (R := ℝ) ez ex ey = wedge3 (R := ℝ) ex ey ez by
        rw [wedge3_swap_left ex ez ey, wedge3_swap_right ex ey ez, neg_neg],
      show wedge3 (R := ℝ) ez ey ex = -wedge3 (R := ℝ) ex ey ez by
        rw [wedge3_swap_left ey ez ex, wedge3_swap_right ey ex ez, wedge3_swap_left ex ey ez,
          neg_neg]]
    module
  have hsumL : ∀ (s : Finset (FlatLieIndex k₀ l₀ m)) (f : _ → FlatLieAlgebra k₀ l₀ m Λ) y z,
      wedge3 (R := ℝ) (∑ i ∈ s, f i) y z = ∑ i ∈ s, wedge3 (R := ℝ) (f i) y z := fun s f y z ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using wedge3_smul_left (0 : ℝ) (0 : FlatLieAlgebra k₀ l₀ m Λ) y z
    | insert a s ha ih => simp [Finset.sum_insert ha, wedge3_add_left, ih]
  have hsumM : ∀ x (s : Finset (FlatLieIndex k₀ l₀ m)) (f : _ → FlatLieAlgebra k₀ l₀ m Λ) z,
      wedge3 (R := ℝ) x (∑ i ∈ s, f i) z = ∑ i ∈ s, wedge3 (R := ℝ) x (f i) z := fun x s f z ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using wedge3_smul_mid (0 : ℝ) x (0 : FlatLieAlgebra k₀ l₀ m Λ) z
    | insert a s ha ih => simp [Finset.sum_insert ha, wedge3_add_mid, ih]
  have hsumR : ∀ x y (s : Finset (FlatLieIndex k₀ l₀ m)) (f : _ → FlatLieAlgebra k₀ l₀ m Λ),
      wedge3 (R := ℝ) x y (∑ i ∈ s, f i) = ∑ i ∈ s, wedge3 (R := ℝ) x y (f i) := fun x y s f ↦ by
    classical induction s using Finset.induction_on with
    | empty => simpa using wedge3_smul_right (0 : ℝ) x y (0 : FlatLieAlgebra k₀ l₀ m Λ)
    | insert a s ha ih => simp [Finset.sum_insert ha, wedge3_add_right, ih]
  have hid : rec3 = LinearMap.id := by
    apply linearMap_wedge3_ext; intro u v w
    conv_lhs => rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr u, ← (flatLieBasis k₀ l₀ m Λ).sum_repr v,
      ← (flatLieBasis k₀ l₀ m Λ).sum_repr w]
    conv_rhs => rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr u, ← (flatLieBasis k₀ l₀ m Λ).sum_repr v,
      ← (flatLieBasis k₀ l₀ m Λ).sum_repr w]
    simp only [hsumL, hsumM, hsumR, wedge3_smul_left, wedge3_smul_mid, wedge3_smul_right,
      map_sum, map_smul, LinearMap.id_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by congr 3; exact hbasis a b c
  exact congrArg (fun f : ⋀[ℝ]^3 _ →ₗ[ℝ] ⋀[ℝ]^3 _ ↦ f Θ) hid

/-- Helper lemma `three_weight_system_zero` for trivector pairings. -/
theorem three_weight_system_zero {k₀ : ℕ} {a b c : Fin k₀ → ℝ}
    {c000 c100 c010 c001 c110 c101 c011 c111 : ℝ}
    (h000 : ∀ r, -a r * c100 - b r * c010 - c r * c001 = 0)
    (h110 : ∀ r, a r * c010 + b r * c100 - c r * c111 = 0)
    (h101 : ∀ r, a r * c001 - b r * c111 + c r * c100 = 0)
    (h011 : ∀ r, -a r * c111 + b r * c001 + c r * c010 = 0)
    (h100 : ∀ r, a r * c000 - b r * c110 - c r * c101 = 0)
    (h010 : ∀ r, -a r * c110 + b r * c000 - c r * c011 = 0)
    (h001 : ∀ r, -a r * c101 - b r * c011 + c r * c000 = 0)
    (h111 : ∀ r, a r * c011 + b r * c101 + c r * c110 = 0)
    (hnonres : ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∃ r : Fin k₀, ε₁ * a r + ε₂ * b r + c r ≠ 0) :
    c000 = 0 ∧ c100 = 0 ∧ c010 = 0 ∧ c001 = 0 ∧
      c110 = 0 ∧ c101 = 0 ∧ c011 = 0 ∧ c111 = 0 := by
  have hRI : ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      (c000 - ε₁ * ε₂ * c110 - ε₁ * c101 - ε₂ * c011 = 0) ∧
      (ε₁ * c100 + ε₂ * c010 + c001 - ε₁ * ε₂ * c111 = 0) := by
    intro ε₁ ε₂ hε₁ hε₂
    obtain ⟨r, hr⟩ := hnonres ε₁ ε₂ hε₁ hε₂
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    all_goals
      refine ⟨(mul_eq_zero.mp ?_).resolve_left hr,
        (mul_eq_zero.mp ?_).resolve_left (neg_ne_zero.mpr hr)⟩
    · linear_combination h100 r + h010 r + h001 r - h111 r
    · linear_combination h000 r - h110 r - h101 r - h011 r
    · linear_combination h100 r - h010 r + h001 r + h111 r
    · linear_combination h000 r + h110 r - h101 r + h011 r
    · linear_combination -h100 r + h010 r + h001 r + h111 r
    · linear_combination h000 r + h110 r + h101 r - h011 r
    · linear_combination -h100 r - h010 r + h001 r - h111 r
    · linear_combination h000 r - h110 r + h101 r + h011 r
  obtain ⟨r1, i1⟩ := hRI 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨r2, i2⟩ := hRI 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨r3, i3⟩ := hRI (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨r4, i4⟩ := hRI (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- Helper lemma `wedge3_term_swap_left` for trivector pairings. -/
theorem wedge3_term_swap_left {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) (x y z : FlatLieIndex k₀ l₀ m) :
    pairWedge3 (coordDual k₀ l₀ m Λ y) (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ z) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ y) (flatLieBasis k₀ l₀ m Λ x)
        (flatLieBasis k₀ l₀ m Λ z) =
    pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y) (coordDual k₀ l₀ m Λ z) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x) (flatLieBasis k₀ l₀ m Λ y)
        (flatLieBasis k₀ l₀ m Λ z) := by
  rw [pairWedge3_swap_left, wedge3_swap_left]; simp only [neg_smul, smul_neg, neg_neg]

/-- Helper lemma `wedge3_term_swap_right` for trivector pairings. -/
theorem wedge3_term_swap_right {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) (x y z : FlatLieIndex k₀ l₀ m) :
    pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ z) (coordDual k₀ l₀ m Λ y) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x) (flatLieBasis k₀ l₀ m Λ z)
        (flatLieBasis k₀ l₀ m Λ y) =
    pairWedge3 (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y) (coordDual k₀ l₀ m Λ z) Θ •
      wedge3 (R := ℝ) (flatLieBasis k₀ l₀ m Λ x) (flatLieBasis k₀ l₀ m Λ y)
        (flatLieBasis k₀ l₀ m Λ z) := by
  rw [pairWedge3_swap_right, wedge3_swap_right]; simp only [neg_smul, smul_neg, neg_neg]

end TrivectorTools


end Papers.arxiv_2310_12966

end
