module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Bez, "The Coxeter symmetries of
   high-level general sequential computation in the invertible-digital and quantum domains",
   arXiv:2302.05171, https://arxiv.org/abs/2302.05171. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2302_05171.Defs
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Two-Step Invertible Digital Computation and the Dihedral/Coxeter Group `D₈`

This module formalizes Sections 3 and 4 of H. E. Bez (`arXiv:2302.05171`, `main.tex`,
 and ):

* General inversion `f̂` and extended permutations `φ = f̂ × e^k`,
  `γ = e^n × ĝ`.
* All algebraic identities Lemmas 1–9 (–), Corollary 1, Corollary 2,
  and Corollary 5 unconditionally.
* The exact necessary and sufficient non-degeneracy characterization
  `IsNonDegenerateTwoStep f g ↔ ∃ x y, g (y + f x) ≠ g y` governing Proposition 1,
  Corollaries 3–4, Lemma 10, Lemma 11, and the Coxeter
  presentation `⟨s₁, s₂ | s₁² = s₂² = (s₁ s₂)⁴ = e⟩` (Section 4.4), together with a concrete
  counterexample on non-invertible, non-constant Boolean maps showing that the unguarded literal
  order-`4` and order-`8` / `D₈` statements require `IsNonDegenerateTwoStep f g`, and a concrete
  non-invertible witness satisfying `IsNonDegenerateTwoStep f g`.

## Main results

* `Papers.arxiv_2302_05171.phi_mul_self`, `Papers.arxiv_2302_05171.gamma_mul_self`: Lemma 1.
* `Papers.arxiv_2302_05171.inv_gamma_mul_phi`, `Papers.arxiv_2302_05171.inv_phi_mul_gamma`:
  Lemma 2.
* `Papers.arxiv_2302_05171.gamma_mul_phi_concat3` through
  `Papers.arxiv_2302_05171.gamma_mul_phi_pow_four`: Lemmas 3–9.
* `Papers.arxiv_2302_05171.orderOf_gamma_mul_phi_eq_four_iff`: sharp characterization of
  Proposition 1.
* `Papers.arxiv_2302_05171.twoStepGroup_carrier_eq`,
  `Papers.arxiv_2302_05171.natCard_twoStepGroup_eq_eight_iff`: Lemma 10 (`FGL13`).
* `Papers.arxiv_2302_05171.twoStepGroupMulEquivDihedralFour`,
  `Papers.arxiv_2302_05171.nonempty_twoStepGroup_mulEquiv_dihedralFour_iff`: Lemma 11 (`FGL14`).
* `Papers.arxiv_2302_05171.twoStepCoxeterSystem`: Section 4.4 Coxeter presentation of `G_{2s}`.
* `Papers.arxiv_2302_05171.counterexample_twoStep_degeneracy`,
  `Papers.arxiv_2302_05171.witness_twoStep_nonDegenerate`: sharpness counterexample and
  non-degenerate non-invertible witness.
-/

public section

namespace Papers.arxiv_2302_05171

open Cslib

section BasicIdentities

variable {n m k : ℕ} (f : BitString n → BitString m) (g : BitString m → BitString k)

/-- **Lemma 1, part 1**: `φ = f̂ × e^k` is self-inverse (`φ ∘ φ = e`). -/
@[simp]
theorem phi_mul_self : phi f k * phi f k = 1 := by
  ext w
  obtain ⟨x, y, z, rfl⟩ := exists_concat3 w
  simp [Equiv.Perm.mul_apply, BitString.add_cancel_right]

/-- **Lemma 1, part 2**: `γ = e^n × ĝ` is self-inverse (`γ ∘ γ = e`). -/
@[simp]
theorem gamma_mul_self : gamma n g * gamma n g = 1 := by
  ext w
  obtain ⟨x, y, z, rfl⟩ := exists_concat3 w
  simp [Equiv.Perm.mul_apply, BitString.add_cancel_right]

/-- `φ⁻¹ = φ` (from Lemma 1). -/
@[simp]
theorem phi_inv : (phi f k)⁻¹ = phi f k :=
  (eq_inv_of_mul_eq_one_right (phi_mul_self f)).symm

/-- `γ⁻¹ = γ` (from Lemma 1). -/
@[simp]
theorem gamma_inv : (gamma n g)⁻¹ = gamma n g :=
  (eq_inv_of_mul_eq_one_right (gamma_mul_self g)).symm

/-- **Lemma 2, part 1**: `(γ ∘ φ)⁻¹ = φ ∘ γ`. -/
theorem inv_gamma_mul_phi : (gamma n g * phi f k)⁻¹ = phi f k * gamma n g := by
  rw [mul_inv_rev, phi_inv, gamma_inv]

/-- **Lemma 2, part 2**: `(φ ∘ γ)⁻¹ = γ ∘ φ`. -/
theorem inv_phi_mul_gamma : (phi f k * gamma n g)⁻¹ = gamma n g * phi f k := by
  rw [mul_inv_rev, gamma_inv, phi_inv]

/-- **Lemma 3** and Section 3.2: explicit action of `γ ∘ φ`. -/
theorem gamma_mul_phi_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    (gamma n g * phi f k) (concat3 x y z) = concat3 x (y + f x) (z + g (y + f x)) := by
  simp only [Equiv.Perm.mul_apply, phi_concat3, gamma_concat3]

/-- Section 3.2 computation formula (`main.tex:190`):
`(γ ∘ φ)(x, 0, 0) = (x, f(x), g(f(x)))`. -/
theorem gamma_mul_phi_zero (x : BitString n) :
    (gamma n g * phi f k) (concat3 x 0 0) = concat3 x (f x) (g (f x)) := by
  rw [gamma_mul_phi_concat3, zero_add, zero_add]

/-- **Lemma 4**: `(φ ∘ γ ∘ φ)(x, y, z) = (x, y, z ⊕ g(y ⊕ f(x)))`. -/
theorem phi_mul_gamma_mul_phi_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    (phi f k * gamma n g * phi f k) (concat3 x y z) = concat3 x y (z + g (y + f x)) := by
  rw [mul_assoc, Equiv.Perm.mul_apply, gamma_mul_phi_concat3, phi_concat3,
    BitString.add_cancel_right]

/-- **Lemma 5**:
`(γ ∘ φ)²(x, y, z) = (x, y, z ⊕ g(y ⊕ f(x)) ⊕ g(y))`. -/
theorem gamma_mul_phi_sq_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    ((gamma n g * phi f k) ^ 2) (concat3 x y z) = concat3 x y (z + g (y + f x) + g y) := by
  rw [pow_two, Equiv.Perm.mul_apply, gamma_mul_phi_concat3, gamma_mul_phi_concat3,
    BitString.add_cancel_right]

/-- **Lemma 6**:
`(φ ∘ (γ ∘ φ)²)(x, y, z) = (x, y ⊕ f(x), (z ⊕ g(y ⊕ f(x))) ⊕ g(y))`. -/
theorem phi_mul_gamma_mul_phi_sq_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    (phi f k * (gamma n g * phi f k) ^ 2) (concat3 x y z) =
      concat3 x (y + f x) (z + g (y + f x) + g y) := by
  rw [Equiv.Perm.mul_apply, gamma_mul_phi_sq_concat3, phi_concat3]

/-- **Lemma 7**: `(γ ∘ φ)³(x, y, z) = (x, y ⊕ f(x), z ⊕ g(y))`. -/
theorem gamma_mul_phi_cube_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    ((gamma n g * phi f k) ^ 3) (concat3 x y z) = concat3 x (y + f x) (z + g y) := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, Equiv.Perm.mul_apply,
    phi_mul_gamma_mul_phi_sq_concat3, gamma_concat3]
  congr 1
  rw [add_assoc z (g (y + f x)) (g y), add_comm (g (y + f x)) (g y), ← add_assoc,
    BitString.add_cancel_right]

/-- **Lemma 8**: `φ ∘ (γ ∘ φ)³ = γ`. -/
theorem phi_mul_gamma_mul_phi_cube : phi f k * (gamma n g * phi f k) ^ 3 = gamma n g := by
  ext w
  obtain ⟨x, y, z, rfl⟩ := exists_concat3 w
  rw [Equiv.Perm.mul_apply, gamma_mul_phi_cube_concat3, phi_concat3, gamma_concat3,
    BitString.add_cancel_right]

/-- **Lemma 9**: `(γ ∘ φ)⁴ = e`. -/
@[simp]
theorem gamma_mul_phi_pow_four : (gamma n g * phi f k) ^ 4 = 1 := by
  calc
    (gamma n g * phi f k) ^ 4 = gamma n g * (phi f k * (gamma n g * phi f k) ^ 3) := by
      rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, mul_assoc]
    _ = gamma n g * gamma n g := by rw [phi_mul_gamma_mul_phi_cube]
    _ = 1 := gamma_mul_self g

/-- **Corollary 1 (`main.tex:326–336`), part 1**: `φ ∘ γ = (γ ∘ φ)³`. -/
theorem phi_mul_gamma_eq_cube : phi f k * gamma n g = (gamma n g * phi f k) ^ 3 := by
  rw [← inv_gamma_mul_phi]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', gamma_mul_phi_pow_four])

/-- **Corollary 1 (`main.tex:326–336`), part 2**: `(φ ∘ γ)² = (γ ∘ φ)²`. -/
theorem phi_mul_gamma_sq : (phi f k * gamma n g) ^ 2 = (gamma n g * phi f k) ^ 2 := by
  rw [phi_mul_gamma_eq_cube, ← pow_mul, show 3 * 2 = 4 + 2 by rfl, pow_add,
    gamma_mul_phi_pow_four, one_mul]

/-- **Corollary 1 (`main.tex:326–336`), part 3**: `(φ ∘ γ)³ = γ ∘ φ`. -/
theorem phi_mul_gamma_cube : (phi f k * gamma n g) ^ 3 = gamma n g * phi f k := by
  rw [phi_mul_gamma_eq_cube, ← pow_mul, show 3 * 3 = 4 * 2 + 1 by rfl, pow_add, pow_mul,
    gamma_mul_phi_pow_four, one_pow, one_mul, pow_one]

/-- **Corollary 1 (`main.tex:326–336`), part 4**: `(φ ∘ γ)⁴ = e`. -/
@[simp]
theorem phi_mul_gamma_pow_four : (phi f k * gamma n g) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, phi_mul_gamma_sq, ← pow_mul,
    gamma_mul_phi_pow_four]

/-- **Corollary 2 (`main.tex:344–350`)**: `(γ ∘ φ)²` is self-inverse. -/
@[simp]
theorem gamma_mul_phi_sq_mul_self :
    (gamma n g * phi f k) ^ 2 * (gamma n g * phi f k) ^ 2 = 1 := by
  rw [← pow_add, gamma_mul_phi_pow_four]

/-- `(γ ∘ φ)²` equals its own inverse (Corollary 2). -/
@[simp]
theorem inv_gamma_mul_phi_sq : ((gamma n g * phi f k) ^ 2)⁻¹ = (gamma n g * phi f k) ^ 2 :=
  (eq_inv_of_mul_eq_one_right (gamma_mul_phi_sq_mul_self f g)).symm

/-- Explicit action of `γ ∘ (φ ∘ γ)` (`main.tex:582`). -/
theorem gamma_mul_phi_mul_gamma_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    (gamma n g * (phi f k * gamma n g)) (concat3 x y z) =
      concat3 x (y + f x) ((z + g y) + g (y + f x)) := by
  simp only [Equiv.Perm.mul_apply, gamma_concat3, phi_concat3]

/-- Explicit action of `φ ∘ γ` (`main.tex:578`). -/
theorem phi_mul_gamma_concat3 (x : BitString n) (y : BitString m) (z : BitString k) :
    (phi f k * gamma n g) (concat3 x y z) = concat3 x (y + f x) (z + g y) := by
  simp only [Equiv.Perm.mul_apply, gamma_concat3, phi_concat3]

end BasicIdentities

section OrderAndSubgroups

variable {n m k : ℕ} (f : BitString n → BitString m) (g : BitString m → BitString k)

/-- `(γ ∘ φ)² ≠ e` if and only if `IsNonDegenerateTwoStep f g`. -/
theorem gamma_mul_phi_sq_ne_one_iff :
    (gamma n g * phi f k) ^ 2 ≠ 1 ↔ IsNonDegenerateTwoStep f g := by
  rw [isNonDegenerateTwoStep_iff]
  constructor
  · intro hne
    by_contra hdeg
    apply hne
    ext1 w
    obtain ⟨x, y, z, rfl⟩ := exists_concat3 w
    rw [gamma_mul_phi_sq_concat3, Equiv.Perm.one_apply]
    have hxy : g (y + f x) = g y := by
      by_contra hne'
      exact hdeg ⟨x, y, hne'⟩
    rw [hxy, BitString.add_cancel_right]
  · rintro ⟨x, y, hxy⟩ heq
    have hpt := congrArg (fun σ : Equiv.Perm (BitString (n + m + k)) ↦ σ (concat3 x y 0)) heq
    rw [gamma_mul_phi_sq_concat3, Equiv.Perm.one_apply, zero_add] at hpt
    have hz : g (y + f x) + g y = 0 := (concat3_injective hpt).2.2
    apply hxy
    have hadd := congrArg (· + g y) hz
    simpa only [BitString.add_cancel_right, zero_add] using hadd

/-- Unconditionally, the order of `γ ∘ φ` divides `4`. -/
theorem orderOf_gamma_mul_phi_dvd_four : orderOf (gamma n g * phi f k) ∣ 4 :=
  orderOf_dvd_of_pow_eq_one (gamma_mul_phi_pow_four f g)

/-- Unconditionally, `φ ∘ γ` and `γ ∘ φ` have the same order. -/
theorem orderOf_phi_mul_gamma_eq :
    orderOf (phi f k * gamma n g) = orderOf (gamma n g * phi f k) := by
  rw [← inv_gamma_mul_phi, orderOf_inv]

/-- **Sharp characterization of Proposition 1**: `γ ∘ φ` has order `4` if and
only if `IsNonDegenerateTwoStep f g`. -/
theorem orderOf_gamma_mul_phi_eq_four_iff :
    orderOf (gamma n g * phi f k) = 4 ↔ IsNonDegenerateTwoStep f g := by
  rw [← gamma_mul_phi_sq_ne_one_iff]
  constructor
  · intro hord hsq
    have hdvd : orderOf (gamma n g * phi f k) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [hord] at hdvd
    omega
  · intro hsq
    have hdvd : orderOf (gamma n g * phi f k) ∣ 4 := orderOf_gamma_mul_phi_dvd_four f g
    have hpos : 0 < orderOf (gamma n g * phi f k) :=
      orderOf_pos_iff.mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by omega, gamma_mul_phi_pow_four f g⟩)
    have hne1 : orderOf (gamma n g * phi f k) ≠ 1 := by
      intro h1
      rw [orderOf_eq_one_iff] at h1
      exact hsq (by rw [h1, one_pow])
    have hne2 : orderOf (gamma n g * phi f k) ≠ 2 := by
      intro h2
      exact hsq (h2 ▸ pow_orderOf_eq_one _)
    have hle : orderOf (gamma n g * phi f k) ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : orderOf (gamma n g * phi f k)
    · exact absurd rfl hne1
    · exact absurd rfl hne2
    · exfalso; omega
    · rfl

/-- **Sharp characterization of Proposition 1 for `φ ∘ γ`**: `φ ∘ γ` has order
`4` if and only if `IsNonDegenerateTwoStep f g`. -/
theorem orderOf_phi_mul_gamma_eq_four_iff :
    orderOf (phi f k * gamma n g) = 4 ↔ IsNonDegenerateTwoStep f g := by
  rw [orderOf_phi_mul_gamma_eq, orderOf_gamma_mul_phi_eq_four_iff]

/-- **Proposition 1 (, repaired)**: under `IsNonDegenerateTwoStep f g`, both
`γ ∘ φ` and `φ ∘ γ` have order `4` in `G(𝔹^{n + m + k})`. -/
theorem orderOf_gamma_mul_phi_and_phi_mul_gamma (h : IsNonDegenerateTwoStep f g) :
    orderOf (gamma n g * phi f k) = 4 ∧ orderOf (phi f k * gamma n g) = 4 :=
  ⟨(orderOf_gamma_mul_phi_eq_four_iff f g).mpr h,
    (orderOf_phi_mul_gamma_eq_four_iff f g).mpr h⟩

/-- Under `IsNonDegenerateTwoStep f g`, `φ ≠ e`. -/
theorem phi_ne_one_of_isNonDegenerateTwoStep (h : IsNonDegenerateTwoStep f g) :
    phi f k ≠ 1 := by
  intro h1
  have hsq : (gamma n g * phi f k) ^ 2 = 1 := by
    rw [h1, mul_one, pow_two, gamma_mul_self]
  exact ((gamma_mul_phi_sq_ne_one_iff f g).mpr h) hsq

/-- Under `IsNonDegenerateTwoStep f g`, `γ ≠ e`. -/
theorem gamma_ne_one_of_isNonDegenerateTwoStep (h : IsNonDegenerateTwoStep f g) :
    gamma n g ≠ 1 := by
  intro h1
  have hsq : (gamma n g * phi f k) ^ 2 = 1 := by
    rw [h1, one_mul, pow_two, phi_mul_self]
  exact ((gamma_mul_phi_sq_ne_one_iff f g).mpr h) hsq

/-- **Corollary 3 (`main.tex:352–358`), carrier**: `C_{γ, φ}` is unconditionally equal to
`{e, γ ∘ φ, (γ ∘ φ)², (γ ∘ φ)³}`. -/
theorem cyclicGammaPhi_carrier_eq :
    (cyclicGammaPhi f g : Set (Equiv.Perm (BitString (n + m + k)))) =
      {1, gamma n g * phi f k, (gamma n g * phi f k) ^ 2, (gamma n g * phi f k) ^ 3} := by
  ext σ
  rw [cyclicGammaPhi_eq_zpowers]
  simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have hmod : (gamma n g * phi f k) ^ a = (gamma n g * phi f k) ^ (a % 4).toNat := by
      have hdiv : a = 4 * (a / 4) + a % 4 := (Int.mul_ediv_add_emod a 4).symm
      have hnn : 0 ≤ a % 4 := Int.emod_nonneg a (by omega)
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, show (gamma n g * phi f k) ^ (4 : ℤ) = 1 from
        by exact_mod_cast gamma_mul_phi_pow_four f g, one_zpow, one_mul]
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    rw [hmod]
    have hlt : (a % 4).toNat < 4 := by
      have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 4)
      omega
    interval_cases (a % 4).toNat
    · exact Or.inl (pow_zero _)
    · exact Or.inr (Or.inl (pow_one _))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- **Corollary 3 (`main.tex:352–358`), cyclicity**: `C_{γ, φ}` is a cyclic subgroup. -/
theorem cyclicGammaPhi_isCyclic : IsCyclic (cyclicGammaPhi f g) := by
  rw [cyclicGammaPhi_eq_zpowers]
  infer_instance

/-- **Corollary 3 (`main.tex:352–358`), sharp order**: `|C_{γ, φ}| = 4` if and only if
`IsNonDegenerateTwoStep f g`. -/
theorem natCard_cyclicGammaPhi_eq_four_iff :
    Nat.card (cyclicGammaPhi f g) = 4 ↔ IsNonDegenerateTwoStep f g := by
  rw [cyclicGammaPhi_eq_zpowers, Nat.card_zpowers, orderOf_gamma_mul_phi_eq_four_iff]

/-- **Corollary 5 (`main.tex:367–379`)**: `C_{φ, γ} = C_{γ, φ}` unconditionally. -/
theorem cyclicPhiGamma_eq_cyclicGammaPhi :
    cyclicPhiGamma f g = cyclicGammaPhi f g := by
  rw [cyclicPhiGamma_eq_zpowers, cyclicGammaPhi_eq_zpowers, ← inv_gamma_mul_phi,
    Subgroup.zpowers_inv]

/-- **Corollary 4 (`main.tex:360–365`), carrier**: `C_{φ, γ}` is unconditionally equal to
`{e, φ ∘ γ, (φ ∘ γ)², (φ ∘ γ)³}`. -/
theorem cyclicPhiGamma_carrier_eq :
    (cyclicPhiGamma f g : Set (Equiv.Perm (BitString (n + m + k)))) =
      {1, phi f k * gamma n g, (phi f k * gamma n g) ^ 2, (phi f k * gamma n g) ^ 3} := by
  rw [cyclicPhiGamma_eq_cyclicGammaPhi, cyclicGammaPhi_carrier_eq,
    phi_mul_gamma_sq, phi_mul_gamma_cube, phi_mul_gamma_eq_cube]
  ext σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Corollary 4 (`main.tex:360–365`), cyclicity**: `C_{φ, γ}` is a cyclic subgroup. -/
theorem cyclicPhiGamma_isCyclic : IsCyclic (cyclicPhiGamma f g) := by
  rw [cyclicPhiGamma_eq_zpowers]
  infer_instance

/-- **Corollary 4 (`main.tex:360–365`), sharp order**: `|C_{φ, γ}| = 4` if and only if
`IsNonDegenerateTwoStep f g`. -/
theorem natCard_cyclicPhiGamma_eq_four_iff :
    Nat.card (cyclicPhiGamma f g) = 4 ↔ IsNonDegenerateTwoStep f g := by
  rw [cyclicPhiGamma_eq_cyclicGammaPhi, natCard_cyclicGammaPhi_eq_four_iff]

/-! ### Section 4.3: The dihedral group `G_{2s}` (`FGL13` and `FGL14`) -/

/-- The canonical homomorphism `D₈ →* G_{2s}` sending `r 1 ↦ φ ∘ γ`, `sr 0 ↦ φ`, `sr 1 ↦ γ`
(built via `TauCeti.dihedralHom`). -/
noncomputable def dihedralFourToTwoStep : DihedralGroup 4 →* twoStepGroup f g :=
  TauCeti.dihedralHom
    (s := ⟨phi f k, phi_mem_twoStepGroup f g⟩)
    (t := ⟨gamma n g, gamma_mem_twoStepGroup f g⟩)
    (Subtype.ext (phi_mul_self f))
    (Subtype.ext (gamma_mul_self g))
    (Subtype.ext (by
      change (phi f k * gamma n g) ^ 4 = 1
      exact phi_mul_gamma_pow_four f g))

/-- The subgroup `twoStepGroup f g` is generated inside itself by `φ` and `γ`. -/
private lemma closure_twoStep_gens :
    Subgroup.closure
        ({⟨phi f k, phi_mem_twoStepGroup f g⟩,
          ⟨gamma n g, gamma_mem_twoStepGroup f g⟩} : Set (twoStepGroup f g)) = ⊤ := by
  have hmem : ∀ (σ : Equiv.Perm (BitString (n + m + k))) (hσ : σ ∈ twoStepGroup f g),
      (⟨σ, hσ⟩ : twoStepGroup f g) ∈
        Subgroup.closure
          ({⟨phi f k, phi_mem_twoStepGroup f g⟩,
            ⟨gamma n g, gamma_mem_twoStepGroup f g⟩} : Set (twoStepGroup f g)) := by
    intro σ hσ
    have hσ' : σ ∈ Subgroup.closure ({phi f k, gamma n g} : Set _) := by
      rwa [← twoStepGroup_eq_closure]
    induction hσ' using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    | one => exact one_mem _
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ twoStepGroup f g := by rwa [twoStepGroup_eq_closure]
      have hy' : y ∈ twoStepGroup f g := by rwa [twoStepGroup_eq_closure]
      exact mul_mem (ihx hx') (ihy hy')
    | inv x hx ihx =>
      have hx' : x ∈ twoStepGroup f g := by rwa [twoStepGroup_eq_closure]
      exact inv_mem (ihx hx')
  rw [eq_top_iff]
  rintro ⟨σ, hσ⟩ _
  exact hmem σ hσ

/-- The homomorphism `dihedralFourToTwoStep f g : D₈ →* G_{2s}` is unconditionally surjective. -/
theorem dihedralFourToTwoStep_surjective :
    Function.Surjective (dihedralFourToTwoStep f g) := by
  rw [← MonoidHom.range_eq_top, dihedralFourToTwoStep, TauCeti.range_dihedralHom,
    closure_twoStep_gens]

/-- The explicit values of `dihedralFourToTwoStep` on the 8 elements of `DihedralGroup 4`. -/
private lemma dihedralFourToTwoStep_val_r (i : ZMod 4) :
    ((dihedralFourToTwoStep f g (.r i) : twoStepGroup f g) :
      Equiv.Perm (BitString (n + m + k))) = (phi f k * gamma n g) ^ i.val := by
  rw [dihedralFourToTwoStep, TauCeti.dihedralHom_r]
  have hz : (ZMod.cast i : ℤ) = (i.val : ℤ) := ZMod.cast_eq_val i
  rw [hz, zpow_natCast]
  rfl

private lemma dihedralFourToTwoStep_val_sr (i : ZMod 4) :
    ((dihedralFourToTwoStep f g (.sr i) : twoStepGroup f g) :
      Equiv.Perm (BitString (n + m + k))) = phi f k * (phi f k * gamma n g) ^ i.val := by
  rw [dihedralFourToTwoStep, TauCeti.dihedralHom_sr]
  have hz : (ZMod.cast i : ℤ) = (i.val : ℤ) := ZMod.cast_eq_val i
  rw [hz, zpow_natCast]
  rfl

/-- **Lemma 10, carrier**: `G_{2s}` is unconditionally equal to the 8-expression
set `{e, φ, γ, φ ∘ γ, (φ ∘ γ)², (φ ∘ γ)³, φ ∘ (γ ∘ φ), γ ∘ (φ ∘ γ)}`. -/
theorem twoStepGroup_carrier_eq :
    (twoStepGroup f g : Set (Equiv.Perm (BitString (n + m + k)))) =
      {1, phi f k, gamma n g, phi f k * gamma n g, (phi f k * gamma n g) ^ 2,
        (phi f k * gamma n g) ^ 3, phi f k * (gamma n g * phi f k),
        gamma n g * (phi f k * gamma n g)} := by
  have hphigam : phi f k * (phi f k * gamma n g) = gamma n g := by
    rw [← mul_assoc, phi_mul_self, one_mul]
  have hsr2 : phi f k * (phi f k * gamma n g) ^ 2 = gamma n g * (phi f k * gamma n g) := by
    rw [pow_two, ← mul_assoc, hphigam]
  have hsr3 : phi f k * (phi f k * gamma n g) ^ 3 = phi f k * (gamma n g * phi f k) := by
    rw [phi_mul_gamma_cube]
  ext σ
  simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hσ
    obtain ⟨d, hd⟩ := dihedralFourToTwoStep_surjective f g ⟨σ, hσ⟩
    have hval : ((dihedralFourToTwoStep f g d : twoStepGroup f g) :
        Equiv.Perm (BitString (n + m + k))) = σ := congrArg Subtype.val hd
    rw [← hval]
    cases d with
    | r i =>
      rw [dihedralFourToTwoStep_val_r]
      fin_cases i
      · exact Or.inl (pow_zero _)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (pow_one _))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | sr i =>
      rw [dihedralFourToTwoStep_val_sr]
      fin_cases i
      · exact Or.inr (Or.inl (by
          change phi f k * (phi f k * gamma n g) ^ (0 : ℕ) = phi f k
          rw [pow_zero, mul_one]))
      · exact Or.inr (Or.inr (Or.inl (by
          change phi f k * (phi f k * gamma n g) ^ (1 : ℕ) = gamma n g
          rw [pow_one, hphigam])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsr2))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsr3))))))
  · have hφ := phi_mem_twoStepGroup f g
    have hγ := gamma_mem_twoStepGroup f g
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact hφ
    · exact hγ
    · exact mul_mem hφ hγ
    · exact pow_mem (mul_mem hφ hγ) 2
    · exact pow_mem (mul_mem hφ hγ) 3
    · exact mul_mem hφ (mul_mem hγ hφ)
    · exact mul_mem hγ (mul_mem hφ hγ)

/-- Alternative listing of `G_{2s}` (`main.tex:434`) using powers of `γ ∘ φ`. -/
theorem twoStepGroup_carrier_eq_alt :
    (twoStepGroup f g : Set (Equiv.Perm (BitString (n + m + k)))) =
      {1, phi f k, gamma n g, gamma n g * phi f k, (gamma n g * phi f k) ^ 2,
        (gamma n g * phi f k) ^ 3, phi f k * (gamma n g * phi f k),
        gamma n g * (phi f k * gamma n g)} := by
  rw [twoStepGroup_carrier_eq, phi_mul_gamma_sq, phi_mul_gamma_cube]
  have hc := phi_mul_gamma_eq_cube f g
  ext σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- Unconditionally, `|G_{2s}| ≤ 8`. -/
theorem natCard_twoStepGroup_le_eight : Nat.card (twoStepGroup f g) ≤ 8 := by
  have hcard : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  exact hcard ▸ Nat.card_le_card_of_surjective _ (dihedralFourToTwoStep_surjective f g)

private lemma orderOf_twoStep_prod_eq_four (h : IsNonDegenerateTwoStep f g) :
    orderOf ((⟨phi f k, phi_mem_twoStepGroup f g⟩ : twoStepGroup f g) *
      ⟨gamma n g, gamma_mem_twoStepGroup f g⟩) = 4 := by
  have hsub := orderOf_injective (twoStepGroup f g).subtype Subtype.val_injective
    ((⟨phi f k, phi_mem_twoStepGroup f g⟩ : twoStepGroup f g) *
      ⟨gamma n g, gamma_mem_twoStepGroup f g⟩)
  rw [← hsub]
  exact (orderOf_phi_mul_gamma_eq_four_iff f g).mpr h

/-- **Lemma 11 (, repaired)**: under `IsNonDegenerateTwoStep f g`, the subgroup
`G_{2s}` is isomorphic to the dihedral group `D₈` (`DihedralGroup 4`). -/
noncomputable def twoStepGroupMulEquivDihedralFour (h : IsNonDegenerateTwoStep f g) :
    twoStepGroup f g ≃* DihedralGroup 4 :=
  (MulEquiv.ofBijective (dihedralFourToTwoStep f g)
    ⟨TauCeti.dihedralHom_injective
      (s := ⟨phi f k, phi_mem_twoStepGroup f g⟩)
      (t := ⟨gamma n g, gamma_mem_twoStepGroup f g⟩)
      (Subtype.ext (phi_mul_self f))
      (Subtype.ext (gamma_mul_self g))
      (fun h1 ↦ phi_ne_one_of_isNonDegenerateTwoStep f g h (congrArg Subtype.val h1))
      (fun h1 ↦ gamma_ne_one_of_isNonDegenerateTwoStep f g h (congrArg Subtype.val h1))
      (orderOf_twoStep_prod_eq_four f g h),
      dihedralFourToTwoStep_surjective f g⟩).symm

/-- **Lemma 10, sharp cardinality**: `|G_{2s}| = 8` if and only if
`IsNonDegenerateTwoStep f g`. -/
theorem natCard_twoStepGroup_eq_eight_iff :
    Nat.card (twoStepGroup f g) = 8 ↔ IsNonDegenerateTwoStep f g := by
  constructor
  · intro h8
    by_contra hdeg
    have hsq : (phi f k * gamma n g) ^ 2 = 1 := by
      rw [phi_mul_gamma_sq]
      by_contra hne
      exact hdeg ((gamma_mul_phi_sq_ne_one_iff f g).mp hne)
    let hom2 : DihedralGroup 2 →* twoStepGroup f g :=
      TauCeti.dihedralHom
        (s := ⟨phi f k, phi_mem_twoStepGroup f g⟩)
        (t := ⟨gamma n g, gamma_mem_twoStepGroup f g⟩)
        (Subtype.ext (phi_mul_self f))
        (Subtype.ext (gamma_mul_self g))
        (Subtype.ext (by simpa using hsq))
    have hsurj : Function.Surjective hom2 := by
      rw [← MonoidHom.range_eq_top, TauCeti.range_dihedralHom, closure_twoStep_gens]
    have hle : Nat.card (twoStepGroup f g) ≤ 4 := by
      have hcard2 : Nat.card (DihedralGroup 2) = 4 := by
        rw [Nat.card_eq_fintype_card, DihedralGroup.card]
      exact hcard2 ▸ Nat.card_le_card_of_surjective _ hsurj
    omega
  · intro h
    rw [Nat.card_congr (twoStepGroupMulEquivDihedralFour f g h).toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]

/-- **Lemma 11, sharp characterization**: `G_{2s} ≃* D₈` if and only if
`IsNonDegenerateTwoStep f g`. -/
theorem nonempty_twoStepGroup_mulEquiv_dihedralFour_iff :
    Nonempty (twoStepGroup f g ≃* DihedralGroup 4) ↔ IsNonDegenerateTwoStep f g := by
  constructor
  · rintro ⟨e⟩
    rw [← natCard_twoStepGroup_eq_eight_iff, Nat.card_congr e.toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  · intro h
    exact ⟨twoStepGroupMulEquivDihedralFour f g h⟩

/-- The canonical surjection `dihedralFourToTwoStep f g : D₈ →* G_{2s}` is injective if and only
if `IsNonDegenerateTwoStep f g`. -/
theorem dihedralFourToTwoStep_injective_iff :
    Function.Injective (dihedralFourToTwoStep f g) ↔ IsNonDegenerateTwoStep f g := by
  constructor
  · intro hinj
    have hcard_le : Nat.card (DihedralGroup 4) ≤ Nat.card (twoStepGroup f g) :=
      Nat.card_le_card_of_injective _ hinj
    have hcardD : Nat.card (DihedralGroup 4) = 8 := by
      rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    have hcard8 : Nat.card (twoStepGroup f g) = 8 :=
      le_antisymm (natCard_twoStepGroup_le_eight f g) (hcardD ▸ hcard_le)
    exact (natCard_twoStepGroup_eq_eight_iff f g).mp hcard8
  · intro hnd
    have hinj := TauCeti.dihedralHom_injective
      (s := ⟨phi f k, phi_mem_twoStepGroup f g⟩)
      (t := ⟨gamma n g, gamma_mem_twoStepGroup f g⟩)
      (Subtype.ext (phi_mul_self f))
      (Subtype.ext (gamma_mul_self g))
      (fun h1 ↦ phi_ne_one_of_isNonDegenerateTwoStep f g hnd (congrArg Subtype.val h1))
      (fun h1 ↦ gamma_ne_one_of_isNonDegenerateTwoStep f g hnd (congrArg Subtype.val h1))
      (orderOf_twoStep_prod_eq_four f g hnd)
    exact hinj

/-! ### Section 4.4: Coxeter presentation of `D₈` and `G_{2s}` -/

/-- The rank-2 Coxeter group `⟨s₁, s₂ | s₁² = s₂² = (s₁ s₂)⁴ = e⟩` (`(CoxeterMatrix.I 2).Group`)
is isomorphic to `DihedralGroup 4` (`main.tex`, Section 4.4). -/
noncomputable def coxeterTwoMulEquivDihedralFour :
    (CoxeterMatrix.I 2).Group ≃* DihedralGroup 4 := by
  let cs := (CoxeterMatrix.I 2).toCoxeterSystem
  let gen : Fin 2 → DihedralGroup 4 := ![DihedralGroup.sr 0, DihedralGroup.sr 1]
  have hlift : (CoxeterMatrix.I 2).IsLiftable gen := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  let toD : (CoxeterMatrix.I 2).Group →* DihedralGroup 4 := cs.lift ⟨gen, hlift⟩
  let fromD : DihedralGroup 4 →* (CoxeterMatrix.I 2).Group :=
    TauCeti.dihedralHom
      (s := cs.simple 0)
      (t := cs.simple 1)
      (cs.simple_mul_simple_self 0)
      (cs.simple_mul_simple_self 1)
      (by simpa [CoxeterMatrix.I] using cs.simple_mul_simple_pow 0 1)
  have hleft : fromD.comp toD = MonoidHom.id _ := by
    apply cs.ext_simple
    intro i
    fin_cases i
    · change fromD (toD (cs.simple 0)) = cs.simple 0
      rw [cs.lift_apply_simple hlift 0]
      change fromD (DihedralGroup.sr 0) = cs.simple 0
      rw [TauCeti.dihedralHom_sr]
      simp
    · change fromD (toD (cs.simple 1)) = cs.simple 1
      rw [cs.lift_apply_simple hlift 1]
      change fromD (DihedralGroup.sr 1) = cs.simple 1
      rw [TauCeti.dihedralHom_sr]
      have hcast : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := rfl
      rw [hcast, zpow_one, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hright : toD.comp fromD = MonoidHom.id _ := by
    have h0 : toD (fromD (DihedralGroup.sr 0)) = DihedralGroup.sr 0 := by
      rw [TauCeti.dihedralHom_sr]
      simp only [ZMod.cast_zero, zpow_zero, mul_one]
      exact cs.lift_apply_simple hlift 0
    have h1 : toD (fromD (DihedralGroup.sr 1)) = DihedralGroup.sr 1 := by
      rw [TauCeti.dihedralHom_sr]
      have hcast : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := rfl
      rw [hcast, zpow_one, ← mul_assoc, cs.simple_mul_simple_self, one_mul]
      exact cs.lift_apply_simple hlift 1
    have hr1 : toD (fromD (DihedralGroup.r 1)) = DihedralGroup.r 1 := by
      have hprod : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 1 =
          DihedralGroup.r 1 := by decide
      rw [← hprod, map_mul, map_mul, h0, h1]
    ext d
    cases d with
    | r i =>
      have hi : (DihedralGroup.r i : DihedralGroup 4) = (DihedralGroup.r 1) ^ i.val := by
        fin_cases i <;> decide
      rw [hi]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, map_pow, hr1]
    | sr i =>
      have hi : (DihedralGroup.sr i : DihedralGroup 4) =
          DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ i.val := by
        fin_cases i <;> decide
      rw [hi]
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, map_mul, map_pow, h0, hr1]
  exact
    { toFun := toD
      invFun := fromD
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := fun x ↦ DFunLike.congr_fun hright x
      map_mul' := toD.map_mul }

/-- Unconditional surjective homomorphism from the rank-2 Coxeter group `(CoxeterMatrix.I 2).Group`
onto `G_{2s}`. -/
noncomputable def coxeterTwoToTwoStep : (CoxeterMatrix.I 2).Group →* twoStepGroup f g :=
  (dihedralFourToTwoStep f g).comp coxeterTwoMulEquivDihedralFour.toMonoidHom

/-- The Coxeter homomorphism `coxeterTwoToTwoStep f g` is unconditionally surjective. -/
theorem coxeterTwoToTwoStep_surjective :
    Function.Surjective (coxeterTwoToTwoStep f g) :=
  (dihedralFourToTwoStep_surjective f g).comp coxeterTwoMulEquivDihedralFour.surjective

/-- **Section 4.4 (repaired)**: under `IsNonDegenerateTwoStep f g`, `G_{2s}` carries the Coxeter
system structure for `CoxeterMatrix.I 2` (`m₁₂ = m₂₁ = 4`). -/
noncomputable def twoStepCoxeterSystem (h : IsNonDegenerateTwoStep f g) :
    CoxeterSystem (CoxeterMatrix.I 2) (twoStepGroup f g) :=
  ⟨(twoStepGroupMulEquivDihedralFour f g h).trans coxeterTwoMulEquivDihedralFour.symm⟩

/-- Under `IsNonDegenerateTwoStep f g`, `G_{2s}` is a Coxeter group (`IsCoxeterGroup`). -/
theorem twoStepGroup_isCoxeterGroup (h : IsNonDegenerateTwoStep f g) :
    IsCoxeterGroup (twoStepGroup f g) :=
  ⟨Fin 2, CoxeterMatrix.I 2, ⟨twoStepCoxeterSystem f g h⟩⟩

end OrderAndSubgroups

/-! ### Sharpness counterexample and non-vacuity witness -/

/-- **Counterexample to unguarded Proposition 1, Corollaries 3–4, and Lemmas `FGL13`–`FGL14`**:
There exist non-invertible, non-constant Boolean maps `f, g : 𝔹² → 𝔹²` with non-invertible
composite `g ∘ f` such that `φ ≠ e` and `γ ≠ e`, yet `γ ∘ φ` has order `2` (not `4`),
`|C_{γ, φ}| = 2` (not `4`), `|G_{2s}| = 4` (not `8`), and `G_{2s}` is not isomorphic to `D₈`. -/
theorem counterexample_twoStep_degeneracy :
    ∃ (f : BitString 2 → BitString 2) (g : BitString 2 → BitString 2),
      ¬ Function.Bijective f ∧ ¬ Function.Bijective g ∧ ¬ Function.Bijective (g ∘ f) ∧
      (∃ x₁ x₂, f x₁ ≠ f x₂) ∧ (∃ y₁ y₂, g y₁ ≠ g y₂) ∧
      phi f 2 ≠ 1 ∧ gamma 2 g ≠ 1 ∧
      orderOf (gamma 2 g * phi f 2) = 2 ∧
      Nat.card (cyclicGammaPhi f g) = 2 ∧
      Nat.card (twoStepGroup f g) = 4 ∧
      IsEmpty (twoStepGroup f g ≃* DihedralGroup 4) := by
  let f : BitString 2 → BitString 2 := fun x i ↦ if i = 0 then x 0 else false
  let g : BitString 2 → BitString 2 := fun y i ↦ if i = 0 then y 1 else false
  let z0 : BitString 2 := fun _ ↦ false
  let z1 : BitString 2 := fun _ ↦ true
  let e0 : BitString 2 := fun i ↦ i = 0
  let e1 : BitString 2 := fun i ↦ i = 1
  have hf_not_bij : ¬ Function.Bijective f := by
    intro hbij
    have h01 : f z0 = f e1 := by
      funext i; fin_cases i <;> rfl
    have h1 := congrFun (hbij.1 h01) 1
    simp [z0, e1] at h1
  have hg_not_bij : ¬ Function.Bijective g := by
    intro hbij
    have h01 : g z0 = g e0 := by
      funext i; fin_cases i <;> rfl
    have h0 := congrFun (hbij.1 h01) 0
    simp [z0, e0] at h0
  have hgf_not_bij : ¬ Function.Bijective (g ∘ f) := by
    intro hbij
    have h01 : (g ∘ f) z0 = (g ∘ f) z1 := by
      funext i; fin_cases i <;> rfl
    have h0 := congrFun (hbij.1 h01) 0
    simp [z0, z1] at h0
  have hf_nc : ∃ x₁ x₂, f x₁ ≠ f x₂ :=
    ⟨z0, z1, fun h ↦ by have := congrFun h 0; simp [f, z0, z1] at this⟩
  have hg_nc : ∃ y₁ y₂, g y₁ ≠ g y₂ :=
    ⟨z0, z1, fun h ↦ by have := congrFun h 0; simp [g, z0, z1] at this⟩
  have hφ_ne : phi f 2 ≠ 1 := by
    intro h1
    have hpt := congrArg (fun σ : Equiv.Perm (BitString (2 + 2 + 2)) ↦
      σ (concat3 z1 0 0)) h1
    rw [phi_concat3, Equiv.Perm.one_apply, zero_add] at hpt
    have h0 := congrFun (concat3_injective hpt).2.1 0
    simp [f, z1] at h0
  have hγ_ne : gamma 2 g ≠ 1 := by
    intro h1
    have hpt := congrArg (fun σ : Equiv.Perm (BitString (2 + 2 + 2)) ↦
      σ (concat3 0 z1 0)) h1
    rw [gamma_concat3, Equiv.Perm.one_apply, zero_add] at hpt
    have h0 := congrFun (concat3_injective hpt).2.2 0
    simp [g, z1] at h0
  have hdeg : ¬ IsNonDegenerateTwoStep f g := by
    rw [isNonDegenerateTwoStep_iff]
    rintro ⟨x, y, hxy⟩
    apply hxy
    funext i
    fin_cases i
    · change (y 1 ^^ false) = y 1
      simp
    · rfl
  have hsq : (gamma 2 g * phi f 2) ^ 2 = 1 := by
    by_contra hne
    exact hdeg ((gamma_mul_phi_sq_ne_one_iff f g).mp hne)
  have hgp_ne : gamma 2 g * phi f 2 ≠ 1 := by
    intro h1
    have hpt := congrArg (fun σ : Equiv.Perm (BitString (2 + 2 + 2)) ↦
      σ (concat3 (fun _ ↦ true) 0 0)) h1
    rw [gamma_mul_phi_concat3, Equiv.Perm.one_apply, zero_add] at hpt
    have h0 := congrFun (concat3_injective hpt).2.1 0
    simp [f] at h0
  have hord : orderOf (gamma 2 g * phi f 2) = 2 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    have hpos : 0 < orderOf (gamma 2 g * phi f 2) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, hsq⟩)
    have hne1 : orderOf (gamma 2 g * phi f 2) ≠ 1 := by
      rwa [ne_eq, orderOf_eq_one_iff]
    have hle : orderOf (gamma 2 g * phi f 2) ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcardC : Nat.card (cyclicGammaPhi f g) = 2 := by
    rw [cyclicGammaPhi_eq_zpowers, Nat.card_zpowers, hord]
  have hcardG : Nat.card (twoStepGroup f g) = 4 := by
    let e2 : DihedralGroup 2 ≃* twoStepGroup f g :=
      TauCeti.dihedralGroupMulEquiv
        (s := ⟨phi f 2, phi_mem_twoStepGroup f g⟩)
        (t := ⟨gamma 2 g, gamma_mem_twoStepGroup f g⟩)
        (Subtype.ext (phi_mul_self f))
        (Subtype.ext (gamma_mul_self g))
        (fun h1 ↦ hφ_ne (congrArg Subtype.val h1))
        (fun h1 ↦ hγ_ne (congrArg Subtype.val h1))
        (by
          rw [← orderOf_injective (twoStepGroup f g).subtype Subtype.val_injective]
          change orderOf (phi f 2 * gamma 2 g) = 2
          rw [orderOf_phi_mul_gamma_eq, hord])
        (closure_twoStep_gens f g)
    rw [← Nat.card_congr e2.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hempty : IsEmpty (twoStepGroup f g ≃* DihedralGroup 4) := by
    refine ⟨fun e ↦ hdeg ?_⟩
    exact (nonempty_twoStepGroup_mulEquiv_dihedralFour_iff f g).mp ⟨e⟩
  exact ⟨f, g, hf_not_bij, hg_not_bij, hgf_not_bij, hf_nc, hg_nc, hφ_ne, hγ_ne,
    hord, hcardC, hcardG, hempty⟩

/-- **Joint non-vacuity witness for Section 4**: there exist non-invertible, non-constant Boolean
maps `f, g : 𝔹² → 𝔹²` with non-invertible composite `g ∘ f` satisfying
`IsNonDegenerateTwoStep f g`, hence realizing `orderOf (γ ∘ φ) = 4`, `|G_{2s}| = 8`, and
`G_{2s} ≃* D₈`. -/
theorem witness_twoStep_nonDegenerate :
    ∃ (f : BitString 2 → BitString 2) (g : BitString 2 → BitString 2),
      ¬ Function.Bijective f ∧ ¬ Function.Bijective g ∧ ¬ Function.Bijective (g ∘ f) ∧
      (∃ x₁ x₂, f x₁ ≠ f x₂) ∧ (∃ y₁ y₂, g y₁ ≠ g y₂) ∧
      IsNonDegenerateTwoStep f g := by
  let f : BitString 2 → BitString 2 := fun x i ↦ if i = 0 then x 0 else false
  let z0 : BitString 2 := fun _ ↦ false
  let z1 : BitString 2 := fun _ ↦ true
  let e1 : BitString 2 := fun i ↦ i = 1
  have hf_not_bij : ¬ Function.Bijective f := by
    intro hbij
    have h01 : f z0 = f e1 := by
      funext i; fin_cases i <;> rfl
    have h1 := congrFun (hbij.1 h01) 1
    simp [z0, e1] at h1
  have hf_nc : ∃ x₁ x₂, f x₁ ≠ f x₂ :=
    ⟨z0, z1, fun h ↦ by have := congrFun h 0; simp [f, z0, z1] at this⟩
  have hff_not_bij : ¬ Function.Bijective (f ∘ f) := by
    intro hbij
    have h01 : (f ∘ f) z0 = (f ∘ f) e1 := by
      funext i; fin_cases i <;> rfl
    have h1 := congrFun (hbij.1 h01) 1
    simp [z0, e1] at h1
  have hnd : IsNonDegenerateTwoStep f f := by
    rw [isNonDegenerateTwoStep_iff]
    refine ⟨z1, 0, fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp [f, z1] at h0
  exact ⟨f, f, hf_not_bij, hf_not_bij, hff_not_bij, hf_nc, hf_nc, hnd⟩

end Papers.arxiv_2302_05171
