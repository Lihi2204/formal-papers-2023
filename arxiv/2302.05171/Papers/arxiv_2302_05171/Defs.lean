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

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Core Definitions for Invertible Sequential Digital Computation

This module sets up the Boolean bit-string carriers, the general-inversion construction
`f̂(x, y) = (x, y ⊕ f(x))`, the Cartesian-product extensions `φ = f̂ × e^k` and `γ = e^n × ĝ` in
the symmetric group `Equiv.Perm (Cslib.BitString (n + m + k))` (`G(𝔹^{n+m+k})`), and the subgroups
`C_{γ, φ}`, `C_{φ, γ}`, and `G_{2s}` of Sections 3 and 4 of H. E. Bez (`arXiv:2302.05171`,
`main.tex`, , , , ).

## Main definitions

* `Papers.arxiv_2302_05171.split3Equiv`, `Papers.arxiv_2302_05171.concat3`: canonical
  identification between `Cslib.BitString (n + m + k)` and
  `Cslib.BitString n × Cslib.BitString m × Cslib.BitString k`.
* `Papers.arxiv_2302_05171.generalInversion`: the general-invertible representation
  `f̂(x, y) = (x, y + f x)` as a permutation of `Cslib.BitString n × Cslib.BitString m`, together
  with `Papers.arxiv_2302_05171.generalInversionBitString` on `Cslib.BitString (n + m)`.
* `Papers.arxiv_2302_05171.phiTuple`, `Papers.arxiv_2302_05171.gammaTuple`,
  `Papers.arxiv_2302_05171.phi`, `Papers.arxiv_2302_05171.gamma`: the Cartesian-product
  extensions `φ = f̂ × e^k` and `γ = e^n × ĝ` acting on `Cslib.BitString (n + m + k)`.
* `Papers.arxiv_2302_05171.cyclicGammaPhi`, `Papers.arxiv_2302_05171.cyclicPhiGamma`,
  `Papers.arxiv_2302_05171.twoStepGroup`: the subgroups `C_{γ, φ}`, `C_{φ, γ}`, and `G_{2s}` of
  `G(𝔹^{n+m+k})`.
* `Papers.arxiv_2302_05171.IsNonDegenerateTwoStep`: the sharp necessary and sufficient condition
  `∃ x y, g (y + f x) ≠ g y` characterizing when `γ * φ` has exact order `4` and `G_{2s} ≃* D₈`.
-/

public section

namespace Papers.arxiv_2302_05171

open Cslib

/-! ### Bit-string register decomposition -/

/-- Canonical equivalence splitting a bit string of length `n + m + k` into three registers of
lengths `n`, `m`, and `k`. -/
def split3Equiv (n m k : ℕ) :
    BitString (n + m + k) ≃ BitString n × BitString m × BitString k :=
  (Fin.appendEquiv (n + m) k).symm.trans
    (((Fin.appendEquiv n m).symm.prodCongr (Equiv.refl (BitString k))).trans
      (Equiv.prodAssoc (BitString n) (BitString m) (BitString k)))

/-- Concatenation of three Boolean registers `(x, y, z) ∈ 𝔹^n × 𝔹^m × 𝔹^k` into `𝔹^{n + m + k}`. -/
def concat3 {n m k : ℕ} (x : BitString n) (y : BitString m) (z : BitString k) :
    BitString (n + m + k) :=
  (split3Equiv n m k).symm (x, y, z)

@[simp]
theorem split3Equiv_concat3 {n m k : ℕ} (x : BitString n) (y : BitString m) (z : BitString k) :
    split3Equiv n m k (concat3 x y z) = (x, y, z) := by
  exact (split3Equiv n m k).apply_symm_apply (x, y, z)

@[simp]
theorem concat3_split3Equiv {n m k : ℕ} (w : BitString (n + m + k)) :
    concat3 (split3Equiv n m k w).1 (split3Equiv n m k w).2.1 (split3Equiv n m k w).2.2 = w := by
  exact (split3Equiv n m k).symm_apply_apply w

/-- `concat3` is injective in all three registers. -/
theorem concat3_injective {n m k : ℕ} {x₁ x₂ : BitString n} {y₁ y₂ : BitString m}
    {z₁ z₂ : BitString k} (h : concat3 x₁ y₁ z₁ = concat3 x₂ y₂ z₂) :
    x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  have h' := congrArg (split3Equiv n m k) h
  simpa only [split3Equiv_concat3, Prod.mk.injEq] using h'

/-- Surjectivity of `concat3`: every bit string in `𝔹^{n + m + k}` decomposes uniquely as
`concat3 x y z`. -/
theorem exists_concat3 {n m k : ℕ} (w : BitString (n + m + k)) :
    ∃ x y z, concat3 x y z = w :=
  ⟨(split3Equiv n m k w).1, (split3Equiv n m k w).2.1, (split3Equiv n m k w).2.2,
    concat3_split3Equiv w⟩

/-! ### Section 3.1: General-inversion process -/

/-- The general-invertible representation `f̂(x, y) = (x, y ⊕ f(x))` of a Boolean map
`f : 𝔹^n → 𝔹^m` on `𝔹^n × 𝔹^m` (`main.tex`, Section 3.1 ). -/
def generalInversion {n m : ℕ} (f : BitString n → BitString m) :
    Equiv.Perm (BitString n × BitString m) where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 + f p.1)
  left_inv p := Prod.ext rfl (BitString.add_cancel_right p.2 (f p.1))
  right_inv p := Prod.ext rfl (BitString.add_cancel_right p.2 (f p.1))

@[simp]
theorem generalInversion_apply {n m : ℕ} (f : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    generalInversion f (x, y) = (x, y + f x) := by
  rfl

/-- General inversion `f̂` is an involution on `𝔹^n × 𝔹^m` (`main.tex`, Section 3.1). -/
@[simp]
theorem generalInversion_mul_self {n m : ℕ} (f : BitString n → BitString m) :
    generalInversion f * generalInversion f = 1 := by
  ext ⟨x, y⟩ <;> simp [Equiv.Perm.mul_apply, BitString.add_cancel_right]

/-- The general-invertible representation `f̂` transported to `𝔹^{n + m}` via
`Fin.appendEquiv n m`. -/
def generalInversionBitString {n m : ℕ} (f : BitString n → BitString m) :
    Equiv.Perm (BitString (n + m)) :=
  Equiv.permCongr (Fin.appendEquiv n m) (generalInversion f)

@[simp]
theorem generalInversionBitString_append {n m : ℕ} (f : BitString n → BitString m)
    (x : BitString n) (y : BitString m) :
    generalInversionBitString f (Fin.append x y) = Fin.append x (y + f x) := by
  change (Fin.appendEquiv n m)
      (generalInversion f ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x, y)))) =
    (Fin.appendEquiv n m) (x, y + f x)
  rw [(Fin.appendEquiv n m).symm_apply_apply]
  rfl

/-- General inversion `f̂` transported to `𝔹^{n + m}` is an involution (`main.tex`, Section 3.1). -/
@[simp]
theorem generalInversionBitString_mul_self {n m : ℕ} (f : BitString n → BitString m) :
    generalInversionBitString f * generalInversionBitString f = 1 := by
  ext1 w
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv n m).surjective w
  change generalInversionBitString f (generalInversionBitString f (Fin.append x y)) = Fin.append x y
  rw [generalInversionBitString_append, generalInversionBitString_append,
    BitString.add_cancel_right]

/-! ### Section 3.2: Extended 2-step permutations `φ` and `γ` -/

/-- The Cartesian-product extension `φ = f̂ × e^k` acting on `𝔹^n × 𝔹^m × 𝔹^k`
(`main.tex`, Section 3.2 ). -/
def phiTuple {n m : ℕ} (f : BitString n → BitString m) (k : ℕ) :
    Equiv.Perm (BitString n × BitString m × BitString k) :=
  Equiv.permCongr (Equiv.prodAssoc (BitString n) (BitString m) (BitString k))
    ((generalInversion f).prodCongr (Equiv.refl (BitString k)))

/-- The Cartesian-product extension `γ = e^n × ĝ` acting on `𝔹^n × 𝔹^m × 𝔹^k`
(`main.tex`, Section 3.2 ). -/
def gammaTuple (n : ℕ) {m k : ℕ} (g : BitString m → BitString k) :
    Equiv.Perm (BitString n × BitString m × BitString k) :=
  (Equiv.refl (BitString n)).prodCongr (generalInversion g)

@[simp]
theorem phiTuple_apply {n m k : ℕ} (f : BitString n → BitString m)
    (x : BitString n) (y : BitString m) (z : BitString k) :
    phiTuple f k (x, y, z) = (x, y + f x, z) := by
  rfl

@[simp]
theorem gammaTuple_apply {n m k : ℕ} (g : BitString m → BitString k)
    (x : BitString n) (y : BitString m) (z : BitString k) :
    gammaTuple n g (x, y, z) = (x, y, z + g y) := by
  rfl

/-- The extended 2-step involution `φ = f̂ × e^k ∈ G(𝔹^{n + m + k})` (`main.tex`, Section 3.2). -/
def phi {n m : ℕ} (f : BitString n → BitString m) (k : ℕ) :
    Equiv.Perm (BitString (n + m + k)) :=
  Equiv.permCongr (split3Equiv n m k).symm (phiTuple f k)

/-- The extended 2-step involution `γ = e^n × ĝ ∈ G(𝔹^{n + m + k})` (`main.tex`, Section 3.2). -/
def gamma (n : ℕ) {m k : ℕ} (g : BitString m → BitString k) :
    Equiv.Perm (BitString (n + m + k)) :=
  Equiv.permCongr (split3Equiv n m k).symm (gammaTuple n g)

@[simp]
theorem phi_concat3 {n m k : ℕ} (f : BitString n → BitString m)
    (x : BitString n) (y : BitString m) (z : BitString k) :
    phi f k (concat3 x y z) = concat3 x (y + f x) z := by
  change (split3Equiv n m k).symm
      (phiTuple f k (split3Equiv n m k (concat3 x y z))) = concat3 x (y + f x) z
  rw [split3Equiv_concat3, phiTuple_apply]
  rfl

@[simp]
theorem gamma_concat3 {n m k : ℕ} (g : BitString m → BitString k)
    (x : BitString n) (y : BitString m) (z : BitString k) :
    gamma n g (concat3 x y z) = concat3 x y (z + g y) := by
  change (split3Equiv n m k).symm
      (gammaTuple n g (split3Equiv n m k (concat3 x y z))) = concat3 x y (z + g y)
  rw [split3Equiv_concat3, gammaTuple_apply]
  rfl

/-! ### Section 4 subgroups and sharp non-degeneracy predicate -/

/-- The cyclic subgroup `C_{γ, φ} = ⟨γ ∘ φ⟩ ≤ G(𝔹^{n + m + k})` (`main.tex`, Section 4.2). -/
def cyclicGammaPhi {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : Subgroup (Equiv.Perm (BitString (n + m + k))) :=
  Subgroup.zpowers (gamma n g * phi f k)

/-- `C_{γ, φ}` is the cyclic subgroup generated by `γ ∘ φ`. -/
theorem cyclicGammaPhi_eq_zpowers {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) :
    cyclicGammaPhi f g = Subgroup.zpowers (gamma n g * phi f k) := by
  rfl

/-- The cyclic subgroup `C_{φ, γ} = ⟨φ ∘ γ⟩ ≤ G(𝔹^{n + m + k})` (`main.tex`, Section 4.2). -/
def cyclicPhiGamma {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : Subgroup (Equiv.Perm (BitString (n + m + k))) :=
  Subgroup.zpowers (phi f k * gamma n g)

/-- `C_{φ, γ}` is the cyclic subgroup generated by `φ ∘ γ`. -/
theorem cyclicPhiGamma_eq_zpowers {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) :
    cyclicPhiGamma f g = Subgroup.zpowers (phi f k * gamma n g) := by
  rfl

/-- The subgroup `G_{2s} = ⟨φ, γ⟩ ≤ G(𝔹^{n + m + k})` generated by the 2-step involutions `φ`
and `γ` (`main.tex`, Lemma `\ref{FGL13}`). -/
def twoStepGroup {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : Subgroup (Equiv.Perm (BitString (n + m + k))) :=
  Subgroup.closure ({phi f k, gamma n g} : Set (Equiv.Perm (BitString (n + m + k))))

/-- `G_{2s}` is the subgroup closure of `{φ, γ}`. -/
theorem twoStepGroup_eq_closure {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) :
    twoStepGroup f g =
      Subgroup.closure ({phi f k, gamma n g} : Set (Equiv.Perm (BitString (n + m + k)))) := by
  rfl

/-- The generator `φ` lies in `G_{2s}`. -/
theorem phi_mem_twoStepGroup {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : phi f k ∈ twoStepGroup f g := by
  exact Subgroup.subset_closure (Set.mem_insert _ _)

/-- The generator `γ` lies in `G_{2s}`. -/
theorem gamma_mem_twoStepGroup {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : gamma n g ∈ twoStepGroup f g := by
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The sharp non-degeneracy condition for a 2-step digital pair `(f, g)`: there exist
`x ∈ 𝔹^n` and `y ∈ 𝔹^m` such that `g(y ⊕ f(x)) ≠ g(y)`. This holds if and only if
`orderOf (γ ∘ φ) = 4`, if and only if `|G_{2s}| = 8`, and if and only if `G_{2s} ≃* D₈`. -/
def IsNonDegenerateTwoStep {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) : Prop :=
  ∃ (x : BitString n) (y : BitString m), g (y + f x) ≠ g y

/-- Characterization of `IsNonDegenerateTwoStep`. -/
theorem isNonDegenerateTwoStep_iff {n m k : ℕ} (f : BitString n → BitString m)
    (g : BitString m → BitString k) :
    IsNonDegenerateTwoStep f g ↔ ∃ (x : BitString n) (y : BitString m), g (y + f x) ≠ g y := by
  rfl

end Papers.arxiv_2302_05171
