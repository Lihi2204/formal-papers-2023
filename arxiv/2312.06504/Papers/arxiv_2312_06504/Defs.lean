module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.GaloisDual.Frobenius
public import TauCeti.InformationTheory.Coding.Hexacode.Basic

/-!
# Shared Definitions for Quaternary Duadic Constacyclic and Quantum Stabilizer Codes

Core definitions and basic API lemmas shared across the formalization of Dastbasteh,
Etxezarreta Martinez, Nemec, deMarti iOlius, and Crespo Bofill (`arXiv:2312.06504v1`):

* Quaternary field `GF4 := GaloisField 2 2`, primitive element `omega` (`ω² = ω + 1`),
  Hermitian inner product `hermitianInner`, and Hermitian dual `hermitianDual`.
* Binary quantum stabilizer codes `BinaryStabilizerCode n` represented as isotropic subspaces of
  the `2n`-dimensional binary symplectic phase space `(Fin n → ZMod 2) × (Fin n → ZMod 2)`,
  together with logical dimension `logicalDim`, minimum distance `minDist`, and degeneracy
  `IsDegenerate`.
* Root-index sets `omegaSet`, `4`-cyclotomic cosets `cyclotomicCoset4`, multipliers `multiplier`,
  constacyclic defining sets `definingSet`, splittings `IsSplitting`, even-like words
  `IsEvenLikeWrt`, and minimum odd-like weight `oddLikeMinWeight`.

## Main declarations

* `Papers.arxiv_2312_06504.GF4`, `omega`, `omegaUnit`, `hermitianInner`, `hermitianDual`,
  `IsHermitianDualContaining`, `IsHermitianSelfDual`.
* `Papers.arxiv_2312_06504.BinaryStabilizerCode`, `BinaryStabilizerCode.logicalDim`,
  `BinaryStabilizerCode.minDist`, `BinaryStabilizerCode.IsDegenerate`,
  `BinaryStabilizerCode.HasParameters`.
* `Papers.arxiv_2312_06504.omegaSet`, `cyclotomicCoset4`, `multiplier`, `IsCyclotomicUnion`,
  `IsConstacyclicRoot`, `definingSet`, `IsSplitting`, `IsTrivialSplitting`, `IsEvenLikeWrt`,
  `oddLikeMinWeight`.

## Source correspondence

* Section 2: Hermitian dual (`\eqref{Hermitian dual}`), `a`-constacyclic codes,
  `Ω_a`, `4`-cyclotomic cosets `Z(s)`, defining sets, splittings,
  even-like/odd-like words, and binary quantum stabilizer codes.
* Section 4: minimum odd-like weight `d_o(C)` and trivial splittings.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Quaternary finite field `𝔽₄` and Hermitian duality -/

/-- The finite field of four elements `𝔽₄ = GaloisField 2 2`. -/
abbrev GF4 : Type := GaloisField 2 2

/-- The chosen root `ω ∈ 𝔽₄` satisfying `ω² + ω + 1 = 0`. -/
noncomputable def omega : GF4 := TauCeti.Hexacode.omega

/-- Definitional unfolding of `omega`. -/
theorem omega_def : omega = TauCeti.Hexacode.omega := rfl

/-- `ω² + ω + 1 = 0` in `𝔽₄`. -/
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 :=
  TauCeti.Hexacode.omega_sq_add_omega_add_one

/-- `ω² = ω + 1` in `𝔽₄`. -/
@[simp]
theorem omega_sq : omega ^ 2 = omega + 1 := by
  have h := omega_sq_add_omega_add_one
  have h2 : (omega ^ 2 + omega + 1) + (omega + 1) = 0 + (omega + 1) :=
    congrArg (· + (omega + 1)) h
  have hchar : ∀ z : GF4, z + z = 0 := CharTwo.add_self_eq_zero
  calc
    omega ^ 2 = omega ^ 2 + ((omega + 1) + (omega + 1)) := by rw [hchar, add_zero]
    _ = (omega ^ 2 + omega + 1) + (omega + 1) := by ring
    _ = 0 + (omega + 1) := h2
    _ = omega + 1 := zero_add _

/-- `ω ≠ 0` in `𝔽₄`. -/
theorem omega_ne_zero : omega ≠ 0 := by
  intro h0
  have h := omega_sq_add_omega_add_one
  rw [h0] at h
  norm_num at h

/-- `ω ≠ 1` in `𝔽₄`. -/
theorem omega_ne_one : omega ≠ 1 := by
  intro h1
  have h := omega_sq_add_omega_add_one
  rw [h1] at h
  have h3 : (1 : GF4) ^ 2 + 1 + 1 = 1 := by
    rw [one_pow, add_assoc, CharTwo.add_self_eq_zero (1 : GF4), add_zero]
  rw [h3] at h
  exact one_ne_zero h

/-- `ω³ = 1` in `𝔽₄`. -/
@[simp]
theorem omega_pow_three : omega ^ 3 = 1 := by
  calc
    omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * (omega + 1) := by rw [omega_sq]
    _ = omega ^ 2 + omega := by ring
    _ = (omega + 1) + omega := by rw [omega_sq]
    _ = (omega + omega) + 1 := by ring
    _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Every element of `𝔽₄` belongs to `{0, 1, ω, ω²}`. -/
theorem gf4_eq_cases (x : GF4) : x = 0 ∨ x = 1 ∨ x = omega ∨ x = omega ^ 2 := by
  have hcard : Nat.card GF4 = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨i, hi⟩ := (TauCeti.finFourEquiv hcard omega_sq_add_omega_add_one).surjective x
  rw [← hi, TauCeti.finFourEquiv_apply]
  fin_cases i <;> simp

/-- The multiplicative order of `ω` in `𝔽₄` is `3`. -/
@[simp]
theorem orderOf_omega : orderOf omega = 3 := by
  rw [orderOf_eq_prime omega_pow_three omega_ne_one]

/-- `ω` bundled as a unit in `GF4ˣ`. -/
noncomputable def omegaUnit : GF4ˣ := Units.mk0 omega omega_ne_zero

/-- Coercion of `omegaUnit` to `GF4`. -/
@[simp]
theorem coe_omegaUnit : (omegaUnit : GF4) = omega := rfl

/-- The multiplicative order of `omegaUnit` in `GF4ˣ` is `3`. -/
@[simp]
theorem orderOf_omegaUnit : orderOf omegaUnit = 3 := by
  rw [← orderOf_units, coe_omegaUnit, orderOf_omega]

/-- The Hermitian inner product `⟨x, y⟩_h = ∑ i, x i * (y i)^2` on `𝔽₄ⁿ`. -/
noncomputable def hermitianInner {n : ℕ} (x y : Fin n → GF4) : GF4 :=
  ∑ i : Fin n, x i * (y i) ^ 2

/-- Definitional unfolding of `hermitianInner`. -/
theorem hermitianInner_def {n : ℕ} (x y : Fin n → GF4) :
    hermitianInner x y = ∑ i : Fin n, x i * (y i) ^ 2 := rfl

/-- The Hermitian dual `C^{⊥_h}` of a quaternary linear code `C : LinearCode GF4 (Fin n)`. -/
noncomputable def hermitianDual {n : ℕ} (C : LinearCode GF4 (Fin n)) : LinearCode GF4 (Fin n) :=
  RingEquiv.galoisDual (frobeniusEquiv GF4 2) C

/-- Definitional unfolding of `hermitianDual`. -/
theorem hermitianDual_def {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    hermitianDual C = RingEquiv.galoisDual (frobeniusEquiv GF4 2) C := rfl

/-- Membership in `hermitianDual C` is characterized by vanishing of `hermitianInner`. -/
@[simp]
theorem mem_hermitianDual_iff {n : ℕ} {C : LinearCode GF4 (Fin n)} {y : Fin n → GF4} :
    y ∈ hermitianDual C ↔ ∀ x ∈ C, hermitianInner x y = 0 := by
  rw [hermitianDual_def, RingEquiv.mem_galoisDual]
  simp [hermitianInner_def, frobenius_def]

/-- Double Hermitian dual recovers the original code. -/
@[simp]
theorem hermitianDual_hermitianDual {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    hermitianDual (hermitianDual C) = C := by
  have hcard : Nat.card GF4 = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  exact RingEquiv.galoisDual_galoisDual (frobeniusEquiv GF4 2)
    (TauCeti.FiniteField.frobeniusEquiv_involutive hcard) C

/-- A quaternary linear code `C` is Hermitian dual-containing if `C^{⊥_h} ≤ C`. -/
def IsHermitianDualContaining {n : ℕ} (C : LinearCode GF4 (Fin n)) : Prop :=
  hermitianDual C ≤ C

/-- Definitional unfolding of `IsHermitianDualContaining`. -/
theorem isHermitianDualContaining_def {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    IsHermitianDualContaining C ↔ hermitianDual C ≤ C := Iff.rfl

/-- A quaternary linear code `C` is Hermitian self-dual if `C^{⊥_h} = C`. -/
def IsHermitianSelfDual {n : ℕ} (C : LinearCode GF4 (Fin n)) : Prop :=
  hermitianDual C = C

/-- Definitional unfolding of `IsHermitianSelfDual`. -/
theorem isHermitianSelfDual_def {n : ℕ} (C : LinearCode GF4 (Fin n)) :
    IsHermitianSelfDual C ↔ hermitianDual C = C := Iff.rfl

/-! ### Binary quantum stabilizer codes -/

/-- A binary quantum stabilizer code of length `n`, modeled via its isotropic stabilizer
subspace `stabilizer ≤ (Fin n → ZMod 2) × (Fin n → ZMod 2)` with respect to the standard
binary symplectic form `TauCeti.symplecticForm`. -/
structure BinaryStabilizerCode (n : ℕ) where
  /-- The stabilizer subgroup as an `𝔽₂`-linear subspace of `2n`-bit symplectic phase space. -/
  stabilizer : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2))
  /-- Commutativity of stabilizer generators: `S ≤ S^{⊥_s}`. -/
  isotropic : stabilizer ≤ TauCeti.symplecticDual stabilizer

/-- Number of logical qubits `k = n - dim_{𝔽₂}(S)` encoded by a binary stabilizer code. -/
noncomputable def BinaryStabilizerCode.logicalDim {n : ℕ} (Q : BinaryStabilizerCode n) : ℕ :=
  n - Module.finrank (ZMod 2) Q.stabilizer

/-- Definitional unfolding of `BinaryStabilizerCode.logicalDim`. -/
theorem BinaryStabilizerCode.logicalDim_def {n : ℕ} (Q : BinaryStabilizerCode n) :
    Q.logicalDim = n - Module.finrank (ZMod 2) Q.stabilizer := rfl

/-- Minimum distance `d` of a binary stabilizer code: the minimum symplectic weight of an element
in `S^{⊥_s} \ S` when `S < S^{⊥_s}`, or the minimum nonzero symplectic weight in `S^{⊥_s}`
when `S = S^{⊥_s}` (`k = 0`). -/
noncomputable def BinaryStabilizerCode.minDist {n : ℕ} (Q : BinaryStabilizerCode n) : ℕ :=
  if Q.stabilizer = TauCeti.symplecticDual Q.stabilizer then
    sInf {d : ℕ | ∃ u ∈ TauCeti.symplecticDual Q.stabilizer, u ≠ 0 ∧ TauCeti.symplecticWeight u = d}
  else
    sInf {d : ℕ | ∃ u ∈ TauCeti.symplecticDual Q.stabilizer,
      u ∉ Q.stabilizer ∧ TauCeti.symplecticWeight u = d}

/-- Definitional unfolding of `BinaryStabilizerCode.minDist`. -/
theorem BinaryStabilizerCode.minDist_def {n : ℕ} (Q : BinaryStabilizerCode n) :
    Q.minDist =
      if Q.stabilizer = TauCeti.symplecticDual Q.stabilizer then
        sInf {d : ℕ | ∃ u ∈ TauCeti.symplecticDual Q.stabilizer,
          u ≠ 0 ∧ TauCeti.symplecticWeight u = d}
      else
        sInf {d : ℕ | ∃ u ∈ TauCeti.symplecticDual Q.stabilizer,
          u ∉ Q.stabilizer ∧ TauCeti.symplecticWeight u = d} := rfl

/-- A binary stabilizer code is *degenerate* if its stabilizer contains a nonzero Pauli operator
of symplectic weight strictly less than `Q.minDist`. -/
def BinaryStabilizerCode.IsDegenerate {n : ℕ} (Q : BinaryStabilizerCode n) : Prop :=
  ∃ u ∈ Q.stabilizer, u ≠ 0 ∧ TauCeti.symplecticWeight u < Q.minDist

/-- Definitional unfolding of `BinaryStabilizerCode.IsDegenerate`. -/
theorem BinaryStabilizerCode.isDegenerate_def {n : ℕ} (Q : BinaryStabilizerCode n) :
    Q.IsDegenerate ↔ ∃ u ∈ Q.stabilizer, u ≠ 0 ∧ TauCeti.symplecticWeight u < Q.minDist := Iff.rfl

/-- Predicate stating that `Q` has quantum code parameters `[[len, dim, dist]]₂`. -/
def BinaryStabilizerCode.HasParameters {n : ℕ} (Q : BinaryStabilizerCode n)
    (len dim dist : ℕ) : Prop :=
  n = len ∧ Q.logicalDim = dim ∧ Q.minDist = dist

/-- Definitional unfolding of `BinaryStabilizerCode.HasParameters`. -/
theorem BinaryStabilizerCode.hasParameters_def {n : ℕ} (Q : BinaryStabilizerCode n)
    (len dim dist : ℕ) :
    Q.HasParameters len dim dist ↔ n = len ∧ Q.logicalDim = dim ∧ Q.minDist = dist := Iff.rfl

/-! ### Root-index sets, cyclotomic cosets, defining sets, and splittings -/

/-- The root-index set `Ω_a = {k * t + 1 mod (t * n) : 0 ≤ k < n}` in `ZMod (t * n)`. -/
def omegaSet (n t : ℕ) : Finset (ZMod (t * n)) :=
  (Finset.range n).image (fun k ↦ ((k * t + 1 : ℕ) : ZMod (t * n)))

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def (n t : ℕ) :
    omegaSet n t = (Finset.range n).image (fun k ↦ ((k * t + 1 : ℕ) : ZMod (t * n))) := rfl

/-- The `4`-cyclotomic coset `Z(s)` of `s` modulo `m`. -/
def cyclotomicCoset4 (m : ℕ) (s : ZMod m) : Finset (ZMod m) :=
  ZMod.cyclotomicCoset m 4 s

/-- Definitional unfolding of `cyclotomicCoset4`. -/
theorem cyclotomicCoset4_def (m : ℕ) (s : ZMod m) :
    cyclotomicCoset4 m s = ZMod.cyclotomicCoset m 4 s := rfl

/-- The multiplier map `μ_b(x) = b * x` on `ZMod m`. -/
def multiplier (m : ℕ) (b : ℤ) (x : ZMod m) : ZMod m :=
  (b : ZMod m) * x

/-- Definitional unfolding of `multiplier`. -/
theorem multiplier_def (m : ℕ) (b : ℤ) (x : ZMod m) :
    multiplier m b x = (b : ZMod m) * x := rfl

/-- Evaluation of `multiplier`. -/
@[simp]
theorem multiplier_apply (m : ℕ) (b : ℤ) (x : ZMod m) :
    multiplier m b x = (b : ZMod m) * x := rfl

/-- A subset `S ⊆ ZMod m` is a union of `4`-cyclotomic cosets if `Z(s) ⊆ S` for all `s ∈ S`. -/
def IsCyclotomicUnion (m : ℕ) (S : Finset (ZMod m)) : Prop :=
  ∀ s ∈ S, cyclotomicCoset4 m s ⊆ S

/-- Definitional unfolding of `IsCyclotomicUnion`. -/
theorem isCyclotomicUnion_def (m : ℕ) (S : Finset (ZMod m)) :
    IsCyclotomicUnion m S ↔ ∀ s ∈ S, cyclotomicCoset4 m s ⊆ S := Iff.rfl

/-- An element `α` in a field extension `K / GF4` is a constacyclic root for `(n, a)` if `α` is
a primitive `(orderOf a * n)`-th root of unity with `α ^ n = a`. -/
def IsConstacyclicRoot {K : Type*} [Field K] [Algebra GF4 K]
    (n : ℕ) (a : GF4ˣ) (α : K) : Prop :=
  IsPrimitiveRoot α (orderOf a * n) ∧ α ^ n = algebraMap GF4 K (a : GF4)

/-- Definitional unfolding of `IsConstacyclicRoot`. -/
theorem isConstacyclicRoot_def {K : Type*} [Field K] [Algebra GF4 K]
    (n : ℕ) (a : GF4ˣ) (α : K) :
    IsConstacyclicRoot n a α ↔
      IsPrimitiveRoot α (orderOf a * n) ∧ α ^ n = algebraMap GF4 K (a : GF4) := Iff.rfl

/-- The defining set `A ⊆ Ω_a` of a polynomial `g ∈ GF4[X]` with respect to `α`: the set of
`s ∈ Ω_a` such that `g(α ^ s.val) = 0`. -/
noncomputable def definingSet {K : Type*} [Field K] [Algebra GF4 K]
    (n : ℕ) (a : GF4ˣ) (α : K) (g : GF4[X]) : Finset (ZMod (orderOf a * n)) := by
  classical
  exact (omegaSet n (orderOf a)).filter (fun s ↦ Polynomial.aeval (α ^ s.val) g = 0)

/-- Membership in `definingSet`. -/
@[simp]
theorem mem_definingSet_iff {K : Type*} [Field K] [Algebra GF4 K]
    {n : ℕ} {a : GF4ˣ} {α : K} {g : GF4[X]} {s : ZMod (orderOf a * n)} :
    s ∈ definingSet n a α g ↔ s ∈ omegaSet n (orderOf a) ∧ Polynomial.aeval (α ^ s.val) g = 0 := by
  classical
  simp [definingSet]

/-- A non-trivial splitting `(X, S₁, S₂)` of `Ω_a` given by the multiplier `μ_b`. -/
structure IsSplitting (n : ℕ) (a : GF4ˣ) (X S₁ S₂ : Finset (ZMod (orderOf a * n)))
    (b : ℤ) : Prop where
  /-- `b` is coprime to `t * n`. -/
  coprime_mul : Int.gcd b (orderOf a * n) = 1
  /-- `X` is a union of `4`-cyclotomic cosets. -/
  isUnion_X : IsCyclotomicUnion (orderOf a * n) X
  /-- `S₁` is a union of `4`-cyclotomic cosets. -/
  isUnion_S₁ : IsCyclotomicUnion (orderOf a * n) S₁
  /-- `S₂` is a union of `4`-cyclotomic cosets. -/
  isUnion_S₂ : IsCyclotomicUnion (orderOf a * n) S₂
  /-- `X ∪ S₁ ∪ S₂ = Ω_a`. -/
  union_eq : X ∪ S₁ ∪ S₂ = omegaSet n (orderOf a)
  /-- `X` is non-empty. -/
  nonempty_X : X.Nonempty
  /-- `S₁` is non-empty. -/
  nonempty_S₁ : S₁.Nonempty
  /-- `S₂` is non-empty. -/
  nonempty_S₂ : S₂.Nonempty
  /-- `X` and `S₁` are disjoint. -/
  disjoint_XS₁ : Disjoint X S₁
  /-- `X` and `S₂` are disjoint. -/
  disjoint_XS₂ : Disjoint X S₂
  /-- `S₁` and `S₂` are disjoint. -/
  disjoint_S₁S₂ : Disjoint S₁ S₂
  /-- `μ_b(S₁) = S₂`. -/
  map_S₁ : S₁.image (multiplier (orderOf a * n) b) = S₂
  /-- `μ_b(S₂) = S₁`. -/
  map_S₂ : S₂.image (multiplier (orderOf a * n) b) = S₁
  /-- `μ_b` fixes every `4`-cyclotomic coset contained in `X`. -/
  fix_coset : ∀ s ∈ X,
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) b) =
      cyclotomicCoset4 (orderOf a * n) s

/-- The trivial splitting `(Ω_a, ∅, ∅)` used for lengths `n = 3^i`. -/
def IsTrivialSplitting (n : ℕ) (a : GF4ˣ)
    (X S₁ S₂ : Finset (ZMod (orderOf a * n))) : Prop :=
  X = omegaSet n (orderOf a) ∧ S₁ = ∅ ∧ S₂ = ∅

/-- Definitional unfolding of `IsTrivialSplitting`. -/
theorem isTrivialSplitting_def (n : ℕ) (a : GF4ˣ)
    (X S₁ S₂ : Finset (ZMod (orderOf a * n))) :
    IsTrivialSplitting n a X S₁ S₂ ↔ X = omegaSet n (orderOf a) ∧ S₁ = ∅ ∧ S₂ = ∅ := Iff.rfl

/-- A codeword `c ∈ 𝔽₄ⁿ` is *even-like* with respect to `X ⊆ Ω_a` if `c(α^s) = 0` for all
`s ∈ X`. -/
def IsEvenLikeWrt {K : Type*} [Field K] [Algebra GF4 K] {n : ℕ}
    (a : GF4ˣ) (α : K) (X : Finset (ZMod (orderOf a * n))) (c : Fin n → GF4) : Prop :=
  ∀ s ∈ X, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0

/-- Definitional unfolding of `IsEvenLikeWrt`. -/
theorem isEvenLikeWrt_def {K : Type*} [Field K] [Algebra GF4 K] {n : ℕ}
    (a : GF4ˣ) (α : K) (X : Finset (ZMod (orderOf a * n))) (c : Fin n → GF4) :
    IsEvenLikeWrt a α X c ↔
      ∀ s ∈ X, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0 := Iff.rfl

/-- The minimum odd-like weight `d_o(C) = min {wt(c) : c ∈ C \ D}`. -/
noncomputable def oddLikeMinWeight {n : ℕ} (C D : LinearCode GF4 (Fin n)) : ℕ :=
  let _ := Classical.decEq GF4
  sInf {d : ℕ | ∃ c ∈ C, c ∉ D ∧ hammingNorm c = d}

/-- Definitional unfolding of `oddLikeMinWeight`. -/
theorem oddLikeMinWeight_def {n : ℕ} (C D : LinearCode GF4 (Fin n)) :
    oddLikeMinWeight C D =
      let _ := Classical.decEq GF4
      sInf {d : ℕ | ∃ c ∈ C, c ∉ D ∧ hammingNorm c = d} := rfl

end Papers.arxiv_2312_06504
