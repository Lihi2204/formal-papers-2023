module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.GroupAlgebra
public import Papers.arxiv_2307_11439.PermCondExp
public import TauCeti.Algebra.Star.StarPolynomial

/-!
# $\mathfrak{S}_k^*$-Probability Spaces and Convergence in $\mathfrak{S}_k^*$-Distribution

Algebraic $*$-probability spaces, positivity over $\mathbb{C}[\mathfrak{S}_k]$, complete positivity
of maps into $\mathbb{C}[\mathfrak{S}_k]$, $\mathfrak{S}_k^*$-probability spaces
$(\mathcal{A}, \mathbb{C}[\mathfrak{S}_k], \mathcal{E})$, canonical scalar states, and convergence
in $*$-distribution and $\mathfrak{S}_k^*$-distribution.

## Main declarations

- `IsStarProbFunctional`: algebraic $*$-probability functional (`\label{Def:StarDistr}` item 1).
- `ConvergesInStarDist`: convergence in $*$-distribution (`\label{Def:StarDistr}` item 2).
- `IsGroupAlgPos`, `IsCompletelyPositiveToGroupAlg`, `SkProbSpace`, `ConvergesInSkDist`:
  $\mathfrak{S}_k^*$-probability space and convergence.
- `SkProbSpace.canonicalState`, `SkProbSpace.isStarProbFunctional_canonicalState`,
  `SkProbSpace.condExp_eq_sum_canonicalState`, `SkProbSpace.canonicalState_incl_condExp`,
  `map_star_of_map_selfAdjoint`, `ConvergesInSkDist.convergesInStarDist`.
- `SkProbSpace.self`: self-amalgamated space
  $(\mathbb{C}[\mathfrak{S}_k], \mathbb{C}[\mathfrak{S}_k], \mathrm{id})$.

## Source correspondence

Formalizes Definitions `\label{Def:StarDistr}` (`\eqref{CVdistr}`) and `\label{DefOpValDistr}`
(`\eqref{CVOPdistr}`), and Remark `\label{RemarkOnOpValSpaces}` of `arXiv:2307.11439v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section OpValSpaces

open scoped SkGroupAlgStar

/-- Algebraic $*$-probability functional (`\label{Def:StarDistr}` item 1). -/
def IsStarProbFunctional {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (φ : A →ₗ[ℂ] ℂ) :
    Prop :=
  φ 1 = 1 ∧ ∀ a : A, 0 ≤ (φ (a * star a)).re ∧ (φ (a * star a)).im = 0

theorem isStarProbFunctional_iff {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (φ : A →ₗ[ℂ] ℂ) :
    IsStarProbFunctional φ ↔
      φ 1 = 1 ∧ ∀ a : A, 0 ≤ (φ (a * star a)).re ∧ (φ (a * star a)).im = 0 := by
  rw [IsStarProbFunctional]

/-- Convergence of random matrices `M N` in $*$-distribution toward a family `m` in `(A, φ)`
(`\label{Def:StarDistr}` item 2, `\eqref{CVdistr}`). -/
def ConvergesInStarDist {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {k : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (φ : A →ₗ[ℂ] ℂ) (m : J → A) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (j : Fin L → J) (ε : Fin L → Bool),
    Tendsto (fun N ↦ phiN (μ N) N k fun ω ↦
      (List.ofFn fun ℓ ↦ if ε ℓ then (M N ω (j ℓ))ᴴ else M N ω (j ℓ)).prod)
      atTop (𝓝 (φ (List.ofFn fun ℓ ↦ StarPolynomial.withStar m (j ℓ, ε ℓ)).prod))

theorem convergesInStarDist_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {k : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (φ : A →ₗ[ℂ] ℂ) (m : J → A) :
    ConvergesInStarDist μ M φ m ↔
      ∀ (L : ℕ), 1 ≤ L → ∀ (j : Fin L → J) (ε : Fin L → Bool),
        Tendsto (fun N ↦ phiN (μ N) N k fun ω ↦
          (List.ofFn fun ℓ ↦ if ε ℓ then (M N ω (j ℓ))ᴴ else M N ω (j ℓ)).prod)
          atTop (𝓝 (φ (List.ofFn fun ℓ ↦ StarPolynomial.withStar m (j ℓ, ε ℓ)).prod)) := by
  rw [ConvergesInStarDist]

/-- Positivity of $b \in \mathbb{C}[\mathfrak{S}_k]$. -/
def IsGroupAlgPos {k : ℕ} (b : SkAlg k) : Prop :=
  star b = b ∧ ∀ c : SkAlg k,
    0 ≤ (unitCoeff (c * b * star c)).re ∧ (unitCoeff (c * b * star c)).im = 0

theorem isGroupAlgPos_iff {k : ℕ} (b : SkAlg k) :
    IsGroupAlgPos b ↔ star b = b ∧ ∀ c : SkAlg k,
      0 ≤ (unitCoeff (c * b * star c)).re ∧ (unitCoeff (c * b * star c)).im = 0 := by
  rw [IsGroupAlgPos]

/-- Complete positivity of $\mathcal{E} : \mathcal{A} \to \mathbb{C}[\mathfrak{S}_k]$. -/
def IsCompletelyPositiveToGroupAlg {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (E : A →ₗ[ℂ] SkAlg k) : Prop :=
  (∀ a : A, E (star a) = star (E a)) ∧
    ∀ (p : ℕ) (a : Fin p → A) (c : Fin p → SkAlg k),
      0 ≤ (unitCoeff (∑ i, ∑ j, c i * E (a i * star (a j)) * star (c j))).re ∧
        (unitCoeff (∑ i, ∑ j, c i * E (a i * star (a j)) * star (c j))).im = 0

theorem isCompletelyPositiveToGroupAlg_iff {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (E : A →ₗ[ℂ] SkAlg k) :
    IsCompletelyPositiveToGroupAlg E ↔ (∀ a : A, E (star a) = star (E a)) ∧
      ∀ (p : ℕ) (a : Fin p → A) (c : Fin p → SkAlg k),
        0 ≤ (unitCoeff (∑ i, ∑ j, c i * E (a i * star (a j)) * star (c j))).re ∧
          (unitCoeff (∑ i, ∑ j, c i * E (a i * star (a j)) * star (c j))).im = 0 := by
  rw [IsCompletelyPositiveToGroupAlg]

/-- Complete positivity implies positivity of $\mathcal{E}(a a^*)$ in $\mathbb{C}[\mathfrak{S}_k]$.
-/
theorem IsCompletelyPositiveToGroupAlg.isGroupAlgPos_mul_star {k : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] {E : A →ₗ[ℂ] SkAlg k}
    (hE : IsCompletelyPositiveToGroupAlg E) (a : A) : IsGroupAlgPos (E (a * star a)) :=
  ⟨by rw [← hE.1, star_mul, star_star], fun c ↦ by simpa using hE.2 1 (fun _ ↦ a) (fun _ ↦ c)⟩

/-- Any $\mathbb{C}$-linear map preserving self-adjoint elements commutes with `star`, via
$a = \mathrm{Re}(a) + i\,\mathrm{Im}(a)$ (`\label{RemarkOnOpValSpaces}` item 2). -/
theorem map_star_of_map_selfAdjoint {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (E : A →ₗ[ℂ] B) (hsa : ∀ x : A, star x = x → star (E x) = E x) (a : A) :
    E (star a) = star (E a) := by
  set reA : A := ((2 : ℂ)⁻¹) • (a + star a); set imA : A := ((2 * Complex.I : ℂ)⁻¹) • (a - star a)
  have hre : star reA = reA := by simp [reA, star_smul, star_add, add_comm]
  have him : star imA = imA := by
    simp only [imA, star_smul, star_sub, star_star, star_inv₀, star_mul', Complex.star_def,
      Complex.conj_I, Complex.conj_ofNat, mul_neg, inv_neg, neg_smul, ← smul_neg, neg_sub]
  have ha : a = reA + Complex.I • imA := by
    have h1 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero; field_simp [hI]
    simp only [reA, imA, smul_smul, h1, smul_add, smul_sub, add_add_sub_cancel, ← add_smul]
    rw [show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  have has : star a = reA - Complex.I • imA := by
    rw [congrArg star ha, star_add, hre, star_smul, him, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  rw [has, map_sub, E.map_smul Complex.I imA]
  conv_rhs => rw [ha, map_add, E.map_smul Complex.I imA, star_add, hsa reA hre, star_smul,
    hsa imA him, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]

/-- An $\mathfrak{S}_k^*$-probability space $(\mathcal{A}, \mathbb{C}[\mathfrak{S}_k], \mathcal{E})$
(`\label{DefOpValDistr}` item 1). -/
structure SkProbSpace (k : ℕ) (A : Type*) [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] where
  /-- Embedding of $\mathbb{C}[\mathfrak{S}_k]$ into $\mathcal{A}$. -/
  incl : SkAlg k →⋆ₐ[ℂ] A
  /-- Conditional expectation $\mathcal{E} : \mathcal{A} \to \mathbb{C}[\mathfrak{S}_k]$. -/
  condExp : A →ₗ[ℂ] SkAlg k
  /-- Unitality $\mathcal{E}(1) = 1$. -/
  map_one : condExp 1 = 1
  /-- Bimodule property $\mathcal{E}(b a b') = b \mathcal{E}(a) b'$. -/
  bimodule (b b' : SkAlg k) (a : A) : condExp (incl b * a * incl b') = b * condExp a * b'
  /-- Complete positivity of $\mathcal{E}$. -/
  completelyPositive : IsCompletelyPositiveToGroupAlg condExp

/-- Convergence of random matrices `M N` in $\mathfrak{S}_k^*$-distribution toward a family `m`
in `S : SkProbSpace k A` (`\label{DefOpValDistr}` item 2, `\eqref{CVOPdistr}`). -/
def ConvergesInSkDist {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {k : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (S : SkProbSpace k A) (m : J → A) : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (j : Fin L → J) (ε : Fin L → Bool)
    (η : Fin L → Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin k)),
    Tendsto (fun N ↦ (condExpCoeff (μ N) N k fun ω ↦
        (List.ofFn fun ℓ ↦
          (if ε ℓ then (M N ω (j ℓ))ᴴ else M N ω (j ℓ)) * permMatrix N k (η ℓ)).prod).coeff τ)
      atTop (𝓝 ((S.condExp (List.ofFn fun ℓ ↦
        StarPolynomial.withStar m (j ℓ, ε ℓ) * S.incl (groupAlgBasis k (η ℓ))).prod).coeff τ))

theorem convergesInSkDist_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {k : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (S : SkProbSpace k A) (m : J → A) :
    ConvergesInSkDist μ M S m ↔
      ∀ (L : ℕ), 1 ≤ L → ∀ (j : Fin L → J) (ε : Fin L → Bool)
        (η : Fin L → Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin k)),
        Tendsto (fun N ↦ (condExpCoeff (μ N) N k fun ω ↦
            (List.ofFn fun ℓ ↦
              (if ε ℓ then (M N ω (j ℓ))ᴴ else M N ω (j ℓ)) *
                permMatrix N k (η ℓ)).prod).coeff τ)
          atTop (𝓝 ((S.condExp (List.ofFn fun ℓ ↦
            StarPolynomial.withStar m (j ℓ, ε ℓ) *
              S.incl (groupAlgBasis k (η ℓ))).prod).coeff τ)) := by
  rw [ConvergesInSkDist]

namespace SkProbSpace

variable {k : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Canonical scalar state $\phi(a) = \mathrm{unitCoeff}(\mathcal{E}(a))$. -/
noncomputable def canonicalState (S : SkProbSpace k A) : A →ₗ[ℂ] ℂ := unitCoeff.comp S.condExp

theorem canonicalState_def (S : SkProbSpace k A) (a : A) :
    S.canonicalState a = unitCoeff (S.condExp a) := by rw [canonicalState]; rfl

@[simp] theorem condExp_incl (S : SkProbSpace k A) (b : SkAlg k) :
    S.condExp (S.incl b) = b := by simpa [S.map_one] using S.bimodule b 1 1

@[simp] theorem condExp_mul_left (S : SkProbSpace k A) (b : SkAlg k) (a : A) :
    S.condExp (S.incl b * a) = b * S.condExp a := by simpa using S.bimodule b 1 a

@[simp] theorem condExp_mul_right (S : SkProbSpace k A) (a : A) (b : SkAlg k) :
    S.condExp (a * S.incl b) = S.condExp a * b := by simpa using S.bimodule 1 b a

@[simp] theorem condExp_star (S : SkProbSpace k A) (a : A) :
    S.condExp (star a) = star (S.condExp a) := S.completelyPositive.1 a

@[simp] theorem canonicalState_one (S : SkProbSpace k A) : S.canonicalState 1 = 1 := by
  rw [canonicalState_def, S.map_one, unitCoeff_one]

@[simp] theorem canonicalState_star (S : SkProbSpace k A) (a : A) :
    S.canonicalState (star a) = star (S.canonicalState a) := by
  rw [canonicalState_def, S.condExp_star, unitCoeff_star, canonicalState_def]

/-- `S.canonicalState` is a $*$-probability functional (`\label{RemarkOnOpValSpaces}` item 1). -/
theorem isStarProbFunctional_canonicalState (S : SkProbSpace k A) :
    IsStarProbFunctional S.canonicalState :=
  ⟨S.canonicalState_one, fun a ↦ by
    simpa [canonicalState_def] using S.completelyPositive.2 1 (fun _ ↦ a) (fun _ ↦ 1)⟩

/-- Reconstruction $\mathcal{E}(a) = \sum_\eta \phi(a u_\eta^*)\, u_\eta$
(`\label{RemarkOnOpValSpaces}` item 1). -/
theorem condExp_eq_sum_canonicalState (S : SkProbSpace k A) (a : A) :
    S.condExp a = ∑ η : Equiv.Perm (Fin k),
      S.canonicalState (a * S.incl (star (groupAlgBasis k η))) • groupAlgBasis k η := by
  conv_lhs => rw [groupAlg_eq_sum_basis (S.condExp a)]
  exact Finset.sum_congr rfl fun η _ ↦ by
    rw [canonicalState_def, S.condExp_mul_right, unitCoeff_mul_star_groupAlgBasis]

/-- Compatibility $\phi(\mathcal{E}(a)) = \phi(a)$ (`\label{RemarkOnOpValSpaces}` item 1). -/
@[simp] theorem canonicalState_incl_condExp (S : SkProbSpace k A) (a : A) :
    S.canonicalState (S.incl (S.condExp a)) = S.canonicalState a := by
  rw [canonicalState_def, S.condExp_incl, canonicalState_def]

/-- Self-amalgamated $\mathfrak{S}_k^*$-probability space $(\mathbb{C}[\mathfrak{S}_k],
\mathbb{C}[\mathfrak{S}_k], \mathrm{id})$. -/
noncomputable def self (k : ℕ) : SkProbSpace k (SkAlg k) where
  incl := StarAlgHom.id ℂ _
  condExp := LinearMap.id
  map_one := rfl
  bimodule _ _ _ := rfl
  completelyPositive := ⟨fun _ ↦ rfl, fun p a c ↦ by
    have hsum : (∑ i : Fin p, ∑ j : Fin p, c i * (a i * star (a j)) * star (c j)) =
        (∑ i : Fin p, c i * a i) * star (∑ i : Fin p, c i * a i) := by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul, mul_assoc]
    simp only [LinearMap.id_apply, hsum]; exact unitCoeff_mul_star_self_nonneg _⟩

@[simp] theorem self_incl (k : ℕ) (b : SkAlg k) : (SkProbSpace.self k).incl b = b := by
  rw [SkProbSpace.self]; rfl

@[simp] theorem self_condExp (k : ℕ) (b : SkAlg k) : (SkProbSpace.self k).condExp b = b := by
  rw [SkProbSpace.self]; rfl

@[simp] theorem self_canonicalState (k : ℕ) (b : SkAlg k) :
    (SkProbSpace.self k).canonicalState b = unitCoeff b := by rw [canonicalState_def, self_condExp]

end SkProbSpace

/-- Convergence in $\mathfrak{S}_k^*$-distribution implies convergence in $*$-distribution with
respect to `S.canonicalState` (`\label{RemarkOnOpValSpaces}` item 1). -/
theorem ConvergesInSkDist.convergesInStarDist {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} {J A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] {M : ∀ N, Ω N → J → Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    {S : SkProbSpace k A} {m : J → A} (hconv : ConvergesInSkDist μ M S m) :
    ConvergesInStarDist μ M S.canonicalState m := by
  intro L hL j ε
  have h := hconv L hL j ε (fun _ ↦ 1) 1
  simpa [condExpCoeff_coeff, permMatrix_one, Matrix.conjTranspose_one, Matrix.mul_one,
    groupAlgBasis_one, map_one, mul_one, SkProbSpace.canonicalState_def, unitCoeff_def] using h

end OpValSpaces

end Papers.arxiv_2307_11439
