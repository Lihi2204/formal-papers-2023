module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Dartois, Camille Male, and Ion Nechita, "The S_k-circular limit of random tensor
flattenings", arXiv:2307.11439 (v1), https://arxiv.org/abs/2307.11439. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_11439.FreeLinearCombRepairs
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

import Mathlib.Tactic.Ring

/-!
# Symmetric-Group Character Convolution and Irrep Linear Combinations

Symmetric-group character convolution identity,
$\mathfrak{S}_k$-freeness of character-weighted linear combinations, and the
standard-Lean-axioms erratum refutation plus sharp
repairs for the scalar-circularity claim in `\label{Cor:FreeLinearCombi1}`.

## Main declarations

- `sum_irreducibleCharacter_mul_star_eq_zero`, `sum_spechtChar_mul_eq_zero`:
  `\label{prop:vanishing-convol-S_k}`.
- `isSkFree_linearCombi_irrep`, `isSkFree_linearCombi_specht`,
  `isSkFree_linearCombi_irrep_pair`: `\label{Cor:FreeLinearCombi1}` ($\mathfrak{S}_k$-freeness and
  $\mathfrak{S}_k$-circularity).
- `not_cor_freeLinearCombi1_circular_without_right_shift`: standard-Lean-axioms disproof of
  scalar circularity in `\label{Cor:FreeLinearCombi1}` for $k \ge 2$.
- `isStarFreelyIndependent_linearCombi_irrep_of_k_eq_one`,
  `isStarFreelyIndependent_linearCombi_diagonal`, `isStarFreelyIndependent_linearCombi_diag_irrep`,
  `nonvacuity_linearCombi_diag_irrep`: sharp repairs at $k = 1$ and via diagonal
  character-weighted combinations for general $k \ge 1$ (non-vacuous for all $k \ge 2$).

## Source correspondence

Formalizes Proposition `\label{prop:vanishing-convol-S_k}` and Corollary
`\label{Cor:FreeLinearCombi1}` of `arXiv:2307.11439v1`.

## Formalization Notes

In `arXiv:2307.11439v1` (`tensor-hyper.tex:513-542`), Corollary `\label{Cor:FreeLinearCombi1}`
claims that left-shift vanishing $b_\rho(\eta) = 0$ ($\eta \ne 1$) makes $\{S_{N,\rho}\}$ converge
to an ordinary scalar circular system. For every $k \ge 2$ and trivial character $\rho_0$ with
$b_{\rho_0} = \delta_{\cdot, 1}$, $\mathcal{E}(s_{\rho_0}^* s_{\rho_0})$ is non-scalar and
$\phi((s_{\rho_0}^* s_{\rho_0})^2) = 12 \ne 8 = 2\phi(s_{\rho_0}^* s_{\rho_0})^2$.
-/

public section

open Filter Finset MeasureTheory TauCeti
open scoped ComplexConjugate Matrix Topology SkGroupAlgStar

namespace Papers.arxiv_2307_11439

local notation3 "SkAlg " k:arg => MonoidAlgebra ℂ (Equiv.Perm (Fin k))

section CharacterConvolutionAndIrrepLinearComb

/-- Proposition `\label{prop:vanishing-convol-S_k}` (character-table form): for distinct
irreducible complex characters $\chi_i \ne \chi_j$ of a finite group $G$ and every $\eta \in G$,
$\sum_{\mu \in G} \chi_i(\eta \mu)\, \overline{\chi_j(\mu)} = 0$. -/
theorem sum_irreducibleCharacter_mul_star_eq_zero {G : Type*} [Group G] [Fintype G]
    {i j : Fin (Nat.card (ConjClasses G))} (hij : i ≠ j) (η : G) :
    ∑ μ : G, irreducibleCharacter ℂ i (η * μ) * star (irreducibleCharacter ℂ j μ) = 0 := by
  classical
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set ρi := irreducibleRepresentation ℂ i
  set ρj := irreducibleRepresentation ℂ j
  have hempty : IsEmpty (ρj.Equiv ρi) :=
    pairwise_isEmpty_equiv_irreducibleRepresentation ℂ hij.symm
  have hmul : TauCeti.Representation.primitiveCentralIdempotent ρj *
      TauCeti.Representation.primitiveCentralIdempotent ρi = 0 := by
    rw [TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
      ite_eq_right (not_nonempty_iff.2 hempty)]
  have hcoeff : (TauCeti.Representation.primitiveCentralIdempotent ρj *
      TauCeti.Representation.primitiveCentralIdempotent ρi).coeff η⁻¹ = 0 := by
    rw [hmul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp] at hcoeff
  have hterm : ∀ μ : G,
      (TauCeti.Representation.primitiveCentralIdempotent ρj).coeff μ *
          (TauCeti.Representation.primitiveCentralIdempotent ρi).coeff (μ⁻¹ * η⁻¹) =
        (((Nat.card G : ℂ)⁻¹ * (characterDegree ℂ j : ℂ)) *
          ((Nat.card G : ℂ)⁻¹ * (characterDegree ℂ i : ℂ))) *
        (irreducibleCharacter ℂ i (η * μ) * star (irreducibleCharacter ℂ j μ)) := fun μ ↦ by
    rw [TauCeti.Representation.primitiveCentralIdempotent_coeff,
      TauCeti.Representation.primitiveCentralIdempotent_coeff,
      character_irreducibleRepresentation, character_irreducibleRepresentation,
      irreducibleCharacter_one, irreducibleCharacter_one,
      show (μ⁻¹ * η⁻¹)⁻¹ = η * μ by group,
      ← conj_irreducibleCharacter j μ, Complex.star_def]
    ring
  simp_rw [hterm, ← Finset.mul_sum] at hcoeff
  have hcard0 : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hdi : (characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ i).ne'
  have hdj : (characterDegree ℂ j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (characterDegree_pos ℂ j).ne'
  exact (mul_eq_zero.1 hcoeff).resolve_left (mul_ne_zero (mul_ne_zero hcard0 hdj)
    (mul_ne_zero hcard0 hdi))

/-- Proposition `\label{prop:vanishing-convol-S_k}` (Specht character form): for distinct
partitions $\mu \ne \nu \vdash k$ and every $\eta \in \mathfrak{S}_k$,
$\sum_{\pi \in \mathfrak{S}_k} \chi^\mu(\eta \pi) \chi^\nu(\pi) = 0$. -/
theorem sum_spechtChar_mul_eq_zero {k : ℕ} {μ ν : k.Partition} (hμν : μ ≠ ν)
    (η : Equiv.Perm (Fin k)) :
    ∑ π : Equiv.Perm (Fin k), (spechtChar μ (η * π) : ℂ) * (spechtChar ν π : ℂ) = 0 := by
  have h := sum_irreducibleCharacter_mul_star_eq_zero
    ((partitionEquivIrreducibleIndex k).injective.ne hμν) η
  simpa only [irreducibleCharacter_partitionEquivIrreducibleIndex, star_intCast] using h

/-- Corollary `\label{Cor:FreeLinearCombi1}` (part 1a, $c' = 0$): for arbitrary $b_i :
\mathfrak{S}_k \to \mathbb{C}$, the linear combinations $s_i = \sum_{\eta_1, \eta_2} b_i(\eta_1)
\chi_i(\eta_2) m_{(\eta_1 \sqcup \eta_2)\sigma}$ are $\mathfrak{S}_k$-free and
$\mathfrak{S}_k$-circular. -/
theorem isSkFree_linearCombi_irrep
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k)))
    (b : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin k)))) → Equiv.Perm (Fin k) → ℂ) :
    let s : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin k)))) → LimitAlg k := fun i ↦
      limitLinearComb k σ fun p ↦ b i p.1 * irreducibleCharacter ℂ i p.2
    IsSkFree (limitSkProbSpace hk hM) (fun i ↦ {s i}) ∧
      IsSkCircular (limitSkProbSpace hk hM) s ∧
      IsSkCentered (limitSkProbSpace hk hM) s := by
  let a : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin k)))) →
      Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ :=
    fun i p ↦ b i p.1 * irreducibleCharacter ℂ i p.2
  refine ⟨isSkFree_linearComb_of_forall hk hM hc' σ a fun i j hij η₁ η₂ ↦ ?_,
    isSkCircular_limitLinearComb hk hM (fun _ ↦ σ) a,
    isSkCentered_limitLinearComb hk hM (fun _ ↦ σ) a⟩
  calc ∑ μ₁, ∑ μ₂, (b i (η₁ * μ₁) * irreducibleCharacter ℂ i (η₂ * μ₂)) *
        star (b j μ₁ * irreducibleCharacter ℂ j μ₂)
      = (∑ μ₁, b i (η₁ * μ₁) * star (b j μ₁)) *
          ∑ μ₂, irreducibleCharacter ℂ i (η₂ * μ₂) * star (irreducibleCharacter ℂ j μ₂) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
        rw [star_mul']; ring
    _ = 0 := by rw [sum_irreducibleCharacter_mul_star_eq_zero hij η₂, mul_zero]

/-- Corollary `\label{Cor:FreeLinearCombi1}` (part 1a, Specht partition indexing):
partition-indexed irrep linear combinations are $\mathfrak{S}_k$-free and
$\mathfrak{S}_k$-circular. -/
theorem isSkFree_linearCombi_specht
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) (b : k.Partition → Equiv.Perm (Fin k) → ℂ) :
    let s : k.Partition → LimitAlg k := fun ν ↦
      limitLinearComb k σ fun p ↦ b ν p.1 * (spechtChar ν p.2 : ℂ)
    IsSkFree (limitSkProbSpace hk hM) (fun ν ↦ {s ν}) ∧
      IsSkCircular (limitSkProbSpace hk hM) s := by
  let a : k.Partition → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ :=
    fun ν p ↦ b ν p.1 * (spechtChar ν p.2 : ℂ)
  refine ⟨isSkFree_linearComb_of_forall hk hM hc' σ a fun ν₁ ν₂ hν η₁ η₂ ↦ ?_,
    isSkCircular_limitLinearComb hk hM (fun _ ↦ σ) a⟩
  calc ∑ μ₁, ∑ μ₂, (b ν₁ (η₁ * μ₁) * (spechtChar ν₁ (η₂ * μ₂) : ℂ)) *
        star (b ν₂ μ₁ * (spechtChar ν₂ μ₂ : ℂ))
      = (∑ μ₁, b ν₁ (η₁ * μ₁) * star (b ν₂ μ₁)) *
          ∑ μ₂, (spechtChar ν₁ (η₂ * μ₂) : ℂ) * (spechtChar ν₂ μ₂ : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
        rw [star_mul', star_intCast]; ring
    _ = 0 := by rw [sum_spechtChar_mul_eq_zero hν η₂, mul_zero]

/-- Corollary `\label{Cor:FreeLinearCombi1}` (part 1b, $c' = 0$): the character-product linear
combinations $s_{i,j} = \sum_{\eta_1, \eta_2} \chi_i(\eta_1) \chi_j(\eta_2)
m_{(\eta_1 \sqcup \eta_2)\sigma}$ are $\mathfrak{S}_k$-free and $\mathfrak{S}_k$-circular. -/
theorem isSkFree_linearCombi_irrep_pair
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) :
    let R := Fin (Nat.card (ConjClasses (Equiv.Perm (Fin k))))
    let s : R × R → LimitAlg k := fun q ↦
      limitLinearComb k σ fun p ↦ irreducibleCharacter ℂ q.1 p.1 * irreducibleCharacter ℂ q.2 p.2
    IsSkFree (limitSkProbSpace hk hM) (fun q ↦ {s q}) ∧
      IsSkCircular (limitSkProbSpace hk hM) s := by
  intro R
  let a : R × R → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ :=
    fun q p ↦ irreducibleCharacter ℂ q.1 p.1 * irreducibleCharacter ℂ q.2 p.2
  refine ⟨isSkFree_linearComb_of_forall hk hM hc' σ a fun q₁ q₂ hq η₁ η₂ ↦ ?_,
    isSkCircular_limitLinearComb hk hM (fun _ ↦ σ) a⟩
  have hprod : ∑ μ₁, ∑ μ₂, a q₁ (η₁ * μ₁, η₂ * μ₂) * star (a q₂ (μ₁, μ₂)) =
      (∑ μ₁, irreducibleCharacter ℂ q₁.1 (η₁ * μ₁) * star (irreducibleCharacter ℂ q₂.1 μ₁)) *
        ∑ μ₂, irreducibleCharacter ℂ q₁.2 (η₂ * μ₂) * star (irreducibleCharacter ℂ q₂.2 μ₂) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
    simp only [a, star_mul']; ring
  rw [hprod]
  by_cases h1 : q₁.1 = q₂.1
  · have h2 : q₁.2 ≠ q₂.2 := fun h2 ↦ hq (Prod.ext h1 h2)
    rw [sum_irreducibleCharacter_mul_star_eq_zero h2 η₂, mul_zero]
  · rw [sum_irreducibleCharacter_mul_star_eq_zero h1 η₁, zero_mul]

/-- Source erratum disproof for `\label{Cor:FreeLinearCombi1}` (standard Lean axioms only): at
$k = 2$, $(c, c') = (1, 0)$, $\sigma = 1$, and $b_i(\eta) = \delta_{\eta, 1}$, the trivial character
$i_0$ gives a non-scalar covariance $\mathcal{E}(s_{i_0}^* s_{i_0})$, fourth moment
$\phi((s_{i_0}^* s_{i_0})^2) = 12 \ne 8 = 2\phi(s_{i_0}^* s_{i_0})^2$, and neither $\{s_i\}$ nor any
scalar multiple $q \cdot s_{i_0}$ is scalar circular. -/
theorem not_cor_freeLinearCombi1_circular_without_right_shift :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N)) (μ : ∀ N, Measure (Ω N))
      (M : ∀ N, Ω N → (Fin (2 * 2) → Fin N) → ℂ)
      (hM : IsRandomTensorModel μ 2 M 1 0)
      (b : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 2)))) → Equiv.Perm (Fin 2) → ℂ)
      (i₀ : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 2))))),
      let S := limitSkProbSpace (by decide : 1 ≤ 2) hM
      let s := fun i ↦ limitLinearComb 2 1 fun p ↦ b i p.1 * irreducibleCharacter ℂ i p.2
      (∀ i η, η ≠ 1 → b i η = 0) ∧
      S.condExp (star (s i₀) * s i₀) ≠ (S.canonicalState (star (s i₀) * s i₀)) • 1 ∧
      S.canonicalState ((star (s i₀) * s i₀) ^ 2) ≠
        2 * (S.canonicalState (star (s i₀) * s i₀)) ^ 2 ∧
      (¬ ∃ C, IsSemicircularSystem S.canonicalState (StarPolynomial.withStar s) C) ∧
      (¬ ∃ q : ℂ, IsCircular S.canonicalState (q • s i₀)) := by
  obtain ⟨Ω, instM, μ, M, hM⟩ := exists_isRandomTensorModel_complex (k := 2) (by decide)
  obtain ⟨i₀, hi₀⟩ := exists_irreducibleCharacter_eq_one ℂ (Equiv.Perm (Fin 2))
  let b : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 2)))) → Equiv.Perm (Fin 2) → ℂ :=
    fun _ η ↦ if η = 1 then 1 else 0
  let a : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) → ℂ := fun p ↦ if p.1 = 1 then 1 else 0
  have hs0 : limitLinearComb 2 1 (fun p ↦ b i₀ p.1 * irreducibleCharacter ℂ i₀ p.2) =
      limitLinearComb 2 1 a := by
    congr 1; ext p; simp [b, a, hi₀]
  obtain ⟨hss, _, hφss, hφst, hφ4⟩ := witness_k2_erratum_moments hM
  let τ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτne : (1 : Equiv.Perm (Fin 2)) ≠ τ₂ := fun h ↦ by
    have := congrArg (fun p : Equiv.Perm (Fin 2) ↦ p 0) h; simp [τ₂] at this
  refine ⟨Ω, instM, μ, M, hM, b, i₀, fun _ η hη ↦ ite_eq_right hη, ?_, ?_, ?_⟩
  · dsimp only; rw [hs0]; intro heq
    have hcoeff := congrArg (fun u : SkAlg 2 ↦ u.coeff τ₂) heq
    rw [hss, hφss, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
      groupAlgBasis_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single] at hcoeff
    dsimp only [τ₂] at hcoeff
    simp at hcoeff
  · dsimp only; rw [hs0, hφss, hφ4]; norm_num
  · have hm := noncircular_of_moments_two_twelve
      (f := fun i ↦ limitLinearComb 2 1 fun p ↦ b i p.1 * irreducibleCharacter ℂ i p.2) i₀
      (by simpa only [hs0] using hφss) (by simpa only [hs0] using hφst)
      (by simpa only [hs0] using hφ4)
    exact hm

/-- Repair 1 for `\label{Cor:FreeLinearCombi1}` ($k = 1$): when $k = 1$, $\mathfrak{S}_1$ is
trivial, so the irrep linear combinations always form a scalar semicircular and $*$-free family. -/
theorem isStarFreelyIndependent_linearCombi_irrep_of_k_eq_one
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → (Fin (2 * 1) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ 1 M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * 1)))
    (b : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 1)))) → Equiv.Perm (Fin 1) → ℂ) :
    let s : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 1)))) → LimitAlg 1 := fun i ↦
      limitLinearComb 1 σ fun p ↦ b i p.1 * irreducibleCharacter ℂ i p.2
    let v : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 1)))) → ℂ := fun i ↦
      (c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin 1), ∑ μ₂ : Equiv.Perm (Fin 1),
        (b i μ₁ * irreducibleCharacter ℂ i μ₂) *
          star (b i μ₁ * irreducibleCharacter ℂ i μ₂)
    IsSemicircularSystem (limitSkProbSpace le_rfl hM).canonicalState (StarPolynomial.withStar s)
        (Matrix.of fun x y ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then v x.1 else 0) ∧
      IsStarFreelyIndependentElements (limitSkProbSpace le_rfl hM).canonicalState s := by
  have hcard1 : Nat.card (ConjClasses (Equiv.Perm (Fin 1))) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ ?_⟩, inferInstance⟩
    rw [Subsingleton.elim a b]
  have hsub : ∀ i j : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 1)))), i = j := fun i j ↦
    Fin.ext (by
      have hi : (i : ℕ) < 1 := lt_of_lt_of_eq i.isLt hcard1
      have hj : (j : ℕ) < 1 := lt_of_lt_of_eq j.isLt hcard1
      omega)
  have h := isStarFreelyIndependent_linearComb_of_right_shift le_rfl hM hc' σ
    (fun i p ↦ b i p.1 * irreducibleCharacter ℂ i p.2)
    (fun _ η hη ↦ absurd (Subsingleton.elim η 1) hη)
    (fun _ η hη ↦ absurd (Subsingleton.elim η 1) hη)
    (fun i j hij _ _ ↦ absurd (hsub i j) hij)
  exact ⟨h.1, h.2.1⟩

/-- Repair 2 for `\label{Cor:FreeLinearCombi1}` (general $k \ge 1$, diagonal weights):
concentrating weights along the diagonal $(\mu, \mu) \in \mathfrak{S}_k \times \mathfrak{S}_k$,
$a_i(\mu_1, \mu_2) = \delta_{\mu_1, \mu_2} b_i(\mu_1)$, satisfies both left- and right-shift
diagonal vanishing automatically; together with shifted cross-orthogonality of $b$, this yields a
scalar semicircular system, $*$-freeness, and convergence in $*$-distribution. -/
theorem isStarFreelyIndependent_linearCombi_diagonal
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) {I : Type*} [DecidableEq I]
    (b : I → Equiv.Perm (Fin k) → ℂ)
    (hcross : ∀ ⦃i j : I⦄, i ≠ j → ∀ η : Equiv.Perm (Fin k),
      ∑ μ : Equiv.Perm (Fin k), b i (η * μ) * star (b j μ) = 0) :
    let a : I → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ := fun i p ↦
      if p.1 = p.2 then b i p.1 else 0
    let s : I → LimitAlg k := fun i ↦ limitLinearComb k σ (a i)
    let v : I → ℂ := fun i ↦ (c : ℂ) * ∑ μ : Equiv.Perm (Fin k), b i μ * star (b i μ)
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState (StarPolynomial.withStar s)
        (Matrix.of fun x y : I × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then v x.1 else 0) ∧
      IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState s ∧
      ConvergesInStarDist μ (fun N ω i ↦ finiteLinearComb (M N ω) σ (a i))
        (limitSkProbSpace hk hM).canonicalState s := by
  intro a s v
  have hvar : ∀ i : I,
      (c : ℂ) * ∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
        a i (μ₁, μ₂) * star (a i (μ₁, μ₂)) = v i := fun i ↦ by
    congr 1
    refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    simp [a]
  have hmain := isStarFreelyIndependent_linearComb_of_right_shift hk hM hc' σ a
    (fun i η hη ↦ Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun μ₂ _ ↦ by
      by_cases h12 : μ₁ = μ₂
      · subst h12
        have hne : η * μ₁ ≠ μ₁ := fun h ↦ hη (by simpa using congrArg (· * μ₁⁻¹) h)
        simp [a, hne]
      · simp [a, h12])
    (fun i η hη ↦ Finset.sum_eq_zero fun μ₁ _ ↦ Finset.sum_eq_zero fun μ₂ _ ↦ by
      by_cases h12 : μ₁ = μ₂
      · subst h12
        have hne : μ₁ ≠ η * μ₁ := fun h ↦ hη (by simpa using congrArg (· * μ₁⁻¹) h.symm)
        simp [a, hne]
      · simp [a, h12])
    (fun i j hij η₁ η₂ ↦ by
      have hcollapse : (∑ μ₁ : Equiv.Perm (Fin k), ∑ μ₂ : Equiv.Perm (Fin k),
          a i (η₁ * μ₁, η₂ * μ₂) * star (a j (μ₁, μ₂))) =
          ∑ μ : Equiv.Perm (Fin k), a i (η₁ * μ, η₂ * μ) * star (b j μ) := by
        refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
        rw [Finset.sum_eq_single μ₁ (fun μ₂ _ hne ↦ by simp [a, hne.symm]) (by simp)]
        simp [a]
      rw [hcollapse]
      by_cases hη : η₁ = η₂
      · subst hη
        simpa [a] using hcross hij η₁
      · exact Finset.sum_eq_zero fun μ _ ↦ by
          have hne : η₁ * μ ≠ η₂ * μ := fun h ↦ hη (mul_right_cancel h)
          simp [a, hne])
  simpa only [hvar] using hmain

/-- Non-vacuous diagonal character repair of `\label{Cor:FreeLinearCombi1}` for all $k \ge 1$:
for diagonal character weights $a_i(\mu_1, \mu_2) = \delta_{\mu_1, \mu_2} \chi_i(\mu_1)$, the
irrep combinations $s_i$ form a scalar semicircular system of variance $c \cdot k!$, are $*$-freely
independent, and converge in $*$-distribution for every $k \ge 1$. -/
theorem isStarFreelyIndependent_linearCombi_diag_irrep
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 1 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') (hc' : c' = 0)
    (σ : Equiv.Perm (Fin (2 * k))) :
    let R := Fin (Nat.card (ConjClasses (Equiv.Perm (Fin k))))
    let a : R → Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → ℂ := fun i p ↦
      if p.1 = p.2 then irreducibleCharacter ℂ i p.1 else 0
    let s : R → LimitAlg k := fun i ↦ limitLinearComb k σ (a i)
    let v : ℂ := (c : ℂ) * (Nat.factorial k : ℂ)
    IsSemicircularSystem (limitSkProbSpace hk hM).canonicalState (StarPolynomial.withStar s)
        (Matrix.of fun x y : R × Bool ↦ if x.1 = y.1 ∧ x.2 ≠ y.2 then v else 0) ∧
      IsStarFreelyIndependentElements (limitSkProbSpace hk hM).canonicalState s ∧
      ConvergesInStarDist μ (fun N ω i ↦ finiteLinearComb (M N ω) σ (a i))
        (limitSkProbSpace hk hM).canonicalState s := by
  intro R a s v
  have hnorm : ∀ i : R,
      ∑ μ : Equiv.Perm (Fin k),
        irreducibleCharacter ℂ i μ * star (irreducibleCharacter ℂ i μ) =
          (Nat.factorial k : ℂ) := fun i ↦ by
    have htab := TauCeti.card_inv_mul_sum_characterTable_mul_conj (G := Equiv.Perm (Fin k)) i i
    simp only [↓reduceIte, TauCeti.characterTable_apply, ← Complex.star_def] at htab
    have hcard : (Nat.card (Equiv.Perm (Fin k)) : ℂ) = (Nat.factorial k : ℂ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hcard] at htab
    have hfac0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul := congrArg ((Nat.factorial k : ℂ) * ·) htab
    simpa [← mul_assoc, mul_inv_cancel₀ hfac0] using hmul
  have hmain := isStarFreelyIndependent_linearCombi_diagonal hk hM hc' σ
    (fun i : R ↦ irreducibleCharacter ℂ i)
    (fun _ _ hij η ↦ sum_irreducibleCharacter_mul_star_eq_zero hij η)
  simpa only [hnorm] using hmain

/-- Joint non-vacuity of `isStarFreelyIndependent_linearCombi_diag_irrep` for every $k \ge 2$:
there exist at least two distinct irreducible characters of $\mathfrak{S}_k$, and every element in
the resulting $*$-free circular family has strictly positive variance $c \cdot k! \ne 0$. -/
theorem nonvacuity_linearCombi_diag_irrep {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} {k : ℕ} (hk : 2 ≤ k)
    {M : ∀ N, Ω N → (Fin (2 * k) → Fin N) → ℂ} {c : ℝ} {c' : ℂ}
    (hM : IsRandomTensorModel μ k M c c') :
    2 ≤ Nat.card (ConjClasses (Equiv.Perm (Fin k))) ∧
      (c : ℂ) * (Nat.factorial k : ℂ) ≠ 0 := by
  have hne : ConjClasses.mk (1 : Equiv.Perm (Fin k)) ≠
      ConjClasses.mk (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := by
    intro heq
    obtain ⟨g, hg⟩ := ConjClasses.mk_eq_mk_iff_isConj.1 heq
    have hg' : (g : Equiv.Perm (Fin k)) * 1 =
        Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * (g : Equiv.Perm (Fin k)) := hg
    have heq1 : Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ = (1 : Equiv.Perm (Fin k)) := by
      simpa using congrArg (· * (g : Equiv.Perm (Fin k))⁻¹) hg'.symm
    have h0 := congrArg (fun p : Equiv.Perm (Fin k) ↦ (p ⟨0, by omega⟩).val) heq1
    simp at h0
  have h2 : 2 ≤ Nat.card (ConjClasses (Equiv.Perm (Fin k))) := by
    have : Fintype (ConjClasses (Equiv.Perm (Fin k))) :=
      Fintype.ofFinite (ConjClasses (Equiv.Perm (Fin k)))
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩
  have hvar : (c : ℂ) * (Nat.factorial k : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hM.hc_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  exact ⟨h2, hvar⟩

end CharacterConvolutionAndIrrepLinearComb

end Papers.arxiv_2307_11439
