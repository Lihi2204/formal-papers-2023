module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Mishra, Kanaka Raju Pandiri, Anupama
   Arjun Pandit, Lucy Sharma, "Non Deterministic Pseudorandom Generator for Quantum Key
   Distribution", arXiv:2311.03024, https://arxiv.org/abs/2311.03024. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import Cslib.Crypto.Primitives.PRG.Basic
public import Cslib.Crypto.Primitives.PRG.Defs
public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# Preliminaries for `arXiv:2311.03024`

This module formalizes Section 2 (*Preliminaries*, `main.tex:63-145`) of Arun Mishra,
Kanaka Raju Pandiri, Anupama Arjun Pandit, and Lucy Sharma, *"Non Deterministic Pseudorandom
Generator for Quantum Key Distribution"* (`arXiv:2311.03024`).

All cryptographic primitives and lattice problems are stated directly on canonical `Cslib`,
`CslibFrontier`, and `Mathlib` carriers:

* Section 2.1–2.2 (`main.tex:64-76`): distinguishing advantage `Adv_g(A)`, maximum advantage
  `Adv_g(t)` over an admissible class of distinguishers, concrete PRNG security
  (`Cslib.Crypto.PRG.Generator.Secure`), and asymptotic PPT PRNGs
  (`Cslib.Crypto.PseudorandomGenerator`).
* Section 2.3, Definition 1 (`main.tex:82-87`): full-rank discrete additive subgroups
  (`EuclideanSpace ℝ (Fin n)` with `DiscreteTopology` and `IsZLattice ℝ L`), together with a
  compiling counterexample (`not_lattice_closed_pos_real_smul`) to the informal prose gloss at
  `main.tex:86` claiming closure under arbitrary positive real scalings `φ > 0`.
* Section 2.3, Hard Problems (`main.tex:95-145`): SVP, GapSVP, SIS (Eq. (1), including existence
  of unconstrained nontrivial kernel solutions by rank-nullity when `n < m`), and Definition 2
  (the single-sample and `m`-sample LWE distributions `A_{s,χ}` over `ℤ_q^n × ℤ_q` and their
  equivalence under `PMF.pi`).

## Main definitions

* `Papers.arxiv_2311_03024.BitStringGenerator`, `distinguisherAdvantage`, `maxAdvantage`,
  `IsConcretePRNG`, `IsAsymptoticPRNG`
* `Papers.arxiv_2311_03024.IsEuclideanLattice`, `standardIntegerLattice`
* `Papers.arxiv_2311_03024.IsSVPSolution`, `IsGapSVPYes`, `IsGapSVPNo`, `IsGapSVPCorrect`,
  `IsSISSolution`, `SISAssumption`
* `Papers.arxiv_2311_03024.lweSingleSample`, `lweMultiSample`, `sampleRowsEquiv`
* `Papers.arxiv_2311_03024.PrimeDecisionLWE`, `PrimeSearchLWE`, `PowerTwoDecisionLWE`

## Main results

* `Papers.arxiv_2311_03024.isExpanding_bitString_iff`
* `Papers.arxiv_2311_03024.maxAdvantage_le_iff`
* `Papers.arxiv_2311_03024.exists_lattice_separation`
* `Papers.arxiv_2311_03024.not_lattice_closed_pos_real_smul`
* `Papers.arxiv_2311_03024.sis_unconstrained_solution_exists`
* `Papers.arxiv_2311_03024.lweMultiSample_eq_pi_singleSample`
-/

public section

namespace Papers.arxiv_2311_03024

open Cslib Cslib.Crypto Cslib.Probability
open scoped Matrix NNReal

/-! ### Section 2.1–2.2: Distinguishing Advantage and PRNGs (`main.tex:64-76`) -/

/-- A bit-string number generator `g : {0, 1}^m → {0, 1}^L` (`main.tex:65`). -/
public abbrev BitStringGenerator (m L : ℕ) :=
  PRG.Generator (BitString m) (BitString L)

/-- Distinguishing advantage `Adv_g(A) = |Pr[A(g(x)) = 1] - Pr[A(y) = 1]|` (`main.tex:69`). -/
public noncomputable abbrev distinguisherAdvantage {m L : ℕ} (G : BitStringGenerator m L)
    (A : PRG.Adversary (BitString L)) : ℝ :=
  G.advantage A

/-- Maximum distinguishing advantage `Adv_g(t) = sup_{A ∈ Admissible} Adv_g(A)` over a class of
admissible (e.g., time-`t`-bounded) distinguishers (`main.tex:73`). -/
public noncomputable def maxAdvantage {m L : ℕ} (G : BitStringGenerator m L)
    (Admissible : PRG.Adversary (BitString L) → Prop) : ℝ :=
  sSup (G.advantage '' {A | Admissible A})

/-- Concrete PRNG security: every admissible distinguisher has advantage at most `ε`
(`main.tex:75-76`). -/
public abbrev IsConcretePRNG {m L : ℕ} (G : BitStringGenerator m L)
    (Admissible : PRG.Adversary (BitString L) → Prop) (ε : ℝ≥0) : Prop :=
  G.Secure Admissible ε

/-- Asymptotic uniform PPT pseudorandom generator (`main.tex:75-76`). -/
public abbrev IsAsymptoticPRNG (generator : List Bool → List Bool) (length : ℕ → ℕ) : Prop :=
  Cslib.Crypto.PseudorandomGenerator generator length

/-- A bit-string generator `g : {0, 1}^m → {0, 1}^L` is expanding iff `m < L` (`main.tex:65`). -/
public theorem isExpanding_bitString_iff {m L : ℕ} (G : BitStringGenerator m L) :
    G.IsExpanding ↔ m < L := by
  change Fintype.card (BitString m) < Fintype.card (BitString L) ↔ m < L
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_iff_right (by decide : 1 < 2)

/-- The image of advantages of admissible distinguishers is bounded above by `1`. -/
private theorem bddAbove_advantage_image {m L : ℕ} (G : BitStringGenerator m L)
    (Admissible : PRG.Adversary (BitString L) → Prop) :
    BddAbove (G.advantage '' {A | Admissible A}) :=
  ⟨1, by rintro _ ⟨A, -, rfl⟩; exact G.advantage_le_one A⟩

/-- Maximum advantage is nonnegative. -/
public theorem maxAdvantage_nonneg {m L : ℕ} (G : BitStringGenerator m L)
    (Admissible : PRG.Adversary (BitString L) → Prop) :
    0 ≤ maxAdvantage G Admissible :=
  Real.sSup_nonneg fun _ ⟨A, _, hA⟩ ↦ hA ▸ G.advantage_nonneg A

/-- Maximum advantage is at most `1`. -/
public theorem maxAdvantage_le_one {m L : ℕ} (G : BitStringGenerator m L)
    (Admissible : PRG.Adversary (BitString L) → Prop) :
    maxAdvantage G Admissible ≤ 1 := by
  by_cases hne : (G.advantage '' {A | Admissible A}).Nonempty
  · exact csSup_le hne fun _ ⟨A, _, hA⟩ ↦ hA ▸ G.advantage_le_one A
  · rw [maxAdvantage, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- For any nonempty class of admissible distinguishers, bounding `Adv_g(t) ≤ ε` is equivalent to
concrete PRNG security `G.Secure Admissible ε` (`main.tex:73-76`). -/
public theorem maxAdvantage_le_iff {m L : ℕ} (G : BitStringGenerator m L)
    {Admissible : PRG.Adversary (BitString L) → Prop}
    (hne : ∃ A, Admissible A) (ε : ℝ≥0) :
    maxAdvantage G Admissible ≤ ε ↔ IsConcretePRNG G Admissible ε := by
  have himg : (G.advantage '' {A | Admissible A}).Nonempty := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨G.advantage A, A, hA, rfl⟩
  rw [maxAdvantage, csSup_le_iff (bddAbove_advantage_image G Admissible) himg]
  constructor
  · intro h A hA
    exact h (G.advantage A) ⟨A, hA, rfl⟩
  · rintro h _ ⟨A, hA, rfl⟩
    exact h A hA

/-- No stretching bit-string generator family is secure against unbounded distinguishers
(recalling `Cslib.Crypto.PRG.Family.not_exists_secure_bitstring_stretch`). -/
public theorem not_exists_unbounded_secure_prng {seedLength outputLength : ℕ → ℕ}
    (hstretch : ∀ᶠ n in Filter.atTop, seedLength n < outputLength n) :
    ¬ ∃ G : PRG.Family (fun n ↦ BitString (seedLength n))
        (fun n ↦ BitString (outputLength n)), G.Secure (fun _ ↦ True) :=
  PRG.Family.not_exists_secure_bitstring_stretch hstretch

/-- Non-vacuity witness for `BitStringGenerator` expansion and bounded advantage. -/
public theorem exists_expanding_bitStringGenerator :
    ∃ G : BitStringGenerator 4 8,
      G.IsExpanding ∧ maxAdvantage G (fun _ ↦ True) ≤ 1 := by
  refine ⟨⟨fun s i ↦ if h : i.val < 4 then s ⟨i.val, h⟩ else false⟩, ?_,
    maxAdvantage_le_one _ _⟩
  exact (isExpanding_bitString_iff _).mpr (by decide)

/-! ### Section 2.3, Definition 1: Euclidean Lattices (`main.tex:82-87`) -/

/-- Definition 1 (`main.tex:82-87`): a full-rank `n`-dimensional Euclidean lattice is a discrete
additive subgroup (equivalently `ℤ`-submodule) of `ℝⁿ` of full rank. -/
public structure IsEuclideanLattice (n : ℕ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- The lattice carries the discrete subspace topology. -/
  discrete : DiscreteTopology L
  /-- The lattice is a full-rank `ℤ`-lattice in `ℝⁿ`. -/
  isZLattice : IsZLattice ℝ L

/-- Every `n`-dimensional Euclidean lattice contains `0`, is closed under addition and negation,
and has `ℤ`-rank equal to `n` (`main.tex:82-84`). -/
public theorem lattice_subgroup_and_rank {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hL : IsEuclideanLattice n L) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ L ∧
      (∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) ∧
      (∀ x ∈ L, -x ∈ L) ∧
      Module.finrank ℤ L = n := by
  have : DiscreteTopology L := hL.discrete
  have : IsZLattice ℝ L := hL.isZLattice
  refine ⟨L.zero_mem, fun _ hx _ hy ↦ L.add_mem hx hy, fun _ hx ↦ L.neg_mem hx, ?_⟩
  rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]

/-- Positive-dimension Euclidean lattices have strictly positive minimum separation between
distinct points (`main.tex:86`), given by the first minimum `λ₁(L) > 0`. -/
public theorem exists_lattice_separation {n : ℕ} (hn : 0 < n)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (hL : IsEuclideanLattice n L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ε ≤ ‖x - y‖ := by
  have : DiscreteTopology L := hL.discrete
  have : IsZLattice ℝ L := hL.isZLattice
  have hne : L ≠ ⊥ := by
    intro hbot
    have hrank := (lattice_subgroup_and_rank hL).2.2.2
    rw [hbot, finrank_bot] at hrank
    omega
  exact ⟨ZLattice.minimum L, ZLattice.minimum_pos hne,
    fun x hx y hy hxy ↦ ZLattice.minimum_le_norm_sub hx hy hxy⟩

/-- The standard integer lattice `ℤⁿ ⊂ ℝⁿ` spanned over `ℤ` by the orthonormal basis of
`EuclideanSpace ℝ (Fin n)`. -/
public noncomputable def standardIntegerLattice (n : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

/-- Every vector in `standardIntegerLattice n` has integer coordinates. -/
private theorem mem_standardIntegerLattice_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ standardIntegerLattice n ↔ ∀ i : Fin n, ∃ k : ℤ, x i = (k : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  constructor
  · intro hx i
    refine Submodule.span_induction (p := fun y _ ↦ ∃ k : ℤ, y i = (k : ℝ)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij
        exact ⟨1, by simp [EuclideanSpace.basisFun_apply]⟩
      · exact ⟨0, by simp [EuclideanSpace.basisFun_apply, Ne.symm hij]⟩
    · exact ⟨0, by simp⟩
    · rintro u v _ _ ⟨ku, hku⟩ ⟨kv, hkv⟩
      exact ⟨ku + kv, by simp [hku, hkv]⟩
    · rintro c u _ ⟨ku, hku⟩
      exact ⟨c * ku, by simp [zsmul_eq_mul, hku]⟩
  · intro h
    choose c hc using h
    have hx : x = ∑ i : Fin n, c i • b i := by
      ext j
      simp [b, EuclideanSpace.basisFun_apply, hc j, zsmul_eq_mul, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The standard integer lattice `ℤⁿ` is a genuine `n`-dimensional Euclidean lattice
(non-vacuity witness for Definition 1). -/
public theorem isEuclideanLattice_standardIntegerLattice (n : ℕ) :
    IsEuclideanLattice n (standardIntegerLattice n) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hspan : standardIntegerLattice n = Submodule.span ℤ (Set.range b) := rfl
  rw [hspan]
  exact ⟨inferInstance, inferInstance⟩

/-- **Formalization Note 1 (`main.tex:86`)**: The informal prose gloss in Definition 1 asserts
that for every `x ∈ L` and `φ > 0`, `x + φ • b ∈ L` where `b` is a lattice basis vector. This
fails for non-integer `φ > 0`: in the standard integer lattice `ℤⁿ` (`n ≥ 1`), with `x = 0`,
basis vector `e₀`, and `φ = 1 / 2 > 0`, we have `x + φ • e₀ ∉ ℤⁿ`. -/
public theorem not_lattice_closed_pos_real_smul {n : ℕ} (hn : 0 < n) :
    let L := standardIntegerLattice n
    let e₀ := EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩
    IsEuclideanLattice n L ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ L ∧
      e₀ ∈ L ∧
      (0 : ℝ) < (1 / 2 : ℝ) ∧
      ((0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • e₀) ∉ L := by
  refine ⟨isEuclideanLattice_standardIntegerLattice n, Submodule.zero_mem _,
    Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, by norm_num, ?_⟩
  intro hmem
  obtain ⟨k, hk⟩ := (mem_standardIntegerLattice_iff _).mp hmem ⟨0, hn⟩
  have hhalf : (k : ℝ) = (1 / 2 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using hk.symm
  have htwo : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show ((2 * k : ℤ) : ℝ) = (1 : ℝ) by push_cast; linarith)
  omega

/-! ### Section 2.3: Hard Lattice Problems — SVP, GapSVP, SIS (`main.tex:95-116`) -/

/-- Exact Shortest Vector Problem (`SVP_1`, `main.tex:99-100`): nonzero `v ∈ L` achieving
`‖v‖ ≤ λ₁(L)`. -/
public abbrev IsSVPSolution {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (v : E) : Prop :=
  SVP.IsSolution 1 L v

/-- Decision Approximate SVP (`GapSVP_γ`, `main.tex:107`) YES instance (`λ₁(L) ≤ d`). -/
public abbrev IsGapSVPYes {E : Type*} [NormedAddCommGroup E]
    (L : Submodule ℤ E) (d : ℝ) : Prop :=
  GapSVP.IsYes L d

/-- Decision Approximate SVP (`GapSVP_γ`, `main.tex:107`) NO instance (`γ · d < λ₁(L)`). -/
public abbrev IsGapSVPNo {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ) (L : Submodule ℤ E) (d : ℝ) : Prop :=
  GapSVP.IsNo γ L d

/-- Correct decision output for `GapSVP_γ` (`main.tex:107`). -/
public abbrev IsGapSVPCorrect {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ) (L : Submodule ℤ E) (d : ℝ) (b : Bool) : Prop :=
  GapSVP.IsCorrect γ L d b

/-- Shortest Integer Solution predicate (`main.tex:108-113`, Eq. (1)): nonzero `z ∈ ℤ^m` with
`‖z‖_∞ ≤ β` and `A z = 0` in `ℤ_q^n`. -/
public abbrev IsSISSolution {q : ℕ} {ρ ι : Type*} [Fintype ι]
    (A : Matrix ρ ι (ZMod q)) (β : ℕ) (z : ι → ℤ) : Prop :=
  SIS.IsSolution A β z

/-- Asymptotic SIS hardness assumption (`main.tex:108-113`). -/
public abbrev SISAssumption (P : SISParams) : Prop :=
  Cslib.Crypto.SIS P

/-- Every discrete nonzero lattice in a proper space admits an exact shortest vector
(recalling `Cslib.Crypto.SVP.exists_isSolution_one`). -/
public theorem exists_svp_solution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {L : Submodule ℤ E} [DiscreteTopology L] (hL : L ≠ ⊥) :
    ∃ v, IsSVPSolution L v :=
  SVP.exists_isSolution_one hL

/-- `GapSVP_γ` reduces to `SVP_γ` (`main.tex:99-107`, recalling
`Cslib.Crypto.GapSVP.isCorrect_decideOfSVP`). -/
public theorem gapSVP_reduces_to_svp {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : 0 ≤ γ) {L : Submodule ℤ E} {v : E}
    (hv : SVP.IsSolution γ L v) (d : ℝ) :
    IsGapSVPCorrect γ L d (GapSVP.decideOfSVP γ d v) :=
  GapSVP.isCorrect_decideOfSVP hγ hv d

/-- Verification of `main.tex:115`: without the short-norm constraint `‖z‖ ≤ β`, over a prime
modulus `q` any underdetermined matrix `A ∈ ℤ_q^{n × m}` (`n < m`) admits a nontrivial kernel
vector `z ≠ 0` with `A *ᵥ z = 0`. -/
public theorem sis_unconstrained_solution_exists {n m q : ℕ} [Fact (Nat.Prime q)]
    (hnm : n < m) (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    ∃ z : Fin m → ZMod q, z ≠ 0 ∧ A *ᵥ z = 0 := by
  let f : (Fin m → ZMod q) →ₗ[ZMod q] (Fin n → ZMod q) := Matrix.mulVecLin A
  have hker_ne_bot : LinearMap.ker f ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  exact ⟨z, hz_ne, LinearMap.mem_ker.mp hz_mem⟩

/-! ### Section 2.3, Definition 2: Learning With Errors (`main.tex:131-134`) -/

/-- Definition 2 (`main.tex:131-134`): single-sample LWE distribution `A_{s,χ}` over
`ℤ_q^n × ℤ_q`, drawing `a ← U(ℤ_q^n)` and `e ← χ` (over `ℤ`) and outputting
`(a, ⟨a, s⟩ + e mod q)`. -/
public noncomputable def lweSingleSample (n q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF ℤ) : PMF ((Fin n → ZMod q) × ZMod q) := do
  let a ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e ← χ
  return (a, dotProduct a s + (e : ZMod q))

/-- `m`-sample LWE distribution over `ℤ_q^{m × n} × ℤ_q^m`, drawing `A ← U(ℤ_q^{m × n})` and
independent reduced errors `e ← (χ mod q)^m` and outputting `(A, A *ᵥ s + e)`. -/
public noncomputable def lweMultiSample (n m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF ℤ) :
    PMF (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) := do
  let A ← PMF.uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))
  let e ← PMF.pi (fun _ : Fin m ↦ χ.map (Int.cast : ℤ → ZMod q))
  return (A, A *ᵥ s + e)

/-- Equivalence identifying `m` rows of `(a_i, b_i) ∈ ℤ_q^n × ℤ_q` with a matrix-vector pair
`(A, b) ∈ ℤ_q^{m × n} × ℤ_q^m`. -/
@[expose, simps]
public def sampleRowsEquiv (n m : ℕ) (R : Type*) :
    (Fin m → (Fin n → R) × R) ≃ Matrix (Fin m) (Fin n) R × (Fin m → R) where
  toFun rows := (fun i j ↦ (rows i).1 j, fun i ↦ (rows i).2)
  invFun p := fun i ↦ (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Drawing `m` independent samples `(a_i, b_i) ← A_{s,χ}` and packing them into `(A, b)` yields
the exact same distribution as `lweMultiSample n m q s χ` (`main.tex:131-139`). -/
public theorem lweMultiSample_eq_pi_singleSample (n m q : ℕ) [NeZero q]
    (s : Fin n → ZMod q) (χ : PMF ℤ) :
    lweMultiSample n m q s χ =
      (PMF.pi (fun _ : Fin m ↦ lweSingleSample n q s χ)).map (sampleRowsEquiv n m (ZMod q)) := by
  let χq : PMF (ZMod q) := χ.map (Int.cast : ℤ → ZMod q)
  have hsingle_eval : ∀ (a : Fin n → ZMod q) (b : ZMod q),
      lweSingleSample n q s χ (a, b) =
        PMF.uniformOfFintype (Fin n → ZMod q) a * χq (b - dotProduct a s) := by
    intro a b
    simp only [lweSingleSample, χq, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_apply, PMF.pure_apply, PMF.map_apply]
    rw [tsum_eq_single a]
    · congr 1
      refine tsum_congr fun e ↦ ?_
      have hiff : (a, b) = (a, dotProduct a s + (e : ZMod q)) ↔
          b - dotProduct a s = (e : ZMod q) := by
        simp only [Prod.mk.injEq, true_and, sub_eq_iff_eq_add']
      by_cases h : b - dotProduct a s = (e : ZMod q)
      · simp [hiff.mpr h, h]
      · simp [mt hiff.mp h, h]
    · intro a' ha'
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun e ↦ ?_)
      have hne : (a, b) ≠ (a', dotProduct a' s + (e : ZMod q)) := fun h ↦
        ha' (congrArg Prod.fst h).symm
      simp [hne]
  ext ⟨A, b⟩
  rw [PMF.map_apply, tsum_eq_single ((sampleRowsEquiv n m (ZMod q)).symm (A, b))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply,
      sampleRowsEquiv_symm_apply]
    simp_rw [hsingle_eval, Finset.prod_mul_distrib]
    simp only [lweMultiSample, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply,
      PMF.pure_apply]
    rw [tsum_eq_single A]
    · rw [tsum_eq_single (b - A *ᵥ s)]
      · have hmul : (A, b) = (A, A *ᵥ s + (b - A *ᵥ s)) := by
          ext <;> simp [add_sub_cancel]
        simp only [hmul, ↓reduceIte, mul_one, PMF.pi_apply, PMF.uniformOfFintype_apply,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
        congr 1
        symm
        rw [← ENNReal.inv_pow]
        congr 1
        norm_cast
        rw [Fintype.card_congr Matrix.of.symm]
        simp only [Fintype.card_fun, Fintype.card_fin]
      · intro e he
        have hne : (A, b) ≠ (A, A *ᵥ s + e) := fun h ↦ by
          have hb : b = A *ᵥ s + e := congrArg Prod.snd h
          exact he (eq_sub_of_add_eq' hb.symm)
        simp [hne]
    · intro A' hA'
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun e ↦ ?_)
      have hne : (A, b) ≠ (A', A' *ᵥ s + e) := fun h ↦ hA' (congrArg Prod.fst h).symm
      simp [hne]
  · intro rows hrows
    have hne : (A, b) ≠ sampleRowsEquiv n m (ZMod q) rows := fun h ↦
      hrows ((sampleRowsEquiv n m (ZMod q)).symm_apply_eq.mpr h).symm
    rw [ite_eq_right hne]

/-- Canonical prime-modulus Decision-LWE assumption from `CslibFrontier` (`main.tex:138-139`). -/
public abbrev PrimeDecisionLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  PrimeLWE.DecisionLWE n m q noise

/-- Canonical prime-modulus Search-LWE assumption from `CslibFrontier` (`main.tex:135-137`). -/
public abbrev PrimeSearchLWE (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) : Prop :=
  PrimeLWE.SearchLWE n m q noise

/-- Canonical power-of-two Decision-LWE assumption from `CslibFrontier` (`main.tex:139`). -/
public abbrev PowerTwoDecisionLWE (n m w : ℕ → ℕ)
    (noise : (κ : ℕ) → PMF (ZMod (2 ^ w κ))) : Prop :=
  Cslib.Crypto.DecisionLWE n m w noise

end Papers.arxiv_2311_03024
