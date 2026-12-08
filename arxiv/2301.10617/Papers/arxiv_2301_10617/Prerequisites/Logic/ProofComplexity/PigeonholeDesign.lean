module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Pigeonhole Polynomial Systems, Partial Restrictions, and the Razborov–Buss Design Theorem
This module develops the polynomial pigeonhole principle system $\neg\mathcal{PHP}_n$, partial
injective restrictions $\rho$, the isomorphism between $(\neg\mathcal{PHP}_n)^\rho$ and
$\neg\mathcal{PHP}_{n_\rho}$ (up to $0$), and a complete proof under standard Lean axioms of the
Razborov–Buss design existence theorem over arbitrary commutative rings and prime fields.

## Main declarations
- `ProofComplexity.phpColPoly`, `ProofComplexity.phpRowPoly`, `ProofComplexity.phpPigeonPoly`,
  `ProofComplexity.phpBoolPoly`, `ProofComplexity.negPHPRing`, `ProofComplexity.negPHP`,
  `ProofComplexity.phpBoolPoly_eq_linear_comb`,
  `ProofComplexity.negPHPRing_isUnsolvable`, `ProofComplexity.negPHPRing_totalDegree_le_two`,
  `ProofComplexity.negPHPRing_card_le`.
- `ProofComplexity.PartialInjection`, `ProofComplexity.PartialInjection.dom`,
  `ProofComplexity.PartialInjection.rng`, `ProofComplexity.PartialInjection.freeDom`,
  `ProofComplexity.PartialInjection.freeRng`, `ProofComplexity.PartialInjection.remSize`,
  `ProofComplexity.PartialInjection.restrictVar`, `ProofComplexity.PartialInjection.restrictPoly`,
  `ProofComplexity.PartialInjection.restrictedNegPHP`,
  `ProofComplexity.PartialInjection.freeDomEquiv`, `ProofComplexity.PartialInjection.freeRngEquiv`,
  `ProofComplexity.PartialInjection.freeVarEmbed`, `ProofComplexity.PartialInjection.embedPoly`,
  `ProofComplexity.PartialInjection.restrictPoly_embed`,
  `ProofComplexity.PartialInjection.mem_restrictedNegPHP_iff`,
  `ProofComplexity.exists_partialInjection_remSize`.
- `ProofComplexity.exists_negPHP_design_linearMap`,
  `ProofComplexity.exists_negPHP_half_design_linearMap`,
  `ProofComplexity.exists_restrictedNegPHP_design_linearMap`: Razborov–Buss
  degree-$\lfloor n/2 \rfloor$ design linear maps over any `CommRing R`. -/

@[expose] public section

namespace ProofComplexity

/-! ### Polynomial Pigeonhole System $\neg\mathcal{PHP}_n$ -/

section NegPHP

section CommRing
variable {R : Type*} [CommRing R] {n : ℕ}
private lemma totalDegree_X_le_one {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)
private lemma totalDegree_aeval_le {σ τ : Type*} (f : σ → MvPolynomial τ R)
    (hf : ∀ v : σ, (f v).totalDegree ≤ 1) (g : MvPolynomial σ R) :
    (MvPolynomial.aeval f g).totalDegree ≤ g.totalDegree := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans
    (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun v _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (m v) (hf v))

/-- Column collision polynomial $Q_{i_1, i_2; j} = X_{(i_1, j)} X_{(i_2, j)}$ forbidding two
pigeons $i_1, i_2$ from occupying the same hole $j$. -/
noncomputable def phpColPoly (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    MvPolynomial (Fin (n + 1) × Fin n) R := MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j)
theorem phpColPoly_def (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    phpColPoly (R := R) i₁ i₂ j = MvPolynomial.X (i₁, j) * MvPolynomial.X (i₂, j) := rfl
@[simp, grind =] theorem eval_phpColPoly (a : Fin (n + 1) × Fin n → R)
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    MvPolynomial.eval a (phpColPoly i₁ i₂ j) = a (i₁, j) * a (i₂, j) := by simp [phpColPoly]

/-- Row collision polynomial $Q_{i; j_1, j_2} = X_{(i, j_1)} X_{(i, j_2)}$ forbidding pigeon $i$
from occupying two holes $j_1, j_2$. -/
noncomputable def phpRowPoly (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    MvPolynomial (Fin (n + 1) × Fin n) R := MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂)
theorem phpRowPoly_def (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    phpRowPoly (R := R) i j₁ j₂ = MvPolynomial.X (i, j₁) * MvPolynomial.X (i, j₂) := rfl
@[simp, grind =] theorem eval_phpRowPoly (a : Fin (n + 1) × Fin n → R) (i : Fin (n + 1))
    (j₁ j₂ : Fin n) :
    MvPolynomial.eval a (phpRowPoly i j₁ j₂) = a (i, j₁) * a (i, j₂) := by simp [phpRowPoly]

/-- Pigeon totality polynomial $Q_i = 1 - \sum_{j \in \mathrm{Fin}\,n} X_{(i, j)}$ requiring
pigeon $i$ to occupy a hole. -/
noncomputable def phpPigeonPoly (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1) × Fin n) R := 1 - ∑ j : Fin n, MvPolynomial.X (i, j)
theorem phpPigeonPoly_def (i : Fin (n + 1)) :
    phpPigeonPoly (R := R) i = 1 - ∑ j : Fin n, MvPolynomial.X (i, j) := rfl
@[simp, grind =] theorem eval_phpPigeonPoly (a : Fin (n + 1) × Fin n → R) (i : Fin (n + 1)) :
    MvPolynomial.eval a (phpPigeonPoly i) = 1 - ∑ j : Fin n, a (i, j) := by
  simp [phpPigeonPoly, map_sum]

/-- Boolean axiom polynomial $X_{(i, j)}^2 - X_{(i, j)}$ for variable $(i, j)$. -/
noncomputable def phpBoolPoly (i : Fin (n + 1)) (j : Fin n) :
    MvPolynomial (Fin (n + 1) × Fin n) R := MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j)
theorem phpBoolPoly_def (i : Fin (n + 1)) (j : Fin n) :
    phpBoolPoly (R := R) i j = MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j) := rfl
@[simp, grind =] theorem eval_phpBoolPoly (a : Fin (n + 1) × Fin n → R) (i : Fin (n + 1))
    (j : Fin n) :
    MvPolynomial.eval a (phpBoolPoly i j) = a (i, j) ^ 2 - a (i, j) := by simp [phpBoolPoly]

/-- Algebraic identity expressing $X_{(i, j)}^2 - X_{(i, j)}$ as an explicit polynomial combination
of the row collision polynomials $Q_{i; j, k}$ ($k \neq j$) and the pigeon polynomial $Q_i$:
$$X_{(i, j)}^2 - X_{(i, j)} = -\sum_{k \neq j} Q_{i; j, k} - X_{(i, j)} Q_i.$$ -/
theorem phpBoolPoly_eq_linear_comb (i : Fin (n + 1)) (j : Fin n) :
    MvPolynomial.X (i, j) ^ 2 - MvPolynomial.X (i, j) =
      -∑ k ∈ Finset.univ.erase j, phpRowPoly (R := R) i j k -
        MvPolynomial.X (i, j) * phpPigeonPoly (R := R) i := by
  rw [phpPigeonPoly, mul_sub, mul_one, Finset.mul_sum]
  have hsplit : (∑ k : Fin n, MvPolynomial.X (i, j) * MvPolynomial.X (i, k) :
        MvPolynomial (Fin (n + 1) × Fin n) R) = MvPolynomial.X (i, j) * MvPolynomial.X (i, j) +
      ∑ k ∈ Finset.univ.erase j, MvPolynomial.X (i, j) * MvPolynomial.X (i, k) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  simp only [phpRowPoly]; rw [hsplit]; ring

/-- Restated Boolean algebraic identity in terms of `phpBoolPoly i j`. -/
theorem phpBoolPoly_eq_neg_sum_sub_mul (i : Fin (n + 1)) (j : Fin n) :
    phpBoolPoly (R := R) i j =
      -∑ k ∈ Finset.univ.erase j, phpRowPoly (R := R) i j k -
        MvPolynomial.X (i, j) * phpPigeonPoly (R := R) i :=
  phpBoolPoly_eq_linear_comb i j

end CommRing

/-- Finite polynomial system $\neg\mathcal{PHP}_n$ over a commutative ring `R`, consisting of:
- column collision axioms $Q_{i_1, i_2; j}$ for $i_1 \neq i_2$ and $j \in \mathrm{Fin}\,n$,
- row collision axioms $Q_{i; j_1, j_2}$ for $i \in \mathrm{Fin}(n + 1)$ and $j_1 \neq j_2$,
- pigeon totality axioms $Q_i$ for $i \in \mathrm{Fin}(n + 1)$, and
- Boolean axioms $X_{(i, j)}^2 - X_{(i, j)}$ for $(i, j)$ in
  $\mathrm{Fin}(n + 1) \times \mathrm{Fin}\,n$. -/
noncomputable def negPHPRing (R : Type*) [CommRing R] (n : ℕ) :
    Finset (MvPolynomial (Fin (n + 1) × Fin n) R) :=
  @Multiset.toFinset (MvPolynomial (Fin (n + 1) × Fin n) R) (Classical.decEq _)
    (((((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Fin n)).filter
          fun t ↦ t.1 ≠ t.2.1).val.map fun t ↦ phpColPoly t.1 t.2.1 t.2.2) +
      (((Finset.univ : Finset (Fin (n + 1) × Fin n × Fin n)).filter
          fun t ↦ t.2.1 ≠ t.2.2).val.map fun t ↦ phpRowPoly t.1 t.2.1 t.2.2)) +
      (((Finset.univ : Finset (Fin (n + 1))).val.map phpPigeonPoly) +
        ((Finset.univ : Finset (Fin (n + 1) × Fin n)).val.map fun v ↦ phpBoolPoly v.1 v.2)))

/-- Finite polynomial system $\neg\mathcal{PHP}_n$ over $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def negPHP (p n : ℕ) :
    Finset (MvPolynomial (Fin (n + 1) × Fin n) (ZMod p)) :=
  negPHPRing (ZMod p) n
theorem negPHP_def (p n : ℕ) : negPHP p n = negPHPRing (ZMod p) n := rfl

section Membership

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Case decomposition for membership in `negPHPRing R n`. -/
theorem mem_negPHPRing_iff {f : MvPolynomial (Fin (n + 1) × Fin n) R} :
    f ∈ negPHPRing R n ↔
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ ≠ i₂ ∧ f = phpColPoly i₁ i₂ j) ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ f = phpRowPoly i j₁ j₂) ∨
      (∃ i : Fin (n + 1), f = phpPigeonPoly i) ∨
      (∃ i : Fin (n + 1), ∃ j : Fin n, f = phpBoolPoly i j) := by
  unfold negPHPRing
  rw [@Multiset.mem_toFinset _ (Classical.decEq _)]
  simp only [Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((⟨⟨i₁, i₂, j⟩, hi, rfl⟩ | ⟨⟨i, j₁, j₂⟩, hj, rfl⟩) | (⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩))
    · exact Or.inl ⟨i₁, i₂, j, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j₁, j₂, hj, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))
  · rintro (⟨i₁, i₂, j, hi, rfl⟩ | ⟨i, j₁, j₂, hj, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl (Or.inl ⟨(i₁, i₂, j), hi, rfl⟩)
    · exact Or.inl (Or.inr ⟨(i, j₁, j₂), hj, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨(i, j), rfl⟩)

/-- Column collision polynomial belongs to `negPHPRing R n` whenever `i₁ ≠ i₂`. -/
theorem phpColPoly_mem_negPHPRing {i₁ i₂ : Fin (n + 1)} (hi : i₁ ≠ i₂) (j : Fin n) :
    phpColPoly i₁ i₂ j ∈ negPHPRing R n := mem_negPHPRing_iff.mpr (Or.inl ⟨i₁, i₂, j, hi, rfl⟩)
/-- Row collision polynomial belongs to `negPHPRing R n` whenever `j₁ ≠ j₂`. -/
theorem phpRowPoly_mem_negPHPRing (i : Fin (n + 1)) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    phpRowPoly i j₁ j₂ ∈ negPHPRing R n :=
  mem_negPHPRing_iff.mpr (Or.inr (Or.inl ⟨i, j₁, j₂, hj, rfl⟩))
@[simp] theorem phpPigeonPoly_mem_negPHPRing (i : Fin (n + 1)) :
    phpPigeonPoly i ∈ negPHPRing R n :=
  mem_negPHPRing_iff.mpr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
@[simp] theorem phpBoolPoly_mem_negPHPRing (i : Fin (n + 1)) (j : Fin n) :
    phpBoolPoly i j ∈ negPHPRing R n :=
  mem_negPHPRing_iff.mpr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩)))

/-- Every polynomial in `negPHPRing R n` has total degree at most `2`. -/
theorem negPHPRing_totalDegree_le_two {f : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hf : f ∈ negPHPRing R n) : f.totalDegree ≤ 2 := by
  rcases mem_negPHPRing_iff.mp hf with
    ⟨i₁, i₂, j, _, rfl⟩ | ⟨i, j₁, j₂, _, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))
  · rw [phpPigeonPoly, sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      totalDegree_X_le_one (i, j)).trans (by omega)
  · rw [phpBoolPoly, sub_eq_add_neg]; have hX := totalDegree_X_le_one (R := R) (i, j)
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_pow _ _).trans (by omega)) ?_)
    rw [MvPolynomial.totalDegree_neg]; omega

end Membership

/-- Explicit cubic polynomial bound on the number of polynomials in `negPHPRing R n`:
`|(negPHPRing R n)| ≤ (n + 1)^2 * n + (n + 1) * n^2 + (n + 1) + (n + 1) * n`. -/
theorem negPHPRing_card_le (R : Type*) [CommRing R] (n : ℕ) :
    (negPHPRing R n).card ≤ (n + 1) ^ 2 * n + (n + 1) * n ^ 2 + (n + 1) + (n + 1) * n := by
  unfold negPHPRing; refine (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans ?_
  simp only [Multiset.card_add, Multiset.card_map, ← Finset.card_def]
  have h1 : ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Fin n)).filter
      fun t ↦ t.1 ≠ t.2.1).card ≤ (n + 1) ^ 2 * n :=
    (Finset.card_filter_le _ _).trans (by simp [sq, Nat.mul_assoc])
  have h2 : ((Finset.univ : Finset (Fin (n + 1) × Fin n × Fin n)).filter
      fun t ↦ t.2.1 ≠ t.2.2).card ≤ (n + 1) * n ^ 2 :=
    (Finset.card_filter_le _ _).trans (by simp [sq])
  have h3 : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  have h4 : (Finset.univ : Finset (Fin (n + 1) × Fin n)).card = (n + 1) * n := by simp
  omega

/-- Unsolvability of $\neg\mathcal{PHP}_n$: over any nontrivial commutative ring `R`, no assignment
`a : Fin (n + 1) × Fin n → R` makes every polynomial in `negPHPRing R n` vanish. -/
theorem negPHPRing_isUnsolvable (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    ¬ ∃ a : Fin (n + 1) × Fin n → R, ∀ f ∈ negPHPRing R n, MvPolynomial.eval a f = 0 := by
  rintro ⟨a, ha⟩; obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let φ : R →+* R ⧸ M := Ideal.Quotient.mk M; let _ : Field (R ⧸ M) := Ideal.Quotient.field M
  let b : Fin (n + 1) × Fin n → R ⧸ M := fun v ↦ φ (a v)
  have hcol : ∀ {i₁ i₂ : Fin (n + 1)} (_ : i₁ ≠ i₂) (j : Fin n), b (i₁, j) * b (i₂, j) = 0 :=
    fun hi j ↦ by simpa [b, map_mul] using congrArg φ (ha _ (phpColPoly_mem_negPHPRing hi j))
  have hpig : ∀ i : Fin (n + 1), ∑ j : Fin n, b (i, j) = 1 := fun i ↦ by
    have h0 := congrArg φ (ha _ (phpPigeonPoly_mem_negPHPRing i))
    simp only [eval_phpPigeonPoly, map_sub, map_one, map_sum, map_zero] at h0
    exact (sub_eq_zero.mp h0).symm
  have hex : ∀ i : Fin (n + 1), ∃ j : Fin n, b (i, j) ≠ 0 := fun i ↦ by
    by_contra h; push Not at h; have h1 := hpig i
    rw [Finset.sum_eq_zero fun j _ ↦ h j] at h1; exact zero_ne_one h1
  choose g hg using hex
  have hinj : Function.Injective g := fun i₁ i₂ heq ↦ by
    by_contra hne; rcases mul_eq_zero.mp (hcol hne (g i₁)) with h1 | h2
    · exact hg i₁ h1
    · exact hg i₂ (heq ▸ h2)
  have hle := Fintype.card_le_of_injective g hinj; simp only [Fintype.card_fin] at hle; omega

end NegPHP

/-! ### Partial Injective Restrictions $\rho$ and $(\neg\mathcal{PHP}_n)^\rho$ -/

section Restrictions

/-- A partial injective map $\rho : \subseteq \mathrm{Fin}(n + 1) \to \mathrm{Fin}\,n$ assigning a
subset of pigeons injectively to holes. -/
@[ext]
structure PartialInjection (n : ℕ) where
  /-- Partial hole assignment (`some j` when pigeon `i` is mapped to hole `j`, `none` otherwise). -/
  toFun : Fin (n + 1) → Option (Fin n)
  /-- Injectivity on assigned pigeons: distinct pigeons never share an assigned hole. -/
  inj' : ∀ i₁ i₂ : Fin (n + 1), ∀ j : Fin n, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

namespace PartialInjection

section Combinatorics

variable {n : ℕ} (ρ : PartialInjection n)

/-- Domain $\mathrm{dom}(\rho) = \{ i \in \mathrm{Fin}(n + 1) \mid \rho(i) \neq \mathrm{none} \}$.
-/
def dom : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ (ρ.toFun i).isSome
theorem dom_def : ρ.dom = Finset.univ.filter fun i ↦ (ρ.toFun i).isSome := rfl
@[simp, grind =] theorem mem_dom_iff {i : Fin (n + 1)} :
    i ∈ ρ.dom ↔ (ρ.toFun i).isSome := by simp [dom]

/-- Range $\mathrm{rng}(\rho) =
  \{ j \in \mathrm{Fin}\,n \mid \exists i, \rho(i) = \mathrm{some}\,j \}$. -/
def rng : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ i : Fin (n + 1), ρ.toFun i = some j
theorem rng_def : ρ.rng = Finset.univ.filter fun j ↦ ∃ i : Fin (n + 1), ρ.toFun i = some j := rfl
@[simp, grind =] theorem mem_rng_iff {j : Fin n} :
    j ∈ ρ.rng ↔ ∃ i : Fin (n + 1), ρ.toFun i = some j := by simp [rng]

/-- Unassigned pigeons $D^\rho = \mathrm{Fin}(n + 1) \setminus \mathrm{dom}(\rho)$. -/
def freeDom : Finset (Fin (n + 1)) := Finset.univ \ ρ.dom
theorem freeDom_def : ρ.freeDom = Finset.univ \ ρ.dom := rfl
@[simp, grind =] theorem mem_freeDom_iff {i : Fin (n + 1)} :
    i ∈ ρ.freeDom ↔ ρ.toFun i = none := by simp [freeDom, Option.isSome_iff_ne_none]
/-- Complement characterization of `freeDom`: `i ∉ ρ.dom ↔ i ∈ ρ.freeDom`. -/
theorem not_mem_dom_iff_mem_freeDom {i : Fin (n + 1)} :
    i ∉ ρ.dom ↔ i ∈ ρ.freeDom := by simp [freeDom]

/-- Unassigned holes $R^\rho = \mathrm{Fin}\,n \setminus \mathrm{rng}(\rho)$. -/
def freeRng : Finset (Fin n) := Finset.univ \ ρ.rng
theorem freeRng_def : ρ.freeRng = Finset.univ \ ρ.rng := rfl
@[simp, grind =] theorem mem_freeRng_iff {j : Fin n} :
    j ∈ ρ.freeRng ↔ ∀ i : Fin (n + 1), ρ.toFun i ≠ some j := by simp [freeRng]
/-- Complement characterization of `freeRng`: `j ∉ ρ.rng ↔ j ∈ ρ.freeRng`. -/
theorem not_mem_rng_iff_mem_freeRng {j : Fin n} :
    j ∉ ρ.rng ↔ j ∈ ρ.freeRng := by simp [freeRng]

/-- Residual hole count $n_\rho = |R^\rho|$. -/
def remSize : ℕ := ρ.freeRng.card
theorem remSize_def : ρ.remSize = ρ.freeRng.card := rfl

/-- `ρ` establishes a bijection between `ρ.dom` and `ρ.rng`, so `ρ.rng.card = ρ.dom.card`. -/
theorem card_rng_eq_card_dom : ρ.rng.card = ρ.dom.card := by
  symm; refine Finset.card_bij (fun i hi ↦ (ρ.toFun i).get (ρ.mem_dom_iff.mp hi)) ?_ ?_ ?_
  · exact fun i hi ↦ ρ.mem_rng_iff.mpr ⟨i, (Option.some_get (ρ.mem_dom_iff.mp hi)).symm⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (Option.some_get (ρ.mem_dom_iff.mp hi₁)).symm
    have h2 := (Option.some_get (ρ.mem_dom_iff.mp hi₂)).symm
    rw [← heq] at h2; exact ρ.inj' i₁ i₂ _ h1 h2
  · intro j hj; rcases ρ.mem_rng_iff.mp hj with ⟨i, hi⟩; exact ⟨i, by simp [hi], by simp [hi]⟩

/-- The matched domain of `ρ` has cardinality at most `n`. -/
theorem card_dom_le : ρ.dom.card ≤ n := by
  rw [← ρ.card_rng_eq_card_dom]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Residual hole count identity $n_\rho = n - |\mathrm{dom}(\rho)|$. -/
theorem remSize_eq : ρ.remSize = n - ρ.dom.card := by
  rw [remSize, freeRng, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Fintype.card_fin, ρ.card_rng_eq_card_dom]

/-- Unassigned pigeon count identity $|D^\rho| = n_\rho + 1$. -/
theorem card_freeDom : ρ.freeDom.card = ρ.remSize + 1 := by
  have hle := ρ.card_dom_le
  rw [freeDom, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    ρ.remSize_eq]; omega

/-- Canonical order-preserving equivalence $\mathrm{Fin}(n_\rho + 1) \simeq D^\rho$. -/
def freeDomEquiv : Fin (ρ.remSize + 1) ≃ ρ.freeDom :=
  (ρ.freeDom.orderIsoOfFin ρ.card_freeDom).toEquiv
/-- Canonical order-preserving equivalence $\mathrm{Fin}\,n_\rho \simeq R^\rho$. -/
def freeRngEquiv : Fin ρ.remSize ≃ ρ.freeRng := (ρ.freeRng.orderIsoOfFin rfl).toEquiv

/-- Injective variable embedding `(Fin (n_ρ + 1) × Fin n_ρ) → (Fin (n + 1) × Fin n)` mapping
residual coordinates onto `D^ρ × R^ρ`. -/
def freeVarEmbed (v : Fin (ρ.remSize + 1) × Fin ρ.remSize) : Fin (n + 1) × Fin n :=
  ((ρ.freeDomEquiv v.1).1, (ρ.freeRngEquiv v.2).1)

/-- Injectivity of the residual variable embedding `ρ.freeVarEmbed`. -/
theorem freeVarEmbed_injective : Function.Injective ρ.freeVarEmbed := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [freeVarEmbed, Prod.mk.injEq, Subtype.val_inj] at h
  exact Prod.ext (ρ.freeDomEquiv.injective h.1) (ρ.freeRngEquiv.injective h.2)

/-- First coordinate of `ρ.freeVarEmbed v` lies in `ρ.freeDom`. -/
theorem fst_freeVarEmbed_mem_freeDom (v : Fin (ρ.remSize + 1) × Fin ρ.remSize) :
    (ρ.freeVarEmbed v).1 ∈ ρ.freeDom := (ρ.freeDomEquiv v.1).2
/-- Second coordinate of `ρ.freeVarEmbed v` lies in `ρ.freeRng`. -/
theorem snd_freeVarEmbed_mem_freeRng (v : Fin (ρ.remSize + 1) × Fin ρ.remSize) :
    (ρ.freeVarEmbed v).2 ∈ ρ.freeRng := (ρ.freeRngEquiv v.2).2

end Combinatorics

section Polynomials

variable {R : Type*} [CommRing R] {n : ℕ} (ρ : PartialInjection n)

/-- Partial variable restriction $x_{i, j}^\rho$:
`1` if `ρ.toFun i = some j`, `0` if `i ∈ ρ.dom` or `j ∈ ρ.rng` (and `ρ.toFun i ≠ some j`),
and `X (i, j)` on `D^ρ × R^ρ`. -/
noncomputable def restrictVar (v : Fin (n + 1) × Fin n) :
    MvPolynomial (Fin (n + 1) × Fin n) R :=
  if ρ.toFun v.1 = some v.2 then 1 else if v.1 ∈ ρ.dom then 0
  else if v.2 ∈ ρ.rng then 0 else MvPolynomial.X v
theorem restrictVar_def (v : Fin (n + 1) × Fin n) :
    ρ.restrictVar (R := R) v =
      if ρ.toFun v.1 = some v.2 then 1 else if v.1 ∈ ρ.dom then 0
      else if v.2 ∈ ρ.rng then 0 else MvPolynomial.X v := rfl
@[simp, grind =] theorem restrictVar_of_eq_some {i : Fin (n + 1)} {j : Fin n}
    (h : ρ.toFun i = some j) : ρ.restrictVar (R := R) (i, j) = 1 := by simp [restrictVar, h]
/-- Variable restriction vanishes when pigeon `i` is matched to a different hole than `j`. -/
theorem restrictVar_of_mem_dom_of_ne {i : Fin (n + 1)} {j : Fin n}
    (hdom : i ∈ ρ.dom) (hne : ρ.toFun i ≠ some j) :
    ρ.restrictVar (R := R) (i, j) = 0 := by simp [restrictVar, hne, hdom]
/-- Variable restriction vanishes when hole `j` is matched to a different pigeon than `i`. -/
theorem restrictVar_of_mem_rng_of_ne {i : Fin (n + 1)} {j : Fin n}
    (hrng : j ∈ ρ.rng) (hne : ρ.toFun i ≠ some j) :
    ρ.restrictVar (R := R) (i, j) = 0 := by
  by_cases hdom : i ∈ ρ.dom <;> simp [restrictVar, hne, hdom, hrng]
@[simp, grind =] theorem restrictVar_of_mem_free {i : Fin (n + 1)} {j : Fin n}
    (hi : i ∈ ρ.freeDom) (hj : j ∈ ρ.freeRng) :
    ρ.restrictVar (R := R) (i, j) = MvPolynomial.X (i, j) := by
  simp [restrictVar, ρ.mem_freeRng_iff.mp hj i, ρ.not_mem_dom_iff_mem_freeDom.mpr hi,
    ρ.not_mem_rng_iff_mem_freeRng.mpr hj]

/-- Over a nontrivial commutative ring, $x_{i, j}^\rho = X_{(i, j)}$ iff
$(i, j) \in D^\rho \times R^\rho$. -/
theorem restrictVar_eq_X_iff [Nontrivial R] {i : Fin (n + 1)} {j : Fin n} :
    ρ.restrictVar (R := R) (i, j) = MvPolynomial.X (i, j) ↔
      i ∈ ρ.freeDom ∧ j ∈ ρ.freeRng := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ ρ.restrictVar_of_mem_free hi hj⟩
  have hX1 : (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin n) R) ≠ 1 := fun heq ↦ by
    have hc := congrArg (MvPolynomial.eval (0 : Fin (n + 1) × Fin n → R)) heq; simp at hc
  have hX0 : (MvPolynomial.X (i, j) : MvPolynomial (Fin (n + 1) × Fin n) R) ≠ 0 :=
    MvPolynomial.X_ne_zero (i, j)
  by_cases h1 : ρ.toFun i = some j
  · exact False.elim (hX1 (h.symm.trans (ρ.restrictVar_of_eq_some h1)))
  · by_cases hdom : i ∈ ρ.dom
    · exact False.elim (hX0 (h.symm.trans (ρ.restrictVar_of_mem_dom_of_ne hdom h1)))
    · by_cases hrng : j ∈ ρ.rng
      · exact False.elim (hX0 (h.symm.trans (ρ.restrictVar_of_mem_rng_of_ne hrng h1)))
      · exact ⟨ρ.not_mem_dom_iff_mem_freeDom.mp hdom, ρ.not_mem_rng_iff_mem_freeRng.mp hrng⟩

/-- Every restricted variable polynomial `ρ.restrictVar v` has total degree at most `1`. -/
theorem totalDegree_restrictVar_le (v : Fin (n + 1) × Fin n) :
    (ρ.restrictVar (R := R) v).totalDegree ≤ 1 := by
  simp only [restrictVar]; split_ifs <;> simp [totalDegree_X_le_one (R := R)]

/-- Algebra endomorphism $g \mapsto g^\rho$ applying the partial restriction $\rho$ to every
variable of `g`. -/
noncomputable def restrictPoly :
    MvPolynomial (Fin (n + 1) × Fin n) R →ₐ[R] MvPolynomial (Fin (n + 1) × Fin n) R :=
  MvPolynomial.aeval ρ.restrictVar
theorem restrictPoly_def : ρ.restrictPoly (R := R) = MvPolynomial.aeval ρ.restrictVar := rfl
@[simp, grind =] theorem restrictPoly_X (v : Fin (n + 1) × Fin n) :
    ρ.restrictPoly (R := R) (MvPolynomial.X v) = ρ.restrictVar v :=
  MvPolynomial.aeval_X ρ.restrictVar v
/-- Constant polynomials are fixed by `ρ.restrictPoly`. -/
@[grind =] theorem restrictPoly_C (c : R) :
    ρ.restrictPoly (R := R) (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C ρ.restrictVar c

/-- Applying a partial restriction $\rho$ never increases the total degree of a polynomial. -/
theorem totalDegree_restrictPoly_le (g : MvPolynomial (Fin (n + 1) × Fin n) R) :
    (ρ.restrictPoly g).totalDegree ≤ g.totalDegree :=
  totalDegree_aeval_le (ρ.restrictVar (R := R)) (ρ.totalDegree_restrictVar_le (R := R)) g

/-- Restricted polynomial system $(\neg\mathcal{PHP}_n)^\rho$. -/
noncomputable def restrictedNegPHP : Finset (MvPolynomial (Fin (n + 1) × Fin n) R) :=
  @Finset.image _ _ (Classical.decEq _) ρ.restrictPoly (negPHPRing R n)
/-- Image-membership characterization of `ρ.restrictedNegPHP`. -/
theorem mem_restrictedNegPHP_image_iff {f : MvPolynomial (Fin (n + 1) × Fin n) R} :
    f ∈ ρ.restrictedNegPHP ↔ ∃ g ∈ negPHPRing R n, ρ.restrictPoly g = f :=
  @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Polynomial algebra homomorphism renaming residual variables `(Fin (n_ρ + 1) × Fin n_ρ)` onto
the free variables `D^ρ × R^ρ` inside `Fin (n + 1) × Fin n`. -/
noncomputable def embedPoly :
    MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R →ₐ[R]
      MvPolynomial (Fin (n + 1) × Fin n) R := MvPolynomial.rename ρ.freeVarEmbed
theorem embedPoly_def : ρ.embedPoly (R := R) = MvPolynomial.rename ρ.freeVarEmbed := rfl
@[simp, grind =] theorem embedPoly_X (v : Fin (ρ.remSize + 1) × Fin ρ.remSize) :
    ρ.embedPoly (R := R) (MvPolynomial.X v) = MvPolynomial.X (ρ.freeVarEmbed v) :=
  MvPolynomial.rename_X ρ.freeVarEmbed v

/-- `ρ.restrictPoly` fixes every polynomial in the image of `ρ.embedPoly`. -/
@[simp, grind =] theorem restrictPoly_embed
    (h : MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R) :
    ρ.restrictPoly (ρ.embedPoly h) = ρ.embedPoly h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [embedPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, embedPoly_X, restrictPoly_X]
    exact congrArg (ρ.embedPoly p * ·)
      (ρ.restrictVar_of_mem_free (ρ.fst_freeVarEmbed_mem_freeDom v)
        (ρ.snd_freeVarEmbed_mem_freeRng v))

/-- Embedding residual polynomials into `Fin (n + 1) × Fin n` preserves degree upper bounds. -/
theorem totalDegree_embedPoly_le (h : MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R) :
    (ρ.embedPoly h).totalDegree ≤ h.totalDegree :=
  MvPolynomial.totalDegree_rename_le ρ.freeVarEmbed h

private lemma sum_restrictVar_free (i : Fin (ρ.remSize + 1)) :
    (∑ j' : Fin n, ρ.restrictVar (R := R) ((ρ.freeDomEquiv i).1, j')) =
      ∑ j : Fin ρ.remSize, MvPolynomial.X (ρ.freeVarEmbed (i, j)) := by
  let i' := (ρ.freeDomEquiv i).1; have hi' : i' ∈ ρ.freeDom := (ρ.freeDomEquiv i).2
  have h1 : (∑ j' : Fin n, ρ.restrictVar (R := R) (i', j')) =
      ∑ j' ∈ ρ.freeRng, MvPolynomial.X (i', j') := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j' _ hj' ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun j' hj' ↦ ρ.restrictVar_of_mem_free hi' hj')
    have hrng : j' ∈ ρ.rng := by by_contra hnr; exact hj' (ρ.not_mem_rng_iff_mem_freeRng.mp hnr)
    exact ρ.restrictVar_of_mem_rng_of_ne hrng (by rw [ρ.mem_freeDom_iff.mp hi']; simp)
  exact h1.trans (Finset.sum_bij (fun j _ ↦ (ρ.freeRngEquiv j).1) (fun j _ ↦ (ρ.freeRngEquiv j).2)
    (fun j₁ _ j₂ _ heq ↦ ρ.freeRngEquiv.injective (Subtype.ext heq))
    (fun j' hj' ↦ ⟨ρ.freeRngEquiv.symm ⟨j', hj'⟩, Finset.mem_univ _, by simp⟩)
    (fun j _ ↦ by simp [freeVarEmbed, i'])).symm

/-- Every `ρ.embedPoly h` for `h ∈ negPHPRing R ρ.remSize` lies in `ρ.restrictedNegPHP`. -/
theorem embedPoly_mem_restrictedNegPHP {h : MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R}
    (hh : h ∈ negPHPRing R ρ.remSize) : ρ.embedPoly h ∈ ρ.restrictedNegPHP := by
  rw [mem_restrictedNegPHP_image_iff]
  rcases mem_negPHPRing_iff.mp hh with
    ⟨i₁, i₂, j, hi, rfl⟩ | ⟨i, j₁, j₂, hj, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · have hi' : (ρ.freeDomEquiv i₁).1 ≠ (ρ.freeDomEquiv i₂).1 :=
      fun heq ↦ hi (ρ.freeDomEquiv.injective (Subtype.ext heq))
    exact ⟨phpColPoly _ _ (ρ.freeRngEquiv j).1, phpColPoly_mem_negPHPRing hi' _, by
      simp [phpColPoly, embedPoly, freeVarEmbed,
        (ρ.freeDomEquiv i₁).2, (ρ.freeDomEquiv i₂).2, (ρ.freeRngEquiv j).2]⟩
  · have hj' : (ρ.freeRngEquiv j₁).1 ≠ (ρ.freeRngEquiv j₂).1 :=
      fun heq ↦ hj (ρ.freeRngEquiv.injective (Subtype.ext heq))
    exact ⟨phpRowPoly (ρ.freeDomEquiv i).1 _ _, phpRowPoly_mem_negPHPRing _ hj', by
      simp [phpRowPoly, embedPoly, freeVarEmbed,
        (ρ.freeDomEquiv i).2, (ρ.freeRngEquiv j₁).2, (ρ.freeRngEquiv j₂).2]⟩
  · exact ⟨phpPigeonPoly (ρ.freeDomEquiv i).1, phpPigeonPoly_mem_negPHPRing _, by
      simp [phpPigeonPoly, map_sub, map_one, map_sum, ρ.sum_restrictVar_free i]⟩
  · exact ⟨phpBoolPoly (ρ.freeDomEquiv i).1 (ρ.freeRngEquiv j).1,
      phpBoolPoly_mem_negPHPRing _ _, by
      simp [phpBoolPoly, embedPoly, freeVarEmbed, (ρ.freeDomEquiv i).2, (ρ.freeRngEquiv j).2]⟩

private lemma restrictVar_eq_zero_or_free (i : Fin (n + 1)) (j : Fin n) (hne : ρ.toFun i ≠ some j) :
    ρ.restrictVar (R := R) (i, j) = 0 ∨ (i ∈ ρ.freeDom ∧ j ∈ ρ.freeRng) := by
  by_cases hdom : i ∈ ρ.dom
  · exact Or.inl (ρ.restrictVar_of_mem_dom_of_ne hdom hne)
  · by_cases hrng : j ∈ ρ.rng
    · exact Or.inl (ρ.restrictVar_of_mem_rng_of_ne hrng hne)
    · exact Or.inr ⟨ρ.not_mem_dom_iff_mem_freeDom.mp hdom, ρ.not_mem_rng_iff_mem_freeRng.mp hrng⟩

/-- Every element of `ρ.restrictedNegPHP` is either `0` or `ρ.embedPoly h` for some
`h ∈ negPHPRing R ρ.remSize`. -/
theorem mem_restrictedNegPHP_iff {f : MvPolynomial (Fin (n + 1) × Fin n) R}
    (hf : f ∈ ρ.restrictedNegPHP) :
    f = 0 ∨ ∃ h ∈ negPHPRing R ρ.remSize, f = ρ.embedPoly h := by
  rcases (ρ.mem_restrictedNegPHP_image_iff).mp hf with ⟨g, hg, rfl⟩
  rcases mem_negPHPRing_iff.mp hg with
    ⟨i₁, i₂, j, hi, rfl⟩ | ⟨i, j₁, j₂, hj, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
  · by_cases h1 : ρ.toFun i₁ = some j
    · have hne2 : ρ.toFun i₂ ≠ some j := fun h2 ↦ hi (ρ.inj' i₁ i₂ j h1 h2)
      exact Or.inl (by simp [phpColPoly, map_mul,
        ρ.restrictVar_of_mem_rng_of_ne (ρ.mem_rng_iff.mpr ⟨i₁, h1⟩) hne2])
    · rcases ρ.restrictVar_eq_zero_or_free (R := R) i₁ j h1 with hz1 | ⟨hi1_f, hj_f⟩
      · exact Or.inl (by simp [phpColPoly, map_mul, hz1])
      · rcases ρ.restrictVar_eq_zero_or_free (R := R) i₂ j (ρ.mem_freeRng_iff.mp hj_f i₂) with
          hz2 | ⟨hi2_f, _⟩
        · exact Or.inl (by simp [phpColPoly, map_mul, hz2])
        · let u₁ := ρ.freeDomEquiv.symm ⟨i₁, hi1_f⟩; let u₂ := ρ.freeDomEquiv.symm ⟨i₂, hi2_f⟩
          let v := ρ.freeRngEquiv.symm ⟨j, hj_f⟩
          have hu : u₁ ≠ u₂ := fun heq ↦ hi (by
            simpa [u₁, u₂] using congrArg (fun x ↦ (ρ.freeDomEquiv x).1) heq)
          exact Or.inr ⟨phpColPoly u₁ u₂ v, phpColPoly_mem_negPHPRing hu v, by
            simp [phpColPoly, embedPoly, freeVarEmbed, u₁, u₂, v, hi1_f, hi2_f, hj_f]⟩
  · by_cases h1 : ρ.toFun i = some j₁
    · have hne2 : ρ.toFun i ≠ some j₂ := by rw [h1]; exact (Option.some_injective _).ne hj
      exact Or.inl (by simp [phpRowPoly, map_mul,
        ρ.restrictVar_of_mem_dom_of_ne (by simp [h1]) hne2])
    · rcases ρ.restrictVar_eq_zero_or_free (R := R) i j₁ h1 with hz1 | ⟨hi_f, hj1_f⟩
      · exact Or.inl (by simp [phpRowPoly, map_mul, hz1])
      · have hne2 : ρ.toFun i ≠ some j₂ := by rw [ρ.mem_freeDom_iff.mp hi_f]; simp
        rcases ρ.restrictVar_eq_zero_or_free (R := R) i j₂ hne2 with hz2 | ⟨_, hj2_f⟩
        · exact Or.inl (by simp [phpRowPoly, map_mul, hz2])
        · let u := ρ.freeDomEquiv.symm ⟨i, hi_f⟩
          let v₁ := ρ.freeRngEquiv.symm ⟨j₁, hj1_f⟩; let v₂ := ρ.freeRngEquiv.symm ⟨j₂, hj2_f⟩
          have hv : v₁ ≠ v₂ := fun heq ↦ hj (by
            simpa [v₁, v₂] using congrArg (fun x ↦ (ρ.freeRngEquiv x).1) heq)
          exact Or.inr ⟨phpRowPoly u v₁ v₂, phpRowPoly_mem_negPHPRing u hv, by
            simp [phpRowPoly, embedPoly, freeVarEmbed, u, v₁, v₂, hi_f, hj1_f, hj2_f]⟩
  · by_cases hdom : i ∈ ρ.dom
    · rcases Option.isSome_iff_exists.mp (ρ.mem_dom_iff.mp hdom) with ⟨j₀, hj₀⟩
      left; simp only [phpPigeonPoly, map_sub, map_one, map_sum, restrictPoly_X]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ρ.restrictVar_of_eq_some hj₀,
        Finset.sum_eq_zero fun j hj ↦ ρ.restrictVar_of_mem_dom_of_ne hdom
          (by rw [hj₀]; simp [(Finset.mem_erase.mp hj).1.symm]), add_zero, sub_self]
    · have hi_f : i ∈ ρ.freeDom := ρ.not_mem_dom_iff_mem_freeDom.mp hdom
      let u := ρ.freeDomEquiv.symm ⟨i, hi_f⟩
      have hu_eq : (ρ.freeDomEquiv u).1 = i := by simp [u]
      refine Or.inr ⟨phpPigeonPoly u, phpPigeonPoly_mem_negPHPRing u, ?_⟩
      simp only [phpPigeonPoly, map_sub, map_one, map_sum, restrictPoly_X, embedPoly_X]
      rw [← hu_eq, ρ.sum_restrictVar_free u]
  · by_cases h1 : ρ.toFun i = some j
    · exact Or.inl (by simp [phpBoolPoly, h1])
    · rcases ρ.restrictVar_eq_zero_or_free (R := R) i j h1 with hz | ⟨hi_f, hj_f⟩
      · exact Or.inl (by simp [phpBoolPoly, hz])
      · let u := ρ.freeDomEquiv.symm ⟨i, hi_f⟩; let v := ρ.freeRngEquiv.symm ⟨j, hj_f⟩
        exact Or.inr ⟨phpBoolPoly u v, phpBoolPoly_mem_negPHPRing u v, by
          simp [phpBoolPoly, embedPoly, freeVarEmbed, u, v, hi_f, hj_f]⟩

end Polynomials

end PartialInjection

/-- Intended-domain witness: for every residual size `k ≤ n`, there exists a `PartialInjection n`
with `ρ.remSize = k` (assigning the first `n - k` pigeons to the first `n - k` holes). -/
theorem exists_partialInjection_remSize {n k : ℕ} (hk : k ≤ n) :
    ∃ ρ : PartialInjection n, ρ.remSize = k := by
  let ρ : PartialInjection n :=
    { toFun := fun i ↦ if hi : i.1 < n - k then some ⟨i.1, by omega⟩ else none
      inj' := fun i₁ i₂ j h1 h2 ↦ by
        split_ifs at h1 h2
        simp only [Option.some.injEq] at h1 h2
        exact Fin.ext (by simpa only [Fin.mk.injEq] using h1.trans h2.symm) }
  refine ⟨ρ, ?_⟩
  have hdom : ρ.dom = Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n - k) := by
    ext i; simp only [PartialInjection.mem_dom_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, ρ]; split_ifs with hi <;> simp [hi]
  have hcard : (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < n - k)).card =
      (Finset.univ : Finset (Fin (n - k))).card :=
    Finset.card_bij (fun (i : Fin (n + 1)) hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa only [Fin.mk.injEq] using heq))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, by ext; rfl⟩)
  rw [ρ.remSize_eq, hdom, hcard, Finset.card_univ, Fintype.card_fin]; omega

end Restrictions

/-! ### Razborov–Buss Degree-$\lfloor n/2 \rfloor$ Design Theorem -/

section RazborovBuss

private def insTuple {k n : ℕ} (r : Fin (k + 1)) (j : Fin n) (y : Fin k → Fin n) :
    Fin (k + 1) → Fin n := @Fin.insertNth k (fun _ ↦ Fin n) r j y

@[simp] private lemma insTuple_same {k n : ℕ} (r : Fin (k + 1)) (j : Fin n) (y : Fin k → Fin n) :
    insTuple r j y r = j := @Fin.insertNth_apply_same k (fun _ ↦ Fin n) r j y

@[simp] private lemma insTuple_succAbove {k n : ℕ} (r : Fin (k + 1)) (j : Fin n)
    (y : Fin k → Fin n) (a : Fin k) : insTuple r j y (r.succAbove a) = y a :=
  @Fin.insertNth_apply_succAbove k (fun _ ↦ Fin n) r j y a

private lemma insTuple_zero {k n : ℕ} (j : Fin n) (y : Fin k → Fin n) :
    insTuple 0 j y = Fin.cons j y := Fin.insertNth_zero' j y

private lemma insTuple_succ_cons {k n : ℕ} (q : Fin (k + 1)) (j a : Fin n) (y : Fin k → Fin n) :
    insTuple q.succ j (Fin.cons a y) = Fin.cons a (insTuple q j y) :=
  Fin.insertNth_succ_cons q j a y

private lemma eq_or_succAbove {k : ℕ} (r a : Fin (k + 1)) :
    a = r ∨ ∃ a' : Fin k, a = r.succAbove a' :=
  if h : a = r then Or.inl h else let ⟨a', ha'⟩ := Fin.exists_succAbove_eq h; Or.inr ⟨a', ha'.symm⟩

private def IsInjIn {k n : ℕ} (H : Finset (Fin n)) (y : Fin k → Fin n) : Prop :=
  Function.Injective y ∧ ∀ i : Fin k, y i ∈ H

private def tupleImg {k n : ℕ} (y : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image y

private lemma mem_tupleImg_iff {k n : ℕ} {y : Fin k → Fin n} {j : Fin n} :
    j ∈ tupleImg y ↔ ∃ i : Fin k, y i = j := by simp [tupleImg]

private lemma card_tupleImg_of_injective {k n : ℕ} {y : Fin k → Fin n} (hy : Function.Injective y) :
    (tupleImg y).card = k := by
  rw [tupleImg, Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]

private lemma isInjIn_insTuple {k n : ℕ} {H : Finset (Fin n)} {y : Fin k → Fin n}
    (hy : IsInjIn H y) (r : Fin (k + 1)) {j : Fin n} (hjH : j ∈ H) (hjy : j ∉ tupleImg y) :
    IsInjIn H (insTuple r j y) := by
  have hjne : ∀ i : Fin k, y i ≠ j := fun i hi ↦ hjy (mem_tupleImg_iff.mpr ⟨i, hi⟩)
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rcases eq_or_succAbove r a with ha | ⟨a', ha⟩ <;>
      rcases eq_or_succAbove r b with hb | ⟨b', hb⟩
    · exact ha.trans hb.symm
    · subst ha hb; rw [insTuple_same, insTuple_succAbove] at hab; exact absurd hab.symm (hjne b')
    · subst ha hb; rw [insTuple_succAbove, insTuple_same] at hab; exact absurd hab (hjne a')
    · subst ha hb; rw [insTuple_succAbove, insTuple_succAbove] at hab
      exact congrArg r.succAbove (hy.1 hab)
  · rcases eq_or_succAbove r a with ha | ⟨a', ha⟩
    · subst ha; simpa using hjH
    · subst ha; simpa using hy.2 a'

private lemma tupleImg_insTuple {k n : ℕ} (r : Fin (k + 1)) (j : Fin n) (y : Fin k → Fin n) :
    tupleImg (insTuple r j y) = insert j (tupleImg y) := by
  ext x; simp only [mem_tupleImg_iff, Finset.mem_insert]; refine ⟨?_, ?_⟩
  · rintro ⟨a, ha_eq⟩; rcases eq_or_succAbove r a with ha | ⟨a', ha⟩
    · rw [← ha_eq, ha, insTuple_same]; exact Or.inl rfl
    · rw [← ha_eq, ha, insTuple_succAbove]; exact Or.inr ⟨a', rfl⟩
  · rintro (hxeq | ⟨a', hxeq⟩)
    · exact ⟨r, (insTuple_same r j y).trans hxeq.symm⟩
    · exact ⟨r.succAbove a', (insTuple_succAbove r j y a').trans hxeq⟩

private lemma tupleImg_cons {k n : ℕ} (a : Fin n) (w : Fin k → Fin n) :
    tupleImg (Fin.cons a w) = insert a (tupleImg w) := by rw [← insTuple_zero, tupleImg_insTuple]

private lemma isInjIn_cons {k n : ℕ} {H : Finset (Fin n)} {a : Fin n} {w : Fin k → Fin n}
    (haH : a ∈ H) (haw : a ∉ tupleImg w) (hw : IsInjIn H w) : IsInjIn H (Fin.cons a w) := by
  rw [← insTuple_zero]; exact isInjIn_insTuple hw 0 haH haw

private lemma insTuple_succ_insTuple_castSucc {k n : ℕ} {r₁ r₂ : Fin (k + 1)} (hr : r₁ ≤ r₂)
    (j₁ j₂ : Fin n) (z : Fin k → Fin n) :
    insTuple r₂.succ j₂ (insTuple r₁ j₁ z) = insTuple r₁.castSucc j₁ (insTuple r₂ j₂ z) := by
  induction k with
  | zero =>
    have hr1 := Fin.eq_zero r₁; have hr2 := Fin.eq_zero r₂
    subst hr1 hr2; ext i; fin_cases i <;> rfl
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨p, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨q, rfl⟩
      · ext i; refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun _ ↦ rfl) i') i <;> rfl
      · simp only [Fin.castSucc_zero, insTuple_zero, insTuple_succ_cons]
    · rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨q, rfl⟩
      · simp at hr
      · cases z using Fin.consCases with
        | cons a z' => simp only [Fin.castSucc_succ, insTuple_succ_cons]
                       rw [ih (Fin.succ_le_succ_iff.mp hr)]

private def tupleMarg {s n : ℕ} (H : Finset (Fin n)) (x : (Fin (s + 1) → Fin n) → ℤ)
    (r : Fin (s + 1)) (y : Fin s → Fin n) : ℤ :=
  ∑ j ∈ H \ tupleImg y, x (insTuple r j y)

private def IsTupleCocycle {n : ℕ} :
    ∀ (s : ℕ), Finset (Fin n) → Finset (Fin n) → (Fin (s + 1) → (Fin s → Fin n) → ℤ) → Prop
  | 0, _, _, _ => True
  | k + 1, H, F, c =>
    ∀ (r₁ r₂ : Fin (k + 1)), r₁ ≤ r₂ → ∀ z : Fin k → Fin n, IsInjIn H z → F ⊆ tupleImg z →
      ∑ j ∈ H \ tupleImg z, c r₂.succ (insTuple r₁ j z) =
        ∑ j ∈ H \ tupleImg z, c r₁.castSucc (insTuple r₂ j z)

private lemma isTupleCocycle_mono {s n : ℕ} {H F₁ F₂ : Finset (Fin n)}
    {c : Fin (s + 1) → (Fin s → Fin n) → ℤ} (hF : F₁ ⊆ F₂) (hc : IsTupleCocycle s H F₁ c) :
    IsTupleCocycle s H F₂ c := by
  cases s with
  | zero => trivial
  | succ k => exact fun r₁ r₂ hr z hz hF₂z ↦ hc r₁ r₂ hr z hz (hF.trans hF₂z)

private lemma isTupleCocycle_sub {s n : ℕ} {H F : Finset (Fin n)}
    {c d : Fin (s + 1) → (Fin s → Fin n) → ℤ}
    (hc : IsTupleCocycle s H F c) (hd : IsTupleCocycle s H F d) :
    IsTupleCocycle s H F (fun r y ↦ c r y - d r y) := by
  cases s with
  | zero => trivial
  | succ k =>
    intro r₁ r₂ hr z hz hFz
    simp only [Finset.sum_sub_distrib, hc r₁ r₂ hr z hz hFz, hd r₁ r₂ hr z hz hFz]

private lemma isTupleCocycle_tupleMarg {s n : ℕ} (H F : Finset (Fin n))
    (x : (Fin (s + 1) → Fin n) → ℤ) : IsTupleCocycle s H F (tupleMarg H x) := by
  cases s with
  | zero => trivial
  | succ k =>
    intro r₁ r₂ hr z _ _; simp only [tupleMarg]
    have hset : ∀ r j, H \ tupleImg (insTuple r j z) = (H \ tupleImg z).erase j := fun r j ↦ by
      ext u; simp [tupleImg_insTuple, and_left_comm]
    have h1 : ∀ j₁ ∈ H \ tupleImg z,
        (∑ j₂ ∈ H \ tupleImg (insTuple r₁ j₁ z), x (insTuple r₂.succ j₂ (insTuple r₁ j₁ z))) =
          ∑ j₂ ∈ (H \ tupleImg z).erase j₁, x (insTuple r₁.castSucc j₁ (insTuple r₂ j₂ z)) :=
      fun j₁ _ ↦ by
        rw [hset]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [insTuple_succ_insTuple_castSucc hr]
    have h2 : ∀ j₂ ∈ H \ tupleImg z,
        (∑ j₁ ∈ H \ tupleImg (insTuple r₂ j₂ z),
          x (insTuple r₁.castSucc j₁ (insTuple r₂ j₂ z))) =
          ∑ j₁ ∈ (H \ tupleImg z).erase j₂, x (insTuple r₁.castSucc j₁ (insTuple r₂ j₂ z)) :=
      fun j₂ _ ↦ by rw [hset]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    let S := H \ tupleImg z
    let g : Fin n → Fin n → ℤ := fun j₁ j₂ ↦ x (insTuple r₁.castSucc j₁ (insTuple r₂ j₂ z))
    have hfL : ∀ j₁ ∈ S,
        (∑ j₂ ∈ S.erase j₁, g j₁ j₂) = ∑ j₂ ∈ S, if j₁ = j₂ then 0 else g j₁ j₂ :=
      fun j₁ hj₁ ↦ by
        rw [← Finset.add_sum_erase _ _ hj₁, ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun j₂ hj₂ ↦
          (ite_eq_right (Ne.symm (Finset.mem_erase.mp hj₂).1)).symm
    have hfR : ∀ j₂ ∈ S,
        (∑ j₁ ∈ S.erase j₂, g j₁ j₂) = ∑ j₁ ∈ S, if j₁ = j₂ then 0 else g j₁ j₂ :=
      fun j₂ hj₂ ↦ by
        rw [← Finset.add_sum_erase _ _ hj₂, ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun j₁ hj₁ ↦ (ite_eq_right (Finset.mem_erase.mp hj₁).1).symm
    change (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, g j₁ j₂) = ∑ j₂ ∈ S, ∑ j₁ ∈ S.erase j₂, g j₁ j₂
    rw [Finset.sum_congr rfl hfL, Finset.sum_congr rfl hfR, Finset.sum_comm]

private lemma sdiff_cons_eq_insert {k n : ℕ} {H : Finset (Fin n)} {h₀ a : Fin n}
    {v : Fin k → Fin n} (hh₀H : h₀ ∈ H) (ha : a ∈ H.erase h₀) (hh₀v : h₀ ∉ tupleImg v) :
    H \ tupleImg (Fin.cons a v) = insert h₀ ((H.erase h₀).erase a \ tupleImg v) := by
  ext u; simp only [Finset.mem_sdiff, tupleImg_cons, Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun ⟨huH, hn⟩ ↦ ?_, ?_⟩
  · push Not at hn; exact if huh₀ : u = h₀ then Or.inl huh₀ else Or.inr ⟨⟨hn.1, huh₀, huH⟩, hn.2⟩
  · rintro (rfl | ⟨⟨hua, _, huH⟩, huv⟩)
    · exact ⟨hh₀H, fun h ↦ h.elim (fun h1 ↦ (Finset.mem_erase.mp ha).1 h1.symm) hh₀v⟩
    · exact ⟨huH, fun h ↦ h.elim hua huv⟩

private lemma tail_isInjIn {k n : ℕ} {H : Finset (Fin n)} {y : Fin (k + 1) → Fin n}
    (hy : IsInjIn H y) : IsInjIn (H.erase (y 0)) (Fin.tail y) :=
  ⟨fun _ _ h ↦ Fin.succ_injective _ (hy.1 h), fun i ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ (Fin.succ_ne_zero i).symm (hy.1 heq.symm), hy.2 i.succ⟩⟩

private lemma isInjIn_subset {k n : ℕ} {H₁ H₂ : Finset (Fin n)} {y : Fin k → Fin n}
    (hsub : H₁ ⊆ H₂) (hy : IsInjIn H₁ y) : IsInjIn H₂ y := ⟨hy.1, fun i ↦ hsub (hy.2 i)⟩

private lemma notMem_tupleImg_of_isInjIn_erase {k n : ℕ} {H : Finset (Fin n)} {a : Fin n}
    {y : Fin k → Fin n} (hy : IsInjIn (H.erase a) y) : a ∉ tupleImg y := fun h ↦
  let ⟨i, hi⟩ := mem_tupleImg_iff.mp h; (Finset.mem_erase.mp (hy.2 i)).1 hi

private lemma sdiff_insert_eq {n : ℕ} {H : Finset (Fin n)} {h₀ : Fin n} {S : Finset (Fin n)}
    (hh₀H : h₀ ∈ H) (hh₀S : h₀ ∉ S) : H \ S = insert h₀ ((H.erase h₀) \ S) := by
  ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨huH, huS⟩ ↦ if h : u = h₀ then Or.inl h else Or.inr ⟨⟨h, huH⟩, huS⟩,
    fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨hh₀H, hh₀S⟩) fun ⟨⟨_, huH⟩, huS⟩ ↦ ⟨huH, huS⟩⟩

private lemma exists_tupleMarg_step {n k : ℕ}
    (ih_s : ∀ (rem : ℕ) (H F : Finset (Fin n)) (c : Fin (k + 1) → (Fin k → Fin n) → ℤ),
      rem = k + 1 - F.card → F ⊆ H → 2 * k + 1 ≤ H.card → IsTupleCocycle k H F c →
      ∃ x : (Fin (k + 1) → Fin n) → ℤ, (∀ f, x f ≠ 0 → IsInjIn H f) ∧
        ∀ r y, IsInjIn H y → F ⊆ tupleImg y → tupleMarg H x r y = c r y)
    (H F : Finset (Fin n)) (c : Fin (k + 2) → (Fin (k + 1) → Fin n) → ℤ)
    (hFH : F ⊆ H) (hH : 2 * (k + 1) + 1 ≤ H.card) (hc : IsTupleCocycle (k + 1) H F c)
    {h₀ : Fin n} (hh₀H : h₀ ∈ H) (hh₀F : h₀ ∉ F)
    (h_h₀ : ∀ r y, IsInjIn H y → F ⊆ tupleImg y → h₀ ∈ tupleImg y → c r y = 0) :
    ∃ x : (Fin (k + 2) → Fin n) → ℤ, (∀ f, x f ≠ 0 → IsInjIn H f) ∧
      ∀ r y, IsInjIn H y → F ⊆ tupleImg y → tupleMarg H x r y = c r y := by
  classical
  let rest := H.erase h₀
  have hsubA2 : ∀ a : Fin n, ∃ xa : (Fin (k + 1) → Fin n) → ℤ,
      (∀ g, xa g ≠ 0 → a ∈ rest → IsInjIn (rest.erase a) g) ∧ (a ∉ rest → xa = 0) ∧
      (a ∈ rest → ∀ q w, IsInjIn (rest.erase a) w → F.erase a ⊆ tupleImg w →
        tupleMarg (rest.erase a) xa q w = c q.succ (Fin.cons a w)) := fun a ↦ by
    by_cases ha : a ∈ rest
    · let H_a := rest.erase a; let F_a := F.erase a
      have hHa_sub : H_a ⊆ H := (Finset.erase_subset a rest).trans (Finset.erase_subset h₀ H)
      have hFaHa : F_a ⊆ H_a := fun u hu ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hu).1, Finset.mem_erase.mpr
          ⟨fun heq ↦ hh₀F (heq ▸ Finset.mem_of_mem_erase hu), hFH (Finset.mem_of_mem_erase hu)⟩⟩
      have hHa_card : 2 * k + 1 ≤ H_a.card := by
        have hc1 : rest.card = H.card - 1 := Finset.card_erase_of_mem hh₀H
        have hc2 : H_a.card = rest.card - 1 := Finset.card_erase_of_mem ha; omega
      let ca : Fin (k + 1) → (Fin k → Fin n) → ℤ := fun q w ↦ c q.succ (Fin.cons a w)
      have hca_coc : IsTupleCocycle k H_a F_a ca := by
        cases k with
        | zero => trivial
        | succ k' =>
          intro q₁ q₂ hq v hv hFav
          have hav : a ∉ tupleImg v := notMem_tupleImg_of_isInjIn_erase hv
          have hh₀v : h₀ ∉ tupleImg v :=
            notMem_tupleImg_of_isInjIn_erase (isInjIn_subset (Finset.erase_subset a rest) hv)
          have hzH := isInjIn_cons (Finset.mem_of_mem_erase ha) hav (isInjIn_subset hHa_sub hv)
          have hFz : F ⊆ tupleImg (Fin.cons a v) := fun u hu ↦ by
            rw [tupleImg_cons, Finset.mem_insert]
            exact if hua : u = a then Or.inl hua else Or.inr (hFav (Finset.mem_erase.mpr ⟨hua, hu⟩))
          have hbig := hc q₁.succ q₂.succ (Fin.succ_le_succ_iff.mpr hq) _ hzH hFz
          have hh₀_not_av : h₀ ∉ tupleImg (Fin.cons a v) := by
            rw [tupleImg_cons, Finset.mem_insert]
            exact fun h ↦ h.elim (fun h1 ↦ (Finset.mem_erase.mp ha).1 h1.symm) hh₀v
          have hh₀_not_sub : h₀ ∉ H_a \ tupleImg v := by simp [H_a, rest]
          rw [sdiff_cons_eq_insert hh₀H ha hh₀v, Finset.sum_insert hh₀_not_sub,
            Finset.sum_insert hh₀_not_sub] at hbig
          have h0_t : ∀ (r : Fin (k' + 3)) (q' : Fin (k' + 1)),
              c r (insTuple q'.succ h₀ (Fin.cons a v)) = 0 := fun r q' ↦
            h_h₀ r _ (isInjIn_insTuple hzH q'.succ hh₀H hh₀_not_av)
              (hFz.trans (by rw [tupleImg_insTuple]; exact Finset.subset_insert _ _))
              (by rw [tupleImg_insTuple]; exact Finset.mem_insert_self _ _)
          rw [h0_t, h0_t, zero_add, zero_add] at hbig
          simpa only [ca, Fin.castSucc_succ, insTuple_succ_cons] using hbig
      obtain ⟨xa, hxa_s, hxa_e⟩ := ih_s (k + 1 - F_a.card) H_a F_a ca rfl hFaHa hHa_card hca_coc
      exact ⟨xa, fun g hg _ ↦ hxa_s g hg, fun hna ↦ False.elim (hna ha), fun _ ↦ hxa_e⟩
    · exact ⟨0, fun _ _ hm ↦ False.elim (ha hm), fun _ ↦ rfl, fun hm ↦ False.elim (ha hm)⟩
  choose xa hxa_supp hxa_out hxa_eq using hsubA2
  let xA₂ : (Fin (k + 2) → Fin n) → ℤ := fun f ↦ xa (f 0) (Fin.tail f)
  have hxA₂_supp : ∀ f, xA₂ f ≠ 0 → IsInjIn rest f := fun f hf ↦ by
    have ha_rest : f 0 ∈ rest := by
      by_contra hna; dsimp only [xA₂] at hf; rw [hxa_out (f 0) hna] at hf; exact hf rfl
    have htail := hxa_supp (f 0) (Fin.tail f) hf ha_rest
    rw [← Fin.cons_self_tail f]
    exact isInjIn_cons ha_rest (notMem_tupleImg_of_isInjIn_erase htail)
      (isInjIn_subset (Finset.erase_subset (f 0) rest) htail)
  have hxA₂_h₀ : ∀ r y, h₀ ∈ tupleImg y → tupleMarg H xA₂ r y = 0 := fun r y hh₀y ↦
    Finset.sum_eq_zero fun j _ ↦ by
      by_contra hnz
      have hh₀_in : h₀ ∈ tupleImg (insTuple r j y) := by
        rw [tupleImg_insTuple]; exact Finset.mem_insert_of_mem hh₀y
      rcases mem_tupleImg_iff.mp hh₀_in with ⟨idx, hidx⟩
      exact (Finset.mem_erase.mp (hidx ▸ (hxA₂_supp _ hnz).2 idx)).1 rfl
  have hxA₂_succ : ∀ (q : Fin (k + 1)) y,
      IsInjIn rest y → F ⊆ tupleImg y → tupleMarg H xA₂ q.succ y = c q.succ y := fun q y hy hFy ↦ by
    let a := y 0; let w := Fin.tail y; have hy_eq : y = Fin.cons a w := (Fin.cons_self_tail y).symm
    have hw_inj := tail_isInjIn hy
    have hh₀w : h₀ ∉ tupleImg w := fun h ↦
      let ⟨i, hi⟩ := mem_tupleImg_iff.mp h; (Finset.mem_erase.mp (hy.2 i.succ)).1 hi
    have hFaw : F.erase a ⊆ tupleImg w := fun u hu ↦ by
      have huy := hFy (Finset.mem_of_mem_erase hu)
      rw [hy_eq, tupleImg_cons, Finset.mem_insert] at huy
      exact huy.resolve_left (Finset.mem_erase.mp hu).1
    rw [hy_eq]; simp only [tupleMarg]
    have hh₀_notin : h₀ ∉ rest.erase a \ tupleImg w := by simp [rest]
    rw [sdiff_cons_eq_insert hh₀H (hy.2 0) hh₀w, Finset.sum_insert hh₀_notin]
    have hh₀_term : xA₂ (insTuple q.succ h₀ (Fin.cons a w)) = 0 := by
      by_contra hnz; have := (hxA₂_supp _ hnz).2 q.succ
      rw [insTuple_same] at this; exact (Finset.mem_erase.mp this).1 rfl
    have hterms : ∀ j ∈ rest.erase a \ tupleImg w,
        xA₂ (insTuple q.succ j (Fin.cons a w)) = xa a (insTuple q j w) :=
      fun j _ ↦ by rw [insTuple_succ_cons]; simp [xA₂]
    rw [hh₀_term, zero_add, Finset.sum_congr rfl hterms]; exact hxa_eq a (hy.2 0) q w hw_inj hFaw
  let c₂ : Fin (k + 2) → (Fin (k + 1) → Fin n) → ℤ := fun r y ↦ c r y - tupleMarg H xA₂ r y
  have hc₂_coc := isTupleCocycle_sub hc (isTupleCocycle_tupleMarg H F xA₂)
  have hc₂_h₀ : ∀ r y, IsInjIn H y → F ⊆ tupleImg y → h₀ ∈ tupleImg y → c₂ r y = 0 :=
    fun r y hy hFy hh₀y ↦ by dsimp only [c₂]; rw [h_h₀ r y hy hFy hh₀y, hxA₂_h₀ r y hh₀y, sub_self]
  have hc₂_succ : ∀ (q : Fin (k + 1)) y, IsInjIn rest y → F ⊆ tupleImg y → c₂ q.succ y = 0 :=
    fun q y hy hFy ↦ by dsimp only [c₂]; rw [hxA₂_succ q y hy hFy, sub_self]
  let xA₁ : (Fin (k + 2) → Fin n) → ℤ := fun f ↦
    if f 0 = h₀ ∧ IsInjIn rest (Fin.tail f) ∧ F ⊆ tupleImg (Fin.tail f) then
      c₂ 0 (Fin.tail f) else 0
  have hxA₁_supp : ∀ f, xA₁ f ≠ 0 → IsInjIn H f := fun f hf ↦ by
    dsimp only [xA₁] at hf
    by_cases hcond : f 0 = h₀ ∧ IsInjIn rest (Fin.tail f) ∧ F ⊆ tupleImg (Fin.tail f)
    · rcases hcond with ⟨hf0, htail, _⟩; rw [← Fin.cons_self_tail f, hf0]
      exact isInjIn_cons hh₀H (notMem_tupleImg_of_isInjIn_erase htail)
        (isInjIn_subset (Finset.erase_subset h₀ H) htail)
    · rw [ite_eq_right hcond] at hf; exact False.elim (hf rfl)
  have hxA₁_eq : ∀ r y, IsInjIn H y → F ⊆ tupleImg y → tupleMarg H xA₁ r y = c₂ r y := by
    intro r y hy hFy
    by_cases hh₀y : h₀ ∈ tupleImg y
    · rw [hc₂_h₀ r y hy hFy hh₀y]
      by_cases hy0 : y 0 = h₀
      · refine Fin.cases ?_ (fun q ↦ ?_) r
        · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun ⟨h0eq, _⟩ ↦ ?_
          rw [insTuple_zero, Fin.cons_zero] at h0eq; exact (Finset.mem_sdiff.mp hj).2 (h0eq ▸ hh₀y)
        · let z := Fin.tail y
          have hy_eq : y = Fin.cons h₀ z := by rw [← hy0]; exact (Fin.cons_self_tail y).symm
          have hz_rest : IsInjIn rest z := by have := tail_isInjIn hy; rwa [hy0] at this
          have hzH := isInjIn_subset (Finset.erase_subset h₀ H) hz_rest
          have hFz : F ⊆ tupleImg z := fun u hu ↦ by
            have huy := hFy hu; rw [hy_eq, tupleImg_cons, Finset.mem_insert] at huy
            exact huy.resolve_left fun heq ↦ hh₀F (heq ▸ hu)
          have hh₀z : h₀ ∉ tupleImg z := notMem_tupleImg_of_isInjIn_erase hz_rest
          rw [hy_eq]; simp only [tupleMarg]
          have hsdiff : H \ tupleImg (Fin.cons h₀ z) = rest \ tupleImg z := by
            ext u; simp [tupleImg_cons, rest, Finset.mem_erase, and_left_comm, and_assoc]
          have hterms : ∀ j ∈ rest \ tupleImg z,
              xA₁ (insTuple q.succ j (Fin.cons h₀ z)) = c₂ 0 (insTuple q j z) := fun j hj ↦ by
            rw [insTuple_succ_cons]; dsimp only [xA₁]
            simp only [Fin.cons_zero, Fin.tail_cons, true_and]
            exact ite_eq_left ⟨isInjIn_insTuple hz_rest q (Finset.mem_sdiff.mp hj).1
              (Finset.mem_sdiff.mp hj).2,
              hFz.trans (by rw [tupleImg_insTuple]; exact Finset.subset_insert _ _)⟩
          rw [hsdiff, Finset.sum_congr rfl hterms]
          have hcoc := hc₂_coc 0 q (Fin.zero_le q) z hzH hFz
          have hh₀_notin2 : h₀ ∉ rest \ tupleImg z := by simp [rest]
          rw [sdiff_insert_eq hh₀H hh₀z, Finset.sum_insert hh₀_notin2,
            Finset.sum_insert hh₀_notin2] at hcoc
          have hL1 : c₂ q.succ (insTuple 0 h₀ z) = 0 := hc₂_h₀ _ _
            (isInjIn_insTuple hzH 0 hh₀H hh₀z)
            (hFz.trans (by rw [tupleImg_insTuple]; exact Finset.subset_insert _ _))
            (by rw [tupleImg_insTuple]; exact Finset.mem_insert_self _ _)
          have hL2 : (∑ j ∈ rest \ tupleImg z, c₂ q.succ (insTuple 0 j z)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ hc₂_succ q _ (isInjIn_insTuple hz_rest 0
                (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)
              (hFz.trans (by rw [tupleImg_insTuple]; exact Finset.subset_insert _ _))
          have hR1 : c₂ (0 : Fin (k + 1)).castSucc (insTuple q h₀ z) = 0 := hc₂_h₀ _ _
            (isInjIn_insTuple hzH q hh₀H hh₀z)
            (hFz.trans (by rw [tupleImg_insTuple]; exact Finset.subset_insert _ _))
            (by rw [tupleImg_insTuple]; exact Finset.mem_insert_self _ _)
          change c₂ q.succ (insTuple 0 h₀ z) +
              ∑ j ∈ rest \ tupleImg z, c₂ q.succ (insTuple 0 j z) =
              c₂ (0 : Fin (k + 1)).castSucc (insTuple q h₀ z) +
              ∑ j ∈ rest \ tupleImg z, c₂ (0 : Fin (k + 1)).castSucc (insTuple q j z) at hcoc
          rw [hL1, hL2, add_zero, hR1, zero_add, Fin.castSucc_zero] at hcoc; exact hcoc.symm
      · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun ⟨h0eq, _⟩ ↦ ?_
        refine Fin.cases (fun h ↦ ?_) (fun q h ↦ ?_) r h0eq
        · rw [insTuple_zero, Fin.cons_zero] at h; exact (Finset.mem_sdiff.mp hj).2 (h ▸ hh₀y)
        · rw [← Fin.cons_self_tail y, insTuple_succ_cons, Fin.cons_zero] at h; exact hy0 h
    · have hy_rest : IsInjIn rest y := ⟨hy.1, fun i ↦ Finset.mem_erase.mpr
        ⟨fun heq ↦ hh₀y (mem_tupleImg_iff.mpr ⟨i, heq⟩), hy.2 i⟩⟩
      refine Fin.cases ?_ (fun q ↦ ?_) r
      · simp only [tupleMarg]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hh₀H, hh₀y⟩)]
        have hmain : xA₁ (insTuple 0 h₀ y) = c₂ 0 y := by
          rw [insTuple_zero]; dsimp only [xA₁]; exact ite_eq_left ⟨rfl, hy_rest, hFy⟩
        rw [hmain, Finset.sum_eq_zero fun j hj ↦ by
          rw [insTuple_zero]; dsimp only [xA₁]
          exact ite_eq_right fun ⟨h0eq, _⟩ ↦ (Finset.mem_erase.mp hj).1 h0eq, add_zero]
      · rw [hc₂_succ q y hy_rest hFy]
        refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨h0eq, _⟩ ↦ ?_
        rw [← Fin.cons_self_tail y, insTuple_succ_cons, Fin.cons_zero] at h0eq
        exact (Finset.mem_erase.mp (hy_rest.2 0)).1 h0eq
  refine ⟨fun f ↦ xA₂ f + xA₁ f, fun f hf ↦ ?_, fun r y hy hFy ↦ ?_⟩
  · dsimp only at hf; by_cases h2 : xA₂ f ≠ 0
    · exact isInjIn_subset (Finset.erase_subset h₀ H) (hxA₂_supp f h2)
    · push Not at h2; rw [h2, zero_add] at hf; exact hxA₁_supp f hf
  · have hlin : tupleMarg H (fun f ↦ xA₂ f + xA₁ f) r y =
        tupleMarg H xA₂ r y + tupleMarg H xA₁ r y := by
      simp only [tupleMarg, Finset.sum_add_distrib]
    rw [hlin, hxA₁_eq r y hy hFy]; dsimp only [c₂]; ring

private lemma exists_tupleMarg_eq {n : ℕ} :
    ∀ (s rem : ℕ) (H F : Finset (Fin n)) (c : Fin (s + 1) → (Fin s → Fin n) → ℤ),
      rem = s + 1 - F.card → F ⊆ H → 2 * s + 1 ≤ H.card → IsTupleCocycle s H F c →
      ∃ x : (Fin (s + 1) → Fin n) → ℤ, (∀ f, x f ≠ 0 → IsInjIn H f) ∧
        ∀ r y, IsInjIn H y → F ⊆ tupleImg y → tupleMarg H x r y = c r y := by
  intro s; induction s with
  | zero =>
    intro rem H F c _ _ hH _
    by_cases hFs : 1 ≤ F.card
    · refine ⟨0, by simp, fun r y hy hFy ↦ ?_⟩
      have := (Finset.card_le_card hFy).trans_eq (card_tupleImg_of_injective hy.1); omega
    · rcases Finset.card_pos.mp (by omega : 0 < H.card) with ⟨h₀, hh₀⟩
      let y₀ : Fin 0 → Fin n := Fin.elim0
      refine ⟨fun f ↦ if f = fun _ ↦ h₀ then c 0 y₀ else 0, fun f hf ↦ ?_, fun r y _ _ ↦ ?_⟩
      · dsimp only at hf; by_cases heq : f = fun _ ↦ h₀
        · subst heq; exact ⟨fun i₁ i₂ _ ↦ Fin.ext (by omega), fun _ ↦ hh₀⟩
        · rw [ite_eq_right heq] at hf; exact False.elim (hf rfl)
      · have hr := Fin.eq_zero r; have hy := Subsingleton.elim y y₀; subst hr hy
        simp only [tupleMarg]
        have himg : H \ tupleImg y₀ = H := by ext x; simp [tupleImg]
        have hself : insTuple (0 : Fin 1) h₀ y₀ = (fun _ ↦ h₀) := by ext i; fin_cases i; rfl
        rw [himg, ← Finset.add_sum_erase _ _ hh₀, hself, ite_eq_left rfl,
          Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun heq ↦
            (Finset.mem_erase.mp hj).1 (by simpa using congrFun heq 0), add_zero]
  | succ k ih_s =>
    intro rem; induction rem with
    | zero =>
      intro H F c hrem _ _ _; refine ⟨0, by simp, fun r y hy hFy ↦ ?_⟩
      have := (Finset.card_le_card hFy).trans_eq (card_tupleImg_of_injective hy.1); omega
    | succ rem' ih_rem =>
      intro H F c hrem hFH hH hc
      rcases Finset.nonempty_iff_ne_empty.mpr (fun hemp ↦ by
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega :
        (H \ F) ≠ ∅) with ⟨h₀, hh₀⟩
      have hh₀H : h₀ ∈ H := (Finset.mem_sdiff.mp hh₀).1
      have hh₀F : h₀ ∉ F := (Finset.mem_sdiff.mp hh₀).2
      classical
      by_cases hbase : F.card = k + 1
      · let x : (Fin (k + 2) → Fin n) → ℤ := fun f ↦
          if IsInjIn H f ∧ tupleImg f = insert h₀ F then
            if hex : ∃ r : Fin (k + 2), f r = h₀ then
              c (Classical.choose hex) (Fin.removeNth (Classical.choose hex) f) else 0 else 0
        refine ⟨x, fun f hf ↦ ?_, fun r y hy hFy ↦ ?_⟩
        · dsimp only [x] at hf; by_cases hcond : IsInjIn H f ∧ tupleImg f = insert h₀ F
          · exact hcond.1
          · rw [ite_eq_right hcond] at hf; exact False.elim (hf rfl)
        · have hyeq : tupleImg y = F := (Finset.eq_of_subset_of_card_le hFy
            (by rw [card_tupleImg_of_injective hy.1, hbase])).symm
          have hh₀y : h₀ ∉ tupleImg y := hyeq ▸ hh₀F
          simp only [tupleMarg]; rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨hh₀H, hh₀y⟩)]
          have hinj0 := isInjIn_insTuple hy r hh₀H hh₀y
          have hex0 : ∃ q : Fin (k + 2), insTuple r h₀ y q = h₀ := ⟨r, insTuple_same r h₀ y⟩
          have hmain : x (insTuple r h₀ y) = c r y := by
            dsimp only [x]
            rw [ite_eq_left ⟨hinj0, by rw [tupleImg_insTuple, hyeq]⟩, dite_eq_left hex0]
            rw [hinj0.1 ((Classical.choose_spec hex0).trans (insTuple_same r h₀ y).symm)]
            exact congrArg (c r) (@Fin.removeNth_insertNth (k + 1) (fun _ ↦ Fin n) r h₀ y)
          rw [hmain, Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun ⟨_, himg⟩ ↦ by
            have hm : h₀ ∈ tupleImg (insTuple r j y) := himg ▸ Finset.mem_insert_self _ _
            rw [tupleImg_insTuple, hyeq, Finset.mem_insert] at hm
            exact hm.elim (fun h1 ↦ (Finset.mem_erase.mp hj).1 h1.symm) hh₀F, add_zero]
      · obtain ⟨xB, hxB_supp, hxB_eq⟩ := ih_rem H (insert h₀ F) c
          (by rw [Finset.card_insert_of_notMem hh₀F]; omega)
          (Finset.insert_subset hh₀H hFH) hH (isTupleCocycle_mono (Finset.subset_insert h₀ F) hc)
        let c₁ : Fin (k + 2) → (Fin (k + 1) → Fin n) → ℤ :=
          fun r y ↦ c r y - tupleMarg H xB r y
        have hc₁_coc := isTupleCocycle_sub hc (isTupleCocycle_tupleMarg H F xB)
        have hc₁_h₀ : ∀ r y, IsInjIn H y → F ⊆ tupleImg y → h₀ ∈ tupleImg y → c₁ r y = 0 :=
          fun r y hy hFy hh₀y ↦ by
            dsimp only [c₁]; rw [hxB_eq r y hy (Finset.insert_subset hh₀y hFy), sub_self]
        obtain ⟨xA, hxA_supp, hxA_eq⟩ :=
          exists_tupleMarg_step ih_s H F c₁ hFH hH hc₁_coc hh₀H hh₀F hc₁_h₀
        refine ⟨fun f ↦ xB f + xA f, fun f hf ↦ ?_, fun r y hy hFy ↦ ?_⟩
        · dsimp only at hf; by_cases h1 : xB f ≠ 0
          · exact hxB_supp f h1
          · push Not at h1; rw [h1, zero_add] at hf; exact hxA_supp f hf
        · have hlin : tupleMarg H (fun f ↦ xB f + xA f) r y =
              tupleMarg H xB r y + tupleMarg H xA r y := by
            simp only [tupleMarg, Finset.sum_add_distrib]
          rw [hlin, hxA_eq r y hy hFy]; dsimp only [c₁]; ring

private lemma exists_orderInv_design {n : ℕ} :
    ∀ (d : ℕ), 2 * d ≤ n + 1 →
      ∃ α : ∀ k : ℕ, (Fin k → Fin n) → ℤ, α 0 Fin.elim0 = 1 ∧
        ∀ (k : ℕ), k < d → ∀ (r : Fin (k + 1)) (y : Fin k → Fin n), Function.Injective y →
          ∑ j ∈ Finset.univ \ tupleImg y, α (k + 1) (insTuple r j y) = α k y := by
  intro d; induction d with
  | zero => exact fun _ ↦ ⟨fun k _ ↦ if k = 0 then 1 else 0, rfl, fun k hk ↦ by omega⟩
  | succ d ih =>
    intro hd; obtain ⟨α₀, hα₀_zero, hα₀_step⟩ := ih (by omega)
    let H : Finset (Fin n) := Finset.univ
    have hH_card : 2 * d + 1 ≤ H.card := by simp [H]; omega
    let c : Fin (d + 1) → (Fin d → Fin n) → ℤ := fun _ y ↦ α₀ d y
    have hc_coc : IsTupleCocycle d H ∅ c := by
      cases d with | zero => trivial | succ d' =>
        exact fun r₁ r₂ _ z hz _ ↦ (hα₀_step d' (Nat.lt_succ_self d') r₁ z hz.1).trans
          (hα₀_step d' (Nat.lt_succ_self d') r₂ z hz.1).symm
    obtain ⟨x_top, _, hx_top⟩ := exists_tupleMarg_eq d (d + 1 - (∅ : Finset (Fin n)).card)
      H ∅ c rfl (Finset.empty_subset _) hH_card hc_coc
    let α' : ∀ k : ℕ, (Fin k → Fin n) → ℤ := fun k ↦ if hk : k = d + 1 then hk ▸ x_top else α₀ k
    refine ⟨α', by simp [α', hα₀_zero], fun k hk r y hy ↦ ?_⟩
    by_cases hkd : k = d
    · subst hkd; simpa [α', tupleMarg, H, c] using
        hx_top r y ⟨hy, fun _ ↦ Finset.mem_univ _⟩ (Finset.empty_subset _)
    · dsimp only [α']; simp_rw [dite_eq_right (by omega : k + 1 ≠ d + 1),
        dite_eq_right (by omega : k ≠ d + 1)]
      exact hα₀_step k (by omega) r y hy

private def IsMatchingSet {n : ℕ} (M : Finset (Fin (n + 1) × Fin n)) : Prop :=
  (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧ (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)
private lemma isMatchingSet_subset {n : ℕ} {M₁ M₂ : Finset (Fin (n + 1) × Fin n)}
    (hsub : M₁ ⊆ M₂) (hM₂ : IsMatchingSet M₂) : IsMatchingSet M₁ :=
  ⟨fun _ h₁ _ h₂ ↦ hM₂.1 _ (hsub h₁) _ (hsub h₂), fun _ h₁ _ h₂ ↦ hM₂.2 _ (hsub h₁) _ (hsub h₂)⟩
private def matchDom {n : ℕ} (M : Finset (Fin (n + 1) × Fin n)) : Finset (Fin (n + 1)) :=
  M.image Prod.fst
private def matchRng {n : ℕ} (M : Finset (Fin (n + 1) × Fin n)) : Finset (Fin n) := M.image Prod.snd
private lemma card_matchDom_of_isMatching {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsMatchingSet M) : (matchDom M).card = M.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ heq ↦ hM.1 _ h₁ _ h₂ heq
private noncomputable def holeTupleOfMatching {n : ℕ} (M : Finset (Fin (n + 1) × Fin n))
    (hM : IsMatchingSet M) (t : Fin M.card) : Fin n :=
  have hex : ∃ p ∈ M, p.1 = (matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM) t :=
    Finset.mem_image.mp ((matchDom M).orderEmbOfFin_mem _ t)
  (Classical.choose hex).2
private lemma holeTupleOfMatching_spec {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsMatchingSet M) (t : Fin M.card) :
    ((matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM) t,
      holeTupleOfMatching M hM t) ∈ M := by
  have hex : ∃ p ∈ M, p.1 = (matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM) t :=
    Finset.mem_image.mp ((matchDom M).orderEmbOfFin_mem _ t)
  rcases Classical.choose_spec hex with ⟨hmem, hfst⟩
  have heq : Classical.choose hex =
      ((matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM) t,
        holeTupleOfMatching M hM t) := Prod.ext hfst rfl
  exact heq ▸ hmem
private lemma holeTupleOfMatching_injective {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsMatchingSet M) : Function.Injective (holeTupleOfMatching M hM) := fun t₁ t₂ heq ↦
  ((matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM)).injective <| congrArg Prod.fst
    (hM.2 _ (holeTupleOfMatching_spec hM t₁) _ (holeTupleOfMatching_spec hM t₂) heq)
private lemma tupleImg_holeTupleOfMatching {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsMatchingSet M) : tupleImg (holeTupleOfMatching M hM) = matchRng M := by
  ext j; simp only [mem_tupleImg_iff, matchRng, Finset.mem_image]
  refine ⟨fun ⟨t, h⟩ ↦ h ▸ ⟨_, holeTupleOfMatching_spec hM t, rfl⟩, ?_⟩
  rintro ⟨⟨i, j'⟩, hijM, rfl⟩
  have hrange : i ∈ Set.range ((matchDom M).orderEmbOfFin (card_matchDom_of_isMatching hM)) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image.mpr ⟨(i, j'), hijM, rfl⟩
  rcases hrange with ⟨t, ht⟩; have hspec := holeTupleOfMatching_spec hM t; rw [ht] at hspec
  exact ⟨t, (Prod.mk.inj (hM.1 (i, holeTupleOfMatching M hM t) hspec (i, j') hijM rfl)).2⟩
private lemma isMatchingSet_insert {n : ℕ} {M : Finset (Fin (n + 1) × Fin n)}
    (hM : IsMatchingSet M) {i : Fin (n + 1)} {j : Fin n}
    (hi : i ∉ matchDom M) (hj : j ∉ matchRng M) : IsMatchingSet (insert (i, j) M) := by
  have hni : ∀ p ∈ M, p.1 ≠ i := fun p hp heq ↦ hi (Finset.mem_image.mpr ⟨p, hp, heq⟩)
  have hnj : ∀ p ∈ M, p.2 ≠ j := fun p hp heq ↦ hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
  refine ⟨fun p₁ h₁ p₂ h₂ heq ↦ ?_, fun p₁ h₁ p₂ h₂ heq ↦ ?_⟩
  · rcases Finset.mem_insert.mp h₁ with rfl | hm₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | hm₂
    · rfl
    · exact absurd heq.symm (hni p₂ hm₂)
    · exact absurd heq (hni p₁ hm₁)
    · exact hM.1 p₁ hm₁ p₂ hm₂ heq
  · rcases Finset.mem_insert.mp h₁ with rfl | hm₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | hm₂
    · rfl
    · exact absurd heq.symm (hnj p₂ hm₂)
    · exact absurd heq (hnj p₁ hm₁)
    · exact hM.2 p₁ hm₁ p₂ hm₂ heq
private lemma exists_rank_insert_matchDom {n k : ℕ} (D : Finset (Fin (n + 1))) (hD : D.card = k)
    {i : Fin (n + 1)} (hi : i ∉ D) :
    ∃ r : Fin (k + 1), ∀ t : Fin (k + 1),
      (insert i D).orderEmbOfFin (by rw [Finset.card_insert_of_notMem hi, hD]) t =
        @Fin.insertNth k (fun _ ↦ Fin (n + 1)) r i (D.orderEmbOfFin hD) t := by
  have hcard' : (insert i D).card = k + 1 := by rw [Finset.card_insert_of_notMem hi, hD]
  let e' := (insert i D).orderEmbOfFin hcard'
  rcases (by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self i D :
      i ∈ Set.range e') with ⟨r, hr⟩
  have hD_eq : (fun a : Fin k ↦ e' (r.succAbove a)) = D.orderEmbOfFin hD :=
    Finset.orderEmbOfFin_unique hD (fun a ↦ by
      rcases Finset.mem_insert.mp ((insert i D).orderEmbOfFin_mem hcard' (r.succAbove a)) with
        heq | hDmem
      · exact False.elim ((Fin.succAbove_ne r a) (e'.injective (heq.trans hr.symm)))
      · exact hDmem) (e'.strictMono.comp (Fin.strictMono_succAbove r))
  refine ⟨r, fun t ↦ ?_⟩; rcases eq_or_succAbove r t with ht | ⟨a, ht⟩
  · rw [ht, @Fin.insertNth_apply_same k (fun _ ↦ Fin (n + 1)) r i (D.orderEmbOfFin hD), hr]
  · rw [ht, @Fin.insertNth_apply_succAbove k (fun _ ↦ Fin (n + 1)) r i (D.orderEmbOfFin hD) a]
    exact congrFun hD_eq a
private lemma exists_matching_design {n d : ℕ} (hd : 2 * d ≤ n + 1) :
    ∃ β : Finset (Fin (n + 1) × Fin n) → ℤ,
      β ∅ = 1 ∧ (∀ M, ¬ IsMatchingSet M → β M = 0) ∧
      ∀ (M : Finset (Fin (n + 1) × Fin n)), IsMatchingSet M → M.card < d →
        ∀ i : Fin (n + 1), i ∉ matchDom M →
          ∑ j ∈ Finset.univ \ matchRng M, β (insert (i, j) M) = β M := by
  obtain ⟨α, hα0, hα_step⟩ := exists_orderInv_design d hd; classical
  let β : Finset (Fin (n + 1) × Fin n) → ℤ :=
    fun M ↦ if hM : IsMatchingSet M then α M.card (holeTupleOfMatching M hM) else 0
  refine ⟨β, ?_, fun M hM ↦ dite_eq_right hM, fun M hM hcard i hi ↦ ?_⟩
  · have hM0 : IsMatchingSet (∅ : Finset (Fin (n + 1) × Fin n)) := by simp [IsMatchingSet]
    dsimp only [β]; rw [dite_eq_left hM0]
    have hsub : holeTupleOfMatching ∅ hM0 = Fin.elim0 := by ext t; exact Fin.elim0 t
    simpa [hsub] using hα0
  · dsimp only [β]; rw [dite_eq_left hM]
    let k := M.card; have hD : (matchDom M).card = k := card_matchDom_of_isMatching hM
    obtain ⟨r, hr⟩ := exists_rank_insert_matchDom (matchDom M) hD hi
    have hstep := hα_step k hcard r (holeTupleOfMatching M hM) (holeTupleOfMatching_injective hM)
    rw [tupleImg_holeTupleOfMatching hM] at hstep; rw [← hstep]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hM' := isMatchingSet_insert hM hi (Finset.mem_sdiff.mp hj).2; rw [dite_eq_left hM']
    have hcard' : (insert (i, j) M).card = k + 1 :=
      Finset.card_insert_of_notMem fun hm ↦ hi (Finset.mem_image.mpr ⟨(i, j), hm, rfl⟩)
    have hdom_ins : matchDom (insert (i, j) M) = insert i (matchDom M) := by
      simp [matchDom, Finset.image_insert]
    have hcast : ∀ t : Fin (k + 1),
        holeTupleOfMatching (insert (i, j) M) hM' (Fin.cast hcard'.symm t) =
          insTuple r j (holeTupleOfMatching M hM) t := fun t ↦ by
      have hspec' := holeTupleOfMatching_spec hM' (Fin.cast hcard'.symm t)
      have hcongr : ∀ (A B : Finset (Fin (n + 1))) (hAB : A = B)
          (hA : A.card = (insert (i, j) M).card) (hB : B.card = k + 1),
          A.orderEmbOfFin hA (Fin.cast hcard'.symm t) = B.orderEmbOfFin hB t := by
        intro A B hAB _ _; subst hAB; exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
      rw [(hcongr _ _ hdom_ins _ _).trans (hr t)] at hspec'
      rcases eq_or_succAbove r t with ht | ⟨a, ht⟩
      · rw [ht, @Fin.insertNth_apply_same k (fun _ ↦ Fin (n + 1)) r i] at hspec'
        rw [ht, insTuple_same]
        exact (Prod.mk.inj (hM'.1 (_, _) hspec' (i, j) (Finset.mem_insert_self (i, j) M) rfl)).2
      · rw [ht, @Fin.insertNth_apply_succAbove k (fun _ ↦ Fin (n + 1)) r i] at hspec'
        rw [ht, insTuple_succAbove]
        have hspeca := Finset.mem_insert_of_mem (b := (i, j)) (holeTupleOfMatching_spec hM a)
        exact (Prod.mk.inj (hM'.1 (_, _) hspec' (_, _) hspeca rfl)).2
    have hfun : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (f : Fin m₁ → Fin n),
        α m₁ f = α m₂ (fun t ↦ f (Fin.cast hm.symm t)) := by intro _ _ hm _; subst hm; rfl
    rw [hfun _ (k + 1) hcard']; exact congrArg (α (k + 1)) (funext hcast)
private lemma totalDegree_phpPigeonPoly_mul_ge {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (i : Fin (n + 1)) {g : MvPolynomial (Fin (n + 1) × Fin n) R} (hg : g ≠ 0) :
    g.totalDegree + 1 ≤ (phpPigeonPoly i * g).totalDegree := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let degM : ((Fin (n + 1) × Fin n) →₀ ℕ) → ℕ := fun m ↦ m.sum fun _ e ↦ e
  obtain ⟨m_top, hm_top, hsup⟩ :=
    Finset.exists_mem_eq_sup g.support (MvPolynomial.support_nonempty.mpr hg) degM
  let S := g.support.filter fun m ↦ degM m = g.totalDegree
  obtain ⟨m₀, hm₀S, hm₀_max⟩ := S.exists_max_image (fun m ↦ m (i, j₀))
    ⟨m_top, Finset.mem_filter.mpr ⟨hm_top, hsup.symm⟩⟩
  have hm₀_supp : m₀ ∈ g.support := (Finset.mem_filter.mp hm₀S).1
  have hm₀_deg : degM m₀ = g.totalDegree := (Finset.mem_filter.mp hm₀S).2
  let m' := m₀ + Finsupp.single (i, j₀) 1
  have hm'_deg : degM m' = g.totalDegree + 1 := by
    change (m₀ + Finsupp.single (i, j₀) 1).sum (fun _ e ↦ e) = g.totalDegree + 1
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    exact congrArg (· + 1) hm₀_deg
  suffices hmem : m' ∈ (phpPigeonPoly i * g).support by
    rw [← hm'_deg]; exact MvPolynomial.le_totalDegree hmem
  rw [MvPolynomial.mem_support_iff, phpPigeonPoly, sub_mul, one_mul, Finset.sum_mul,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  have hc_one : g.coeff m' = 0 := by
    by_contra hnz; have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
    change degM m' ≤ g.totalDegree at hle; omega
  rw [hc_one, zero_sub, neg_ne_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hc_j₀ : (MvPolynomial.X (i, j₀) * g).coeff m' = g.coeff m₀ := by
    rw [mul_comm, MvPolynomial.coeff_mul_X m₀ (i, j₀) g]
  have hc_other : ∀ j ∈ Finset.univ.erase j₀, (MvPolynomial.X (i, j) * g).coeff m' = 0 := by
    intro j hj; have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1; rw [MvPolynomial.coeff_X_mul']
    by_cases hmem_ij : (i, j) ∈ m'.support
    · rw [ite_eq_left hmem_ij]; by_contra hnz
      let m₁ := m' - Finsupp.single (i, j) 1
      have hpos : 1 ≤ m' (i, j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem_ij)
      have hm₁_eq : m₁ + Finsupp.single (i, j) 1 = m' := by
        ext v; by_cases hv : v = (i, j)
        · subst hv; simp only [m₁, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [m₁, Finsupp.single_eq_of_ne hv]
      have hm₁_deg_add : degM m₁ + 1 = degM m' := by
        rw [← hm₁_eq]; change degM m₁ + 1 = (m₁ + Finsupp.single (i, j) 1).sum fun _ e ↦ e
        exact ((Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).trans
          (by rw [Finsupp.sum_single_index rfl])).symm
      have hm₁S : m₁ ∈ S := Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hnz, by omega⟩
      have hval := congrArg (fun f : (Fin (n + 1) × Fin n) →₀ ℕ ↦ f (i, j₀)) hm₁_eq
      have hne_pair : (i, j₀) ≠ (i, j) := fun h ↦ hjne (Prod.mk.inj h).2.symm
      simp only [Finsupp.add_apply, m', Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_pair, add_zero] at hval
      have := hm₀_max m₁ hm₁S; omega
    · exact ite_eq_right hmem_ij
  rw [hc_j₀, Finset.sum_eq_zero hc_other, add_zero]; exact MvPolynomial.mem_support_iff.mp hm₀_supp
private noncomputable def polyMatchingMap (R : Type*) [CommRing R] {n : ℕ}
    (β : Finset (Fin (n + 1) × Fin n) → ℤ) :
    MvPolynomial (Fin (n + 1) × Fin n) R →ₗ[R] R where
  toFun p := ∑ m ∈ p.support, p.coeff m * (β m.support : R)
  map_add' p q := by
    classical
    let U := p.support ∪ q.support
    have hpad : ∀ r : MvPolynomial (Fin (n + 1) × Fin n) R, r.support ⊆ U →
        (∑ m ∈ r.support, r.coeff m * (β m.support : R)) =
          ∑ m ∈ U, r.coeff m * (β m.support : R) := fun r hr ↦
      Finset.sum_subset hr fun m _ hm ↦ by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    rw [hpad p Finset.subset_union_left, hpad q Finset.subset_union_right,
      hpad (p + q) MvPolynomial.support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hc : (p + q).coeff m = p.coeff m + q.coeff m := (MvPolynomial.lcoeff R m).map_add p q
      rw [hc, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_subset MvPolynomial.support_smul fun m _ hm ↦ ?_).trans
      (Finset.sum_congr rfl fun m _ ↦ ?_)
    · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
private lemma polyMatchingMap_monomial {R : Type*} [CommRing R] {n : ℕ}
    (β : Finset (Fin (n + 1) × Fin n) → ℤ) (m : (Fin (n + 1) × Fin n) →₀ ℕ) (c : R) :
    polyMatchingMap R β (MvPolynomial.monomial m c) = c * (β m.support : R) := by
  classical
  change (∑ m' ∈ (MvPolynomial.monomial m c).support,
      (MvPolynomial.monomial m c).coeff m' * (β m'.support : R)) = c * (β m.support : R)
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial m c).support = {m} := by
      ext m'
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, Finset.mem_singleton]
      by_cases heq : m = m' <;> simp [heq, Ne.symm, hc]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
private lemma support_add_single_pos {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (v : σ)
    {k : ℕ} (hk : 0 < k) : (m + Finsupp.single v k).support = insert v m.support := by
  ext u; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
  by_cases huv : u = v <;> simp [huv, hk.ne']
private lemma card_support_le_sum {σ : Type*} (m : σ →₀ ℕ) :
    m.support.card ≤ m.sum fun _ e ↦ e := by
  rw [Finsupp.sum]
  exact (by simp : m.support.card = ∑ _ ∈ m.support, 1).trans_le
    (Finset.sum_le_sum fun x hx ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx))

/-- **Razborov–Buss Pigeonhole Design Theorem** (general form over any commutative ring):
for any commutative ring `R`, any `n ≥ 1`, and any degree bound `d` with `2 * d ≤ n + 1`, there
exists an `R`-linear map `ω : MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d →ₗ[R] R`
sending `1 ↦ 1` and annihilating every `f * g` of total degree at most `d` with
`f ∈ negPHPRing R n`. -/
theorem exists_negPHP_design_linearMap (R : Type*) [CommRing R] {n d : ℕ}
    (hn : 1 ≤ n) (hd : 2 * d ≤ n + 1) :
    ∃ ω : MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d →ₗ[R] R,
      ω ⟨1, (MvPolynomial.mem_restrictTotalDegree _ d 1).mpr (by simp)⟩ = 1 ∧
      ∀ f ∈ negPHPRing R n, ∀ g : MvPolynomial (Fin (n + 1) × Fin n) R,
        (hfg : (f * g).totalDegree ≤ d) →
        ω ⟨f * g, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hfg⟩ = 0 := by
  obtain ⟨β, hβ0, hβ_non, hβ_step⟩ := exists_matching_design (n := n) (d := d) hd
  let Φ := polyMatchingMap R β
  refine ⟨Φ.comp (MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d).subtype, ?_, ?_⟩
  · change Φ (MvPolynomial.monomial 0 1) = 1
    rw [polyMatchingMap_monomial, Finsupp.support_zero, hβ0]; simp
  · intro f hf g hfg; change Φ (f * g) = 0; classical
    have hpair_zero : ∀ (u v : Fin (n + 1) × Fin n),
        (u.2 = v.2 ∧ u.1 ≠ v.1 ∨ u.1 = v.1 ∧ u.2 ≠ v.2) →
        Φ (MvPolynomial.X u * MvPolynomial.X v * g) = 0 := fun u v huv ↦ by
      rw [g.as_sum, Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hmon : MvPolynomial.X u * MvPolynomial.X v * MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m + Finsupp.single u 1 + Finsupp.single v 1) (g.coeff m) := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        exact congrArg (fun e ↦ MvPolynomial.monomial e (g.coeff m)) (by abel)
      rw [hmon, polyMatchingMap_monomial]
      have hnot : ¬ IsMatchingSet (m + Finsupp.single u 1 + Finsupp.single v 1).support :=
        fun hM ↦ by
          have hs1 : u ∈ (m + Finsupp.single u 1 + Finsupp.single v 1).support := by
            rw [support_add_single_pos _ _ Nat.one_pos, support_add_single_pos _ _ Nat.one_pos]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hs2 : v ∈ (m + Finsupp.single u 1 + Finsupp.single v 1).support := by
            rw [support_add_single_pos _ _ Nat.one_pos]; exact Finset.mem_insert_self _ _
          rcases huv with ⟨h2, h1⟩ | ⟨h1, h2⟩
          · exact h1 (congrArg Prod.fst (hM.2 _ hs1 _ hs2 h2))
          · exact h2 (congrArg Prod.snd (hM.1 _ hs1 _ hs2 h1))
      rw [hβ_non _ hnot, Int.cast_zero, mul_zero]
    rcases mem_negPHPRing_iff.mp hf with
      ⟨i₁, i₂, j, hi, rfl⟩ | ⟨i, j₁, j₂, hj, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · exact hpair_zero (i₁, j) (i₂, j) (Or.inl ⟨rfl, hi⟩)
    · exact hpair_zero (i, j₁) (i, j₂) (Or.inr ⟨rfl, hj⟩)
    · by_cases hg0 : g = 0
      · subst hg0; simp
      · have hg_deg : g.totalDegree + 1 ≤ d :=
          (totalDegree_phpPigeonPoly_mul_ge hn i hg0).trans hfg
        conv_lhs => rw [g.as_sum]
        rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_card : m.support.card < d := (card_support_le_sum m).trans_lt
          (Nat.lt_of_le_of_lt (MvPolynomial.le_totalDegree hm) (by omega))
        rw [phpPigeonPoly, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum,
          polyMatchingMap_monomial]
        have hterm : ∀ j : Fin n,
            Φ (MvPolynomial.X (i, j) * MvPolynomial.monomial m (g.coeff m)) =
              g.coeff m * (β (insert (i, j) m.support) : R) := fun j ↦ by
          have hmon : MvPolynomial.X (i, j) * MvPolynomial.monomial m (g.coeff m) =
              MvPolynomial.monomial (m + Finsupp.single (i, j) 1) (g.coeff m) := by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
            exact congrArg (fun e ↦ MvPolynomial.monomial e (g.coeff m)) (add_comm _ _)
          rw [hmon, polyMatchingMap_monomial, support_add_single_pos m (i, j) Nat.one_pos]
        simp_rw [hterm, ← Finset.mul_sum]
        have hsum_Z : β m.support = ∑ j : Fin n, β (insert (i, j) m.support) := by
          by_cases hM : IsMatchingSet m.support
          · by_cases hidom : i ∈ matchDom m.support
            · rcases Finset.mem_image.mp hidom with ⟨⟨i', j₀⟩, hij₀, hfst⟩
              dsimp only at hfst; subst hfst
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Finset.insert_eq_of_mem hij₀]
              have hrest0 : ∀ j ∈ Finset.univ.erase j₀, β (insert (i', j) m.support) = 0 :=
                fun j hj ↦ hβ_non _ fun hM' ↦ (Finset.mem_erase.mp hj).1 <|
                  congrArg Prod.snd (hM'.1 (i', j) (Finset.mem_insert_self _ _) (i', j₀)
                    (Finset.mem_insert_of_mem hij₀) rfl)
              rw [Finset.sum_eq_zero hrest0, add_zero]
            · rw [← hβ_step m.support hM hm_card i hidom]
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
              have hjrng : j ∈ matchRng m.support := by
                by_contra hnr; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnr⟩)
              rcases Finset.mem_image.mp hjrng with ⟨⟨i', j'⟩, hij', hsnd⟩
              dsimp only at hsnd; subst hsnd
              exact hβ_non _ fun hM' ↦ hidom (Finset.mem_image.mpr ⟨(i', j'), hij',
                (congrArg Prod.fst (hM'.2 _ (Finset.mem_insert_self _ _) _
                  (Finset.mem_insert_of_mem hij') rfl)).symm⟩)
          · rw [hβ_non _ hM]; exact (Finset.sum_eq_zero fun j _ ↦
              hβ_non _ fun hM' ↦ hM (isMatchingSet_subset (Finset.subset_insert _ _) hM')).symm
        rw [hsum_Z, Int.cast_sum, sub_self]
    · rw [g.as_sum, Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [phpBoolPoly, sub_mul, map_sub]
      have hm2 : MvPolynomial.X (i, j) ^ 2 * MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m + Finsupp.single (i, j) 2) (g.coeff m) := by
        rw [sq, mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
        refine congrArg (fun e ↦ MvPolynomial.monomial e (g.coeff m)) ?_
        ext v; simp only [Finsupp.add_apply]; by_cases hv : v = (i, j)
        · subst hv; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hv, Finsupp.single_eq_of_ne hv]; omega
      have hm1 : MvPolynomial.X (i, j) * MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.monomial (m + Finsupp.single (i, j) 1) (g.coeff m) := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        exact congrArg (fun e ↦ MvPolynomial.monomial e (g.coeff m)) (add_comm _ _)
      rw [hm2, hm1, polyMatchingMap_monomial, polyMatchingMap_monomial,
        support_add_single_pos m (i, j) (by decide : 0 < 2),
        support_add_single_pos m (i, j) Nat.one_pos, sub_self]

/-- **Razborov–Buss Theorem (Degree $\lfloor n / 2 \rfloor$ Specialization)**:
for any commutative ring `R` and any `n ≥ 1`, $\neg\mathcal{PHP}_n$ admits a degree-`n / 2`
design linear map over `R`. -/
theorem exists_negPHP_half_design_linearMap (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ ω : MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R (n / 2) →ₗ[R] R,
      ω ⟨1, (MvPolynomial.mem_restrictTotalDegree _ (n / 2) 1).mpr (by simp)⟩ = 1 ∧
      ∀ f ∈ negPHPRing R n, ∀ g : MvPolynomial (Fin (n + 1) × Fin n) R,
        (hfg : (f * g).totalDegree ≤ n / 2) →
        ω ⟨f * g, (MvPolynomial.mem_restrictTotalDegree _ (n / 2) _).mpr hfg⟩ = 0 :=
  exists_negPHP_design_linearMap R hn ((Nat.mul_div_le n 2).trans (Nat.le_succ n))

/-- **Restricted Pigeonhole Design Corollary**:
for any commutative ring `R`, any `ρ : PartialInjection n` with `1 ≤ ρ.remSize`, and any `d` with
`2 * d ≤ ρ.remSize + 1`, the restricted system `ρ.restrictedNegPHP` admits a degree-`d` design
linear map over `R`. -/
theorem exists_restrictedNegPHP_design_linearMap (R : Type*) [CommRing R] {n d : ℕ}
    (ρ : PartialInjection n) (hrem : 1 ≤ ρ.remSize) (hd : 2 * d ≤ ρ.remSize + 1) :
    ∃ L : MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d →ₗ[R] R,
      L ⟨1, (MvPolynomial.mem_restrictTotalDegree _ d 1).mpr (by simp)⟩ = 1 ∧
      ∀ f ∈ ρ.restrictedNegPHP (R := R), ∀ g : MvPolynomial (Fin (n + 1) × Fin n) R,
        (hfg : (f * g).totalDegree ≤ d) →
        L ⟨f * g, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hfg⟩ = 0 := by
  classical
  let projVar : Fin (n + 1) × Fin n → MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R :=
    fun v ↦ if hex : ∃ u, ρ.freeVarEmbed u = v then MvPolynomial.X (Classical.choose hex) else 0
  let Ψ : MvPolynomial (Fin (n + 1) × Fin n) R →ₐ[R]
      MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R := MvPolynomial.aeval projVar
  have hΨ_deg : ∀ p : MvPolynomial (Fin (n + 1) × Fin n) R, (Ψ p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_le projVar fun v ↦ by
      dsimp only [projVar]; by_cases hex : ∃ u, ρ.freeVarEmbed u = v
      · rw [dite_eq_left hex]; exact totalDegree_X_le_one _
      · rw [dite_eq_right hex]; simp
  have hΨ_embed : ∀ h : MvPolynomial (Fin (ρ.remSize + 1) × Fin ρ.remSize) R,
      Ψ (ρ.embedPoly h) = h := fun h ↦ by
    induction h using MvPolynomial.induction_on with
    | C c => simp [Ψ, PartialInjection.embedPoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p u hp =>
      rw [map_mul, map_mul, hp, PartialInjection.embedPoly_X]; congr 1
      dsimp only [Ψ]; rw [MvPolynomial.aeval_X]
      have hex : ∃ u', ρ.freeVarEmbed u' = ρ.freeVarEmbed u := ⟨u, rfl⟩
      dsimp only [projVar]; rw [dite_eq_left hex]
      exact congrArg MvPolynomial.X (ρ.freeVarEmbed_injective (Classical.choose_spec hex))
  obtain ⟨ω₀, hω₀_one, hω₀_ann⟩ := exists_negPHP_design_linearMap R hrem hd
  let Ψ_lin : MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d →ₗ[R]
      MvPolynomial.restrictTotalDegree (Fin (ρ.remSize + 1) × Fin ρ.remSize) R d :=
    { toFun := fun p ↦ ⟨Ψ p.1, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr
        ((hΨ_deg p.1).trans ((MvPolynomial.mem_restrictTotalDegree _ d p.1).mp p.2))⟩
      map_add' := fun p q ↦ Subtype.ext (map_add Ψ p.1 q.1)
      map_smul' := fun c p ↦ Subtype.ext (AlgHom.map_smul_of_tower Ψ c p.1) }
  refine ⟨ω₀.comp Ψ_lin, by simpa [Ψ_lin, Ψ] using hω₀_one, fun f hf g hfg ↦ ?_⟩
  rcases ρ.mem_restrictedNegPHP_iff hf with rfl | ⟨h, hh, rfl⟩
  · have hz : (⟨(0 : MvPolynomial (Fin (n + 1) × Fin n) R) * g,
        (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hfg⟩ :
        MvPolynomial.restrictTotalDegree (Fin (n + 1) × Fin n) R d) = 0 := by ext; simp
    rw [hz, map_zero]
  · change ω₀ ⟨Ψ (ρ.embedPoly h * g), _⟩ = 0
    have hmul : Ψ (ρ.embedPoly h * g) = h * Ψ g := by rw [map_mul, hΨ_embed h]
    have hdeg' : (h * Ψ g).totalDegree ≤ d := by rw [← hmul]; exact (hΨ_deg _).trans hfg
    rw [show (⟨Ψ (ρ.embedPoly h * g),
        (MvPolynomial.mem_restrictTotalDegree _ d _).mpr ((hΨ_deg _).trans hfg)⟩ :
        MvPolynomial.restrictTotalDegree (Fin (ρ.remSize + 1) × Fin ρ.remSize) R d) =
        ⟨h * Ψ g, (MvPolynomial.mem_restrictTotalDegree _ d _).mpr hdeg'⟩ from Subtype.ext hmul]
    exact hω₀_ann h hh (Ψ g) hdeg'

end RazborovBuss
end ProofComplexity
