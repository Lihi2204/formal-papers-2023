module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Data.Finset.CountingToolbox.FilterIntervals
public import PaperLib.RingTheory.GradedResolution.LinearQuotients
public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.StanleyReisner.PathIdeal

/-!
# Core Definitions for Powers of Path Ideals of Line Graphs

Core definitions and canonical carrier abbreviations for the formalization of Jiawen Shan and
Dancheng Lu, *Regularity of powers of path ideals of line graphs* (`arXiv:2305.00670v3`,
`main.tex`; published version DOI `10.1080/00927872.2024.2367170`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live strictly inside `namespace Papers.«arxiv-2305.00670»` and build directly on
`SimpleGraph.pathGraph`, `SimpleGraph.pathIdeal`, `SimpleGraph.pathSegmentMonomial`,
`Finset.CountingToolbox.weakCompositions`, `MvPolynomial.IsMonomialIdeal`,
`MvPolynomial.HasLinearQuotients`, `MvPolynomial.IsQuasiLinear`, `TauCeti.IsLinearResolution`,
`TauCeti.polyReg`, `TauCeti.polyBetti`, `TauCeti.totalBetti`, and `TauCeti.polyPd`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

/-- The `n`-vertex line graph $L_n$ (`SimpleGraph.pathGraph n` on `Fin n`). -/
abbrev lineGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.pathGraph n

/-- The `t`-path ideal $I_t(L_n)$ of the line graph `SimpleGraph.pathGraph n` in
`MvPolynomial (Fin n) R`. -/
noncomputable abbrev linePathIdeal (R : Type*) [CommSemiring R] (n t : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  (SimpleGraph.pathGraph n).pathIdeal R t

/-- The `k`-th contiguous `t`-segment monomial generator $u_{k+1} = x_{k+1} \cdots x_{k+t}$ of
`(SimpleGraph.pathGraph n).pathIdeal R t` (`0 ≤ k ≤ n - t`). -/
noncomputable abbrev pathSegmentGen (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (k : Fin (n - t + 1)) : MvPolynomial (Fin n) R :=
  SimpleGraph.pathSegmentMonomial R ht k

/-- Exponent vector `∑ i, a i • SimpleGraph.pathSegmentExp ht i` in `Fin n →₀ ℕ` of the product
`∏ i, u_i ^ (a i)` of contiguous `t`-segment generators of
`(SimpleGraph.pathGraph n).pathIdeal R t`. -/
noncomputable def pathSegmentPowExp {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    Fin n →₀ ℕ :=
  ∑ i : Fin (n - t + 1), a i • SimpleGraph.pathSegmentExp ht i

/-- Definitional formula for `pathSegmentPowExp`. -/
lemma pathSegmentPowExp_def {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    pathSegmentPowExp ht a = ∑ i : Fin (n - t + 1), a i • SimpleGraph.pathSegmentExp ht i :=
  rfl

/-- The integer-valued path-ideal regularity function $\Gamma(n, t)$ defined by
`p * (t - 1)` when `n = p * (t + 1) + d` with `d < t`, and `(p + 1) * (t - 1)` when
`n = p * (t + 1) + t` (valued in `ℤ` so that `t - 1 = -1` when `t = 0`). -/
def pathIdealGamma (n t : ℕ) : ℤ :=
  if n % (t + 1) < t then ((n / (t + 1) : ℕ) : ℤ) * ((t : ℤ) - 1)
  else (((n / (t + 1) : ℕ) : ℤ) + 1) * ((t : ℤ) - 1)

/-- Definitional formula for `pathIdealGamma`. -/
lemma pathIdealGamma_def (n t : ℕ) :
    pathIdealGamma n t =
      if n % (t + 1) < t then ((n / (t + 1) : ℕ) : ℤ) * ((t : ℤ) - 1)
      else (((n / (t + 1) : ℕ) : ℤ) + 1) * ((t : ℤ) - 1) :=
  rfl

/-- The variable support $\mathrm{supp}(I)$ of a monomial ideal `I`: the union of the variable
supports of its minimal monomial exponents. -/
def monomialIdealSupport {V R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) : Set V :=
  ⋃ α ∈ MvPolynomial.minimalMonomialExponents I, (α.support : Set V)

/-- Definitional formula for `monomialIdealSupport`. -/
lemma monomialIdealSupport_def {V R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) :
    monomialIdealSupport I = ⋃ α ∈ MvPolynomial.minimalMonomialExponents I, (α.support : Set V) :=
  rfl

/-- Membership characterization for `monomialIdealSupport`. -/
@[simp, grind =]
lemma mem_monomialIdealSupport_iff {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {v : V} :
    v ∈ monomialIdealSupport I ↔ ∃ α ∈ MvPolynomial.minimalMonomialExponents I, v ∈ α.support := by
  simp [monomialIdealSupport_def]

/-- Canonical strictly descending lexicographic enumeration of
`Finset.CountingToolbox.weakCompositions (n - t + 1) s`, constructed via `Finset.orderIsoOfFin`
on the image of `weakCompositions (n - t + 1) s` in `OrderDual (Lex (Fin (n - t + 1) → ℕ))`. -/
noncomputable def pathPowOrderEnum (n t s : ℕ)
    (j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card) :
    Fin (n - t + 1) → ℕ :=
  ofLex (OrderDual.ofDual ((Finset.orderIsoOfFin
    ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map
      (toLex.trans OrderDual.toDual).toEmbedding)
    (Finset.card_map _)) j).1)

/-- Definitional formula for `pathPowOrderEnum`. -/
lemma pathPowOrderEnum_def (n t s : ℕ)
    (j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card) :
    pathPowOrderEnum n t s j =
      ofLex (OrderDual.ofDual ((Finset.orderIsoOfFin
        ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).map
          (toLex.trans OrderDual.toDual).toEmbedding)
        (Finset.card_map _)) j).1) :=
  rfl

/-- For `t ≤ n` and `a : Fin (n - t + 1) → ℕ`, the finite set of variables
`{X_{i - 1} | 1 ≤ i ≤ n - t, 0 < a i}` in `Fin n` generating the linear-quotients colon ideal at
`a`. -/
def pathPowColonVars {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin (n - t) ↦ 0 < a j.succ).map
    ((Fin.castAddEmb t).trans (Fin.castOrderIso (Nat.sub_add_cancel ht)).toEmbedding)

/-- Definitional formula for `pathPowColonVars`. -/
lemma pathPowColonVars_def {n t : ℕ} (ht : t ≤ n) (a : Fin (n - t + 1) → ℕ) :
    pathPowColonVars ht a =
      (Finset.univ.filter fun j : Fin (n - t) ↦ 0 < a j.succ).map
        ((Fin.castAddEmb t).trans (Fin.castOrderIso (Nat.sub_add_cancel ht)).toEmbedding) :=
  rfl

/-- The suffix-adjoined path-power ideal
`(SimpleGraph.pathGraph n).pathIdeal R t ^ s ⊔ Ideal.span {u_k | m ≤ k.1}` in
`MvPolynomial (Fin n) R`, obtained by adjoining to `I_t(L_n)^s` all contiguous `t`-segment
generators `SimpleGraph.pathSegmentMonomial R ht k` with 0-indexed starting coordinate `m ≤ k.1`.
-/
noncomputable def pathIdealAddSuffix (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (s m : ℕ) : Ideal (MvPolynomial (Fin n) R) :=
  (SimpleGraph.pathGraph n).pathIdeal R t ^ s ⊔
    Ideal.span {p : MvPolynomial (Fin n) R |
      ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k}

/-- Definitional formula for `pathIdealAddSuffix`. -/
lemma pathIdealAddSuffix_def (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n) (s m : ℕ) :
    pathIdealAddSuffix R ht s m =
      (SimpleGraph.pathGraph n).pathIdeal R t ^ s ⊔
        Ideal.span {p : MvPolynomial (Fin n) R |
          ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} :=
  rfl

end Papers.arxiv_2305_00670

end
