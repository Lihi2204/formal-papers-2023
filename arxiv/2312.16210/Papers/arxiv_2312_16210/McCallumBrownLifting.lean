module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v2), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder
public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic
public import Papers.arxiv_2312_16210.Prerequisites.AlgebraicGeometry.Real.VarietyDelineability.McCallumBrown
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Topology.Connected.Basic
import Papers.arxiv_2312_16210.VarietyDelineability

/-!
# McCallum–Brown Two-Equation Lifting Pipeline (Section 5.1)

Formalization of Theorem 5.1 (`[McCallumBrown2009, Theorem 4.1]`) and its combination with
Corrected Theorem 5.3 (`[McCallumBrown2009, Theorem 4.2 corrected]`) from Section 5 of Davenport,
England, McCallum, and Uncu, *Iterated Resultants and Rational Functions in Real Quantifier
Elimination* (`arXiv:2312.16210v2`).

## Main declarations

* `Papers.arxiv_2312_16210.theorem_5_1_variety_delineable`: Theorem 5.1 (`[McCallumBrown2009,
  Theorem 4.1]`), establishing analytic variety delineability of `V(f, g)` over `S` via
  `PaperLib`'s unconditional proof `AlgebraicGeometry.mcCallumBrown_variety_delineability` under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* `Papers.arxiv_2312_16210.mccallum_brown_two_equation_lifting`: combined two-equation lifting
  theorem showing that under the hypotheses of Theorem 5.1 and Theorem 5.3, `V(f, g)` is analytic
  variety delineable on `S` and `h` is sign-invariant on every section of `V(f, g)` over `S`.
* `Papers.arxiv_2312_16210.mccallum_brown_lifting_witness`: unconditional joint-hypothesis
  satisfiability witness under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  for the combined Theorem 5.1 + Theorem 5.3 hypotheses and conclusions.

## Source correspondence

* `arXiv:2312.16210v2`, Section 5.1 (`[McCallumBrown2009, Theorem 4.1]`):
  `theorem_5_1_variety_delineable`.
* `arXiv:2312.16210v2`, Section 5 intro & Section 5.1 (two-equation CAD lifting step combining
  Theorems 4.1 and 4.2): `mccallum_brown_two_equation_lifting`, `mccallum_brown_lifting_witness`.

## Formalization Notes

None. `AlgebraicGeometry.mcCallumBrown_variety_delineability` is proved unconditionally in
`PaperLib.AlgebraicGeometry.Real.VarietyDelineability.McCallumBrown` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), so every declaration in this module holds without
megatheorem or custom axioms.
-/

public section

namespace Papers.arxiv_2312_16210

open AlgebraicGeometry MvPolynomial

/-- **Theorem 5.1 (`[McCallumBrown2009, Theorem 4.1]`)**: Let `f, g ∈ ℝ[x_0, …, x_{d-1}, y, z]`
be relatively prime real polynomials of positive fiber total degree, let `D ∈ ℝ[x]` be a nonzero
generalized discriminant of `f` and `g`, and let `S ⊆ ℝ^d` be a simply connected `dim`-dimensional
real analytic submanifold over which `f` and `g` have constant finite total complex multiplicity
`N`, `D` is order-invariant, and no common real zero of `f` and `g` in `S × ℝ^2` annihilates all
four fiber partial derivatives `f_y, f_z, g_y, g_z`. Then the real variety `V` of `f` and `g` is
analytic delineable on `S` with respect to `y` and `z`. Instantiates
`AlgebraicGeometry.mcCallumBrown_variety_delineability` (proved unconditionally in `PaperLib` under
standard Lean axioms). -/
theorem theorem_5_1_variety_delineable {d dim N : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    (hf_deg : 0 < fiberTotalDegree f) (hg_deg : 0 < fiberTotalDegree g)
    (hcop : IsRelPrime f g) {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hS_sc : SimplyConnectedSpace S)
    (hN : HasConstantTotalComplexMultiplicity ![f, g] S N)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) :
    IsAnalyticVarietyDelineable dim ![f, g] S :=
  mcCallumBrown_variety_delineability hf_deg hg_deg hcop hD hD_ne hS hS_sc hN hD_ord hreg

/-- **Combined McCallum–Brown two-equation CAD lifting theorem (Theorems 5.1 & 5.3)**:
under the hypotheses of Theorem 5.1 for `(f, g, D, S)` together with a nonzero generalized resultant
`R` of `(f, g, h)` that is order-invariant on `S`, the real variety `V(f, g)` is analytic
delineable on `S` and `h` is sign-invariant on every section of `V(f, g)` over `S`. -/
theorem mccallum_brown_two_equation_lifting {d dim N : ℕ}
    {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    (hf_deg : 0 < fiberTotalDegree f) (hg_deg : 0 < fiberTotalDegree g)
    (hh_deg : 0 < fiberTotalDegree h)
    (hcop : IsRelPrime f g) {D R : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    (hR : IsGeneralizedResultant ![f, g] h R) (hR_ne : R ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hS_sc : SimplyConnectedSpace S)
    (hN : HasConstantTotalComplexMultiplicity ![f, g] S N)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) :
    ∃ (k : ℕ) (θ : Fin k → (Fin d → ℝ) → (Fin 2 → ℝ)) (m : Fin k → ℕ),
      (∀ j, TauCeti.AnalyticOnSubmanifold dim (θ j) S) ∧
      (∀ i j, i ≠ j → ∀ x ∈ S, θ i x ≠ θ j x) ∧
      (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
        (MvPolynomial.eval (Sum.elim x y) f = 0 ∧
         MvPolynomial.eval (Sum.elim x y) g = 0) ↔ ∃ j, θ j x = y) ∧
      (∀ j, 0 < m j) ∧
      (∀ j, ∀ x ∈ S,
        complexIntersectionMult
          (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
          (fun i ↦ (θ j x i : ℂ)) = (m j : ℕ∞)) ∧
      (∀ j, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x (θ j x)) h) S) := by
  have hdelin := theorem_5_1_variety_delineable hf_deg hg_deg hcop hD hD_ne hS hS_sc hN hD_ord hreg
  have : SimplyConnectedSpace S := hS_sc
  have hS_conn : IsConnected S := isConnected_iff_connectedSpace.2 inferInstance
  exact theorem_5_3_all_sections hf_deg hg_deg hh_deg hR hR_ne hS hS_conn hdelin hR_ord hreg

/-- **Joint-hypothesis non-vacuity witness under standard Lean axioms**: for `d = 1`, `p(x) = x₀`,
`q(x) = x₀^2`, `f = y - x₀`, `g = z - x₀^2`, `h = (y - x₀) * z + 1`, `D = 1`, `R = 1`, and
`S = Set.univ`, every hypothesis and conclusion of Theorems 5.1 and 5.3 holds simultaneously
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem mccallum_brown_lifting_witness :
    let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
    let f : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
      MvPolynomial.X (Sum.inr 0) - MvPolynomial.rename Sum.inl p
    let g : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
      MvPolynomial.X (Sum.inr 1) - MvPolynomial.rename Sum.inl q
    let h : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := f * MvPolynomial.X (Sum.inr 1) + 1
    let D : MvPolynomial (Fin 1) ℝ := 1
    let R : MvPolynomial (Fin 1) ℝ := 1
    let S : Set (Fin 1 → ℝ) := Set.univ
    0 < fiberTotalDegree f ∧ 0 < fiberTotalDegree g ∧ 0 < fiberTotalDegree h ∧
    IsRelPrime f g ∧ IsGeneralizedDiscriminant ![f, g] D ∧ D ≠ 0 ∧
    IsGeneralizedResultant ![f, g] h R ∧ R ≠ 0 ∧
    TauCeti.IsAnalyticSubmanifold 1 S ∧ SimplyConnectedSpace S ∧
    HasConstantTotalComplexMultiplicity ![f, g] S 1 ∧
    (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) ∧
    (∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y) ∧
    IsAnalyticVarietyDelineable 1 ![f, g] S ∧
    TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x ![x 0, x 0 ^ 2]) h) S := by
  intro p q f g h D R S
  obtain ⟨hf_deg, hg_deg, hcop, hD, hD_ne, hS, hS_sc, hN, hD_ord, hreg, hdelin⟩ :=
    graph_pair_satisfies_mcCallumBrown_hypotheses 1 p q
  have hh_deg : 0 < fiberTotalDegree h := by
    have hev : MvPolynomial.eval (Sum.elim ![0] ![1, 1]) h ≠
        MvPolynomial.eval (Sum.elim ![0] ![0, 0]) h := by
      simp [h, f, p]
    by_contra h0
    have hle : fiberTotalDegree h = 0 := by omega
    have hsub := totalDegree_specializeBase_le (RingHom.id ℝ) (![0] : Fin 1 → ℝ) h
    rw [hle, Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hsub
    have hev1 : MvPolynomial.eval (Sum.elim (![0] : Fin 1 → ℝ) ![1, 1]) h =
        MvPolynomial.eval ![1, 1] (specializeBase (RingHom.id ℝ) ![0] h) := by
      rw [eval_specializeBase]; rfl
    have hev0 : MvPolynomial.eval (Sum.elim (![0] : Fin 1 → ℝ) ![0, 0]) h =
        MvPolynomial.eval ![0, 0] (specializeBase (RingHom.id ℝ) ![0] h) := by
      rw [eval_specializeBase]; rfl
    apply hev
    rw [hev1, hev0, hsub]; simp
  have hR : IsGeneralizedResultant ![f, g] h R := by
    rw [isGeneralizedResultant_iff]
    have h1 : (MvPolynomial.rename Sum.inl R : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) =
        h - MvPolynomial.X (Sum.inr 1) * f := by simp [R, h]; ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton h)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self 0))))
  have hsign :
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x ![x 0, x 0 ^ 2]) h) S := by
    have heq : (fun x : Fin 1 → ℝ ↦ MvPolynomial.eval (Sum.elim x ![x 0, x 0 ^ 2]) h) =
        fun _ ↦ (1 : ℝ) := funext fun x ↦ by simp [h, f, p]
    rw [heq]; exact TauCeti.signInvariant_const 1
  exact ⟨hf_deg, hg_deg, hh_deg, hcop, hD, hD_ne, hR, one_ne_zero, hS, hS_sc, hN,
    hD_ord, hD_ord, hdelin, hsign⟩

end Papers.arxiv_2312_16210
