module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "On spectrum
   of corona product of duplication signed graph and its application", arXiv:2312.12843,
   https://arxiv.org/abs/2312.12843. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12843.Spectra

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integral and Equienergetic Signed Graphs via Duplication Add-Vertex Corona

Applications of the duplication add-vertex corona spectrum from Sonar and Srivastava
(`arXiv:2312.12843`, Section 4), together with explicit counterexamples and sharp repairs for
discrepancies across Sections 3.2 and 4:

## Main declarations

- **Integral signed graphs and sharp repairs (Section 4.1)**: `IsIntegralSignedGraph`,
  `isIntegralSignedGraph_iff_forall_mem_roots`,
  `isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff` (sharp repair adding `(r, k)`-
  co-regularity and dropping integrality of `Γ_{1μ}`), and
  `isIntegralSignedGraph_dupAddVertexCorona_star_iff` (sharp repair using eigenvalues of `Γ_{1μ}`
  and dropping integrality of `Γ₁, Γ₂`).
- **Signed energy and equienergetic family construction (Section 4.2)**: `signedEnergy`,
  `signedEnergy_eq_sum_roots`, `dupAddVertexCorona_noncospectral_equienergetic`,
  `canonicalDupAddVertexCorona_noncospectral_equienergetic`, the sharp co-regular corollary
  `canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular`, and concrete joint
  satisfiability witness `canonicalDupAddVertexCorona_noncospectral_equienergetic_witness`.
- **Verified counterexamples**: `cor1_coRegular_counterexample`,
  `cor2_star_unbalanced_counterexample`, `cor3_4_part2_counterexample`,
  `prop4_1_netRegular_counterexample`, `prop4_1_forward_counterexample`,
  `prop4_2_star_counterexample`, and `cor4_3_1_regular_counterexample`.

## Source correspondence

- `\label{TH3}` (`main.tex` line 579): `dupAddVertexCorona_noncospectral_equienergetic`,
  `canonicalDupAddVertexCorona_noncospectral_equienergetic`.

## Formalization Notes

Documents and disproves the source discrepancies in Corollaries `\label{C1}`,
Corollary 3.4(2), Propositions 4.1 and 4.2, and Corollary 4.3.1, and supplies sharp repaired
statements (Table 1 counterexamples live in `Structure.lean`).
-/

@[expose] public section

open Finset SimpleGraph
open scoped Matrix Polynomial RatFunc

namespace Papers.arxiv_2312_12843

/-! ### 1. Integral Signed Graphs and Sharp Characterizations -/

section IntegralSignedGraphs

/-- A finite signed graph `(G, σ)` is *integral* if every eigenvalue of its signed adjacency
matrix `A(G, σ)` is an integer. -/
def IsIntegralSignedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : Prop :=
  ∀ i : Fin (Fintype.card V), ∃ m : ℤ, (m : ℝ) = signedAdjEigenvalues G σ i

theorem isIntegralSignedGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    IsIntegralSignedGraph G σ ↔
      ∀ i : Fin (Fintype.card V), ∃ m : ℤ, (m : ℝ) = signedAdjEigenvalues G σ i := Iff.rfl

@[simp, grind =]
theorem isIntegralSignedGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    IsIntegralSignedGraph G σ ↔
      ∀ i : Fin (Fintype.card V), ∃ m : ℤ, (m : ℝ) = signedAdjEigenvalues G σ i := Iff.rfl

/-- `IsIntegralSignedGraph G σ` holds iff every real root of `charpoly A(G, σ)` is an integer. -/
theorem isIntegralSignedGraph_iff_forall_mem_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    IsIntegralSignedGraph G σ ↔
      ∀ x ∈ (signedAdjMatrix G σ ℝ).charpoly.roots, ∃ m : ℤ, (m : ℝ) = x := by
  rw [isIntegralSignedGraph_def, roots_charpoly_signedAdjMatrix_real]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨fun h x ⟨i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h _ ⟨i, rfl⟩⟩

theorem isIntegralSignedGraph_iff_forall_isRoot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    IsIntegralSignedGraph G σ ↔
      ∀ x : ℝ, (signedAdjMatrix G σ ℝ).charpoly.IsRoot x → ∃ m : ℤ, (m : ℝ) = x := by
  rw [isIntegralSignedGraph_iff_forall_mem_roots]
  have hne : (signedAdjMatrix G σ ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  simp only [Polynomial.mem_roots hne]

theorem isIntegralSignedGraph_of_areACospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {σ₂ : G₂.EdgeLabeling ℤˣ} (hco : AreACospectral G₁ σ₁ G₂ σ₂) :
    IsIntegralSignedGraph G₁ σ₁ ↔ IsIntegralSignedGraph G₂ σ₂ := by
  rw [isIntegralSignedGraph_iff_forall_mem_roots, isIntegralSignedGraph_iff_forall_mem_roots,
    (areACospectral_def _ _ _ _).mp hco]

theorem isIntegralSignedGraph_muSignature_iff_of_isBalanced {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ}
    (hbal : IsBalanced σ) (μ : V → ℤˣ) :
    IsIntegralSignedGraph G (muSignature G μ) ↔ IsIntegralSignedGraph G σ :=
  isIntegralSignedGraph_of_areACospectral (areACospectral_muSignature_of_isBalanced μ hbal).symm

private lemma coRegCubic_monic' (k c lam2 : ℝ) :
    (Polynomial.X ^ 3 - Polynomial.C k * Polynomial.X ^ 2 -
      Polynomial.C (c + lam2) * Polynomial.X + Polynomial.C (k * lam2)).Monic := by
  let tail : ℝ[X] := Polynomial.C k * Polynomial.X ^ 2 + Polynomial.C (c + lam2) * Polynomial.X -
    Polynomial.C (k * lam2)
  rw [show Polynomial.X ^ 3 - Polynomial.C k * Polynomial.X ^ 2 -
      Polynomial.C (c + lam2) * Polynomial.X + Polynomial.C (k * lam2) = Polynomial.X ^ 3 - tail by
    simp only [tail]; ring]
  exact Polynomial.monic_X_pow_sub (by dsimp [tail]; compute_degree! : tail.degree < (3 : ℕ))

private lemma starQuartic_monic' (c₁ c₂ c₀ : ℝ) :
    (Polynomial.X ^ 4 - Polynomial.C c₁ * Polynomial.X ^ 2 - Polynomial.C c₂ * Polynomial.X +
      Polynomial.C c₀).Monic := by
  let tail : ℝ[X] := Polynomial.C c₁ * Polynomial.X ^ 2 + Polynomial.C c₂ * Polynomial.X -
    Polynomial.C c₀
  rw [show Polynomial.X ^ 4 - Polynomial.C c₁ * Polynomial.X ^ 2 - Polynomial.C c₂ * Polynomial.X +
      Polynomial.C c₀ = Polynomial.X ^ 4 - tail by simp only [tail]; ring]
  exact Polynomial.monic_X_pow_sub (by dsimp [tail]; compute_degree! : tail.degree < (4 : ℕ))

/-- **Sharp repaired Proposition 4.1**: when `Γ₁` and `Γ₂` are nonempty and `Γ₂` is
`(r, k)`-co-regular with canonical marking, `Γ₁ ⊛ Γ₂` is integral iff `Γ₂` is integral and every
real root of each co-regular cubic `x^3 - k x^2 - (n₂ + λ'_{1i}^2) x + k λ'_{1i}^2` is an
integer. -/
theorem isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) {r : ℕ} {k : ℤ}
    (hco : IsCoRegular G₂ σ₂ r k) :
    IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
        (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ (canonicalMarking G₂ σ₂)) ↔
      IsIntegralSignedGraph G₂ σ₂ ∧ ∀ i : Fin (Fintype.card V₁), ∀ x : ℝ,
        (Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 -
          Polynomial.C ((Fintype.card V₂ : ℝ) +
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) * Polynomial.X +
          Polynomial.C ((k : ℝ) *
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)).IsRoot x →
        ∃ m : ℤ, (m : ℝ) = x := by
  let cubic : Fin (Fintype.card V₁) → ℝ[X] := fun i ↦
    Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C ((Fintype.card V₂ : ℝ) +
        (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) * Polynomial.X +
      Polynomial.C ((k : ℝ) * (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)
  rw [isIntegralSignedGraph_iff_forall_mem_roots, isIntegralSignedGraph_iff_forall_mem_roots,
    roots_charpoly_dupAddVertexCorona_coRegular G₁ μ₁ G₂ σ₂ hco]
  simp only [Multiset.mem_add, Multiset.mem_nsmul, Multiset.mem_bind, Finset.mem_val,
    Finset.mem_univ, true_and]
  have hcard1 : Fintype.card V₁ ≠ 0 := Fintype.card_ne_zero
  have hcubic_ne : ∀ i, cubic i ≠ 0 := fun i ↦ (coRegCubic_monic' _ _ _).ne_zero
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun i x hroot ↦ h x (Or.inr ⟨i, (Polynomial.mem_roots
      (hcubic_ne i)).mpr hroot⟩)⟩
    by_cases hxk : x = (k : ℝ)
    · exact ⟨k, hxk.symm⟩
    · exact h x (Or.inl ⟨hcard1, (Multiset.mem_erase_of_ne hxk).mpr hx⟩)
  · rintro ⟨hG₂, hc⟩ x (⟨_, hx⟩ | ⟨i, hx⟩)
    · exact hG₂ x (Multiset.mem_of_mem_erase hx)
    · exact hc i x ((Polynomial.mem_roots (hcubic_ne i)).mp hx)

/-- Canonical-marking specialization of `isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff`.
-/
theorem isIntegralSignedGraph_canonicalDupAddVertexCorona_coRegular_iff {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Nonempty V₁] [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    {r : ℕ} {k : ℤ} (hco : IsCoRegular G₂ σ₂ r k) :
    IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ↔
      IsIntegralSignedGraph G₂ σ₂ ∧ ∀ i : Fin (Fintype.card V₁), ∀ x : ℝ,
        (Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 -
          Polynomial.C ((Fintype.card V₂ : ℝ) +
            (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2) * Polynomial.X +
          Polynomial.C ((k : ℝ) *
            (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2)).IsRoot x →
        ∃ m : ℤ, (m : ℝ) = x := by
  simpa only [canonicalDupAddVertexCoronaSig_def, canonicalMuSignature_def] using
    isIntegralSignedGraph_dupAddVertexCorona_coRegular_iff G₁ (canonicalMarking G₁ σ₁) G₂ σ₂ hco

private lemma isIntegral_of_X_pow_mul_prod {V V₁ : Type*} [Fintype V] [DecidableEq V] [Fintype V₁]
    {G' : SimpleGraph V} [DecidableRel G'.Adj] {σ' : G'.EdgeLabeling ℤˣ} {k : ℕ}
    {q : Fin (Fintype.card V₁) → ℝ[X]} (hq : ∀ i, (q i).Monic)
    (hchar : (signedAdjMatrix G' σ' ℝ).charpoly = Polynomial.X ^ k * ∏ i, q i) :
    IsIntegralSignedGraph G' σ' ↔ ∀ i, ∀ x : ℝ, (q i).IsRoot x → ∃ m : ℤ, (m : ℝ) = x := by
  have hq_ne : ∀ i, q i ≠ 0 := fun i ↦ (hq i).ne_zero
  have hprod_ne : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne i
  have hX_ne : (Polynomial.X : ℝ[X]) ^ k ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [isIntegralSignedGraph_iff_forall_mem_roots, hchar,
    Polynomial.roots_mul (mul_ne_zero hX_ne hprod_ne), Polynomial.roots_pow,
    Polynomial.roots_X, Multiset.nsmul_singleton, Polynomial.roots_prod q Finset.univ hprod_ne]
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_bind, Finset.mem_val,
    Finset.mem_univ, true_and]
  constructor
  · intro h i x hx
    exact h x (Or.inr ⟨i, (Polynomial.mem_roots (hq_ne i)).mpr hx⟩)
  · rintro h x (⟨_, rfl⟩ | ⟨i, hx⟩)
    · exact ⟨0, Int.cast_zero⟩
    · exact h i x ((Polynomial.mem_roots (hq_ne i)).mp hx)

/-- **Sharp repaired Proposition 4.2**: for `Γ₂ = (K_{1, n₂}, σ₂)` (`n₂ ≥ 1`) with canonical
marking, `Γ₁ ⊛ Γ₂` is integral iff every real root of each quartic
`x^4 - (2 n₂ + 1 + λ'_{1i}^2) x^2 - 2 n₂ μ₂(c) x + n₂ λ'_{1i}^2` is an integer. -/
theorem isIntegralSignedGraph_dupAddVertexCorona_star_iff {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (μ₁ : V₁ → ℤˣ) (c : V₂) (σ₂ : (starGraph c).EdgeLabeling ℤˣ) (hcard : 2 ≤ Fintype.card V₂) :
    IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ (starGraph c))
        (dupAddVertexCoronaSig G₁ μ₁ (starGraph c) σ₂
          (canonicalMarking (starGraph c) σ₂)) ↔
      ∀ i : Fin (Fintype.card V₁), ∀ x : ℝ,
        (Polynomial.X ^ 4 - Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) + 1 +
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            ((canonicalMarking (starGraph c) σ₂ c : ℤ) : ℝ)) * Polynomial.X +
          Polynomial.C (((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)).IsRoot x →
        ∃ m : ℤ, (m : ℝ) = x :=
  isIntegral_of_X_pow_mul_prod (fun _ ↦ starQuartic_monic' _ _ _)
    (charpoly_signedAdjMatrix_dupAddVertexCorona_star G₁ μ₁ c σ₂ hcard)

/-- Balanced-`Γ₁` specialization of `isIntegralSignedGraph_dupAddVertexCorona_star_iff` using the
eigenvalues of `(G₁, σ₁)`. -/
theorem isIntegralSignedGraph_dupAddVertexCorona_star_iff_of_isBalanced {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} (hbal : IsBalanced σ₁) (μ₁ : V₁ → ℤˣ)
    (c : V₂) (σ₂ : (starGraph c).EdgeLabeling ℤˣ) (hcard : 2 ≤ Fintype.card V₂) :
    IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ (starGraph c))
        (dupAddVertexCoronaSig G₁ μ₁ (starGraph c) σ₂
          (canonicalMarking (starGraph c) σ₂)) ↔
      ∀ i : Fin (Fintype.card V₁), ∀ x : ℝ,
        (Polynomial.X ^ 4 - Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) + 1 +
            (signedAdjEigenvalues G₁ σ₁ i) ^ 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            ((canonicalMarking (starGraph c) σ₂ c : ℤ) : ℝ)) * Polynomial.X +
          Polynomial.C (((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            (signedAdjEigenvalues G₁ σ₁ i) ^ 2)).IsRoot x →
        ∃ m : ℤ, (m : ℝ) = x :=
  isIntegral_of_X_pow_mul_prod (fun _ ↦ starQuartic_monic' _ _ _)
    (charpoly_signedAdjMatrix_dupAddVertexCorona_star_of_isBalanced G₁ hbal μ₁ c σ₂ hcard)

end IntegralSignedGraphs

/-! ### 2. Signed Energy, Theorem `TH3`, and Repaired Corollary 4.3.1 -/

section EquienergeticSignedGraphs

/-- The energy `E_Γ = ∑ i, |λ_i|` of a finite signed graph `(G, σ)`. -/
noncomputable def signedEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : ℝ :=
  ∑ i : Fin (Fintype.card V), |signedAdjEigenvalues G σ i|

theorem signedEnergy_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    signedEnergy G σ = ∑ i : Fin (Fintype.card V), |signedAdjEigenvalues G σ i| := rfl

theorem signedEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : 0 ≤ signedEnergy G σ := by
  rw [signedEnergy_def]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Expressing `signedEnergy G σ` as the sum of absolute values over `(charpoly A(G, σ)).roots`. -/
theorem signedEnergy_eq_sum_roots {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    signedEnergy G σ = ((signedAdjMatrix G σ ℝ).charpoly.roots.map abs).sum := by
  rw [signedEnergy_def, roots_charpoly_signedAdjMatrix_real, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]

theorem signedEnergy_eq_of_areACospectral {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    {σ₁ : G₁.EdgeLabeling ℤˣ} {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {σ₂ : G₂.EdgeLabeling ℤˣ} (hco : AreACospectral G₁ σ₁ G₂ σ₂) :
    signedEnergy G₁ σ₁ = signedEnergy G₂ σ₂ := by
  rw [signedEnergy_eq_sum_roots, signedEnergy_eq_sum_roots, (areACospectral_def _ _ _ _).mp hco]

private lemma multiset_eq_of_nsmul_eq {α : Type*} {n : ℕ} (hn : n ≠ 0) {s t : Multiset α}
    (h : n • s = n • t) : s = t := by
  classical
  ext a
  have hc := congrArg (Multiset.count a) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at hc
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) hc

private lemma coronalNumPoly_eq_of_signedAdjCoronal_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G' : SimpleGraph W) [DecidableRel G'.Adj] (σ' : G'.EdgeLabeling ℤˣ) (μ' : W → ℤˣ)
    {χ : ℝ⟮X⟯} {F P R : ℝ[X]} (hF_ne : F ≠ 0) (hP : P = RatFunc.num χ)
    (hF : F = RatFunc.denom χ) (hcor' : signedAdjCoronal G' σ' μ' = χ)
    (hR : (signedAdjMatrix G' σ' ℝ).charpoly = F * R) :
    coronalNumPoly (signedAdjMatrix G' σ' ℝ) (markingVec μ' ℝ) = P * R := by
  have hD' : (signedAdjMatrix G' σ' ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hrat : algebraMap ℝ[X] ℝ⟮X⟯ (coronalNumPoly (signedAdjMatrix G' σ' ℝ) (markingVec μ' ℝ)) /
      algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G' σ' ℝ).charpoly =
      algebraMap ℝ[X] ℝ⟮X⟯ P / algebraMap ℝ[X] ℝ⟮X⟯ F := by
    rw [← matrixCoronal_eq_coronalNumPoly_div_charpoly, ← signedAdjCoronal_def, hcor', hP, hF]
    exact (RatFunc.num_div_denom χ).symm
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hD') (RatFunc.algebraMap_ne_zero hF_ne),
    ← map_mul, ← map_mul] at hrat
  have hpoly := RatFunc.algebraMap_injective ℝ hrat
  rw [hR, show P * (F * R) = F * (P * R) by ring, mul_comm _ F] at hpoly
  exact mul_left_cancel₀ hF_ne hpoly

private lemma charpoly_dupAddVertexCorona_factor {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℤˣ)
    (G' : SimpleGraph W) [DecidableRel G'.Adj] (σ' : G'.EdgeLabeling ℤˣ) (μ' : W → ℤˣ)
    {χ : ℝ⟮X⟯} {F P R : ℝ[X]} (hF_ne : F ≠ 0) (hP : P = RatFunc.num χ)
    (hF : F = RatFunc.denom χ) (hcor' : signedAdjCoronal G' σ' μ' = χ)
    (hR : (signedAdjMatrix G' σ' ℝ).charpoly = F * R) :
    (signedAdjMatrix (dupAddVertexCoronaGraph G G')
        (dupAddVertexCoronaSig G μ G' σ' μ') ℝ).charpoly =
      R ^ Fintype.card V * ∏ i : Fin (Fintype.card V), (Polynomial.X ^ 2 * F - Polynomial.X * P -
        Polynomial.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2) * F) := by
  have hN := coronalNumPoly_eq_of_signedAdjCoronal_eq G' σ' μ' hF_ne hP hF hcor' hR
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona_poly]
  calc ∏ i : Fin (Fintype.card V), (Polynomial.X ^ 2 * (signedAdjMatrix G' σ' ℝ).charpoly -
        Polynomial.X * coronalNumPoly (signedAdjMatrix G' σ' ℝ) (markingVec μ' ℝ) -
        Polynomial.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2) *
          (signedAdjMatrix G' σ' ℝ).charpoly)
      = ∏ i : Fin (Fintype.card V), (R * (Polynomial.X ^ 2 * F - Polynomial.X * P -
          Polynomial.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2) * F)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hR, hN]; ring
    _ = R ^ Fintype.card V * ∏ i : Fin (Fintype.card V), (Polynomial.X ^ 2 * F - Polynomial.X * P -
          Polynomial.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2) * F) := by
        rw [Finset.prod_mul_distrib]; simp

/-- **Equienergetic non-cospectral construction** (`TH3`): if `Γ₁` and `Γ₂` are non-cospectral
equienergetic signed graphs with equal `A`-coronals, then for any nonempty signed graph `Γ`, the
products `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂` are non-cospectral and equienergetic. -/
theorem dupAddVertexCorona_noncospectral_equienergetic {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V → ℤˣ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
    (hnco : ¬ AreACospectral G₁ σ₁ G₂ σ₂) (hen : signedEnergy G₁ σ₁ = signedEnergy G₂ σ₂)
    (hcor : signedAdjCoronal G₁ σ₁ μ₁ = signedAdjCoronal G₂ σ₂ μ₂) :
    ¬ AreACospectral (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁)
        (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) ∧
      signedEnergy (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁) =
        signedEnergy (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) := by
  let D₁ := (signedAdjMatrix G₁ σ₁ ℝ).charpoly
  let D₂ := (signedAdjMatrix G₂ σ₂ ℝ).charpoly
  let χ := signedAdjCoronal G₁ σ₁ μ₁
  let F := RatFunc.denom χ
  let P := RatFunc.num χ
  have hD₁_ne : D₁ ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hD₂_ne : D₂ ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hF_dvd₁ : F ∣ D₁ := denom_matrixCoronal_dvd_charpoly _ _
  have hF_dvd₂ : F ∣ D₂ := by
    change RatFunc.denom (signedAdjCoronal G₁ σ₁ μ₁) ∣ _
    rw [hcor, signedAdjCoronal_def]
    exact denom_matrixCoronal_dvd_charpoly _ _
  obtain ⟨R₁, hR₁⟩ := hF_dvd₁
  obtain ⟨R₂, hR₂⟩ := hF_dvd₂
  have hF_ne : F ≠ 0 := fun h0 ↦ hD₁_ne (by rw [hR₁, h0, zero_mul])
  have hR₁_ne : R₁ ≠ 0 := fun h0 ↦ hD₁_ne (by rw [hR₁, h0, mul_zero])
  have hR₂_ne : R₂ ≠ 0 := fun h0 ↦ hD₂_ne (by rw [hR₂, h0, mul_zero])
  let Q : ℝ[X] := ∏ i : Fin (Fintype.card V),
    (Polynomial.X ^ 2 * F - Polynomial.X * P -
      Polynomial.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2) * F)
  have hchar₁ : (signedAdjMatrix (dupAddVertexCoronaGraph G G₁)
      (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁) ℝ).charpoly = R₁ ^ Fintype.card V * Q :=
    charpoly_dupAddVertexCorona_factor G μ G₁ σ₁ μ₁ hF_ne rfl rfl rfl hR₁
  have hchar₂ : (signedAdjMatrix (dupAddVertexCoronaGraph G G₂)
      (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) ℝ).charpoly = R₂ ^ Fintype.card V * Q :=
    charpoly_dupAddVertexCorona_factor G μ G₂ σ₂ μ₂ hF_ne rfl rfl hcor.symm hR₂
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    (Matrix.charpoly_monic (signedAdjMatrix (dupAddVertexCoronaGraph G G₁)
      (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁) ℝ)).ne_zero (by rw [hchar₁, h0, mul_zero])
  constructor
  · intro hco
    rw [areACospectral_def, hchar₁, hchar₂] at hco
    have hpow := mul_right_cancel₀ hQ_ne hco
    have hroots_pow : R₁.roots = R₂.roots := by
      have hr := congrArg Polynomial.roots hpow
      rw [Polynomial.roots_pow, Polynomial.roots_pow] at hr
      exact multiset_eq_of_nsmul_eq Fintype.card_ne_zero hr
    have hsp₁ : R₁.Splits := (isHermitian_signedAdjMatrix G₁ σ₁ ℝ).splits_charpoly.of_dvd hD₁_ne
      ⟨F, by change D₁ = R₁ * F; rw [hR₁, mul_comm]⟩
    have hsp₂ : R₂.Splits := (isHermitian_signedAdjMatrix G₂ σ₂ ℝ).splits_charpoly.of_dvd hD₂_ne
      ⟨F, by change D₂ = R₂ * F; rw [hR₂, mul_comm]⟩
    have hlc : R₁.leadingCoeff = R₂.leadingCoeff := by
      have h1 : R₁.leadingCoeff * F.leadingCoeff = 1 := by
        have h := (Matrix.charpoly_monic (signedAdjMatrix G₁ σ₁ ℝ)).leadingCoeff
        change D₁.leadingCoeff = 1 at h
        rw [hR₁, Polynomial.leadingCoeff_mul, mul_comm] at h; exact h
      have h2 : R₂.leadingCoeff * F.leadingCoeff = 1 := by
        have h := (Matrix.charpoly_monic (signedAdjMatrix G₂ σ₂ ℝ)).leadingCoeff
        change D₂.leadingCoeff = 1 at h
        rw [hR₂, Polynomial.leadingCoeff_mul, mul_comm] at h; exact h
      exact mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hF_ne) (h1.trans h2.symm)
    have hReq : R₁ = R₂ := by
      rw [hsp₁.eq_prod_roots, hsp₂.eq_prod_roots, hlc, hroots_pow]
    exact hnco ((areACospectral_def _ _ _ _).mpr (by change D₁ = D₂; rw [hR₁, hR₂, hReq]))
  · have hD₁_roots : D₁.roots = F.roots + R₁.roots := by
      rw [hR₁, Polynomial.roots_mul (mul_ne_zero hF_ne hR₁_ne)]
    have hD₂_roots : D₂.roots = F.roots + R₂.roots := by
      rw [hR₂, Polynomial.roots_mul (mul_ne_zero hF_ne hR₂_ne)]
    have hR_sum : (R₁.roots.map abs).sum = (R₂.roots.map abs).sum := by
      rw [signedEnergy_eq_sum_roots, signedEnergy_eq_sum_roots] at hen
      change (D₁.roots.map abs).sum = (D₂.roots.map abs).sum at hen
      rw [hD₁_roots, hD₂_roots, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
        Multiset.sum_add] at hen
      exact add_left_cancel hen
    rw [signedEnergy_eq_sum_roots, signedEnergy_eq_sum_roots, hchar₁, hchar₂,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ hR₁_ne) hQ_ne),
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ hR₂_ne) hQ_ne),
      Polynomial.roots_pow, Polynomial.roots_pow,
      Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_nsmul, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.sum_nsmul, hR_sum]

/-- Canonical-marking specialization of `dupAddVertexCorona_noncospectral_equienergetic`. -/
theorem canonicalDupAddVertexCorona_noncospectral_equienergetic {V V₁ V₂ : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (hnco : ¬ AreACospectral G₁ σ₁ G₂ σ₂) (hen : signedEnergy G₁ σ₁ = signedEnergy G₂ σ₂)
    (hcor : canonicalAdjCoronal G₁ σ₁ = canonicalAdjCoronal G₂ σ₂) :
    ¬ AreACospectral (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁)
        (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) ∧
      signedEnergy (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁) =
        signedEnergy (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) :=
  dupAddVertexCorona_noncospectral_equienergetic G (canonicalMarking G σ) G₁ σ₁
    (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) hnco hen hcor

/-- **Sharp repaired Corollary 4.3.1**: if `Γ₁` and `Γ₂` are non-cospectral equienergetic signed
graphs of the same order, co-regular with the same net degree `k` (canonical markings), then for
any nonempty `Γ`, `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂` are non-cospectral and equienergetic. -/
theorem canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    {r₁ r₂ : ℕ} {k : ℤ} (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hco₁ : IsCoRegular G₁ σ₁ r₁ k) (hco₂ : IsCoRegular G₂ σ₂ r₂ k)
    (hnco : ¬ AreACospectral G₁ σ₁ G₂ σ₂) (hen : signedEnergy G₁ σ₁ = signedEnergy G₂ σ₂) :
    ¬ AreACospectral (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁)
        (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) ∧
      signedEnergy (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁) =
        signedEnergy (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) := by
  refine canonicalDupAddVertexCorona_noncospectral_equienergetic G σ G₁ σ₁ G₂ σ₂ hnco hen ?_
  rw [canonicalAdjCoronal_of_isCoRegular hco₁, canonicalAdjCoronal_of_isCoRegular hco₂, hcard]

end EquienergeticSignedGraphs

/-! ### 3. Explicit Errata Counterexamples and Non-Vacuity Witness -/

section ErrataCounterexamples

private lemma charpoly_fin_three {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * ((Polynomial.X - Polynomial.C (M 1 1)) *
        (Polynomial.X - Polynomial.C (M 2 2)) - Polynomial.C (M 1 2) * Polynomial.C (M 2 1)) -
      (-Polynomial.C (M 0 1)) * ((-Polynomial.C (M 1 0)) * (Polynomial.X - Polynomial.C (M 2 2)) -
        (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 0))) +
      (-Polynomial.C (M 0 2)) * ((-Polynomial.C (M 1 0)) * (-Polynomial.C (M 2 1)) -
        (Polynomial.X - Polynomial.C (M 1 1)) * (-Polynomial.C (M 2 0))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Fin.isValue, ne_eq,
    Fin.reduceEq, not_false_eq_true]; ring
private lemma charpoly_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
      Polynomial.C (M 0 1) * Polynomial.C (M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, Fin.isValue, ne_eq,
    Fin.reduceEq, not_false_eq_true]; ring
private lemma signedAdjEigenvalues_fin1_bot (μ : Fin 1 → ℤˣ) (i : Fin 1) :
    signedAdjEigenvalues (⊥ : SimpleGraph (Fin 1)) (muSignature (⊥ : SimpleGraph (Fin 1)) μ)
      i = 0 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hcp : (signedAdjMatrix (⊥ : SimpleGraph (Fin 1))
      (muSignature (⊥ : SimpleGraph (Fin 1)) μ) ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [signedAdjMatrix_apply]
  have hr := roots_charpoly_signedAdjMatrix_real (⊥ : SimpleGraph (Fin 1))
    (muSignature (⊥ : SimpleGraph (Fin 1)) μ)
  rw [hcp, Polynomial.roots_X] at hr
  exact Multiset.mem_singleton.mp (hr ▸ Multiset.mem_map.mpr
    ⟨0, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩)
private lemma signedAdjEigenvalues_fin1_bot_card (μ : Fin 1 → ℤˣ)
    (i : Fin (Fintype.card (Fin 1))) :
    signedAdjEigenvalues (⊥ : SimpleGraph (Fin 1)) (muSignature (⊥ : SimpleGraph (Fin 1)) μ)
      i = 0 := signedAdjEigenvalues_fin1_bot μ i
private lemma real_root_not_int_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ¬ ∃ m : ℤ, (m : ℝ) = x := by
  rintro ⟨m, rfl⟩
  have h1 : (0 : ℤ) < m := by exact_mod_cast hx0
  have h2 : m < (1 : ℤ) := by exact_mod_cast hx1
  omega
private lemma sqrt_not_int_of_lt {n a b : ℕ} (ha : (a : ℝ) ^ 2 < n) (hb : (n : ℝ) < b ^ 2)
    (hab : b ≤ a + 1) : ¬ ∃ m : ℤ, (m : ℝ) = Real.sqrt n := by
  rintro ⟨m, hm⟩
  have h1 : (a : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg a)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) ha
  have h2 : Real.sqrt n < b := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg b)]; exact Real.sqrt_lt_sqrt (Nat.cast_nonneg n) hb
  rw [← hm] at h1 h2
  have hm1 : (a : ℤ) < m := by exact_mod_cast h1
  have hm2 : m < (b : ℤ) := by exact_mod_cast h2
  omega
private lemma isInt_of_eval_list_prod {x : ℝ} (l : List ℤ)
    (h : (l.map fun m : ℤ ↦ Polynomial.X - Polynomial.C (m : ℝ)).prod.eval x = 0) :
    ∃ k : ℤ, (k : ℝ) = x := by
  change (Polynomial.evalRingHom x) _ = 0 at h
  rw [map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h
  obtain ⟨_, hp, hm⟩ := h
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨m, by simpa [sub_eq_zero, eq_comm] using hm⟩
private lemma isInt_of_isRoot_list_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (l : List ℤ)
    (hl : (signedAdjMatrix G σ ℝ).charpoly =
      (l.map fun m : ℤ ↦ Polynomial.X - Polynomial.C (m : ℝ)).prod) :
    IsIntegralSignedGraph G σ :=
  (isIntegralSignedGraph_iff_forall_isRoot G σ).mpr fun _ hx ↦ isInt_of_eval_list_prod l (hl ▸ hx)
private lemma canonicalMarking_eq_prod {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (f : V → V → ℤˣ)
    (hf : ∀ u v (h : G.Adj u v), σ.get u v h = f u v) (u : V) :
    canonicalMarking G σ u = ∏ v : V, if G.Adj u v then f u v else 1 := by
  calc canonicalMarking G σ u
      = ∏ v ∈ (G.neighborFinset u).attach, if G.Adj u v.1 then f u v.1 else 1 := by
        rw [canonicalMarking_def]
        exact Finset.prod_congr rfl fun v _ ↦ by
          have h := (G.mem_neighborFinset u v.1).mp v.2; simp [h, hf u v.1 h]
    _ = ∏ v ∈ G.neighborFinset u, if G.Adj u v then f u v else 1 :=
        Finset.prod_attach (G.neighborFinset u) (fun x ↦ if G.Adj u x then f u x else 1)
    _ = ∏ v : V, if G.Adj u v then f u v else 1 := Finset.prod_subset (Finset.subset_univ _)
        fun v _ hv ↦ by simp [mt (G.mem_neighborFinset u v).mpr hv]
private lemma signedDegree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (f : V → V → ℝ)
    (hf : ∀ u v (h : G.Adj u v), ((σ.get u v h : ℤ) : ℝ) = f u v) (u : V) :
    (signedDegree G σ u : ℝ) = ∑ v : V, if G.Adj u v then f u v else 0 := by
  rw [signedDegree_eq_sum_signedAdjMatrix G σ ℝ u]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [signedAdjMatrix_apply]; split_ifs with h
  · exact hf u v h
  · rfl
private lemma degree_eq_sum_ite {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
  calc G.degree u = ∑ _v ∈ G.neighborFinset u, 1 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    _ = ∑ v ∈ G.neighborFinset u, if G.Adj u v then 1 else 0 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(G.mem_neighborFinset u v).mp hv]
    _ = ∑ v : V, if G.Adj u v then 1 else 0 := Finset.sum_subset (Finset.subset_univ _)
        fun v _ hv ↦ by simp [mt (G.mem_neighborFinset u v).mpr hv]
private lemma isCoRegular_allPositive_of_isRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    IsCoRegular G (allPositiveSignature G) r r := by
  refine ⟨hreg, fun u ↦ ?_⟩
  rw [signedDegree_def]
  simp only [allPositiveSignature_get, Units.val_one, Finset.sum_const,
    Finset.card_attach, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one, hreg u]
private lemma X_add_C_ne_zero (c : ℝ) : Polynomial.X + Polynomial.C c ≠ 0 := by
  rw [← sub_neg_eq_add, ← map_neg]; exact Polynomial.X_sub_C_ne_zero (-c)
private lemma sum_abs_roots_mul {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((p * q).roots.map abs).sum = (p.roots.map abs).sum + (q.roots.map abs).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add, Multiset.sum_add]
private lemma sum_abs_roots_pow (p : ℝ[X]) (k : ℕ) :
    ((p ^ k).roots.map abs).sum = k * (p.roots.map abs).sum := by
  rw [Polynomial.roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
private lemma sum_abs_roots_X_pow (k : ℕ) :
    (((Polynomial.X : ℝ[X]) ^ k).roots.map abs).sum = 0 := by
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]
private lemma sum_abs_roots_X_sub (c : ℝ) :
    ((Polynomial.X - Polynomial.C c).roots.map abs).sum = |c| := by
  rw [Polynomial.roots_X_sub_C]; simp
private lemma sum_abs_roots_X_sub_pow (c : ℝ) (k : ℕ) :
    (((Polynomial.X - Polynomial.C c) ^ k).roots.map abs).sum = k * |c| := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]
private lemma sum_abs_roots_X_add_pow (c : ℝ) (k : ℕ) :
    (((Polynomial.X + Polynomial.C c) ^ k).roots.map abs).sum = k * |c| := by
  rw [← sub_neg_eq_add, ← map_neg]; simpa using sum_abs_roots_X_sub_pow (-c) k
private lemma sum_abs_roots_X_add (c : ℝ) :
    ((Polynomial.X + Polynomial.C c).roots.map abs).sum = |c| := by
  rw [← sub_neg_eq_add, ← map_neg, sum_abs_roots_X_sub, abs_neg]

/-- Counterexample showing that for co-regular `Γ₂`, the net degree `k` need not equal the
largest eigenvalue `λ₂₁`: taking `Γ₁ = K₁` and `Γ₂ = K₂^-` (`(1, -1)`-co-regular with `p = 1`
and `λ₂₁ = 1 > -1 = k = λ₂₂`), erasing `λ₂₁` erroneously retains `-1` in the `A`-spectrum of
`K₁ ⊛ K₂^-`, whereas `charpoly A(K₁ ⊛ K₂^-)` evaluates to `-4 ≠ 0` at `-1`. -/
theorem cor1_coRegular_counterexample :
    let G₁ : SimpleGraph (Fin 1) := ⊥
    let σ₁ : G₁.EdgeLabeling ℤˣ := allPositiveSignature G₁
    let G₂ : SimpleGraph (Fin 2) := ⊤
    let σ₂ : G₂.EdgeLabeling ℤˣ := fun _ ↦ -1
    IsCoRegular G₂ σ₂ 1 (-1) ∧
      (signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots.count (-1 : ℝ) = 1 ∧
      signedAdjEigenvalues G₂ σ₂ ⟨1, by decide⟩ = -1 ∧
      ¬ (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ℝ).charpoly.IsRoot (-1 : ℝ) := by
  intro G₁ σ₁ G₂ σ₂
  have hco : IsCoRegular G₂ σ₂ 1 (-1) := by
    rw [isCoRegular_iff, isNetRegular_iff]
    refine ⟨fun u ↦ by fin_cases u <;> decide, fun u ↦ ?_⟩
    rw [← Int.cast_inj (α := ℝ), signedDegree_eq_sum_ite G₂ σ₂ (fun _ _ ↦ -1)
      (fun _ _ _ ↦ by rw [EdgeLabeling.get_eq]; simp [σ₂]), Fin.sum_univ_two]
    fin_cases u <;> simp [G₂]
  have hcp₂ : (signedAdjMatrix G₂ σ₂ ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [charpoly_fin_two]; simp only [signedAdjMatrix_apply, EdgeLabeling.get_eq]
    simp [G₂, σ₂]; ring
  have hroots₂ : (signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots = {(1 : ℝ), -1} := by
    rw [hcp₂, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hcount : (signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots.count (-1 : ℝ) = 1 := by
    rw [hroots₂]; simp [show (-1 : ℝ) ≠ 1 by norm_num]
  have heig₁ : signedAdjEigenvalues G₂ σ₂ ⟨1, by decide⟩ = -1 := by
    have hsort := (isHermitian_signedAdjMatrix G₂ σ₂ ℝ).sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots₂, show (RCLike.re : ℝ → ℝ) = id from rfl, Multiset.map_id,
      show ({(1 : ℝ), -1} : Multiset ℝ).sort (· ≥ ·) = [1, -1] by
        rw [show ({(1 : ℝ), -1} : Multiset ℝ) = ([1, -1] : List ℝ) from rfl, Multiset.coe_sort,
          List.mergeSort_of_pairwise (by simp [show (-1 : ℝ) ≤ 1 by norm_num])]] at hsort
    have hget := congrArg (fun l : List ℝ ↦ l[1]?) hsort
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
    change some (-1 : ℝ) = some (signedAdjEigenvalues G₂ σ₂ ⟨1, by decide⟩) at hget
    exact (Option.some.inj hget).symm
  have hnot : ¬ (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ℝ).charpoly.IsRoot (-1 : ℝ) := by
    rw [canonicalDupAddVertexCoronaSig_def,
      charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div G₁ (canonicalMarking G₁ σ₁)
        G₂ σ₂ hco, hcp₂,
      show ((Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) /
        (Polynomial.X - Polynomial.C ((-1 : ℤ) : ℝ)) = Polynomial.X - Polynomial.C (1 : ℝ) by
        push_cast; exact mul_div_cancel_right₀ _ (Polynomial.X_sub_C_ne_zero _)]
    dsimp only [G₁]; simp_rw [signedAdjEigenvalues_fin1_bot_card]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      Polynomial.IsRoot, Polynomial.eval_mul, Int.cast_neg, Int.cast_one, sq,
      mul_zero, add_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  exact ⟨hco, hcount, heig₁, hnot⟩

/-- The `4`-cycle graph `C₄` on `Fin 4`. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> omega⟩

/-- Decidability of adjacency on `c4Graph`. -/
instance instDecidableRelC4GraphAdj : DecidableRel c4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

/-- Unbalanced signature on `c4Graph` with a single negative edge `{0, 3}`. -/
def c4OneNegSig : c4Graph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then -1 else 1)
    (fun u v _ ↦ by split_ifs <;> tauto)

@[simp] private lemma c4OneNegSig_get (u v : Fin 4) (h : c4Graph.Adj u v) :
    c4OneNegSig.get u v h = if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then -1 else 1 := rfl

/-- Balanced alternating `(2, 0)`-co-regular signature on `c4Graph` (`+1` on `{0,1}`, `{2,3}` and
`-1` on `{1,2}`, `{3,0}`). -/
def c4AltSig : c4Graph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1 else -1)
    (fun u v _ ↦ by split_ifs <;> tauto)

@[simp] private lemma c4AltSig_get (u v : Fin 4) (h : c4Graph.Adj u v) :
    c4AltSig.get u v h = if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1 else -1 := rfl

private lemma charpoly_c4_allPos :
    (signedAdjMatrix c4Graph (allPositiveSignature c4Graph) ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 2) * (Polynomial.X + 2) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := fun k ↦ if h : k.1 < 2 then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - 2, by omega⟩
      invFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun i ↦ ⟨i.1 + 2, by omega⟩)
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  have hmat : (signedAdjMatrix c4Graph (allPositiveSignature c4Graph) ℝ).submatrix
      e.symm e.symm = Matrix.fromBlocks B B B B := by
    rw [signedAdjMatrix_allPositive]
    ext (i | i) (j | j) <;>
      simp only [Matrix.submatrix_apply, adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      fin_cases i <;> fin_cases j <;> simp [B, c4Graph, e]
  rw [← Matrix.charpoly_reindex e (signedAdjMatrix c4Graph (allPositiveSignature c4Graph) ℝ),
    Matrix.reindex_apply, hmat, charpoly_fromBlocks_symm_offdiag]
  have hp : (B + B).charpoly = (Polynomial.X - 2) * (Polynomial.X + 2) := by
    rw [charpoly_fin_two]; simp [B]; ring
  have hm : (B - B).charpoly = Polynomial.X ^ 2 := by rw [sub_self, charpoly_fin_two]; simp; ring
  rw [hp, hm]; ring

/-- Counterexample showing that balancedness of `Γ₁` cannot be omitted when expressing the star
corona characteristic polynomial in terms of the eigenvalues of `Γ₁` rather than `Γ_{1μ}`: for
unbalanced `Γ₁ = C₄^-` (eigenvalues `±√2`, so `λ₁ᵢ^2 = 2` for all `i`) and `Γ₂ = K_{1,1}^+`, the
quartics using `λ₁ᵢ` evaluate to `16 ≠ 0` at `0`, whereas `0` is a root of
`charpoly A(C₄^- ⊛ K_{1,1}^+)`. -/
theorem cor2_star_unbalanced_counterexample :
    let G₁ := c4Graph
    let σ₁ := c4OneNegSig
    let G₂ : SimpleGraph (Fin 2) := starGraph 0
    let σ₂ : G₂.EdgeLabeling ℤˣ := allPositiveSignature G₂
    ¬ IsBalanced σ₁ ∧
      (∀ i : Fin 4, (signedAdjEigenvalues G₁ σ₁ i) ^ 2 = 2) ∧
      (∏ i : Fin 4, (Polynomial.X ^ 4 - Polynomial.C (2 * (1 : ℝ) + 1 +
          (signedAdjEigenvalues G₁ σ₁ i) ^ 2) * Polynomial.X ^ 2 -
        Polynomial.C (2 * (1 : ℝ) * ((canonicalMarking G₂ σ₂ 0 : ℤ) : ℝ)) * Polynomial.X +
        Polynomial.C ((1 : ℝ) * (signedAdjEigenvalues G₁ σ₁ i) ^ 2))).eval 0 ≠ 0 ∧
      (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ℝ).charpoly.IsRoot 0 := by
  intro G₁ σ₁ G₂ σ₂
  have hnotbal : ¬ IsBalanced σ₁ := by
    intro hbal
    let c : G₁.Walk 0 0 := Walk.cons (show G₁.Adj 0 1 by decide)
      (Walk.cons (show G₁.Adj 1 2 by decide) (Walk.cons (show G₁.Adj 2 3 by decide)
        (Walk.cons (show G₁.Adj 3 0 by decide) .nil)))
    have hcyc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]; refine ⟨Walk.IsPath.mk' (by decide), ?_⟩
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      decide
    have hsign : c.sign σ₁ = -1 := by
      simp only [c, σ₁, Walk.sign_cons, Walk.sign_nil, mul_one, c4OneNegSig_get]; decide
    exact absurd ((hbal c hcyc).symm.trans hsign) (by decide)
  let A := signedAdjMatrix G₁ σ₁ ℝ
  have hA : A.IsHermitian := isHermitian_signedAdjMatrix G₁ σ₁ ℝ
  have hA2 : A * A = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    simp only [A, Matrix.mul_apply, Fin.sum_univ_four, signedAdjMatrix_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp only [G₁, σ₁, c4OneNegSig_get] <;>
      simp [c4Graph] <;> norm_num
  have hsq : ∀ i : Fin 4, (signedAdjEigenvalues G₁ σ₁ i) ^ 2 = 2 := by
    let U : Matrix (Fin 4) (Fin 4) ℝ := hA.eigenvectorUnitary
    let D := Matrix.diagonal hA.eigenvalues
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hspec : A = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hD2 : D * D = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      have hD : D = star U * A * U := by
        rw [hspec]; calc D = 1 * D * 1 := by simp
          _ = (star U * U) * D * (star U * U) := by rw [hU]
          _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
      calc D * D = star U * A * (U * star U) * A * U := by rw [hD]; simp only [Matrix.mul_assoc]
        _ = star U * (A * A) * U := by rw [hUU]; simp [Matrix.mul_assoc]
        _ = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [hA2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
    have hdiag : ∀ v : Fin 4, (hA.eigenvalues v) ^ 2 = 2 := fun v ↦ by
      simpa [D, Matrix.diagonal_mul_diagonal, pow_two] using congrFun (congrFun hD2 v) v
    intro i
    have hr := hA.roots_charpoly_eq_eigenvalues
    have hr0 := hA.roots_charpoly_eq_eigenvalues₀
    simp only [show (RCLike.ofReal : ℝ → ℝ) = id from rfl, Function.id_comp] at hr hr0
    have hmem : hA.eigenvalues₀ i ∈ Multiset.map hA.eigenvalues Finset.univ.val := by
      rw [← hr, hr0]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rcases Multiset.mem_map.mp hmem with ⟨v, _, hv⟩
    rw [signedAdjEigenvalues_def, ← hv]; exact hdiag v
  have hC2_ne : (∏ i : Fin 4, (Polynomial.X ^ 4 - Polynomial.C (2 * (1 : ℝ) + 1 +
      (signedAdjEigenvalues G₁ σ₁ i) ^ 2) * Polynomial.X ^ 2 -
      Polynomial.C (2 * (1 : ℝ) * ((canonicalMarking G₂ σ₂ 0 : ℤ) : ℝ)) * Polynomial.X +
      Polynomial.C ((1 : ℝ) * (signedAdjEigenvalues G₁ σ₁ i) ^ 2))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_congr rfl fun i _ ↦ by rw [hsq i]]; norm_num
  have hzero_eig : ∃ i₀ : Fin (Fintype.card (Fin 4)),
      signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i₀ = 0 := by
    have hco := areACospectral_of_isSwitchingEquiv
      ((isBalanced_iff_isSwitchingEquiv_allPositive _).mp (isBalanced_canonicalMuSignature G₁ σ₁))
    have hroot : (signedAdjMatrix G₁ (canonicalMuSignature G₁ σ₁) ℝ).charpoly.IsRoot 0 := by
      rw [Polynomial.IsRoot, (areACospectral_def _ _ _ _).mp hco, charpoly_c4_allPos]; simp
    have hmem : (0 : ℝ) ∈ (signedAdjMatrix G₁ (canonicalMuSignature G₁ σ₁) ℝ).charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hroot
    rw [roots_charpoly_signedAdjMatrix_real] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨i₀, _, hi₀⟩; exact ⟨i₀, hi₀⟩
  have hroot0 : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ℝ).charpoly.IsRoot 0 := by
    obtain ⟨i₀, hi₀⟩ := hzero_eig
    rw [canonicalDupAddVertexCoronaSig_def, charpoly_signedAdjMatrix_dupAddVertexCorona_star G₁
        (canonicalMarking G₁ σ₁) 0 σ₂ (by decide),
      Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
    rw [canonicalMuSignature_def] at hi₀; simp [hi₀]
  exact ⟨hnotbal, hsq, hC2_ne, hroot0⟩

/-- The `3`-prism graph `Prism_6` on `Fin 3 ⊕ Fin 3` (two triangles joined by a matching). -/
def prismGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj | .inl i, .inl j => i ≠ j | .inr i, .inr j => i ≠ j
      | .inl i, .inr j => i = j | .inr i, .inl j => i = j
  symm := ⟨fun x y h ↦ by rcases x with i | i <;> rcases y with j | j <;> simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with i | i <;> simp_all⟩

/-- Decidability of adjacency on `prismGraph`. -/
instance instDecidableRelPrismAdj : DecidableRel prismGraph.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))

/-- Underlying edge-sign function for `prismSig1` on `Fin 3 ⊕ Fin 3`. -/
def prismSig1Fn : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℤˣ
  | .inl i, .inr j | .inr i, .inl j => if i = 0 ∧ j = 0 then 1 else -1 | _, _ => 1

/-- First signed structure on `prismGraph`: `-1` on two matching rungs (`i = 1, 2`) and `+1` on
all other edges. -/
def prismSig1 : prismGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun x y _ ↦ prismSig1Fn x y)
    (fun x y _ ↦ by rcases x with i | i <;> rcases y with j | j <;> simp [prismSig1Fn, and_comm])

@[simp] private lemma prismSig1_get (x y : Fin 3 ⊕ Fin 3) (h : prismGraph.Adj x y) :
    prismSig1.get x y h = prismSig1Fn x y := rfl

/-- Underlying edge-sign function for `prismSig2` on `Fin 3 ⊕ Fin 3`. -/
def prismSig2Fn : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℤˣ
  | .inl i, .inl j | .inr i, .inr j =>
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 1 | _, _ => 1

/-- Second signed structure on `prismGraph`: `-1` on `{inl 0, inl 2}` and `{inr 0, inr 2}` and `+1`
on all other edges. -/
def prismSig2 : prismGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun x y _ ↦ prismSig2Fn x y)
    (fun x y _ ↦ by
      rcases x with i | i <;> rcases y with j | j <;> simp [prismSig2Fn, or_comm, and_comm])

@[simp] private lemma prismSig2_get (x y : Fin 3 ⊕ Fin 3) (h : prismGraph.Adj x y) :
    prismSig2.get x y h = prismSig2Fn x y := rfl

private lemma prism_3regular : prismGraph.IsRegularOfDegree 3 := fun x ↦ by
  rw [degree_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  rcases x with i | i <;> fin_cases i <;> simp [prismGraph]

private lemma prism1_canonicalMarking :
    canonicalMarking prismGraph prismSig1 = Sum.elim ![1, -1, -1] ![1, -1, -1] := by
  ext x
  rw [canonicalMarking_eq_prod prismGraph prismSig1 prismSig1Fn prismSig1_get,
    Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_three]
  rcases x with i | i <;> fin_cases i <;> simp [prismGraph, prismSig1Fn]

private lemma prism2_canonicalMarking :
    canonicalMarking prismGraph prismSig2 = Sum.elim ![-1, 1, -1] ![-1, 1, -1] := by
  ext x
  rw [canonicalMarking_eq_prod prismGraph prismSig2 prismSig2Fn prismSig2_get,
    Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_three]
  rcases x with i | i <;> fin_cases i <;> simp [prismGraph, prismSig2Fn]

private lemma prism1_adj_mulVec_marking :
    signedAdjMatrix prismGraph prismSig1 ℝ *ᵥ markingVec (canonicalMarking prismGraph prismSig1) ℝ =
      (-1 : ℝ) • markingVec (canonicalMarking prismGraph prismSig1) ℝ := by
  ext x; rw [prism1_canonicalMarking]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    signedAdjMatrix_apply, Pi.smul_apply, smul_eq_mul, markingVec_apply]
  rcases x with i | i <;> fin_cases i <;> simp only [prismSig1_get] <;>
    simp [prismGraph, prismSig1Fn]

private lemma prism2_adj_mulVec_marking :
    signedAdjMatrix prismGraph prismSig2 ℝ *ᵥ markingVec (canonicalMarking prismGraph prismSig2) ℝ =
      (-1 : ℝ) • markingVec (canonicalMarking prismGraph prismSig2) ℝ := by
  ext x; rw [prism2_canonicalMarking]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    signedAdjMatrix_apply, Pi.smul_apply, smul_eq_mul, markingVec_apply]
  rcases x with i | i <;> fin_cases i <;> simp only [prismSig2_get] <;>
    simp [prismGraph, prismSig2Fn]

private lemma prism_coronal_one_neg :
    canonicalAdjCoronal prismGraph prismSig1 = RatFunc.C 6 / (RatFunc.X - RatFunc.C (-1)) ∧
      canonicalAdjCoronal prismGraph prismSig2 = RatFunc.C 6 / (RatFunc.X - RatFunc.C (-1)) := by
  refine ⟨?_, ?_⟩
  · rw [canonicalAdjCoronal_def, signedAdjCoronal_def, matrixCoronal_def,
      matrixCoronalAt_of_mulVec_eq_smul _ prism1_adj_mulVec_marking 0 (by simp),
      dotProduct_markingVec_self]; norm_num
  · rw [canonicalAdjCoronal_def, signedAdjCoronal_def, matrixCoronal_def,
      matrixCoronalAt_of_mulVec_eq_smul _ prism2_adj_mulVec_marking 0 (by simp),
      dotProduct_markingVec_self]; norm_num

private def triPosMat : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ

private def triNegMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1 else 1

private lemma signedAdjMatrix_prism_allPos :
    signedAdjMatrix prismGraph (allPositiveSignature prismGraph) ℝ =
      Matrix.fromBlocks triPosMat 1 1 triPosMat := by
  rw [signedAdjMatrix_allPositive]
  ext (i | i) (j | j) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, triPosMat, adjMatrix_apply] <;>
    by_cases hij : i = j <;> simp [prismGraph, hij]

private lemma signedAdjMatrix_prismSig2 :
    signedAdjMatrix prismGraph prismSig2 ℝ = Matrix.fromBlocks triNegMat 1 1 triNegMat := by
  ext (i | i) (j | j) <;> simp only [signedAdjMatrix_apply]
  · fin_cases i <;> fin_cases j <;> simp only [prismSig2_get] <;>
      simp [prismGraph, prismSig2Fn, triNegMat]
  · by_cases hij : i = j <;> simp only [prismSig2_get] <;> simp [prismGraph, prismSig2Fn, hij]
  · by_cases hij : i = j <;> simp only [prismSig2_get] <;> simp [prismGraph, prismSig2Fn, hij]
  · fin_cases i <;> fin_cases j <;> simp only [prismSig2_get] <;>
      simp [prismGraph, prismSig2Fn, triNegMat]

private lemma charpoly_prism_allPos :
    (signedAdjMatrix prismGraph (allPositiveSignature prismGraph) ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) ^ 2 := by
  rw [signedAdjMatrix_prism_allPos, charpoly_fromBlocks_symm_offdiag]
  have hp : (triPosMat + 1).charpoly = (Polynomial.X - Polynomial.C 3) * Polynomial.X ^ 2 := by
    rw [charpoly_fin_three]; simp [triPosMat, map_ofNat]; ring
  have hm : (triPosMat - 1).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ^ 2 := by
    rw [charpoly_fin_three]; simp [triPosMat, map_ofNat]; ring
  rw [hp, hm]; ring

private lemma charpoly_prismSig2 :
    (signedAdjMatrix prismGraph prismSig2 ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C 1) *
        (Polynomial.X + Polynomial.C 3) * (Polynomial.X - Polynomial.C 2) ^ 2 := by
  rw [signedAdjMatrix_prismSig2, charpoly_fromBlocks_symm_offdiag]
  have hp : (triNegMat + 1).charpoly =
      (Polynomial.X + Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) ^ 2 := by
    rw [charpoly_fin_three]; simp [triNegMat, map_ofNat]; ring
  have hm : (triNegMat - 1).charpoly = (Polynomial.X + Polynomial.C 3) * Polynomial.X ^ 2 := by
    rw [charpoly_fin_three]; simp [triNegMat, map_ofNat]; ring
  rw [hp, hm]; ring

/-- Counterexample showing that `A(Γ_μ)`-cospectrality and equal `A`-coronals do not suffice for
`A`-cospectrality of right-hand corona products `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂`: on `Prism_6`, `σ₁` and
`σ₂` have `A`-cospectral canonical `μ`-signed graphs and identical `A`-coronal `6 / (X + 1)`, yet
`K₁ ⊛ (Prism_6, σ₁)` and `K₁ ⊛ (Prism_6, σ₂)` are not `A`-cospectral (`charpoly` differs at `1`).
-/
theorem cor3_4_part2_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥
    let σ : G.EdgeLabeling ℤˣ := allPositiveSignature G
    AreACospectral prismGraph (canonicalMuSignature prismGraph prismSig1)
        prismGraph (canonicalMuSignature prismGraph prismSig2) ∧
      canonicalAdjCoronal prismGraph prismSig1 = canonicalAdjCoronal prismGraph prismSig2 ∧
      ¬ AreACospectral (dupAddVertexCoronaGraph G prismGraph)
        (canonicalDupAddVertexCoronaSig G σ prismGraph prismSig1)
        (dupAddVertexCoronaGraph G prismGraph)
        (canonicalDupAddVertexCoronaSig G σ prismGraph prismSig2) := by
  intro G σ
  have hco_mu : AreACospectral prismGraph (canonicalMuSignature prismGraph prismSig1)
      prismGraph (canonicalMuSignature prismGraph prismSig2) := by
    have h1 := areACospectral_of_isSwitchingEquiv ((isBalanced_iff_isSwitchingEquiv_allPositive
      (canonicalMuSignature prismGraph prismSig1)).mp
      (isBalanced_canonicalMuSignature prismGraph prismSig1))
    have h2 := areACospectral_of_isSwitchingEquiv ((isBalanced_iff_isSwitchingEquiv_allPositive
      (canonicalMuSignature prismGraph prismSig2)).mp
      (isBalanced_canonicalMuSignature prismGraph prismSig2))
    rw [areACospectral_def] at h1 h2 ⊢; exact h1.trans h2.symm
  have hcor12 := prism_coronal_one_neg
  have hcor : canonicalAdjCoronal prismGraph prismSig1 = canonicalAdjCoronal prismGraph prismSig2 :=
    hcor12.1.trans hcor12.2.symm
  have hnot : ¬ AreACospectral (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph prismSig1)
      (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph prismSig2) := by
    intro hco
    have hrat := congrArg (algebraMap ℝ[X] ℝ⟮X⟯) ((areACospectral_def _ _ _ _).mp hco)
    simp only [canonicalDupAddVertexCoronaSig_def] at hrat
    rw [charpoly_signedAdjMatrix_dupAddVertexCorona,
      charpoly_signedAdjMatrix_dupAddVertexCorona] at hrat
    change _ * ∏ i, (_ - _ * canonicalAdjCoronal prismGraph prismSig1 - _) =
      _ * ∏ i, (_ - _ * canonicalAdjCoronal prismGraph prismSig2 - _) at hrat
    dsimp only [G] at hrat; simp_rw [signedAdjEigenvalues_fin1_bot_card] at hrat
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      hcor12.1, hcor12.2] at hrat
    have hfac : (RatFunc.X ^ 2 - RatFunc.X * (RatFunc.C 6 / (RatFunc.X - RatFunc.C (-1))) -
        RatFunc.C ((0 : ℝ) ^ 2)) ≠ 0 := by
      have hx1 : (RatFunc.X - RatFunc.C (-1 : ℝ) : ℝ⟮X⟯) ≠ 0 := by
        rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
      have hx1' : (RatFunc.X - (-1 : ℝ⟮X⟯) : ℝ⟮X⟯) ≠ 0 := by simpa [map_neg, map_one] using hx1
      intro h0; have hmul := congrArg (· * (RatFunc.X - RatFunc.C (-1))) h0
      rw [zero_mul] at hmul
      have hpoly_eq :
          algebraMap ℝ[X] ℝ⟮X⟯ (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 6 * Polynomial.X) =
            algebraMap ℝ[X] ℝ⟮X⟯ 0 := by
        rw [map_zero, ← hmul]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
          sq, zero_mul, map_zero, sub_zero, map_neg, map_one]
        field_simp [hx1']; ring
      have hev := congrArg (Polynomial.eval 1) (RatFunc.algebraMap_injective ℝ hpoly_eq)
      norm_num at hev
    have hcp : (signedAdjMatrix prismGraph prismSig1 ℝ).charpoly =
        (signedAdjMatrix prismGraph prismSig2 ℝ).charpoly :=
      RatFunc.algebraMap_injective ℝ (mul_right_cancel₀ hfac hrat)
    have hev2 : (signedAdjMatrix prismGraph prismSig2 ℝ).charpoly.eval 1 = 8 := by
      rw [charpoly_prismSig2]; simp; norm_num
    have hev1 : (signedAdjMatrix prismGraph prismSig1 ℝ).charpoly.eval 1 = 24 := by
      rw [Matrix.eval_charpoly]
      let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
      have hmat : Matrix.scalar (Fin 3 ⊕ Fin 3) (1 : ℝ) -
          signedAdjMatrix prismGraph prismSig1 ℝ =
          Matrix.fromBlocks (1 - triPosMat) (-D) (-D) (1 - triPosMat) := by
        ext (i | i) (j | j) <;>
          simp only [Matrix.sub_apply, Matrix.scalar_apply, signedAdjMatrix_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.neg_apply] <;>
          fin_cases i <;> fin_cases j <;> simp only [prismSig1_get] <;>
          simp [D, triPosMat, prismGraph, prismSig1Fn]
      rw [hmat, det_fromBlocks_symm_offdiag]
      have h1 : (1 - triPosMat + (-D)).det = -6 := by
        rw [Matrix.det_fin_three]; simp [D, triPosMat]; norm_num
      have h2 : (1 - triPosMat - (-D)).det = -4 := by
        rw [Matrix.det_fin_three]; simp [D, triPosMat]; norm_num
      rw [h1, h2]; norm_num
    have heval1 := congrArg (Polynomial.eval (1 : ℝ)) hcp
    rw [hev1, hev2] at heval1; norm_num at heval1
  exact ⟨hco_mu, hcor, hnot⟩

/-- The double-star graph `S_{2,2}` on `Fin 3 ⊕ Fin 3` joining two `K_{1,2}` centers. -/
def doubleStarGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj | .inl i, .inl j => (starGraph (0 : Fin 3)).Adj i j
      | .inr i, .inr j => (starGraph (0 : Fin 3)).Adj i j
      | .inl i, .inr j => i = 0 ∧ j = 0 | .inr i, .inl j => i = 0 ∧ j = 0
  symm := ⟨fun x y h ↦ by
    rcases x with i | i <;> rcases y with j | j <;> [exact h.symm; exact ⟨h.2, h.1⟩;
      exact ⟨h.2, h.1⟩; exact h.symm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | i <;> exact (starGraph (0 : Fin 3)).loopless.irrefl i h⟩
/-- Decidability of adjacency on `doubleStarGraph`. -/
instance instDecidableRelDoubleStarAdj : DecidableRel doubleStarGraph.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((starGraph (0 : Fin 3)).Adj i j))
  | .inr i, .inr j => inferInstanceAs (Decidable ((starGraph (0 : Fin 3)).Adj i j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = 0 ∧ j = 0))
/-- Underlying edge-sign function for `doubleStarSig` on `Fin 3 ⊕ Fin 3`. -/
def doubleStarSigFn : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℤˣ
  | .inl _, .inr _ | .inr _, .inl _ => -1 | _, _ => 1
/-- Net-regular (`k = 1`) signature on `doubleStarGraph`: `-1` on the bridge and `+1` on stars.
-/
def doubleStarSig : doubleStarGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk (fun x y _ ↦ doubleStarSigFn x y)
    (fun x y _ ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> rfl)
@[simp] private lemma doubleStarSig_get (x y : Fin 3 ⊕ Fin 3) (h : doubleStarGraph.Adj x y) :
    doubleStarSig.get x y h = doubleStarSigFn x y := rfl
/-- Counterexample showing that `k`-net-regularity without `r`-regularity does not suffice for the
co-regular integrality criterion: `S_{2,2}` is `1`-net-regular and integral (`{0, 0, ±1, ±2}`), and
`K₁` yields the integer-root cubic `x^3 - x^2 - 6x`, yet `K₁ ⊛ S_{2,2}` has a non-integer root in
`(0, 1)`. -/
theorem prop4_1_netRegular_counterexample :
    let G₁ : SimpleGraph (Fin 1) := ⊥; let σ₁ : G₁.EdgeLabeling ℤˣ := allPositiveSignature G₁
    IsNetRegular doubleStarGraph doubleStarSig 1 ∧
      IsIntegralSignedGraph G₁ (canonicalMuSignature G₁ σ₁) ∧
      IsIntegralSignedGraph doubleStarGraph doubleStarSig ∧
      (∀ i : Fin 1, ∀ x : ℝ, (Polynomial.X ^ 3 - Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 -
          Polynomial.C ((6 : ℝ) + (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2) *
            Polynomial.X + Polynomial.C ((1 : ℝ) *
            (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2)).IsRoot x →
          ∃ m : ℤ, (m : ℝ) = x) ∧
      ¬ IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ doubleStarGraph)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ doubleStarGraph doubleStarSig) := by
  intro G₁ σ₁
  have hnet : IsNetRegular doubleStarGraph doubleStarSig 1 := by
    rw [isNetRegular_iff]; intro x
    rw [← Int.cast_inj (α := ℝ), signedDegree_eq_sum_ite doubleStarGraph doubleStarSig
      (fun x y ↦ ((doubleStarSigFn x y : ℤ) : ℝ)) (fun _ _ _ ↦ by simp),
      Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    rcases x with i | i <;> fin_cases i <;> simp [doubleStarGraph, doubleStarSigFn, starGraph_adj]
  have hint₁ : IsIntegralSignedGraph G₁ (canonicalMuSignature G₁ σ₁) := fun i ↦
    ⟨0, by dsimp only [G₁]; rw [canonicalMuSignature_def, signedAdjEigenvalues_fin1_bot_card,
      Int.cast_zero]⟩
  let T : Matrix (Fin 3) (Fin 3) ℝ := (starGraph (0 : Fin 3)).adjMatrix ℝ
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, 0, 0]
  have hmat : signedAdjMatrix doubleStarGraph doubleStarSig ℝ = Matrix.fromBlocks T B B T := by
    ext (i | i) (j | j) <;> simp only [signedAdjMatrix_apply] <;>
      fin_cases i <;> fin_cases j <;> simp only [doubleStarSig_get] <;>
      simp [doubleStarGraph, doubleStarSigFn, T, B, starGraph_adj]
  have hcp₂ : (signedAdjMatrix doubleStarGraph doubleStarSig ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 1) * (Polynomial.X + 1) *
        (Polynomial.X - 2) * (Polynomial.X + 2) := by
    rw [hmat, charpoly_fromBlocks_symm_offdiag]
    have hp : (T + B).charpoly = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 2) := by
      rw [charpoly_fin_three]; simp [T, B, starGraph_adj]; ring
    have hm : (T - B).charpoly = Polynomial.X * (Polynomial.X + 1) * (Polynomial.X - 2) := by
      rw [charpoly_fin_three]; simp [T, B, starGraph_adj]; ring
    rw [hp, hm]; ring
  have hint₂ : IsIntegralSignedGraph doubleStarGraph doubleStarSig :=
    isInt_of_isRoot_list_prod [0, 0, 1, -1, 2, -2] (by rw [hcp₂]; simp; ring)
  have hcub : ∀ i : Fin 1, ∀ x : ℝ, (Polynomial.X ^ 3 - Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 -
      Polynomial.C ((6 : ℝ) + (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2) *
        Polynomial.X + Polynomial.C ((1 : ℝ) *
        (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2)).IsRoot x →
      ∃ m : ℤ, (m : ℝ) = x := by
    intro i x hx
    rw [canonicalMuSignature_def, signedAdjEigenvalues_fin1_bot, Polynomial.IsRoot] at hx
    refine isInt_of_eval_list_prod [0, 3, -2] ?_; convert hx using 2; simp [map_ofNat]; ring
  have hμ : canonicalMarking doubleStarGraph doubleStarSig =
      Sum.elim (fun i : Fin 3 ↦ if i = 0 then (-1 : ℤˣ) else 1)
        (fun i : Fin 3 ↦ if i = 0 then (-1 : ℤˣ) else 1) := by
    ext x
    rw [canonicalMarking_eq_prod doubleStarGraph doubleStarSig doubleStarSigFn doubleStarSig_get,
      Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_three]
    rcases x with i | i <;> fin_cases i <;> simp [doubleStarGraph, doubleStarSigFn, starGraph_adj]
  have hdenom : (RatFunc.X ^ 2 + RatFunc.X - 2 : ℝ⟮X⟯) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_ofNat (algebraMap ℝ[X] ℝ⟮X⟯) 2,
      ← map_pow (algebraMap ℝ[X] ℝ⟮X⟯), ← map_add, ← map_sub]
    exact RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hev := congrArg (Polynomial.eval (0 : ℝ)) h0; simp at hev
  have hdenom' : (RatFunc.X + RatFunc.X ^ 2 - 2 : ℝ⟮X⟯) ≠ 0 := by convert hdenom using 1; ring
  have hdenom'' : (-2 + RatFunc.X + RatFunc.X ^ 2 : ℝ⟮X⟯) ≠ 0 := by convert hdenom using 1; ring
  have hcor : canonicalAdjCoronal doubleStarGraph doubleStarSig =
      (RatFunc.C 6 * RatFunc.X - RatFunc.C 4) / (RatFunc.X ^ 2 + RatFunc.X - RatFunc.C 2) := by
    let den : ℝ⟮X⟯ := RatFunc.X ^ 2 + RatFunc.X - 2
    let u₀ : Fin 3 → ℝ⟮X⟯ := fun i ↦ if i = 0 then (2 - RatFunc.X) / den else RatFunc.X / den
    let u : Fin 3 ⊕ Fin 3 → ℝ⟮X⟯ := Sum.elim u₀ u₀
    let w : Fin 3 ⊕ Fin 3 → ℝ⟮X⟯ :=
      fun x ↦ RatFunc.C (markingVec (canonicalMarking doubleStarGraph doubleStarSig) ℝ x)
    let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
      signedAdjMatrix doubleStarGraph doubleStarSig ℝ
    have hAu : ((RatFunc.X : ℝ⟮X⟯) • 1 - M.map RatFunc.C) *ᵥ u = w := by
      have hM : M = Matrix.fromBlocks T B B T := hmat
      ext x; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hM]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
      rcases x with i | i <;> fin_cases i <;>
        (simp [w, u, u₀, den, hμ, T, B, starGraph_adj]; field_simp [hdenom, hdenom', hdenom''];
         first | linear_combination -inv_mul_cancel₀ hdenom'' |
           linear_combination inv_mul_cancel₀ hdenom'')
    have hinv : ((RatFunc.X : ℝ⟮X⟯) • 1 - M.map RatFunc.C)⁻¹ *ᵥ w = u := by
      have h := congrArg (((RatFunc.X : ℝ⟮X⟯) • 1 - M.map RatFunc.C)⁻¹ *ᵥ ·) hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_sub_map_C M 0 (by simp)),
        Matrix.one_mulVec] at h; exact h.symm
    rw [canonicalAdjCoronal_def, signedAdjCoronal_def, matrixCoronal_def, matrixCoronalAt_def]
    change w ⬝ᵥ (((RatFunc.X : ℝ⟮X⟯) • 1 - M.map RatFunc.C)⁻¹ *ᵥ w) = _
    rw [hinv]
    simp only [w, u, u₀, den, hμ, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      Sum.elim_inl, Sum.elim_inr, markingVec_apply, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, map_neg, map_one, map_ofNat, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hdenom, hdenom', hdenom'']; ring
  have hcp_cor : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ doubleStarGraph)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ doubleStarGraph doubleStarSig) ℝ).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + 1) * (Polynomial.X - 2) *
        (Polynomial.X ^ 3 + Polynomial.X ^ 2 - 8 * Polynomial.X + 4) := by
    apply RatFunc.algebraMap_injective ℝ
    rw [canonicalDupAddVertexCoronaSig_def, charpoly_signedAdjMatrix_dupAddVertexCorona]
    change _ * ∏ i, (_ - _ * canonicalAdjCoronal doubleStarGraph doubleStarSig - _) = _
    dsimp only [G₁]; simp_rw [signedAdjEigenvalues_fin1_bot_card]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, hcp₂, hcor,
      map_mul, map_pow, map_sub, map_add, map_zero, map_one, map_ofNat, RatFunc.algebraMap_X]
    field_simp [hdenom, hdenom', hdenom'']
    linear_combination (-6 * RatFunc.X ^ 6 + 10 * RatFunc.X ^ 5 + 8 * RatFunc.X ^ 4 -
      8 * RatFunc.X ^ 3) * inv_mul_cancel₀ hdenom''
  have hnotint : ¬ IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ doubleStarGraph)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ doubleStarGraph doubleStarSig) := by
    intro hint; rw [isIntegralSignedGraph_iff_forall_isRoot] at hint
    let g : ℝ[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 8 * Polynomial.X + 4
    have h0 : g.eval 0 = 4 := by simp [g]
    have h1 : g.eval 1 = -2 := by simp [g]; norm_num
    rcases intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) (by norm_num) g.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g.eval 1) (g.eval 0) by rw [h0, h1]; norm_num) with
      ⟨r, ⟨hr0, hr1⟩, hgr⟩
    dsimp only at hgr
    have hr0' : 0 < r := lt_of_le_of_ne hr0 fun h ↦ by rw [← h, h0] at hgr; norm_num at hgr
    have hr1' : r < 1 := lt_of_le_of_ne hr1 fun h ↦ by rw [h, h1] at hgr; norm_num at hgr
    exact real_root_not_int_of_Ioo hr0' hr1' (hint r (by
      rw [Polynomial.IsRoot, hcp_cor, Polynomial.eval_mul, show g.eval r = 0 from hgr, mul_zero]))
  exact ⟨hnet, hint₁, hint₂, hcub, hnotint⟩
/-- Counterexample showing that integrality of `Γ_{1μ}` is not necessary when `Γ₂` is
`(r, k)`-co-regular: `K_{1,5}^+ ⊛ (C₄, +-+-)` is integral (`{0, ±2, ±3}`) while `K_{1,5}^+` has
non-integral eigenvalue `√5`. -/
theorem prop4_1_forward_counterexample :
    let G₁ : SimpleGraph (Fin 6) := starGraph 0
    let σ₁ : G₁.EdgeLabeling ℤˣ := allPositiveSignature G₁
    let G₂ := c4Graph; let σ₂ := c4AltSig
    IsCoRegular G₂ σ₂ 2 0 ∧
      IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ∧
      ¬ IsIntegralSignedGraph G₁ (canonicalMuSignature G₁ σ₁) := by
  intro G₁ σ₁ G₂ σ₂
  have hco : IsCoRegular G₂ σ₂ 2 0 := by
    rw [isCoRegular_iff, isNetRegular_iff]; refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · rw [degree_eq_sum_ite, Fin.sum_univ_four]; fin_cases u <;> simp [G₂, c4Graph]
    · rw [← Int.cast_inj (α := ℝ), signedDegree_eq_sum_ite G₂ σ₂ (fun u v ↦
        if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1 else -1)
        (fun u v h ↦ by dsimp only [σ₂]; rw [c4AltSig_get]; split_ifs <;> simp),
        Fin.sum_univ_four]
      fin_cases u <;> simp [G₂, c4Graph]
  have hbal₂ : IsBalanced σ₂ := (isBalanced_iff_exists_marking σ₂).mpr
    ⟨![1, 1, -1, -1], fun u v h ↦ by
      dsimp only [G₂, σ₂] at h ⊢; rw [c4AltSig_get]
      fin_cases u <;> fin_cases v <;> simp_all [c4Graph]⟩
  have hcp₂ : (signedAdjMatrix G₂ σ₂ ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 2) * (Polynomial.X + 2) :=
    ((areACospectral_def _ _ _ _).mp (areACospectral_of_isSwitchingEquiv
      ((isBalanced_iff_isSwitchingEquiv_allPositive σ₂).mp hbal₂))).trans charpoly_c4_allPos
  have hint₂ : IsIntegralSignedGraph G₂ σ₂ :=
    isInt_of_isRoot_list_prod [0, 0, 2, -2] (by rw [hcp₂]; simp; ring)
  have hcp₁ : (signedAdjMatrix G₁ (canonicalMuSignature G₁ σ₁) ℝ).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 5) := by
    dsimp only [G₁, σ₁]
    simpa [map_ofNat] using charpoly_signedAdjMatrix_starGraph (0 : Fin 6)
      (canonicalMuSignature (starGraph 0) (allPositiveSignature (starGraph 0))) (by norm_num)
  have hint_prod : IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) := by
    rw [isIntegralSignedGraph_canonicalDupAddVertexCorona_coRegular_iff G₁ σ₁ G₂ σ₂ hco]
    refine ⟨hint₂, fun i x hx ↦ ?_⟩
    have hroot_i : (Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 5) : ℝ[X]).IsRoot
        (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) := by
      rw [← hcp₁, ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
        roots_charpoly_signedAdjMatrix_real]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    have hsq : (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2 = 0 ∨
        (signedAdjEigenvalues G₁ (canonicalMuSignature G₁ σ₁) i) ^ 2 = 5 := by
      rw [Polynomial.IsRoot] at hroot_i
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_ofNat, mul_eq_zero, pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, and_true] at hroot_i
      rcases hroot_i with h0 | h5
      · exact Or.inl (by simp [h0])
      · exact Or.inr (sub_eq_zero.mp h5)
    rw [Polynomial.IsRoot] at hx
    rcases hsq with h0 | h5
    · rw [h0] at hx; refine isInt_of_eval_list_prod [0, 2, -2] ?_
      convert hx using 2; simp [map_ofNat]; ring
    · rw [h5] at hx; refine isInt_of_eval_list_prod [0, 3, -3] ?_
      convert hx using 2; simp [map_ofNat]; ring
  have hnotint₁ : ¬ IsIntegralSignedGraph G₁ (canonicalMuSignature G₁ σ₁) := by
    intro hint; rw [isIntegralSignedGraph_iff_forall_isRoot] at hint
    have hroot : (signedAdjMatrix G₁ (canonicalMuSignature G₁ σ₁) ℝ).charpoly.IsRoot
        (Real.sqrt 5) := by
      rw [Polynomial.IsRoot, hcp₁]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact sqrt_not_int_of_lt (a := 2) (b := 3) (by norm_num) (by norm_num) (by omega)
      (hint (Real.sqrt 5) hroot)
  exact ⟨hco, hint_prod, hnotint₁⟩
/-- Counterexample showing that integrality of the star factor `Γ₂ = K_{1, n₂}` is not necessary
for `Γ₁ ⊛ Γ₂` to be integral: `K₁ ⊛ K_{1,3}^+` is integral (`X^3 (X + 1)(X + 2)(X - 3)`), yet
`K_{1,3}^+` has non-integral eigenvalue `√3`. -/
theorem prop4_2_star_counterexample :
    let G₁ : SimpleGraph (Fin 1) := ⊥; let σ₁ : G₁.EdgeLabeling ℤˣ := allPositiveSignature G₁
    let G₂ : SimpleGraph (Fin 4) := starGraph 0
    let σ₂ : G₂.EdgeLabeling ℤˣ := allPositiveSignature G₂
    IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
        (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ∧
      ¬ IsIntegralSignedGraph G₂ σ₂ := by
  intro G₁ σ₁ G₂ σ₂
  have hμ₂ : canonicalMarking G₂ σ₂ 0 = 1 := by
    rw [canonicalMarking_eq_prod G₂ σ₂ (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)]; simp
  have hcp : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ℝ).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X - 3) := by
    rw [canonicalDupAddVertexCoronaSig_def, charpoly_signedAdjMatrix_dupAddVertexCorona_star G₁
      (canonicalMarking G₁ σ₁) 0 σ₂ (by decide)]
    dsimp only [G₁]; simp_rw [signedAdjEigenvalues_fin1_bot_card]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hμ₂]
    simp [map_ofNat]; ring
  have hint : IsIntegralSignedGraph (dupAddVertexCoronaGraph G₁ G₂)
      (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) :=
    isInt_of_isRoot_list_prod [0, 0, 0, -1, -2, 3] (by rw [hcp]; simp; ring)
  have hnot : ¬ IsIntegralSignedGraph G₂ σ₂ := by
    intro hint₂; rw [isIntegralSignedGraph_iff_forall_isRoot] at hint₂
    have hcp₂ : (signedAdjMatrix G₂ σ₂ ℝ).charpoly = Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 3) := by
      simpa [map_ofNat] using charpoly_signedAdjMatrix_starGraph (0 : Fin 4) σ₂ (by norm_num)
    have hroot : (signedAdjMatrix G₂ σ₂ ℝ).charpoly.IsRoot (Real.sqrt 3) := by
      rw [Polynomial.IsRoot, hcp₂]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact sqrt_not_int_of_lt (a := 1) (b := 2) (by norm_num) (by norm_num) (by omega)
      (hint₂ (Real.sqrt 3) hroot)
  exact ⟨hint, hnot⟩
/-- Counterexample showing that `r`-regularity alone (without equal net degree `k` and canonical
marking) does not preserve equienergeticity under duplication add-vertex corona: on `Prism_6`,
`Γ₁ = (Prism_6, +)` and `Γ₂ = (Prism_6, σ₂)` are both `3`-regular, non-cospectral, and
equienergetic (`E = 8`), yet `E(K₁ ⊛ Γ₁) < 12 = E(K₁ ⊛ Γ₂)`. -/
theorem cor4_3_1_regular_counterexample :
    let G : SimpleGraph (Fin 1) := ⊥; let σ : G.EdgeLabeling ℤˣ := allPositiveSignature G
    let σ₁ := allPositiveSignature prismGraph; let σ₂ := prismSig2
    prismGraph.IsRegularOfDegree 3 ∧ ¬ AreACospectral prismGraph σ₁ prismGraph σ₂ ∧
      signedEnergy prismGraph σ₁ = signedEnergy prismGraph σ₂ ∧
      signedEnergy (dupAddVertexCoronaGraph G prismGraph)
        (canonicalDupAddVertexCoronaSig G σ prismGraph σ₁) ≠
      signedEnergy (dupAddVertexCoronaGraph G prismGraph)
        (canonicalDupAddVertexCoronaSig G σ prismGraph σ₂) := by
  intro G σ σ₁ σ₂
  have hnco : ¬ AreACospectral prismGraph σ₁ prismGraph σ₂ := by
    intro hco
    have hev := congrArg (Polynomial.eval (3 : ℝ)) ((areACospectral_def _ _ _ _).mp hco)
    rw [charpoly_prism_allPos, charpoly_prismSig2] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at hev; norm_num at hev
  have hE_prism1 : signedEnergy prismGraph σ₁ = 8 := by
    rw [signedEnergy_eq_sum_roots, charpoly_prism_allPos,
      sum_abs_roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero _ (X_add_C_ne_zero _)),
      sum_abs_roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _),
      sum_abs_roots_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero _),
      sum_abs_roots_X_pow, sum_abs_roots_X_sub, sum_abs_roots_X_sub, sum_abs_roots_X_add_pow]
    norm_num
  have hE_prism2 : signedEnergy prismGraph σ₂ = 8 := by
    rw [signedEnergy_eq_sum_roots, charpoly_prismSig2,
      sum_abs_roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (X_add_C_ne_zero _)) (X_add_C_ne_zero _))
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
      sum_abs_roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (X_add_C_ne_zero _))
        (X_add_C_ne_zero _),
      sum_abs_roots_mul (pow_ne_zero _ Polynomial.X_ne_zero) (X_add_C_ne_zero _),
      sum_abs_roots_X_pow, sum_abs_roots_X_add, sum_abs_roots_X_add, sum_abs_roots_X_sub_pow]
    norm_num
  have hco₁ : IsCoRegular prismGraph σ₁ 3 3 :=
    isCoRegular_allPositive_of_isRegular prismGraph prism_3regular
  have hcp_cor₁ : (signedAdjMatrix (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph σ₁) ℝ).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ^ 2 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X - 6) := by
    rw [canonicalDupAddVertexCoronaSig_def,
      charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div G (canonicalMarking G σ)
        prismGraph σ₁ hco₁, charpoly_prism_allPos]
    dsimp only [G]; simp_rw [signedAdjEigenvalues_fin1_bot_card]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      show ((3 : ℤ) : ℝ) = 3 by norm_num]
    have hdiv : (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 : ℝ)) *
          (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) ^ 2 : ℝ[X]) /
          (Polynomial.X - Polynomial.C 3) =
          Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) *
            (Polynomial.X + Polynomial.C 2) ^ 2 := by
      rw [show (Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 : ℝ)) *
            (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) ^ 2 : ℝ[X]) =
            Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) *
              (Polynomial.X + Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 3) by ring]
      exact mul_div_cancel_right₀ _ (Polynomial.X_sub_C_ne_zero _)
    rw [hdiv]; simp [map_ofNat]; ring
  have hcp_cor₂ : (signedAdjMatrix (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph σ₂) ℝ).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C 3) ^ 2 *
        (Polynomial.X - Polynomial.C 2) ^ 3 := by
    apply RatFunc.algebraMap_injective ℝ
    rw [canonicalDupAddVertexCoronaSig_def, charpoly_signedAdjMatrix_dupAddVertexCorona]
    change _ * ∏ i, (_ - _ * canonicalAdjCoronal prismGraph σ₂ - _) = _
    dsimp only [G, σ₂]; simp_rw [signedAdjEigenvalues_fin1_bot_card]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      prism_coronal_one_neg.2, charpoly_prismSig2]
    have hx1 : (RatFunc.X - (-1 : ℝ⟮X⟯) : ℝ⟮X⟯) ≠ 0 := by
      rw [← RatFunc.algebraMap_X, show (-1 : ℝ⟮X⟯) = algebraMap ℝ[X] ℝ⟮X⟯ (-1) by simp, ← map_sub]
      exact RatFunc.algebraMap_ne_zero (by simpa using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
    simp only [map_mul, map_pow, map_sub, map_add, map_zero, map_neg, map_one, map_ofNat,
      RatFunc.algebraMap_X]
    field_simp [hx1]; ring
  have hE₂ : signedEnergy (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph σ₂) = 12 := by
    rw [signedEnergy_eq_sum_roots, hcp_cor₂,
      sum_abs_roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (pow_ne_zero _ (X_add_C_ne_zero _))) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
      sum_abs_roots_mul (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ (X_add_C_ne_zero _)),
      sum_abs_roots_X_pow, sum_abs_roots_X_add_pow, sum_abs_roots_X_sub_pow]
    norm_num
  have hE₁ : signedEnergy (dupAddVertexCoronaGraph G prismGraph)
      (canonicalDupAddVertexCoronaSig G σ prismGraph σ₁) < 12 := by
    let q : ℝ[X] := Polynomial.X ^ 2 - 3 * Polynomial.X - 6
    have hq_monic : q.Monic := by
      rw [show q = Polynomial.X ^ 2 - (3 * Polynomial.X + 6) by dsimp [q]; ring]
      exact Polynomial.monic_X_pow_sub
        (by compute_degree! : (3 * Polynomial.X + 6 : ℝ[X]).degree < 2)
    have hq_sp : q.Splits := (isHermitian_signedAdjMatrix _ _ ℝ).splits_charpoly.of_dvd
      (Matrix.charpoly_monic _).ne_zero ⟨Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C 1) *
        (Polynomial.X + Polynomial.C 2) ^ 2, by rw [hcp_cor₁]; ring⟩
    have hq_card : q.roots.card = 2 := by
      rw [Polynomial.splits_iff_card_roots.mp hq_sp]; dsimp [q]; compute_degree!
    rcases Multiset.card_eq_two.mp hq_card with ⟨r₁, r₂, hrq⟩
    have hquad : Polynomial.X ^ 2 - Polynomial.C (3 : ℝ) * Polynomial.X - Polynomial.C 6 =
        Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
      calc Polynomial.X ^ 2 - Polynomial.C (3 : ℝ) * Polynomial.X - Polynomial.C 6
          = q := by dsimp [q]; simp [map_ofNat]
        _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
          have h := hq_sp.eq_prod_roots_of_monic hq_monic; rw [hrq] at h; simpa using h
        _ = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
          simp only [map_add, map_mul]; ring
    have hsum : r₁ + r₂ = 3 := by
      have hc := congrArg (·.coeff 1) hquad; simp at hc; linarith
    have hprod : r₁ * r₂ = -6 := by
      have hc := congrArg (·.coeff 0) hquad; simp at hc; linarith
    have habs_lt : |r₁| + |r₂| < 7 := by
      have h12 : |r₁| * |r₂| = 6 := by rw [← abs_mul, hprod]; norm_num
      have hsq : (|r₁| + |r₂|) ^ 2 = 33 := by
        nlinarith [sq (r₁ + r₂), hsum, hprod, sq_abs r₁, sq_abs r₂, h12]
      nlinarith [abs_nonneg r₁, abs_nonneg r₂]
    rw [signedEnergy_eq_sum_roots, hcp_cor₁,
      sum_abs_roots_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Polynomial.X_sub_C_ne_zero _)) (pow_ne_zero _ (X_add_C_ne_zero _))) hq_monic.ne_zero,
      sum_abs_roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Polynomial.X_sub_C_ne_zero _)) (pow_ne_zero _ (X_add_C_ne_zero _)),
      sum_abs_roots_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero _),
      sum_abs_roots_X_pow, sum_abs_roots_X_sub, sum_abs_roots_X_add_pow, hrq]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]; norm_num; linarith
  exact ⟨prism_3regular, hnco, hE_prism1.trans hE_prism2.symm, ne_of_lt (hE₁.trans_eq hE₂.symm)⟩
/-- The `6`-cycle `C₆` represented as `K_{3,3}` minus a matching on `Fin 3 ⊕ Fin 3`. -/
def c6Graph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj | .inl i, .inr j => i ≠ j | .inr i, .inl j => i ≠ j | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | i <;> rcases y with j | j <;> simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with i | i <;> exact h⟩
/-- Decidability of adjacency on `c6Graph`. -/
instance instDecidableRelC6Adj : DecidableRel c6Graph.Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)
/-- The disjoint union `C₃ ⊔ C₃` of two triangles on `Fin 3 ⊕ Fin 3`. -/
def twoC3Graph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj | .inl i, .inl j => i ≠ j | .inr i, .inr j => i ≠ j | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with i | i <;> rcases y with j | j <;> simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with i | i <;> exact h rfl⟩
/-- Decidability of adjacency on `twoC3Graph`. -/
instance instDecidableRelTwoC3Adj : DecidableRel twoC3Graph.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl _, .inr _ => inferInstanceAs (Decidable False)
  | .inr _, .inl _ => inferInstanceAs (Decidable False)
/-- Joint non-vacuity witness for `canonicalDupAddVertexCorona_noncospectral_equienergetic` and
`canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular`: `C₆^+` and `C₃^+ ⊔ C₃^+`
are `(2, 2)`-co-regular, non-cospectral, and equienergetic (`E = 8`), yielding non-cospectral
equienergetic products `K₂^+ ⊛ C₆^+` and `K₂^+ ⊛ (C₃^+ ⊔ C₃^+)`. -/
theorem canonicalDupAddVertexCorona_noncospectral_equienergetic_witness :
    let G : SimpleGraph (Fin 2) := ⊤; let σ := allPositiveSignature G
    let σ₁ := allPositiveSignature c6Graph; let σ₂ := allPositiveSignature twoC3Graph
    IsCoRegular c6Graph σ₁ 2 2 ∧ IsCoRegular twoC3Graph σ₂ 2 2 ∧
      ¬ AreACospectral c6Graph σ₁ twoC3Graph σ₂ ∧
      signedEnergy c6Graph σ₁ = signedEnergy twoC3Graph σ₂ ∧
      ¬ AreACospectral (dupAddVertexCoronaGraph G c6Graph)
          (canonicalDupAddVertexCoronaSig G σ c6Graph σ₁)
          (dupAddVertexCoronaGraph G twoC3Graph)
          (canonicalDupAddVertexCoronaSig G σ twoC3Graph σ₂) ∧
      signedEnergy (dupAddVertexCoronaGraph G c6Graph)
          (canonicalDupAddVertexCoronaSig G σ c6Graph σ₁) =
        signedEnergy (dupAddVertexCoronaGraph G twoC3Graph)
          (canonicalDupAddVertexCoronaSig G σ twoC3Graph σ₂) := by
  intro G σ σ₁ σ₂
  have hco₁ : IsCoRegular c6Graph σ₁ 2 2 :=
    isCoRegular_allPositive_of_isRegular c6Graph fun u ↦ by
      rw [degree_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
      rcases u with i | i <;> fin_cases i <;> simp [c6Graph]
  have hco₂ : IsCoRegular twoC3Graph σ₂ 2 2 :=
    isCoRegular_allPositive_of_isRegular twoC3Graph fun u ↦ by
      rw [degree_eq_sum_ite, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
      rcases u with i | i <;> fin_cases i <;> simp [twoC3Graph]
  have hA₁ : signedAdjMatrix c6Graph σ₁ ℝ = Matrix.fromBlocks 0 triPosMat triPosMat 0 := by
    rw [show σ₁ = allPositiveSignature c6Graph from rfl, signedAdjMatrix_allPositive]
    ext (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, triPosMat,
      adjMatrix_apply]
    · simp [c6Graph]
    · by_cases hij : i = j <;> simp [c6Graph, hij]
    · by_cases hij : i = j <;> simp [c6Graph, hij]
    · simp [c6Graph]
  have hA₂ : signedAdjMatrix twoC3Graph σ₂ ℝ = Matrix.fromBlocks triPosMat 0 0 triPosMat := by
    rw [show σ₂ = allPositiveSignature twoC3Graph from rfl, signedAdjMatrix_allPositive]
    ext (i | i) (j | j) <;> simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, triPosMat,
      adjMatrix_apply]
    · by_cases hij : i = j <;> simp [twoC3Graph, hij]
    · simp [twoC3Graph]
    · simp [twoC3Graph]
    · by_cases hij : i = j <;> simp [twoC3Graph, hij]
  have htri_p : triPosMat.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2 := by
    rw [charpoly_fin_three]; simp [triPosMat, map_ofNat]; ring
  have htri_m : (-triPosMat).charpoly =
      (Polynomial.X + Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [charpoly_fin_three]; simp [triPosMat, map_ofNat]; ring
  have hcp₁ : (signedAdjMatrix c6Graph σ₁ ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2 *
        ((Polynomial.X + Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) ^ 2) := by
    rw [hA₁, charpoly_fromBlocks_symm_offdiag, zero_add, zero_sub, htri_p, htri_m]
  have hcp₂ : (signedAdjMatrix twoC3Graph σ₂ ℝ).charpoly =
      ((Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) ^ 2) ^ 2 := by
    rw [hA₂, charpoly_fromBlocks_symm_offdiag, add_zero, sub_zero, htri_p, ← pow_two]
  have hnco : ¬ AreACospectral c6Graph σ₁ twoC3Graph σ₂ := by
    intro hco; have hev := congrArg (Polynomial.eval (1 : ℝ)) ((areACospectral_def _ _ _ _).mp hco)
    rw [hcp₁, hcp₂] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at hev; norm_num at hev
  have hnz_t1 : (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X + Polynomial.C 1) ^ 2 ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ (X_add_C_ne_zero _))
  have hnz_t2 : (Polynomial.X + Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C 1) ^ 2 ≠ 0 :=
    mul_ne_zero (X_add_C_ne_zero _) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hE₁ : signedEnergy c6Graph σ₁ = 8 := by
    rw [signedEnergy_eq_sum_roots, hcp₁, sum_abs_roots_mul hnz_t1 hnz_t2,
      sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ (X_add_C_ne_zero _)),
      sum_abs_roots_mul (X_add_C_ne_zero _) (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
      sum_abs_roots_X_sub, sum_abs_roots_X_add_pow, sum_abs_roots_X_add, sum_abs_roots_X_sub_pow]
    norm_num
  have hE₂ : signedEnergy twoC3Graph σ₂ = 8 := by
    rw [signedEnergy_eq_sum_roots, hcp₂, sum_abs_roots_pow,
      sum_abs_roots_mul (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ (X_add_C_ne_zero _)),
      sum_abs_roots_X_sub, sum_abs_roots_X_add_pow]; norm_num
  have hprod := canonicalDupAddVertexCorona_noncospectral_equienergetic_of_isCoRegular
    G σ c6Graph σ₁ twoC3Graph σ₂ rfl hco₁ hco₂ hnco (hE₁.trans hE₂.symm)
  exact ⟨hco₁, hco₂, hnco, hE₁.trans hE₂.symm, hprod.1, hprod.2⟩

end ErrataCounterexamples

end Papers.arxiv_2312_12843
