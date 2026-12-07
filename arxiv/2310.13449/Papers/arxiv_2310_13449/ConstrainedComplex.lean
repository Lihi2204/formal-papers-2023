module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v2), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Papers.arxiv_2310_13449.OrientedChainMaps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constrained Chain and Cochain Complexes on Hypergraphs

Formalization of the constrained chain complex $R_*(\mathcal{K}, \alpha, m)$ of a simplicial
complex, the constrained cochain complex $R^*(\mathcal{L}, \omega, m)$ of an independence
hypergraph, their constrained (co)homology modules, even-degree multivector actions and wedge
commutativity diagrams, oriented vertex-bijection (co)chain maps, and Lemma 4.3
from Section 4.1–4.2 (`\label{s4}`, lines 1003–1418) of Shiquan Ren, *Differential Calculus on
Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology*
(`arXiv:2310.13449v2`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- **Degree arithmetic**: `constrainedModDecomposition`, `constrainedDeg`,
  `constrainedDeg_eq_decomp`.
- **Constrained complexes & (co)homology**: `constrainedChainDiff`, `constrainedChainComplex`,
  `constrainedHomology`, `constrainedCochainDiff`, `constrainedCochainComplex`,
  `constrainedCohomology`.
- **Even-degree actions & commutative diagrams**: `evenExtMul`, `constrainedEvenChainMap`,
  `constrainedEvenChainMap_comp`, `constrainedEvenChainMap_comp_swap`,
  `constrainedEvenHomologyMap`, `constrainedEvenHomologyMap_comp`,
  `constrainedEvenHomologyMap_comp_swap`, `constrainedEvenCochainMap`,
  `constrainedEvenCochainMap_comp`, `constrainedEvenCochainMap_comp_swap`,
  `constrainedEvenCohomologyMap`, `constrainedEvenCohomologyMap_comp`,
  `constrainedEvenCohomologyMap_comp_swap`.
- **Bijection functoriality & Lemma 4.3**: `constrainedSimplicialChainMap`,
  `constrainedSimplicialChainMap_comp_evenChainMap`, `constrainedIndependenceCochainMap`,
  `constrainedIndependenceCochainMap_comp_evenCochainMap`, `constrainedInclusionChainMap`,
  `constrainedInclusionCochainMap`, `lowerToUpperSimplicialChainMap`,
  `lowerToUpperIndependenceCochainMap`.

## Source correspondence

- Lines 1005–1038: `constrainedModDecomposition`,
  `constrainedDeg`, `constrainedChainComplex`, `constrainedHomology`, `constrainedCochainComplex`,
  `constrainedCohomology`.
- Lines 1039–1086: `constrainedEvenChainMap`,
  `constrainedEvenHomologyMap_comp`, `constrainedEvenHomologyMap_comp_swap`,
  `constrainedEvenCochainMap`, `constrainedEvenCohomologyMap_comp`,
  `constrainedEvenCohomologyMap_comp_swap`.
- Lines 1138–1225: `constrainedSimplicialChainMap`,
  `constrainedSimplicialChainMap_comp_evenChainMap`, `constrainedIndependenceCochainMap`,
  `constrainedIndependenceCochainMap_comp_evenCochainMap`.
- Lemma 4.3 (`\label{le-5.a}`, lines 1339–1418): `lowerToUpperSimplicialChainMap`,
  `lowerToUpperIndependenceCochainMap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory
open scoped Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Euclidean Decomposition and Constrained Degree -/

section DegreeArithmetic

/-- Unique Euclidean decomposition $m = \lambda (2t + 1) + q$ with $0 \le q \le 2t$ from the
opening paragraph of Section 4 (`main.tex` lines 1005–1006). -/
theorem constrainedModDecomposition (t : ℕ) (m : ℤ) :
    ∃! p : ℤ × ℤ, 0 ≤ p.2 ∧ p.2 ≤ 2 * (t : ℤ) ∧ m = p.1 * (2 * (t : ℤ) + 1) + p.2 := by
  have hd : (0 : ℤ) < 2 * (t : ℤ) + 1 := by positivity
  refine ⟨(m / (2 * (t : ℤ) + 1), m % (2 * (t : ℤ) + 1)),
    ⟨Int.emod_nonneg m hd.ne', ?_, (Int.ediv_mul_add_emod m (2 * (t : ℤ) + 1)).symm⟩, ?_⟩
  · have hlt := Int.emod_lt_of_pos m hd
    omega
  · rintro ⟨lam, q⟩ ⟨hq0, hq1, hm⟩
    have hq0' : 0 ≤ m % (2 * (t : ℤ) + 1) := Int.emod_nonneg m hd.ne'
    have hq1' : m % (2 * (t : ℤ) + 1) ≤ 2 * (t : ℤ) := by
      have hlt := Int.emod_lt_of_pos m hd
      omega
    have hm' : m = (m / (2 * (t : ℤ) + 1)) * (2 * (t : ℤ) + 1) + m % (2 * (t : ℤ) + 1) :=
      (Int.ediv_mul_add_emod m (2 * (t : ℤ) + 1)).symm
    have hdiff : (lam - m / (2 * (t : ℤ) + 1)) * (2 * (t : ℤ) + 1) =
        m % (2 * (t : ℤ) + 1) - q := by linarith
    have hlam : lam = m / (2 * (t : ℤ) + 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : lam - m / (2 * (t : ℤ) + 1) ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ lam - m / (2 * (t : ℤ) + 1) := by omega
        nlinarith
    exact Prod.ext hlam (by subst hlam; linarith)

/-- Hyperedge dimension $m + n(2t + 1)$ at homological/cohomological degree `n` in the constrained
(co)chain complexes `(\ref{eq-vb345})` and `(\ref{eq-vb368})`. -/
def constrainedDeg (t : ℕ) (m : ℤ) (n : ℕ) : ℤ :=
  m + (n : ℤ) * (2 * (t : ℤ) + 1)

@[simp]
theorem constrainedDeg_zero (t : ℕ) (m : ℤ) : constrainedDeg t m 0 = m := by
  simp [constrainedDeg]

@[simp]
theorem constrainedDeg_succ (t : ℕ) (m : ℤ) (n : ℕ) :
    constrainedDeg t m (n + 1) = constrainedDeg t m n + (2 * (t : ℤ) + 1) := by
  simp [constrainedDeg]; ring

/-- When $m = \lambda(2t + 1) + q$, `constrainedDeg t m n` equals $(n + \lambda)(2t + 1) + q$ as
written in `(\ref{eq-vb345})` and `(\ref{eq-vb368})`. -/
theorem constrainedDeg_eq_decomp {t : ℕ} {m lam q : ℤ}
    (hm : m = lam * (2 * (t : ℤ) + 1) + q) (n : ℕ) :
    constrainedDeg t m n = ((n : ℤ) + lam) * (2 * (t : ℤ) + 1) + q := by
  rw [constrainedDeg, hm]; ring

end DegreeArithmetic

/-! ### 2. Constrained Chain and Cochain Complexes -/

section ConstrainedComplexes

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- Differential $\alpha : R_{m + (n+1)(2t+1)}(\mathcal{K}) \to R_{m + n(2t+1)}(\mathcal{K})$ of the
constrained chain complex `(\ref{eq-vb345})`. -/
def constrainedChainDiff (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg t m (n + 1)) →ₗ[R]
      IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg t m n) :=
  simplicialIntExtAction K α (by unfold constrainedDeg; push_cast; ring)

/-- Definitional expansion of `constrainedChainDiff`. -/
theorem constrainedChainDiff_def (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedChainDiff K α m n =
      simplicialIntExtAction K α (by unfold constrainedDeg; push_cast; ring) := by rfl

@[simp]
theorem constrainedChainDiff_comp (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedChainDiff K α m n).comp (constrainedChainDiff K α m (n + 1)) = 0 := by
  have hsq : (⟨α.1 * α.1, SetLike.mul_mem_graded α.2 α.2⟩ :
      ⋀[R]^((2 * t + 1) + (2 * t + 1)) (V →₀ R)) = 0 :=
    Subtype.ext (odd_exteriorPower_mul_self_eq_zero t α)
  rw [constrainedChainDiff_def, constrainedChainDiff_def,
    simplicialIntExtAction_comp K α α _ _ (by unfold constrainedDeg; push_cast; ring), hsq,
    simplicialIntExtAction_zero]

/-- The constrained chain complex $R_*(\mathcal{K}, \alpha, m)$ of a simplicial complex `K` with
respect to an odd-degree multivector `α ∈ ⋀[R]^(2 * t + 1) (V →₀ R)` and `m : ℤ`
(`\label{eq-vb345}`, lines 1016–1027). -/
abbrev constrainedChainComplex (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of R
      (IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg t m n)))
    (fun n ↦ ModuleCat.ofHom (constrainedChainDiff K α m n))
    (fun n ↦ by
      rw [← ModuleCat.ofHom_comp, constrainedChainDiff_comp, ModuleCat.ofHom_zero])

@[simp]
theorem constrainedChainComplex_X (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedChainComplex K α m).X n =
      ModuleCat.of R (IntHyperedgeChain (simplicialToHypergraph K) R (constrainedDeg t m n)) := by
  rfl

/-- Differential of `constrainedChainComplex` in degree `n + 1 → n`. -/
theorem constrainedChainComplex_d (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedChainComplex K α m).d (n + 1) n =
      ModuleCat.ofHom (constrainedChainDiff K α m n) := by
  simp [constrainedChainComplex]

/-- The $n$-th constrained homology $R$-module $H_n(\mathcal{K}, \alpha, m)$ of `K` with respect to
`α` and `m` (line 1038). -/
abbrev constrainedHomology (K : PreAbstractSimplicialComplex V) {t : ℕ}
    (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : ModuleCat R :=
  (constrainedChainComplex K α m).homology n

/-- Differential $\omega : R_{m + n(2t+1)}(\mathcal{L}) \to R_{m + (n+1)(2t+1)}(\mathcal{L})$ of
the constrained cochain complex `(\ref{eq-vb368})`. -/
def constrainedCochainDiff (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    IntHyperedgeChain L.toHypergraph R (constrainedDeg t m n) →ₗ[R]
      IntHyperedgeChain L.toHypergraph R (constrainedDeg t m (n + 1)) :=
  independenceIntExtAction L ω (by unfold constrainedDeg; push_cast; ring)

/-- Definitional expansion of `constrainedCochainDiff`. -/
theorem constrainedCochainDiff_def (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    constrainedCochainDiff L ω m n =
      independenceIntExtAction L ω (by unfold constrainedDeg; push_cast; ring) := by rfl

@[simp]
theorem constrainedCochainDiff_comp (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedCochainDiff L ω m (n + 1)).comp (constrainedCochainDiff L ω m n) = 0 := by
  have hsq : (⟨ω.1 * ω.1, SetLike.mul_mem_graded ω.2 ω.2⟩ :
      ⋀[R]^((2 * t + 1) + (2 * t + 1)) (V →₀ R)) = 0 :=
    Subtype.ext (odd_exteriorPower_mul_self_eq_zero t ω)
  rw [constrainedCochainDiff_def, constrainedCochainDiff_def,
    independenceIntExtAction_comp L ω ω _ _ (by unfold constrainedDeg; push_cast; ring), hsq,
    independenceIntExtAction_zero]

/-- The constrained cochain complex $R^*(\mathcal{L}, \omega, m)$ of an independence hypergraph `L`
with respect to an odd-degree exterior form `ω ∈ ⋀[R]^(2 * t + 1) (V →₀ R)` and `m : ℤ`
(`\label{eq-vb368}`, lines 1028–1037). -/
abbrev constrainedCochainComplex (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (IntHyperedgeChain L.toHypergraph R (constrainedDeg t m n)))
    (fun n ↦ ModuleCat.ofHom (constrainedCochainDiff L ω m n))
    (fun n ↦ by
      rw [← ModuleCat.ofHom_comp, constrainedCochainDiff_comp, ModuleCat.ofHom_zero])

@[simp]
theorem constrainedCochainComplex_X (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedCochainComplex L ω m).X n =
      ModuleCat.of R (IntHyperedgeChain L.toHypergraph R (constrainedDeg t m n)) := by
  rfl

/-- Differential of `constrainedCochainComplex` in degree `n → n + 1`. -/
theorem constrainedCochainComplex_d (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) :
    (constrainedCochainComplex L ω m).d n (n + 1) =
      ModuleCat.ofHom (constrainedCochainDiff L ω m n) := by
  simp [constrainedCochainComplex]

/-- The $n$-th constrained cohomology $R$-module $H^n(\mathcal{L}, \omega, m)$ of `L` with respect
to `ω` and `m` (line 1038). -/
abbrev constrainedCohomology (L : IndependenceHypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) (n : ℕ) : ModuleCat R :=
  (constrainedCochainComplex L ω m).homology n

end ConstrainedComplexes

/-! ### 3. Even-Degree Multivector Maps and Wedge Commutativity -/

section EvenDegreeMaps

/-- Wedge product $\beta_1 \wedge \beta_2 \in \bigwedge^{2(s_1 + s_2)}_R M$ of two even-degree
homogeneous multivectors. -/
def evenExtMul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s₁ s₂ : ℕ} (β₁ : ⋀[R]^(2 * s₁) M) (β₂ : ⋀[R]^(2 * s₂) M) :
    ⋀[R]^(2 * (s₁ + s₂)) M :=
  ⟨β₁.1 * β₂.1, (Nat.mul_add 2 s₁ s₂).symm ▸ SetLike.mul_mem_graded β₁.2 β₂.2⟩

@[simp]
theorem coe_evenExtMul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s₁ s₂ : ℕ} (β₁ : ⋀[R]^(2 * s₁) M) (β₂ : ⋀[R]^(2 * s₂) M) :
    (evenExtMul β₁ β₂ : ExteriorAlgebra R M) = β₁.1 * β₂.1 := by rfl

/-- Underlying exterior-algebra commutativity $\beta_1 \wedge \beta_2 = \beta_2 \wedge \beta_1$ of
even-degree homogeneous multivectors. -/
theorem evenExtMul_comm_val {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s₁ s₂ : ℕ} (β₁ : ⋀[R]^(2 * s₁) M) (β₂ : ⋀[R]^(2 * s₂) M) :
    (evenExtMul β₁ β₂ : ExteriorAlgebra R M) = (evenExtMul β₂ β₁ : ExteriorAlgebra R M) :=
  even_exteriorPower_mul_comm β₁.2 β₂.1

/-- `extPowerEquivOfEquiv` preserves `evenExtMul`. -/
@[simp]
theorem extPowerEquivOfEquiv_evenExtMul (R : Type*) [CommRing R] {V V' : Type*}
    (φ : V ≃ V') {s₁ s₂ : ℕ}
    (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R)) :
    extPowerEquivOfEquiv R φ (2 * (s₁ + s₂)) (evenExtMul β₁ β₂) =
      evenExtMul (extPowerEquivOfEquiv R φ (2 * s₁) β₁)
        (extPowerEquivOfEquiv R φ (2 * s₂) β₂) := by
  have hcoe : ∀ (d : ℕ) (ξ : ⋀[R]^d (V →₀ R)),
      (extPowerEquivOfEquiv R φ d ξ : ExteriorAlgebra R (V' →₀ R)) =
        extAlgEquivOfEquiv R φ ξ.1 := fun d ξ ↦ by
    rw [← LinearEquiv.coe_toLinearMap, extPowerEquivOfEquiv_toLinearMap, exteriorPower.coe_map,
      ← AlgEquiv.coe_toAlgHom, extAlgEquivOfEquiv_def]
  apply Subtype.ext
  rw [hcoe, coe_evenExtMul, coe_evenExtMul, hcoe, hcoe, map_mul]

/-- The unit $1 \in \bigwedge^{2 \cdot 0}_R M$ as a degree-$0$ even multivector. -/
def evenExtOne (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ⋀[R]^(2 * 0) M :=
  ⟨1, SetLike.one_mem_graded (fun d ↦ ⋀[R]^d M)⟩

variable {V R : Type*} [LinearOrder V] [CommRing R]

private lemma simplicialIntExtAction_congr_arg (K : PreAbstractSimplicialComplex V)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (ξ₁ : ⋀[R]^d₁ (V →₀ R)) (ξ₂ : ⋀[R]^d₂ (V →₀ R))
    (hξ : ξ₁.1 = ξ₂.1) {k l : ℤ} (h₁ : k - (d₁ : ℤ) = l) (h₂ : k - (d₂ : ℤ) = l) :
    simplicialIntExtAction K ξ₁ h₁ = simplicialIntExtAction K ξ₂ h₂ := by
  subst hd
  obtain rfl : ξ₁ = ξ₂ := Subtype.ext hξ
  rfl

private lemma independenceIntExtAction_congr_arg (L : IndependenceHypergraph V)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (ω₁ : ⋀[R]^d₁ (V →₀ R)) (ω₂ : ⋀[R]^d₂ (V →₀ R))
    (hω : ω₁.1 = ω₂.1) {k l : ℤ} (h₁ : k + (d₁ : ℤ) = l) (h₂ : k + (d₂ : ℤ) = l) :
    independenceIntExtAction L ω₁ h₁ = independenceIntExtAction L ω₂ h₂ := by
  subst hd
  obtain rfl : ω₁ = ω₂ := Subtype.ext hω
  rfl

/-- Induced chain map $\beta : R_*(\mathcal{K}, \alpha, m) \to R_*(\mathcal{K}, \alpha, m')$ for
$\beta \in \bigwedge^{2s}_R (V \to_0 R)$ and $m - 2s = m'$ (lines 1039–1042). -/
def constrainedEvenChainMap (K : PreAbstractSimplicialComplex V)
    {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') :
    constrainedChainComplex K α m ⟶ constrainedChainComplex K α m' :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      (simplicialIntExtAction K β (by unfold constrainedDeg; push_cast; linarith)))
    (fun n ↦ by
      rw [constrainedChainComplex_d, constrainedChainComplex_d]
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, constrainedChainDiff_def,
        constrainedChainDiff_def]
      have hcomm : α.1 * β.1 = β.1 * α.1 := (even_exteriorPower_mul_comm β.2 α.1).symm
      have h1 := simplicialIntExtAction_comp K α β
        (k₀ := constrainedDeg t m (n + 1)) (k₁ := constrainedDeg t m' (n + 1))
        (k₂ := constrainedDeg t m' n)
        (by unfold constrainedDeg; push_cast; linarith)
        (by unfold constrainedDeg; push_cast; ring)
        (by unfold constrainedDeg; push_cast; linarith)
      have h2 := simplicialIntExtAction_comp K β α
        (k₀ := constrainedDeg t m (n + 1)) (k₁ := constrainedDeg t m n)
        (k₂ := constrainedDeg t m' n)
        (by unfold constrainedDeg; push_cast; ring)
        (by unfold constrainedDeg; push_cast; linarith)
        (by unfold constrainedDeg; push_cast; linarith)
      exact h1.trans ((simplicialIntExtAction_congr_arg K (Nat.add_comm _ _) _ _ hcomm _ _).trans
        h2.symm))

@[simp]
theorem constrainedEvenChainMap_f (K : PreAbstractSimplicialComplex V)
    {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') (n : ℕ) :
    (constrainedEvenChainMap K α β hm).f n =
      ModuleCat.ofHom (simplicialIntExtAction K β
        (by unfold constrainedDeg; push_cast; linarith)) := by rfl

@[simp]
theorem constrainedEvenChainMap_one (K : PreAbstractSimplicialComplex V)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) {m : ℤ}
    (hm : m - 2 * ((0 : ℕ) : ℤ) = m) :
    constrainedEvenChainMap K α (evenExtOne R (V →₀ R)) hm =
      𝟙 (constrainedChainComplex K α m) := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [constrainedEvenChainMap_f, HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [evenExtOne, ModuleCat.hom_id]

/-- Wedge composition law $\beta_2 \circ \beta_1 = \beta_1 \wedge \beta_2$ of even-degree chain maps
(`main.tex` lines 1055–1062). -/
theorem constrainedEvenChainMap_comp (K : PreAbstractSimplicialComplex V)
    {t s₁ s₂ : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₁ : m₀ - 2 * (s₁ : ℤ) = m₁) (h₂ : m₁ - 2 * (s₂ : ℤ) = m₂)
    (h₁₂ : m₀ - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    constrainedEvenChainMap K α β₁ h₁ ≫ constrainedEvenChainMap K α β₂ h₂ =
      constrainedEvenChainMap K α (evenExtMul β₁ β₂) h₁₂ := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, constrainedEvenChainMap_f, constrainedEvenChainMap_f,
    constrainedEvenChainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  refine (simplicialIntExtAction_comp K β₂ β₁ _ _
    (by unfold constrainedDeg; push_cast; linarith)).trans ?_
  exact simplicialIntExtAction_congr_arg K (by omega) _ _
    (even_exteriorPower_mul_comm β₂.2 β₁.1) _ _

/-- Swapped wedge composition law $\beta_1 \circ \beta_2 = \beta_1 \wedge \beta_2$ of even-degree
chain maps (`main.tex` lines 1055–1062). -/
theorem constrainedEvenChainMap_comp_swap (K : PreAbstractSimplicialComplex V)
    {t s₁ s₂ : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₂ : m₀ - 2 * (s₂ : ℤ) = m₁) (h₁ : m₁ - 2 * (s₁ : ℤ) = m₂)
    (h₁₂ : m₀ - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    constrainedEvenChainMap K α β₂ h₂ ≫ constrainedEvenChainMap K α β₁ h₁ =
      constrainedEvenChainMap K α (evenExtMul β₁ β₂) h₁₂ := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, constrainedEvenChainMap_f, constrainedEvenChainMap_f,
    constrainedEvenChainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  refine (simplicialIntExtAction_comp K β₁ β₂ _ _
    (by unfold constrainedDeg; push_cast; linarith)).trans ?_
  exact simplicialIntExtAction_congr_arg K (by omega) _ _
    (rfl : β₁.1 * β₂.1 = (evenExtMul β₁ β₂).1) _ _

/-- Induced homomorphism $\beta_* : H_n(\mathcal{K}, \alpha, m) \to H_n(\mathcal{K}, \alpha, m')$ on
constrained homology (lines 1043–1046). -/
def constrainedEvenHomologyMap (K : PreAbstractSimplicialComplex V)
    {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedHomology K α m n ⟶ constrainedHomology K α m' n :=
  HomologicalComplex.homologyMap (constrainedEvenChainMap K α β hm) n

/-- Definitional expansion of `constrainedEvenHomologyMap`. -/
theorem constrainedEvenHomologyMap_def (K : PreAbstractSimplicialComplex V)
    {t s : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (β : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedEvenHomologyMap K α β hm n =
      HomologicalComplex.homologyMap (constrainedEvenChainMap K α β hm) n := by rfl

@[simp]
theorem constrainedEvenHomologyMap_one (K : PreAbstractSimplicialComplex V)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) {m : ℤ}
    (hm : m - 2 * ((0 : ℕ) : ℤ) = m) (n : ℕ) :
    constrainedEvenHomologyMap K α (evenExtOne R (V →₀ R)) hm n =
      𝟙 (constrainedHomology K α m n) := by
  simp [constrainedEvenHomologyMap_def]

/-- Upper triangle $(\beta_2)_* \circ (\beta_1)_* = (\beta_1 \wedge \beta_2)_*$ of commutative
diagram `(\ref{eq-diag-k})` (lines 1063–1070). -/
theorem constrainedEvenHomologyMap_comp (K : PreAbstractSimplicialComplex V)
    {t s₁ s₂ : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₁ : m₀ - 2 * (s₁ : ℤ) = m₁) (h₂ : m₁ - 2 * (s₂ : ℤ) = m₂)
    (h₁₂ : m₀ - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) (n : ℕ) :
    constrainedEvenHomologyMap K α β₁ h₁ n ≫ constrainedEvenHomologyMap K α β₂ h₂ n =
      constrainedEvenHomologyMap K α (evenExtMul β₁ β₂) h₁₂ n := by
  rw [constrainedEvenHomologyMap_def, constrainedEvenHomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, constrainedEvenChainMap_comp K α β₁ β₂ h₁ h₂ h₁₂,
    constrainedEvenHomologyMap_def]

/-- Lower triangle $(\beta_1)_* \circ (\beta_2)_* = (\beta_1 \wedge \beta_2)_*$ of commutative
diagram `(\ref{eq-diag-k})` (lines 1063–1070). -/
theorem constrainedEvenHomologyMap_comp_swap (K : PreAbstractSimplicialComplex V)
    {t s₁ s₂ : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (β₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (β₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₂ : m₀ - 2 * (s₂ : ℤ) = m₁) (h₁ : m₁ - 2 * (s₁ : ℤ) = m₂)
    (h₁₂ : m₀ - 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) (n : ℕ) :
    constrainedEvenHomologyMap K α β₂ h₂ n ≫ constrainedEvenHomologyMap K α β₁ h₁ n =
      constrainedEvenHomologyMap K α (evenExtMul β₁ β₂) h₁₂ n := by
  rw [constrainedEvenHomologyMap_def, constrainedEvenHomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, constrainedEvenChainMap_comp_swap K α β₁ β₂ h₂ h₁ h₁₂,
    constrainedEvenHomologyMap_def]

/-- Induced cochain map $\mu : R^*(\mathcal{L}, \omega, m) \to R^*(\mathcal{L}, \omega, m')$ for
$\mu \in \bigwedge^{2s}_R (V \to_0 R)$ and $m + 2s = m'$ (lines 1047–1050). -/
def constrainedEvenCochainMap (L : IndependenceHypergraph V)
    {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') :
    constrainedCochainComplex L ω m ⟶ constrainedCochainComplex L ω m' :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      (independenceIntExtAction L μ (by unfold constrainedDeg; push_cast; linarith)))
    (fun n ↦ by
      rw [constrainedCochainComplex_d, constrainedCochainComplex_d]
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, constrainedCochainDiff_def,
        constrainedCochainDiff_def]
      have hcomm : ω.1 * μ.1 = μ.1 * ω.1 := (even_exteriorPower_mul_comm μ.2 ω.1).symm
      have h1 := independenceIntExtAction_comp L ω μ
        (k₀ := constrainedDeg t m n) (k₁ := constrainedDeg t m' n)
        (k₂ := constrainedDeg t m' (n + 1))
        (by unfold constrainedDeg; push_cast; linarith)
        (by unfold constrainedDeg; push_cast; ring)
        (by unfold constrainedDeg; push_cast; linarith)
      have h2 := independenceIntExtAction_comp L μ ω
        (k₀ := constrainedDeg t m n) (k₁ := constrainedDeg t m (n + 1))
        (k₂ := constrainedDeg t m' (n + 1))
        (by unfold constrainedDeg; push_cast; ring)
        (by unfold constrainedDeg; push_cast; linarith)
        (by unfold constrainedDeg; push_cast; linarith)
      exact h1.trans ((independenceIntExtAction_congr_arg L (Nat.add_comm _ _) _ _ hcomm _ _).trans
        h2.symm))

@[simp]
theorem constrainedEvenCochainMap_f (L : IndependenceHypergraph V)
    {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') (n : ℕ) :
    (constrainedEvenCochainMap L ω μ hm).f n =
      ModuleCat.ofHom (independenceIntExtAction L μ
        (by unfold constrainedDeg; push_cast; linarith)) := by rfl

@[simp]
theorem constrainedEvenCochainMap_one (L : IndependenceHypergraph V)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) {m : ℤ}
    (hm : m + 2 * ((0 : ℕ) : ℤ) = m) :
    constrainedEvenCochainMap L ω (evenExtOne R (V →₀ R)) hm =
      𝟙 (constrainedCochainComplex L ω m) := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [constrainedEvenCochainMap_f, HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [evenExtOne, ModuleCat.hom_id]

/-- Wedge composition law $\mu_2 \circ \mu_1 = \mu_1 \wedge \mu_2$ of even-degree cochain maps
(`main.tex` lines 1071–1078). -/
theorem constrainedEvenCochainMap_comp (L : IndependenceHypergraph V)
    {t s₁ s₂ : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₁ : m₀ + 2 * (s₁ : ℤ) = m₁) (h₂ : m₁ + 2 * (s₂ : ℤ) = m₂)
    (h₁₂ : m₀ + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    constrainedEvenCochainMap L ω μ₁ h₁ ≫ constrainedEvenCochainMap L ω μ₂ h₂ =
      constrainedEvenCochainMap L ω (evenExtMul μ₁ μ₂) h₁₂ := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, constrainedEvenCochainMap_f, constrainedEvenCochainMap_f,
    constrainedEvenCochainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  refine (independenceIntExtAction_comp L μ₂ μ₁ _ _
    (by unfold constrainedDeg; push_cast; linarith)).trans ?_
  exact independenceIntExtAction_congr_arg L (by omega) _ _
    (even_exteriorPower_mul_comm μ₂.2 μ₁.1) _ _

/-- Swapped wedge composition law $\mu_1 \circ \mu_2 = \mu_1 \wedge \mu_2$ of even-degree cochain
maps (`main.tex` lines 1071–1078). -/
theorem constrainedEvenCochainMap_comp_swap (L : IndependenceHypergraph V)
    {t s₁ s₂ : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₂ : m₀ + 2 * (s₂ : ℤ) = m₁) (h₁ : m₁ + 2 * (s₁ : ℤ) = m₂)
    (h₁₂ : m₀ + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) :
    constrainedEvenCochainMap L ω μ₂ h₂ ≫ constrainedEvenCochainMap L ω μ₁ h₁ =
      constrainedEvenCochainMap L ω (evenExtMul μ₁ μ₂) h₁₂ := by
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, constrainedEvenCochainMap_f, constrainedEvenCochainMap_f,
    constrainedEvenCochainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  refine (independenceIntExtAction_comp L μ₁ μ₂ _ _
    (by unfold constrainedDeg; push_cast; linarith)).trans ?_
  exact independenceIntExtAction_congr_arg L (by omega) _ _
    (rfl : μ₁.1 * μ₂.1 = (evenExtMul μ₁ μ₂).1) _ _

/-- Induced homomorphism $\mu_* : H^n(\mathcal{L}, \omega, m) \to H^n(\mathcal{L}, \omega, m')$ on
constrained cohomology (lines 1051–1054). -/
def constrainedEvenCohomologyMap (L : IndependenceHypergraph V)
    {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedCohomology L ω m n ⟶ constrainedCohomology L ω m' n :=
  HomologicalComplex.homologyMap (constrainedEvenCochainMap L ω μ hm) n

/-- Definitional expansion of `constrainedEvenCohomologyMap`. -/
theorem constrainedEvenCohomologyMap_def (L : IndependenceHypergraph V)
    {t s : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (μ : ⋀[R]^(2 * s) (V →₀ R))
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') (n : ℕ) :
    constrainedEvenCohomologyMap L ω μ hm n =
      HomologicalComplex.homologyMap (constrainedEvenCochainMap L ω μ hm) n := by rfl

@[simp]
theorem constrainedEvenCohomologyMap_one (L : IndependenceHypergraph V)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) {m : ℤ}
    (hm : m + 2 * ((0 : ℕ) : ℤ) = m) (n : ℕ) :
    constrainedEvenCohomologyMap L ω (evenExtOne R (V →₀ R)) hm n =
      𝟙 (constrainedCohomology L ω m n) := by
  simp [constrainedEvenCohomologyMap_def]

/-- Upper triangle $(\mu_2)_* \circ (\mu_1)_* = (\mu_1 \wedge \mu_2)_*$ of commutative diagram
`(\ref{eq-diag-l})` (lines 1079–1086). -/
theorem constrainedEvenCohomologyMap_comp (L : IndependenceHypergraph V)
    {t s₁ s₂ : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₁ : m₀ + 2 * (s₁ : ℤ) = m₁) (h₂ : m₁ + 2 * (s₂ : ℤ) = m₂)
    (h₁₂ : m₀ + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) (n : ℕ) :
    constrainedEvenCohomologyMap L ω μ₁ h₁ n ≫ constrainedEvenCohomologyMap L ω μ₂ h₂ n =
      constrainedEvenCohomologyMap L ω (evenExtMul μ₁ μ₂) h₁₂ n := by
  rw [constrainedEvenCohomologyMap_def, constrainedEvenCohomologyMap_def,
    ← HomologicalComplex.homologyMap_comp, constrainedEvenCochainMap_comp L ω μ₁ μ₂ h₁ h₂ h₁₂,
    constrainedEvenCohomologyMap_def]

/-- Lower triangle $(\mu_1)_* \circ (\mu_2)_* = (\mu_1 \wedge \mu_2)_*$ of commutative diagram
`(\ref{eq-diag-l})` (lines 1079–1086). -/
theorem constrainedEvenCohomologyMap_comp_swap (L : IndependenceHypergraph V)
    {t s₁ s₂ : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (μ₁ : ⋀[R]^(2 * s₁) (V →₀ R)) (μ₂ : ⋀[R]^(2 * s₂) (V →₀ R))
    {m₀ m₁ m₂ : ℤ} (h₂ : m₀ + 2 * (s₂ : ℤ) = m₁) (h₁ : m₁ + 2 * (s₁ : ℤ) = m₂)
    (h₁₂ : m₀ + 2 * ((s₁ + s₂ : ℕ) : ℤ) = m₂) (n : ℕ) :
    constrainedEvenCohomologyMap L ω μ₂ h₂ n ≫ constrainedEvenCohomologyMap L ω μ₁ h₁ n =
      constrainedEvenCohomologyMap L ω (evenExtMul μ₁ μ₂) h₁₂ n := by
  rw [constrainedEvenCohomologyMap_def, constrainedEvenCohomologyMap_def,
    ← HomologicalComplex.homologyMap_comp,
    constrainedEvenCochainMap_comp_swap L ω μ₁ μ₂ h₂ h₁ h₁₂,
    constrainedEvenCohomologyMap_def]

end EvenDegreeMaps

/-! ### 4. Oriented Vertex-Bijection Chain/Cochain Maps and Lemma 4.3 -/

section BijectionAndInclusionMaps

universe u v

/-- Oriented chain map $\varphi_\# : R_*(\mathcal{K}, \alpha, m) \to R_*(\mathcal{K}', \alpha', m)$
induced by a simplicial map `φ : K →ₛ K'` with bijective vertex map and
`extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α'` (`\label{eq-mblqo1}`,
lines 1138–1148). -/
def constrainedSimplicialChainMap {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (φ : PreAbstractSimplicialComplex.SimplicialMap K K') (hbij : Function.Bijective φ)
    {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α') (m : ℤ) :
    constrainedChainComplex K α m ⟶ constrainedChainComplex K' α' m :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      (orientedIntChainMap (R := R) (simplicialMapEquivHypergraphHom K K' φ)
        ((coe_simplicialMapEquivHypergraphHom φ).symm ▸ hbij)
        (constrainedDeg t m n)))
    (fun n ↦ by
      have hbij' : Function.Bijective ⇑(simplicialMapEquivHypergraphHom K K' φ) :=
        (coe_simplicialMapEquivHypergraphHom φ).symm ▸ hbij
      have heq : Equiv.ofBijective ⇑(simplicialMapEquivHypergraphHom K K' φ) hbij' =
          Equiv.ofBijective ⇑φ hbij := by
        ext v; exact congrFun (coe_simplicialMapEquivHypergraphHom φ) v
      rw [← hα, ← heq, constrainedChainComplex_d, constrainedChainComplex_d]
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, constrainedChainDiff_def,
        constrainedChainDiff_def]
      exact (orientedIntChainMap_comp_simplicialIntExtAction
        (simplicialMapEquivHypergraphHom K K' φ) hbij' α
        (k := constrainedDeg t m (n + 1)) (l := constrainedDeg t m n)
        (by unfold constrainedDeg; push_cast; ring)).symm)

@[simp]
theorem constrainedSimplicialChainMap_f {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (φ : PreAbstractSimplicialComplex.SimplicialMap K K') (hbij : Function.Bijective φ)
    {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α') (m : ℤ) (n : ℕ) :
    (constrainedSimplicialChainMap φ hbij hα m).f n =
      ModuleCat.ofHom (orientedIntChainMap (R := R)
        (simplicialMapEquivHypergraphHom K K' φ)
        ((coe_simplicialMapEquivHypergraphHom φ).symm ▸ hbij)
        (constrainedDeg t m n)) := by rfl

@[simp]
theorem constrainedSimplicialChainMap_id {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V)
    (hbij : Function.Bijective (PreAbstractSimplicialComplex.SimplicialMap.id K))
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) α = α) (m : ℤ) :
    constrainedSimplicialChainMap (PreAbstractSimplicialComplex.SimplicialMap.id K) hbij hα m =
      𝟙 (constrainedChainComplex K α m) := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : simplicialMapEquivHypergraphHom K K
      (PreAbstractSimplicialComplex.SimplicialMap.id K) =
      HypergraphHom.id (simplicialToHypergraph K) := by
    apply DFunLike.coe_injective; ext v
    simp [PreAbstractSimplicialComplex.SimplicialMap.id_apply]
  rw [constrainedSimplicialChainMap_f, HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [hhom, ModuleCat.hom_id]

/-- Composition functoriality of `constrainedSimplicialChainMap`. -/
theorem constrainedSimplicialChainMap_comp {V V' V'' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [CommRing R]
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    {K'' : PreAbstractSimplicialComplex V''}
    (ψ : PreAbstractSimplicialComplex.SimplicialMap K' K'') (hψ : Function.Bijective ψ)
    (φ : PreAbstractSimplicialComplex.SimplicialMap K K') (hφ : Function.Bijective φ)
    (hψφ : Function.Bijective (ψ.comp φ))
    {t : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {α'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hφ) (2 * t + 1) α = α')
    (hα' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ hψ) (2 * t + 1) α' = α'')
    (hα'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ.comp φ) hψφ)
      (2 * t + 1) α = α'') (m : ℤ) :
    constrainedSimplicialChainMap (ψ.comp φ) hψφ hα'' m =
      constrainedSimplicialChainMap φ hφ hα m ≫ constrainedSimplicialChainMap ψ hψ hα' m := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : simplicialMapEquivHypergraphHom K K'' (ψ.comp φ) =
      (simplicialMapEquivHypergraphHom K' K'' ψ).comp
        (simplicialMapEquivHypergraphHom K K' φ) := by
    apply DFunLike.coe_injective; ext v
    simp [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
  rw [constrainedSimplicialChainMap_f, HomologicalComplex.comp_f, constrainedSimplicialChainMap_f,
    constrainedSimplicialChainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  have hbij' : Function.Bijective
      ⇑((simplicialMapEquivHypergraphHom K' K'' ψ).comp
        (simplicialMapEquivHypergraphHom K K' φ)) :=
    hhom ▸ ((coe_simplicialMapEquivHypergraphHom (ψ.comp φ)).symm ▸ hψφ)
  simpa [hhom] using orientedIntChainMap_comp (R := R)
    (simplicialMapEquivHypergraphHom K' K'' ψ)
    ((coe_simplicialMapEquivHypergraphHom ψ).symm ▸ hψ)
    (simplicialMapEquivHypergraphHom K K' φ)
    ((coe_simplicialMapEquivHypergraphHom φ).symm ▸ hφ)
    hbij' (constrainedDeg t m n)

/-- Commutative square `(\ref{diag-mgoan1})` (lines 1152–1175) intertwining
`constrainedSimplicialChainMap` with `constrainedEvenChainMap`. -/
theorem constrainedSimplicialChainMap_comp_evenChainMap {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (φ : PreAbstractSimplicialComplex.SimplicialMap K K') (hbij : Function.Bijective φ)
    {t s : ℕ} {α : ⋀[R]^(2 * t + 1) (V →₀ R)} {α' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hα : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) α = α')
    {β : ⋀[R]^(2 * s) (V →₀ R)} {β' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hβ : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * s) β = β')
    {m m' : ℤ} (hm : m - 2 * (s : ℤ) = m') :
    constrainedEvenChainMap K α β hm ≫ constrainedSimplicialChainMap φ hbij hα m' =
      constrainedSimplicialChainMap φ hbij hα m ≫ constrainedEvenChainMap K' α' β' hm := by
  have hbij' : Function.Bijective ⇑(simplicialMapEquivHypergraphHom K K' φ) :=
    (coe_simplicialMapEquivHypergraphHom φ).symm ▸ hbij
  have heq : Equiv.ofBijective ⇑(simplicialMapEquivHypergraphHom K K' φ) hbij' =
      Equiv.ofBijective ⇑φ hbij := by
    ext v; exact congrFun (coe_simplicialMapEquivHypergraphHom φ) v
  rw [← hβ, ← heq]
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, constrainedEvenChainMap_f,
    constrainedSimplicialChainMap_f, constrainedSimplicialChainMap_f, constrainedEvenChainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact orientedIntChainMap_comp_simplicialIntExtAction
    (simplicialMapEquivHypergraphHom K K' φ) hbij' β
    (k := constrainedDeg t m n) (l := constrainedDeg t m' n)
    (by unfold constrainedDeg; push_cast; linarith)

/-- Oriented cochain map $\varphi_\# : R^*(\mathcal{L}, \omega, m) \to
R^*(\mathcal{L}', \omega', m)$ induced by a morphism `φ : L → L'` of independence hypergraphs with
bijective vertex map (`\label{eq-vmwf1}`, lines 1187–1197). -/
def constrainedIndependenceCochainMap {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {L : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
    (φ : IndependenceHypergraph.Hom L L') (hbij : Function.Bijective φ)
    {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω') (m : ℤ) :
    constrainedCochainComplex L ω m ⟶ constrainedCochainComplex L' ω' m :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom
      (orientedIntChainMap (R := R) (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ)
        ((IndependenceHypergraph.Hom.coe_equivHypergraphHom φ).symm ▸ hbij)
        (constrainedDeg t m n)))
    (fun n ↦ by
      have hbij' : Function.Bijective ⇑(IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) :=
        (IndependenceHypergraph.Hom.coe_equivHypergraphHom φ).symm ▸ hbij
      have heq : Equiv.ofBijective ⇑(IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) hbij' =
          Equiv.ofBijective ⇑φ hbij := by
        ext v; exact congrFun (IndependenceHypergraph.Hom.coe_equivHypergraphHom φ) v
      rw [← hω, ← heq, constrainedCochainComplex_d, constrainedCochainComplex_d]
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, constrainedCochainDiff_def,
        constrainedCochainDiff_def]
      exact (orientedIntChainMap_comp_independenceIntExtAction
        (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) hbij' ω
        (k := constrainedDeg t m n) (l := constrainedDeg t m (n + 1))
        (by unfold constrainedDeg; push_cast; ring)).symm)

@[simp]
theorem constrainedIndependenceCochainMap_f {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {L : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
    (φ : IndependenceHypergraph.Hom L L') (hbij : Function.Bijective φ)
    {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω') (m : ℤ) (n : ℕ) :
    (constrainedIndependenceCochainMap φ hbij hω m).f n =
      ModuleCat.ofHom (orientedIntChainMap (R := R)
        (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ)
        ((IndependenceHypergraph.Hom.coe_equivHypergraphHom φ).symm ▸ hbij)
        (constrainedDeg t m n)) := by rfl

@[simp]
theorem constrainedIndependenceCochainMap_id {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V)
    (hbij : Function.Bijective (IndependenceHypergraph.Hom.id L))
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R))
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective _ hbij) (2 * t + 1) ω = ω) (m : ℤ) :
    constrainedIndependenceCochainMap (IndependenceHypergraph.Hom.id L) hbij hω m =
      𝟙 (constrainedCochainComplex L ω m) := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : IndependenceHypergraph.Hom.equivHypergraphHom L L
      (IndependenceHypergraph.Hom.id L) =
      HypergraphHom.id L.toHypergraph := by
    apply DFunLike.coe_injective; ext v; simp
  rw [constrainedIndependenceCochainMap_f, HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [hhom, ModuleCat.hom_id]

/-- Composition functoriality of `constrainedIndependenceCochainMap`. -/
theorem constrainedIndependenceCochainMap_comp {V V' V'' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [LinearOrder V''] [CommRing R]
    {L : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
    {L'' : IndependenceHypergraph V''}
    (ψ : IndependenceHypergraph.Hom L' L'') (hψ : Function.Bijective ψ)
    (φ : IndependenceHypergraph.Hom L L') (hφ : Function.Bijective φ)
    (hψφ : Function.Bijective (ψ.comp φ))
    {t : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    {ω'' : ⋀[R]^(2 * t + 1) (V'' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hφ) (2 * t + 1) ω = ω')
    (hω' : extPowerEquivOfEquiv R (Equiv.ofBijective ψ hψ) (2 * t + 1) ω' = ω'')
    (hω'' : extPowerEquivOfEquiv R (Equiv.ofBijective (ψ.comp φ) hψφ)
      (2 * t + 1) ω = ω'') (m : ℤ) :
    constrainedIndependenceCochainMap (ψ.comp φ) hψφ hω'' m =
      constrainedIndependenceCochainMap φ hφ hω m ≫
        constrainedIndependenceCochainMap ψ hψ hω' m := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : IndependenceHypergraph.Hom.equivHypergraphHom L L'' (ψ.comp φ) =
      (IndependenceHypergraph.Hom.equivHypergraphHom L' L'' ψ).comp
        (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) := by
    apply DFunLike.coe_injective; ext v; simp
  rw [constrainedIndependenceCochainMap_f, HomologicalComplex.comp_f,
    constrainedIndependenceCochainMap_f, constrainedIndependenceCochainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  have hbij' : Function.Bijective
      ⇑((IndependenceHypergraph.Hom.equivHypergraphHom L' L'' ψ).comp
        (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ)) :=
    hhom ▸ ((IndependenceHypergraph.Hom.coe_equivHypergraphHom (ψ.comp φ)).symm ▸ hψφ)
  simpa [hhom] using orientedIntChainMap_comp (R := R)
    (IndependenceHypergraph.Hom.equivHypergraphHom L' L'' ψ)
    ((IndependenceHypergraph.Hom.coe_equivHypergraphHom ψ).symm ▸ hψ)
    (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ)
    ((IndependenceHypergraph.Hom.coe_equivHypergraphHom φ).symm ▸ hφ)
    hbij' (constrainedDeg t m n)

/-- Commutative square `(\ref{oadnfmao})` (lines 1200–1224) intertwining
`constrainedIndependenceCochainMap` with `constrainedEvenCochainMap`. -/
theorem constrainedIndependenceCochainMap_comp_evenCochainMap {V V' : Type u} {R : Type v}
    [LinearOrder V] [LinearOrder V'] [CommRing R]
    {L : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
    (φ : IndependenceHypergraph.Hom L L') (hbij : Function.Bijective φ)
    {t s : ℕ} {ω : ⋀[R]^(2 * t + 1) (V →₀ R)} {ω' : ⋀[R]^(2 * t + 1) (V' →₀ R)}
    (hω : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * t + 1) ω = ω')
    {μ : ⋀[R]^(2 * s) (V →₀ R)} {μ' : ⋀[R]^(2 * s) (V' →₀ R)}
    (hμ : extPowerEquivOfEquiv R (Equiv.ofBijective φ hbij) (2 * s) μ = μ')
    {m m' : ℤ} (hm : m + 2 * (s : ℤ) = m') :
    constrainedEvenCochainMap L ω μ hm ≫ constrainedIndependenceCochainMap φ hbij hω m' =
      constrainedIndependenceCochainMap φ hbij hω m ≫ constrainedEvenCochainMap L' ω' μ' hm := by
  have hbij' : Function.Bijective ⇑(IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) :=
    (IndependenceHypergraph.Hom.coe_equivHypergraphHom φ).symm ▸ hbij
  have heq : Equiv.ofBijective ⇑(IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) hbij' =
      Equiv.ofBijective ⇑φ hbij := by
    ext v; exact congrFun (IndependenceHypergraph.Hom.coe_equivHypergraphHom φ) v
  rw [← hμ, ← heq]
  apply HomologicalComplex.Hom.ext; funext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, constrainedEvenCochainMap_f,
    constrainedIndependenceCochainMap_f, constrainedIndependenceCochainMap_f,
    constrainedEvenCochainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact orientedIntChainMap_comp_independenceIntExtAction
    (IndependenceHypergraph.Hom.equivHypergraphHom L L' φ) hbij' μ
    (k := constrainedDeg t m n) (l := constrainedDeg t m' n)
    (by unfold constrainedDeg; push_cast; linarith)

/-- Whenever `f : V → V` acts as the identity on vertices, `extPowerEquivOfEquiv` of
`Equiv.ofBijective f hbij` acts as the identity on every exterior power. -/
theorem extPowerEquivOfEquiv_of_eq_refl (R : Type*) [CommRing R] {V : Type*}
    {f : V → V} (hf : ∀ v, f v = v) (hbij : Function.Bijective f) (d : ℕ)
    (ξ : ⋀[R]^d (V →₀ R)) :
    extPowerEquivOfEquiv R (Equiv.ofBijective f hbij) d ξ = ξ := by
  have heq : Equiv.ofBijective f hbij = Equiv.refl V := by ext v; exact hf v
  rw [heq, extPowerEquivOfEquiv_refl, LinearEquiv.refl_apply]

/-- Every simplicial inclusion `SimplicialMap.inclusion h` has bijective vertex map. -/
theorem bijective_simplicialMap_inclusion {V : Type*} [DecidableEq V]
    {K₁ K₂ : PreAbstractSimplicialComplex V} (h : K₁ ≤ K₂) :
    Function.Bijective (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion]
  exact Function.bijective_id

/-- Every inclusion `IndependenceHypergraph.Hom.inclusion h` has bijective vertex map. -/
theorem bijective_independenceHom_inclusion {V : Type*}
    {L₁ L₂ : IndependenceHypergraph V} (h : L₁ ≤ L₂) :
    Function.Bijective (IndependenceHypergraph.Hom.inclusion h) := by
  rw [IndependenceHypergraph.Hom.coe_inclusion]
  exact Function.bijective_id

/-- Constrained chain map $R_*(\mathcal{K}_1, \alpha, m) \to R_*(\mathcal{K}_2, \alpha, m)$ induced
by a subcomplex inclusion `h : K₁ ≤ K₂` on the same vertex set `V`. -/
def constrainedInclusionChainMap {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {K₁ K₂ : PreAbstractSimplicialComplex V} (h : K₁ ≤ K₂)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedChainComplex K₁ α m ⟶ constrainedChainComplex K₂ α m :=
  constrainedSimplicialChainMap (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)
    (bijective_simplicialMap_inclusion h)
    (extPowerEquivOfEquiv_of_eq_refl R
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply h)
      (bijective_simplicialMap_inclusion h) _ α) m

/-- Definitional expansion of `constrainedInclusionChainMap`. -/
theorem constrainedInclusionChainMap_def {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {K₁ K₂ : PreAbstractSimplicialComplex V} (h : K₁ ≤ K₂)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionChainMap h α m =
      constrainedSimplicialChainMap (PreAbstractSimplicialComplex.SimplicialMap.inclusion h)
        (bijective_simplicialMap_inclusion h)
        (extPowerEquivOfEquiv_of_eq_refl R
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply h)
          (bijective_simplicialMap_inclusion h) _ α) m := by rfl

@[simp]
theorem constrainedInclusionChainMap_rfl {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (K : PreAbstractSimplicialComplex V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionChainMap (le_refl K) α m = 𝟙 (constrainedChainComplex K α m) := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : simplicialMapEquivHypergraphHom K K
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion (le_refl K)) =
      HypergraphHom.id (simplicialToHypergraph K) := by
    apply DFunLike.coe_injective; ext v
    simp [PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
  rw [constrainedInclusionChainMap_def, constrainedSimplicialChainMap_f, HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [hhom, ModuleCat.hom_id]

/-- Transitivity of `constrainedInclusionChainMap`. -/
theorem constrainedInclusionChainMap_trans {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {K₁ K₂ K₃ : PreAbstractSimplicialComplex V} (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃)
    {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionChainMap (h₁₂.trans h₂₃) α m =
      constrainedInclusionChainMap h₁₂ α m ≫ constrainedInclusionChainMap h₂₃ α m := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : simplicialMapEquivHypergraphHom K₁ K₃
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion (h₁₂.trans h₂₃)) =
      (simplicialMapEquivHypergraphHom K₂ K₃
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₂₃)).comp
      (simplicialMapEquivHypergraphHom K₁ K₂
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₁₂)) := by
    apply DFunLike.coe_injective; ext v
    simp [PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
  rw [constrainedInclusionChainMap_def, constrainedInclusionChainMap_def,
    constrainedInclusionChainMap_def, HomologicalComplex.comp_f, constrainedSimplicialChainMap_f,
    constrainedSimplicialChainMap_f, constrainedSimplicialChainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  have hbij' : Function.Bijective
      ⇑((simplicialMapEquivHypergraphHom K₂ K₃
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₂₃)).comp
        (simplicialMapEquivHypergraphHom K₁ K₂
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₁₂))) := by
    rw [← hhom, coe_simplicialMapEquivHypergraphHom]
    exact bijective_simplicialMap_inclusion (h₁₂.trans h₂₃)
  simpa [hhom] using orientedIntChainMap_comp (R := R)
    (simplicialMapEquivHypergraphHom K₂ K₃
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₂₃))
    ((coe_simplicialMapEquivHypergraphHom
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₂₃)).symm ▸
      bijective_simplicialMap_inclusion h₂₃)
    (simplicialMapEquivHypergraphHom K₁ K₂
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₁₂))
    ((coe_simplicialMapEquivHypergraphHom
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion h₁₂)).symm ▸
      bijective_simplicialMap_inclusion h₁₂)
    hbij' (constrainedDeg t m n)

/-- Constrained cochain map $R^*(\mathcal{L}_1, \omega, m) \to R^*(\mathcal{L}_2, \omega, m)$
induced by an inclusion `h : L₁ ≤ L₂` of independence hypergraphs on the same vertex set `V`. -/
def constrainedInclusionCochainMap {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {L₁ L₂ : IndependenceHypergraph V} (h : L₁ ≤ L₂)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedCochainComplex L₁ ω m ⟶ constrainedCochainComplex L₂ ω m :=
  constrainedIndependenceCochainMap (IndependenceHypergraph.Hom.inclusion h)
    (bijective_independenceHom_inclusion h)
    (extPowerEquivOfEquiv_of_eq_refl R
      (IndependenceHypergraph.Hom.inclusion_apply h)
      (bijective_independenceHom_inclusion h) _ ω) m

/-- Definitional expansion of `constrainedInclusionCochainMap`. -/
theorem constrainedInclusionCochainMap_def {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {L₁ L₂ : IndependenceHypergraph V} (h : L₁ ≤ L₂)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionCochainMap h ω m =
      constrainedIndependenceCochainMap (IndependenceHypergraph.Hom.inclusion h)
        (bijective_independenceHom_inclusion h)
        (extPowerEquivOfEquiv_of_eq_refl R
          (IndependenceHypergraph.Hom.inclusion_apply h)
          (bijective_independenceHom_inclusion h) _ ω) m := by rfl

@[simp]
theorem constrainedInclusionCochainMap_rfl {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (L : IndependenceHypergraph V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionCochainMap (le_refl L) ω m = 𝟙 (constrainedCochainComplex L ω m) := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : IndependenceHypergraph.Hom.equivHypergraphHom L L
      (IndependenceHypergraph.Hom.inclusion (le_refl L)) =
      HypergraphHom.id L.toHypergraph := by
    apply DFunLike.coe_injective; ext v; simp
  rw [constrainedInclusionCochainMap_def, constrainedIndependenceCochainMap_f,
    HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  simp [hhom, ModuleCat.hom_id]

/-- Transitivity of `constrainedInclusionCochainMap`. -/
theorem constrainedInclusionCochainMap_trans {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    {L₁ L₂ L₃ : IndependenceHypergraph V} (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃)
    {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedInclusionCochainMap (h₁₂.trans h₂₃) ω m =
      constrainedInclusionCochainMap h₁₂ ω m ≫ constrainedInclusionCochainMap h₂₃ ω m := by
  apply HomologicalComplex.Hom.ext; funext n
  have hhom : IndependenceHypergraph.Hom.equivHypergraphHom L₁ L₃
      (IndependenceHypergraph.Hom.inclusion (h₁₂.trans h₂₃)) =
      (IndependenceHypergraph.Hom.equivHypergraphHom L₂ L₃
        (IndependenceHypergraph.Hom.inclusion h₂₃)).comp
      (IndependenceHypergraph.Hom.equivHypergraphHom L₁ L₂
        (IndependenceHypergraph.Hom.inclusion h₁₂)) := by
    apply DFunLike.coe_injective; ext v; simp
  rw [constrainedInclusionCochainMap_def, constrainedInclusionCochainMap_def,
    constrainedInclusionCochainMap_def, HomologicalComplex.comp_f,
    constrainedIndependenceCochainMap_f, constrainedIndependenceCochainMap_f,
    constrainedIndependenceCochainMap_f]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  have hbij' : Function.Bijective
      ⇑((IndependenceHypergraph.Hom.equivHypergraphHom L₂ L₃
          (IndependenceHypergraph.Hom.inclusion h₂₃)).comp
        (IndependenceHypergraph.Hom.equivHypergraphHom L₁ L₂
          (IndependenceHypergraph.Hom.inclusion h₁₂))) :=
    hhom ▸ ((IndependenceHypergraph.Hom.coe_equivHypergraphHom _).symm ▸
      bijective_independenceHom_inclusion (h₁₂.trans h₂₃))
  simpa [hhom] using orientedIntChainMap_comp (R := R)
    (IndependenceHypergraph.Hom.equivHypergraphHom L₂ L₃
      (IndependenceHypergraph.Hom.inclusion h₂₃))
    ((IndependenceHypergraph.Hom.coe_equivHypergraphHom _).symm ▸
      bijective_independenceHom_inclusion h₂₃)
    (IndependenceHypergraph.Hom.equivHypergraphHom L₁ L₂
      (IndependenceHypergraph.Hom.inclusion h₁₂))
    ((IndependenceHypergraph.Hom.coe_equivHypergraphHom _).symm ▸
      bijective_independenceHom_inclusion h₁₂)
    hbij' (constrainedDeg t m n)

/-- **Lemma 4.3(1)** (`\label{le-5.a}`, lines 1341–1348): the canonical inclusion
$\iota : \delta\mathcal{H} \to \Delta\mathcal{H}$ induces a chain map
$\iota_\# : R_*(\delta\mathcal{H}, \alpha, m) \to R_*(\Delta\mathcal{H}, \alpha, m)$. -/
def lowerToUpperSimplicialChainMap {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (H : Hypergraph V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedChainComplex (lowerSimplicial H) α m ⟶
      constrainedChainComplex (upperSimplicial H) α m :=
  constrainedInclusionChainMap (lowerSimplicial_le_upperSimplicial H) α m

/-- Definitional expansion of `lowerToUpperSimplicialChainMap`. -/
theorem lowerToUpperSimplicialChainMap_def {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (H : Hypergraph V) {t : ℕ} (α : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    lowerToUpperSimplicialChainMap H α m =
      constrainedInclusionChainMap (lowerSimplicial_le_upperSimplicial H) α m := by rfl

/-- **Lemma 4.3(2)** (`\label{le-5.a}`, lines 1349–1356): the canonical inclusion
$\bar\iota : \bar\delta\mathcal{H} \to \bar\Delta\mathcal{H}$ induces a cochain map
$\bar\iota_\# : R^*(\bar\delta\mathcal{H}, \omega, m) \to R^*(\bar\Delta\mathcal{H}, \omega, m)$. -/
def lowerToUpperIndependenceCochainMap {V : Type u} {R : Type v} [LinearOrder V] [CommRing R]
    (H : Hypergraph V) {t : ℕ} (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    constrainedCochainComplex (lowerIndependence H) ω m ⟶
      constrainedCochainComplex (upperIndependence H) ω m :=
  constrainedInclusionCochainMap (lowerIndependence_le_upperIndependence H) ω m

/-- Definitional expansion of `lowerToUpperIndependenceCochainMap`. -/
theorem lowerToUpperIndependenceCochainMap_def {V : Type u} {R : Type v}
    [LinearOrder V] [CommRing R] (H : Hypergraph V) {t : ℕ}
    (ω : ⋀[R]^(2 * t + 1) (V →₀ R)) (m : ℤ) :
    lowerToUpperIndependenceCochainMap H ω m =
      constrainedInclusionCochainMap (lowerIndependence_le_upperIndependence H) ω m := by rfl

end BijectionAndInclusionMaps

end

end Papers.arxiv_2310_13449

end
