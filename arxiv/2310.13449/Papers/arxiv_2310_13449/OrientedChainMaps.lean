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

public import Papers.arxiv_2310_13449.HypergraphDifferential

import TauCeti.Data.Finset.Sort
import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Integer-Graded Exterior Actions and Oriented Bijection Chain Maps

Formalization of the integer-graded exterior actions on simplicial complexes and independence
hypergraphs, even-degree multivector centrality, and the oriented vertex-bijection chain maps
$\varphi_\#$ from Section 4.1 (`\label{s4}`, lines 1005–1225) of Shiquan Ren, *Differential Calculus
on Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology*
(`arXiv:2310.13449v2`, `main.tex`). All results are proved under
standard Lean axioms.

## Main declarations

- **Even-degree centrality**: `even_exteriorPower_mul_comm`.
- **Integer-graded exterior actions**: `completeIntExtLowerAction`, `completeIntExtUpperAction`,
  `completeIntExtLowerAction_comp`, `completeIntExtUpperAction_comp`, `simplicialIntExtAction`,
  `simplicialIntExtAction_comp`, `independenceIntExtAction`, `independenceIntExtAction_comp`.
- **Oriented bijection chain maps**: `mapCompleteEdge`, `mapCompleteEdgePerm`,
  `orientedCompleteChainEquiv`, `orientedCompleteChainEquiv_single`,
  `orientedCompleteChainEquiv_single_of_strictMono`, `orientedIntChainMap`,
  `orientedIntChainMap_id`, `orientedIntChainMap_comp`, `orientedIntChainMap_ofLE_single`,
  `orientedIntChainMap_comp_simplicialIntExtAction`,
  `orientedIntChainMap_comp_independenceIntExtAction`.

## Source correspondence

- Lines 1005–1086: `even_exteriorPower_mul_comm`,
  `completeIntExtLowerAction`, `completeIntExtUpperAction`, `simplicialIntExtAction`,
  `independenceIntExtAction`.
- Lines 1124–1225: `orientedCompleteChainEquiv`,
  `orientedCompleteChainEquiv_single`, `orientedIntChainMap`, `orientedIntChainMap_id`,
  `orientedIntChainMap_comp`, `orientedIntChainMap_comp_simplicialIntExtAction`,
  `orientedIntChainMap_comp_independenceIntExtAction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CliffordAlgebra
open scoped BigOperators DirectSum Hypergraph PreAbstractSimplicialComplex

private lemma end_mul_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl

private lemma mapsTo_supported_of_single {α β R : Type*} [Semiring R]
    {s : Set α} {t : Set β} (f : (α →₀ R) →ₗ[R] (β →₀ R))
    (hf : ∀ a ∈ s, f (Finsupp.single a 1) ∈ Finsupp.supported R R t) :
    Set.MapsTo f (Finsupp.supported R R s) (Finsupp.supported R R t) := by
  intro x hx
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨a, ha, rfl⟩; exact hf a ha
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [map_add]; exact add_mem ih1 ih2
  | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-! ### 1. Even-Degree Multivector Centrality and Integer-Graded Exterior Actions -/

section EvenCentrality

/-- Over any commutative ring `R` and any `R`-module `M`, every even-degree homogeneous multivector
`β ∈ ⋀[R]^(2 * s) M` commutes with every element of `ExteriorAlgebra R M`. -/
theorem even_exteriorPower_mul_comm {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {s : ℕ} {β : ExteriorAlgebra R M} (hβ : β ∈ ⋀[R]^(2 * s) M) (ξ : ExteriorAlgebra R M) :
    β * ξ = ξ * β := by
  induction ξ using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r β).symm
  | ι m =>
    rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul hβ, Even.neg_one_pow ⟨s, two_mul s⟩, one_smul]
  | mul a b iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  | add a b iha ihb => rw [mul_add, add_mul, iha, ihb]

end EvenCentrality

section IntActions

variable {V R : Type*} [LinearOrder V] [CommRing R]

private lemma extLower_ι_lof_succ (w : V →₀ R) (m : ℕ)
    (z : HyperedgeChain (completeFinsetHypergraph V) R (m + 1)) :
    ∃ y : HyperedgeChain (completeFinsetHypergraph V) R m,
      extLowerHyperedgeAction (ExteriorAlgebra.ι R w)
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) (m + 1) z) =
        DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m y := by
  rw [extLowerHyperedgeAction_ι]
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨y₁, hy₁⟩ := ih₁; obtain ⟨y₂, hy₂⟩ := ih₂
    exact ⟨y₁ + y₂, by rw [map_add, LinearMap.add_apply, hy₁, hy₂, map_add]⟩
  | single v r =>
    refine ⟨r • hyperedgePartialDeriv v m z, ?_⟩
    simp [Finsupp.linearCombination_single]

private lemma exists_extLower_lof {d : ℕ} {ξ : ExteriorAlgebra R (V →₀ R)}
    (hξ : ξ ∈ ⋀[R]^d (V →₀ R)) {k m : ℕ} (hk : k = m + d)
    (x : HyperedgeChain (completeFinsetHypergraph V) R k) :
    ∃ y : HyperedgeChain (completeFinsetHypergraph V) R m,
      extLowerHyperedgeAction ξ
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k x) =
        DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m y := by
  induction hξ using Submodule.pow_induction_on_left' generalizing k m with
  | algebraMap r =>
    subst hk
    exact ⟨r • x, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add a b i _ _ iha ihb =>
    obtain ⟨ya, hya⟩ := iha hk x; obtain ⟨yb, hyb⟩ := ihb hk x
    exact ⟨ya + yb, by rw [map_add, LinearMap.add_apply, hya, hyb, map_add]⟩
  | mem_mul y hy i a _ iha =>
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨z, hz⟩ := iha (m := m + 1) (by omega) x
    obtain ⟨u, hu⟩ := extLower_ι_lof_succ w m z
    exact ⟨u, by rw [map_mul, end_mul_apply, hz, hu]⟩

private lemma extLowerHyperedgeAction_lof_of_mem {d : ℕ} {ξ : ExteriorAlgebra R (V →₀ R)}
    (hξ : ξ ∈ ⋀[R]^d (V →₀ R)) {k m : ℕ} (hk : k = m + d)
    (x : HyperedgeChain (completeFinsetHypergraph V) R k) :
    extLowerHyperedgeAction ξ
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k x) =
      DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m
        (DirectSum.component R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m
          (extLowerHyperedgeAction ξ
            (DirectSum.lof R ℕ
              (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k x))) := by
  obtain ⟨y, hy⟩ := exists_extLower_lof hξ hk x
  rw [hy, DirectSum.component.lof_self]

private lemma extUpper_ι_lof (w : V →₀ R) (m : ℕ)
    (z : HyperedgeChain (completeFinsetHypergraph V) R m) :
    ∃ y : HyperedgeChain (completeFinsetHypergraph V) R (m + 1),
      extUpperHyperedgeAction (ExteriorAlgebra.ι R w)
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m z) =
        DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) (m + 1) y := by
  rw [extUpperHyperedgeAction_ι]
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add w₁ w₂ ih₁ ih₂ =>
    obtain ⟨y₁, hy₁⟩ := ih₁; obtain ⟨y₂, hy₂⟩ := ih₂
    exact ⟨y₁ + y₂, by rw [map_add, LinearMap.add_apply, hy₁, hy₂, map_add]⟩
  | single v r =>
    refine ⟨r • hyperedgePartialDiff v m z, ?_⟩
    simp [Finsupp.linearCombination_single]

private lemma exists_extUpper_lof {d : ℕ} {ω : ExteriorAlgebra R (V →₀ R)}
    (hω : ω ∈ ⋀[R]^d (V →₀ R)) {m l : ℕ} (hl : l = m + d)
    (x : HyperedgeChain (completeFinsetHypergraph V) R m) :
    ∃ y : HyperedgeChain (completeFinsetHypergraph V) R l,
      extUpperHyperedgeAction ω
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m x) =
        DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l y := by
  induction hω using Submodule.pow_induction_on_left' generalizing l with
  | algebraMap r =>
    subst hl
    exact ⟨r • x, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add a b i _ _ iha ihb =>
    obtain ⟨ya, hya⟩ := iha hl; obtain ⟨yb, hyb⟩ := ihb hl
    exact ⟨ya + yb, by rw [map_add, LinearMap.add_apply, hya, hyb, map_add]⟩
  | mem_mul y hy i a _ iha =>
    obtain ⟨w, rfl⟩ := hy
    obtain ⟨z, hz⟩ := iha (l := m + i) rfl
    obtain ⟨u, hu⟩ := extUpper_ι_lof w (m + i) z
    obtain rfl : l = (m + i) + 1 := by omega
    exact ⟨u, by rw [map_mul, end_mul_apply, hz, hu]⟩

private lemma extUpperHyperedgeAction_lof_of_mem {d : ℕ} {ω : ExteriorAlgebra R (V →₀ R)}
    (hω : ω ∈ ⋀[R]^d (V →₀ R)) {m l : ℕ} (hl : l = m + d)
    (x : HyperedgeChain (completeFinsetHypergraph V) R m) :
    extUpperHyperedgeAction ω
        (DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m x) =
      DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l
        (DirectSum.component R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l
          (extUpperHyperedgeAction ω
            (DirectSum.lof R ℕ
              (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) m x))) := by
  obtain ⟨y, hy⟩ := exists_extUpper_lof hω hl x
  rw [hy, DirectSum.component.lof_self]

/-- Integer-graded lower exterior action $\xi : R_k(\Delta[V]) \to R_l(\Delta[V])$ for
$\xi \in \bigwedge^d_R (V \to_0 R)$ and $k - d = l$. -/
def completeIntExtLowerAction {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    IntHyperedgeChain (completeFinsetHypergraph V) R k →ₗ[R]
      IntHyperedgeChain (completeFinsetHypergraph V) R l :=
  if hl : 0 ≤ l then
    (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hl).symm.toLinearMap ∘ₗ
      DirectSum.component R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l.toNat ∘ₗ
        extLowerHyperedgeAction ξ.1 ∘ₗ
          DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k.toNat ∘ₗ
            (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R (by omega)).toLinearMap
  else 0

/-- Integer-graded upper exterior action $\omega : R_k(\Delta[V]) \to R_l(\Delta[V])$ for
$\omega \in \bigwedge^d_R (V \to_0 R)$ and $k + d = l$. -/
def completeIntExtUpperAction {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    IntHyperedgeChain (completeFinsetHypergraph V) R k →ₗ[R]
      IntHyperedgeChain (completeFinsetHypergraph V) R l :=
  if hk : 0 ≤ k then
    (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R (by omega)).symm.toLinearMap ∘ₗ
      DirectSum.component R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) l.toNat ∘ₗ
        extUpperHyperedgeAction ω.1 ∘ₗ
          DirectSum.lof R ℕ (fun n ↦ HyperedgeChain (completeFinsetHypergraph V) R n) k.toNat ∘ₗ
            (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hk).toLinearMap
  else 0

@[simp]
theorem completeIntExtLowerAction_zero (d : ℕ) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    completeIntExtLowerAction (V := V) (0 : ⋀[R]^d (V →₀ R)) hkl = 0 := by
  ext x; simp only [completeIntExtLowerAction]; split_ifs <;> simp

@[simp]
theorem completeIntExtUpperAction_zero (d : ℕ) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    completeIntExtUpperAction (V := V) (0 : ⋀[R]^d (V →₀ R)) hkl = 0 := by
  ext x; simp only [completeIntExtUpperAction]; split_ifs <;> simp

@[simp]
theorem completeIntExtLowerAction_one {k : ℤ} (hkl : k - ((0 : ℕ) : ℤ) = k) :
    completeIntExtLowerAction (V := V)
        (⟨1, SetLike.one_mem_graded _⟩ : ⋀[R]^0 (V →₀ R)) hkl =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [completeIntExtLowerAction]
  split_ifs with hk
  · simp
  · have := subsingleton_intHyperedgeChain_of_neg (completeFinsetHypergraph V) R (not_le.mp hk)
    exact Subsingleton.elim _ _

@[simp]
theorem completeIntExtUpperAction_one {k : ℤ} (hkl : k + ((0 : ℕ) : ℤ) = k) :
    completeIntExtUpperAction (V := V)
        (⟨1, SetLike.one_mem_graded _⟩ : ⋀[R]^0 (V →₀ R)) hkl =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [completeIntExtUpperAction]
  split_ifs with hk
  · simp
  · have := subsingleton_intHyperedgeChain_of_neg (completeFinsetHypergraph V) R (not_le.mp hk)
    exact Subsingleton.elim _ _

/-- Multiplicative composition law for `completeIntExtLowerAction`. -/
theorem completeIntExtLowerAction_comp {d₁ d₂ : ℕ}
    (ξ₁ : ⋀[R]^d₁ (V →₀ R)) (ξ₂ : ⋀[R]^d₂ (V →₀ R))
    {k₀ k₁ k₂ : ℤ} (h₁ : k₀ - (d₂ : ℤ) = k₁) (h₂ : k₁ - (d₁ : ℤ) = k₂)
    (h₃ : k₀ - ((d₁ + d₂ : ℕ) : ℤ) = k₂) :
    (completeIntExtLowerAction ξ₁ h₂).comp (completeIntExtLowerAction ξ₂ h₁) =
      completeIntExtLowerAction ⟨ξ₁.1 * ξ₂.1, SetLike.mul_mem_graded ξ₁.2 ξ₂.2⟩ h₃ := by
  refine LinearMap.ext fun x ↦ ?_
  by_cases hk₂ : 0 ≤ k₂
  · have hk₁ : 0 ≤ k₁ := by omega
    have hk₀ : 0 ≤ k₀ := by omega
    simp only [completeIntExtLowerAction, hk₂, hk₁, ↓reduceDIte, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_mul,
      end_mul_apply]
    rw [← extLowerHyperedgeAction_lof_of_mem ξ₂.2 (by omega : k₀.toNat = k₁.toNat + d₂)]
  · have := subsingleton_intHyperedgeChain_of_neg (completeFinsetHypergraph V) R (not_le.mp hk₂)
    exact Subsingleton.elim _ _

/-- Multiplicative composition law for `completeIntExtUpperAction`. -/
theorem completeIntExtUpperAction_comp {d₁ d₂ : ℕ}
    (ω₁ : ⋀[R]^d₁ (V →₀ R)) (ω₂ : ⋀[R]^d₂ (V →₀ R))
    {k₀ k₁ k₂ : ℤ} (h₁ : k₀ + (d₂ : ℤ) = k₁) (h₂ : k₁ + (d₁ : ℤ) = k₂)
    (h₃ : k₀ + ((d₁ + d₂ : ℕ) : ℤ) = k₂) :
    (completeIntExtUpperAction ω₁ h₂).comp (completeIntExtUpperAction ω₂ h₁) =
      completeIntExtUpperAction ⟨ω₁.1 * ω₂.1, SetLike.mul_mem_graded ω₁.2 ω₂.2⟩ h₃ := by
  refine LinearMap.ext fun x ↦ ?_
  by_cases hk₀ : 0 ≤ k₀
  · have hk₁ : 0 ≤ k₁ := by omega
    simp only [completeIntExtUpperAction, hk₀, hk₁, ↓reduceDIte, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_mul,
      end_mul_apply]
    rw [← extUpperHyperedgeAction_lof_of_mem ω₂.2 (by omega : k₁.toNat = k₀.toNat + d₂)]
  · have := subsingleton_intHyperedgeChain_of_neg (completeFinsetHypergraph V) R (not_le.mp hk₀)
    rw [Subsingleton.elim x 0, map_zero, map_zero]

omit [LinearOrder V] in
private lemma mem_intHyperedgeSubmodule_iff_nonneg {H : Hypergraph V} {k : ℤ} (hk : 0 ≤ k)
    (x : IntHyperedgeChain (completeFinsetHypergraph V) R k) :
    x ∈ intHyperedgeSubmodule H R k ↔
      intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hk x ∈
        hyperedgeSubmodule H R k.toNat := by
  rw [intHyperedgeSubmodule_def, hyperedgeSubmodule_def, Finsupp.mem_supported',
    Finsupp.mem_supported']
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · simpa [intHyperedgeChainEquivOfNonneg_def] using
      h ((intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk).symm e) he
  · have h' := h (intDimEdgeEquivOfNonneg (completeFinsetHypergraph V) hk e) he
    simpa [intHyperedgeChainEquivOfNonneg_def] using h'

private lemma component_gradedHyperedgePartialDeriv (v : V) (n : ℕ)
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    DirectSum.component R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) n
        (gradedHyperedgePartialDeriv v z) =
      hyperedgePartialDeriv v n
        (DirectSum.component R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k)
          (n + 1) z) := by
  classical
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k y =>
    rw [← DirectSum.lof_eq_of (R := R)]
    rcases k with _ | k
    · simp only [gradedHyperedgePartialDeriv_lof_zero, map_zero, DirectSum.component.of,
        dite_eq_right_of_eq_false (eq_false (Nat.zero_ne_add_one n))]
    · rw [gradedHyperedgePartialDeriv_lof_succ]
      by_cases hk : k = n
      · subst hk; simp
      · rw [DirectSum.component.of, DirectSum.component.of,
          dite_eq_right_of_eq_false (eq_false hk),
          dite_eq_right_of_eq_false (eq_false (by omega : k + 1 ≠ n + 1)), map_zero]
  | add _ _ ih1 ih2 => simp only [map_add, ih1, ih2]

private lemma component_zero_gradedHyperedgePartialDiff (v : V)
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    DirectSum.component R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) 0
        (gradedHyperedgePartialDiff v z) = 0 := by
  classical
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k y =>
    rw [← DirectSum.lof_eq_of (R := R), gradedHyperedgePartialDiff_lof, DirectSum.component.of]
    exact dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero k))
  | add _ _ ih1 ih2 => simp only [map_add, ih1, ih2, add_zero]

private lemma component_succ_gradedHyperedgePartialDiff (v : V) (n : ℕ)
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    DirectSum.component R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k) (n + 1)
        (gradedHyperedgePartialDiff v z) =
      hyperedgePartialDiff v n
        (DirectSum.component R ℕ (fun k ↦ HyperedgeChain (completeFinsetHypergraph V) R k)
          n z) := by
  classical
  induction z using DirectSum.induction_on with
  | zero => simp
  | of k y =>
    rw [← DirectSum.lof_eq_of (R := R), gradedHyperedgePartialDiff_lof]
    by_cases hk : k = n
    · subst hk; simp
    · rw [DirectSum.component.of, DirectSum.component.of,
        dite_eq_right_of_eq_false (eq_false hk),
        dite_eq_right_of_eq_false (eq_false (by omega : k + 1 ≠ n + 1)), map_zero]
  | add _ _ ih1 ih2 => simp only [map_add, ih1, ih2]

private lemma component_extLowerHyperedgeAction_mem {H : Hypergraph V}
    (hH : IsSimplicialHypergraph H) (ξ : ExteriorAlgebra R (V →₀ R))
    {z : GradedHyperedgeChain (completeFinsetHypergraph V) R}
    (hz : ∀ n, DirectSum.component R ℕ (fun m ↦ HyperedgeChain (completeFinsetHypergraph V) R m)
      n z ∈ hyperedgeSubmodule H R n) (n : ℕ) :
    DirectSum.component R ℕ (fun m ↦ HyperedgeChain (completeFinsetHypergraph V) R m) n
      (extLowerHyperedgeAction ξ z) ∈ hyperedgeSubmodule H R n := by
  classical
  induction ξ using CliffordAlgebra.induction generalizing z n with
  | algebraMap r =>
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r (hz n)
  | ι m =>
    rw [extLowerHyperedgeAction_ι]
    induction m using Finsupp.induction with
    | zero => simp
    | single_add v r m' _ _ ihm =>
      simp only [map_add, map_smul, LinearMap.add_apply, Finsupp.linearCombination_single,
        LinearMap.smul_apply]
      refine add_mem (Submodule.smul_mem _ r ?_) ihm
      rw [component_gradedHyperedgePartialDeriv]
      exact hH.mapsTo_hyperedgePartialDeriv v n (hz (n + 1))
  | mul a b iha ihb =>
    rw [map_mul, end_mul_apply]
    exact iha (fun k ↦ ihb hz k) n
  | add a b iha ihb =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact add_mem (iha hz n) (ihb hz n)

private lemma component_extUpperHyperedgeAction_mem {H : Hypergraph V}
    (hH : IsIndependenceHypergraph H) (ω : ExteriorAlgebra R (V →₀ R))
    {z : GradedHyperedgeChain (completeFinsetHypergraph V) R}
    (hz : ∀ n, DirectSum.component R ℕ (fun m ↦ HyperedgeChain (completeFinsetHypergraph V) R m)
      n z ∈ hyperedgeSubmodule H R n) (n : ℕ) :
    DirectSum.component R ℕ (fun m ↦ HyperedgeChain (completeFinsetHypergraph V) R m) n
      (extUpperHyperedgeAction ω z) ∈ hyperedgeSubmodule H R n := by
  classical
  induction ω using CliffordAlgebra.induction generalizing z n with
  | algebraMap r =>
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r (hz n)
  | ι m =>
    rw [extUpperHyperedgeAction_ι]
    induction m using Finsupp.induction with
    | zero => simp
    | single_add v r m' _ _ ihm =>
      simp only [map_add, map_smul, LinearMap.add_apply, Finsupp.linearCombination_single,
        LinearMap.smul_apply]
      refine add_mem (Submodule.smul_mem _ r ?_) ihm
      rcases n with _ | n
      · rw [component_zero_gradedHyperedgePartialDiff]; exact zero_mem _
      · rw [component_succ_gradedHyperedgePartialDiff]
        exact hH.mapsTo_hyperedgePartialDiff v n (hz n)
  | mul a b iha ihb =>
    rw [map_mul, end_mul_apply]
    exact iha (fun k ↦ ihb hz k) n
  | add a b iha ihb =>
    rw [map_add, LinearMap.add_apply, map_add]
    exact add_mem (iha hz n) (ihb hz n)

private lemma mapsTo_completeIntExtLowerAction (K : PreAbstractSimplicialComplex V)
    {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    Set.MapsTo (completeIntExtLowerAction ξ hkl)
      (intHyperedgeSubmodule (simplicialToHypergraph K) R k)
      (intHyperedgeSubmodule (simplicialToHypergraph K) R l) := by
  intro x hx
  simp only [completeIntExtLowerAction]
  split_ifs with hl
  · have hk : 0 ≤ k := by omega
    rw [SetLike.mem_coe, mem_intHyperedgeSubmodule_iff_nonneg hl]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    refine component_extLowerHyperedgeAction_mem
      (isSimplicialHypergraph_simplicialToHypergraph K) ξ.1 (fun m ↦ ?_) l.toNat
    by_cases hm : k.toNat = m
    · subst hm; simpa using (mem_intHyperedgeSubmodule_iff_nonneg hk x).mp hx
    · rw [DirectSum.component.of, dite_eq_right_of_eq_false (eq_false hm)]
      exact zero_mem _
  · exact zero_mem _

private lemma mapsTo_completeIntExtUpperAction (L : IndependenceHypergraph V)
    {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    Set.MapsTo (completeIntExtUpperAction ω hkl)
      (intHyperedgeSubmodule L.toHypergraph R k)
      (intHyperedgeSubmodule L.toHypergraph R l) := by
  intro x hx
  simp only [completeIntExtUpperAction]
  split_ifs with hk
  · have hl : 0 ≤ l := by omega
    rw [SetLike.mem_coe, mem_intHyperedgeSubmodule_iff_nonneg hl]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    refine component_extUpperHyperedgeAction_mem
      (isIndependenceHypergraph_toHypergraph L) ω.1 (fun m ↦ ?_) l.toNat
    by_cases hm : k.toNat = m
    · subst hm; simpa using (mem_intHyperedgeSubmodule_iff_nonneg hk x).mp hx
    · rw [DirectSum.component.of, dite_eq_right_of_eq_false (eq_false hm)]
      exact zero_mem _
  · exact zero_mem _

/-- Induced integer-graded lower exterior action $\xi : R_k(\mathcal{K}) \to R_l(\mathcal{K})$ on a
simplicial complex `K` for $\xi \in \bigwedge^d_R (V \to_0 R)$ and $k - d = l$. -/
def simplicialIntExtAction (K : PreAbstractSimplicialComplex V)
    {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    IntHyperedgeChain (simplicialToHypergraph K) R k →ₗ[R]
      IntHyperedgeChain (simplicialToHypergraph K) R l :=
  (intHyperedgeChainEquivSubmodule (simplicialToHypergraph K) R l).symm.toLinearMap ∘ₗ
    (completeIntExtLowerAction ξ hkl).restrict (mapsTo_completeIntExtLowerAction K ξ hkl) ∘ₗ
      (intHyperedgeChainEquivSubmodule (simplicialToHypergraph K) R k).toLinearMap

@[simp]
theorem intHyperedgeChainEmbed_simplicialIntExtAction (K : PreAbstractSimplicialComplex V)
    {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l)
    (x : IntHyperedgeChain (simplicialToHypergraph K) R k) :
    intHyperedgeChainEmbed (simplicialToHypergraph K) R l (simplicialIntExtAction K ξ hkl x) =
      completeIntExtLowerAction ξ hkl
        (intHyperedgeChainEmbed (simplicialToHypergraph K) R k x) := by
  rw [intHyperedgeChainEmbed_def, intHyperedgeChainEmbed_def]
  simp [simplicialIntExtAction]
  rfl

@[simp]
theorem simplicialIntExtAction_zero (K : PreAbstractSimplicialComplex V)
    (d : ℕ) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    simplicialIntExtAction K (0 : ⋀[R]^d (V →₀ R)) hkl = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R l
  simp

@[simp]
theorem simplicialIntExtAction_one (K : PreAbstractSimplicialComplex V)
    {k : ℤ} (hkl : k - ((0 : ℕ) : ℤ) = k) :
    simplicialIntExtAction K
        (⟨1, SetLike.one_mem_graded _⟩ : ⋀[R]^0 (V →₀ R)) hkl = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R k
  simp

/-- Multiplicative composition law for `simplicialIntExtAction`. -/
theorem simplicialIntExtAction_comp (K : PreAbstractSimplicialComplex V)
    {d₁ d₂ : ℕ} (ξ₁ : ⋀[R]^d₁ (V →₀ R)) (ξ₂ : ⋀[R]^d₂ (V →₀ R))
    {k₀ k₁ k₂ : ℤ} (h₁ : k₀ - (d₂ : ℤ) = k₁) (h₂ : k₁ - (d₁ : ℤ) = k₂)
    (h₃ : k₀ - ((d₁ + d₂ : ℕ) : ℤ) = k₂) :
    (simplicialIntExtAction K ξ₁ h₂).comp (simplicialIntExtAction K ξ₂ h₁) =
      simplicialIntExtAction K ⟨ξ₁.1 * ξ₂.1, SetLike.mul_mem_graded ξ₁.2 ξ₂.2⟩ h₃ := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K) R k₂
  simpa using LinearMap.congr_fun (completeIntExtLowerAction_comp ξ₁ ξ₂ h₁ h₂ h₃)
    (intHyperedgeChainEmbed (simplicialToHypergraph K) R k₀ x)

/-- Induced integer-graded upper exterior action $\omega : R_k(\mathcal{L}) \to R_l(\mathcal{L})$ on
an independence hypergraph `L` for $\omega \in \bigwedge^d_R (V \to_0 R)$ and $k + d = l$. -/
def independenceIntExtAction (L : IndependenceHypergraph V)
    {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    IntHyperedgeChain L.toHypergraph R k →ₗ[R] IntHyperedgeChain L.toHypergraph R l :=
  (intHyperedgeChainEquivSubmodule L.toHypergraph R l).symm.toLinearMap ∘ₗ
    (completeIntExtUpperAction ω hkl).restrict (mapsTo_completeIntExtUpperAction L ω hkl) ∘ₗ
      (intHyperedgeChainEquivSubmodule L.toHypergraph R k).toLinearMap

@[simp]
theorem intHyperedgeChainEmbed_independenceIntExtAction (L : IndependenceHypergraph V)
    {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l)
    (x : IntHyperedgeChain L.toHypergraph R k) :
    intHyperedgeChainEmbed L.toHypergraph R l (independenceIntExtAction L ω hkl x) =
      completeIntExtUpperAction ω hkl (intHyperedgeChainEmbed L.toHypergraph R k x) := by
  rw [intHyperedgeChainEmbed_def, intHyperedgeChainEmbed_def]
  simp [independenceIntExtAction]
  rfl

@[simp]
theorem independenceIntExtAction_zero (L : IndependenceHypergraph V)
    (d : ℕ) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    independenceIntExtAction L (0 : ⋀[R]^d (V →₀ R)) hkl = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L.toHypergraph R l
  simp

@[simp]
theorem independenceIntExtAction_one (L : IndependenceHypergraph V)
    {k : ℤ} (hkl : k + ((0 : ℕ) : ℤ) = k) :
    independenceIntExtAction L
        (⟨1, SetLike.one_mem_graded _⟩ : ⋀[R]^0 (V →₀ R)) hkl = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L.toHypergraph R k
  simp

/-- Multiplicative composition law for `independenceIntExtAction`. -/
theorem independenceIntExtAction_comp (L : IndependenceHypergraph V)
    {d₁ d₂ : ℕ} (ω₁ : ⋀[R]^d₁ (V →₀ R)) (ω₂ : ⋀[R]^d₂ (V →₀ R))
    {k₀ k₁ k₂ : ℤ} (h₁ : k₀ + (d₂ : ℤ) = k₁) (h₂ : k₁ + (d₁ : ℤ) = k₂)
    (h₃ : k₀ + ((d₁ + d₂ : ℕ) : ℤ) = k₂) :
    (independenceIntExtAction L ω₁ h₂).comp (independenceIntExtAction L ω₂ h₁) =
      independenceIntExtAction L ⟨ω₁.1 * ω₂.1, SetLike.mul_mem_graded ω₁.2 ω₂.2⟩ h₃ := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L.toHypergraph R k₂
  simpa using LinearMap.congr_fun (completeIntExtUpperAction_comp ω₁ ω₂ h₁ h₂ h₃)
    (intHyperedgeChainEmbed L.toHypergraph R k₀ x)

end IntActions

/-! ### 2. Oriented Bijection Chain Maps -/

section OrientedChainMaps

/-- Image of an $n$-hyperedge of $\Delta[V]$ along a vertex bijection `φ : V ≃ V'`. -/
def mapCompleteEdge {V V' : Type*} (φ : V ≃ V') {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) :
    EdgeOfDim (completeFinsetHypergraph V') n :=
  ⟨e.1.map φ.toEmbedding, coe_mem_completeFinsetHypergraph_edgeSet_iff.mpr e.nonempty.map,
    by rw [Finset.card_map]; exact e.card_eq⟩

@[simp]
theorem val_mapCompleteEdge {V V' : Type*} (φ : V ≃ V') {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) :
    (mapCompleteEdge φ e).1 = e.1.map φ.toEmbedding := by rfl

/-- The reordering permutation $\tau \in S_{n+1}$ comparing `φ` applied to the increasing
enumeration of `e` with the increasing enumeration of `mapCompleteEdge φ e`. -/
def mapCompleteEdgePerm {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') {n : ℕ}
    (e : EdgeOfDim (completeFinsetHypergraph V) n) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    ((mapCompleteEdge φ e).1.orderIsoOfFin (mapCompleteEdge φ e).card_eq).symm
      ⟨φ (e.1.orderEmbOfFin e.card_eq i),
        Finset.mem_map_of_mem φ.toEmbedding (Finset.orderEmbOfFin_mem e.1 e.card_eq i)⟩
  invFun j :=
    (e.1.orderIsoOfFin e.card_eq).symm
      ⟨φ.symm ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq j), by
        have hj := Finset.orderEmbOfFin_mem (mapCompleteEdge φ e).1 (mapCompleteEdge φ e).card_eq j
        rcases Finset.mem_map.mp hj with ⟨v, hv, hEq⟩
        have hEq' :
            φ.symm ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq j) = v := by
          simpa using (congrArg φ.symm hEq).symm
        exact hEq' ▸ hv⟩
  left_inv i := by
    have h1 : (mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq
        (((mapCompleteEdge φ e).1.orderIsoOfFin (mapCompleteEdge φ e).card_eq).symm
          ⟨φ (e.1.orderEmbOfFin e.card_eq i),
            Finset.mem_map_of_mem φ.toEmbedding (Finset.orderEmbOfFin_mem e.1 e.card_eq i)⟩) =
        φ (e.1.orderEmbOfFin e.card_eq i) :=
      congrArg Subtype.val
        (((mapCompleteEdge φ e).1.orderIsoOfFin (mapCompleteEdge φ e).card_eq).apply_symm_apply _)
    apply (e.1.orderEmbOfFin e.card_eq).injective
    refine (congrArg Subtype.val ((e.1.orderIsoOfFin e.card_eq).apply_symm_apply _)).trans ?_
    dsimp only
    rw [h1]
    exact φ.symm_apply_apply _
  right_inv j := by
    have h1 : e.1.orderEmbOfFin e.card_eq
        ((e.1.orderIsoOfFin e.card_eq).symm
          ⟨φ.symm ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq j), by
            have hj := Finset.orderEmbOfFin_mem (mapCompleteEdge φ e).1
              (mapCompleteEdge φ e).card_eq j
            rcases Finset.mem_map.mp hj with ⟨v, hv, hEq⟩
            have hEq' :
                φ.symm ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq j) =
                  v := by
              simpa using (congrArg φ.symm hEq).symm
            exact hEq' ▸ hv⟩) =
        φ.symm ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq j) :=
      congrArg Subtype.val ((e.1.orderIsoOfFin e.card_eq).apply_symm_apply _)
    apply ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq).injective
    have h2 :=
      ((mapCompleteEdge φ e).1.orderIsoOfFin (mapCompleteEdge φ e).card_eq).apply_symm_apply
    refine (congrArg Subtype.val (h2 _)).trans ?_
    dsimp only
    rw [h1]
    exact φ.apply_symm_apply _

theorem orderEmbOfFin_mapCompleteEdgePerm_apply {V V' : Type*} [LinearOrder V] [LinearOrder V']
    (φ : V ≃ V') {n : ℕ} (e : EdgeOfDim (completeFinsetHypergraph V) n) (i : Fin (n + 1)) :
    (mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq
        (mapCompleteEdgePerm φ e i) =
      φ (e.1.orderEmbOfFin e.card_eq i) :=
  congrArg Subtype.val
    (((mapCompleteEdge φ e).1.orderIsoOfFin (mapCompleteEdge φ e).card_eq).apply_symm_apply _)

/-- Oriented chain isomorphism $\varphi_\# : R_n(\Delta[V]) \simeq_R R_n(\Delta[V'])$ induced by a
vertex bijection `φ : V ≃ V'`. -/
def orientedCompleteChainEquiv (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (n : ℕ) :
    HyperedgeChain (completeFinsetHypergraph V) R n ≃ₗ[R]
      HyperedgeChain (completeFinsetHypergraph V') R n :=
  (completeHyperedgeChainEquivExteriorPower V R n).trans
    ((extPowerEquivOfEquiv R φ (n + 1)).trans
      (completeHyperedgeChainEquivExteriorPower V' R n).symm)

/-- Definitional formula for `orientedCompleteChainEquiv`. -/
theorem orientedCompleteChainEquiv_def (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (n : ℕ) :
    orientedCompleteChainEquiv R φ n =
      (completeHyperedgeChainEquivExteriorPower V R n).trans
        ((extPowerEquivOfEquiv R φ (n + 1)).trans
          (completeHyperedgeChainEquivExteriorPower V' R n).symm) := by rfl

@[simp]
theorem extPowerEquivOfEquiv_refl (R : Type*) [CommRing R] {V : Type*} (n : ℕ) :
    extPowerEquivOfEquiv R (Equiv.refl V) n = LinearEquiv.refl R _ := by
  apply LinearEquiv.toLinearMap_injective
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
  change extPowerEquivOfEquiv R (Equiv.refl V) n (exteriorPower.ιMulti R n m) =
    exteriorPower.ιMulti R n m
  rw [extPowerEquivOfEquiv_ιMulti]; congr 1; ext i v; simp

@[simp]
theorem extPowerEquivOfEquiv_trans (R : Type*) [CommRing R] {V V' V'' : Type*}
    (φ : V ≃ V') (ψ : V' ≃ V'') (n : ℕ) :
    extPowerEquivOfEquiv R (φ.trans ψ) n =
      (extPowerEquivOfEquiv R φ n).trans (extPowerEquivOfEquiv R ψ n) := by
  apply LinearEquiv.toLinearMap_injective
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
  change extPowerEquivOfEquiv R (φ.trans ψ) n (exteriorPower.ιMulti R n m) =
    extPowerEquivOfEquiv R ψ n (extPowerEquivOfEquiv R φ n (exteriorPower.ιMulti R n m))
  rw [extPowerEquivOfEquiv_ιMulti, extPowerEquivOfEquiv_ιMulti, extPowerEquivOfEquiv_ιMulti]
  congr 1; ext i v; simp

@[simp]
theorem orientedCompleteChainEquiv_refl (R : Type*) [CommRing R] {V : Type*} [LinearOrder V]
    (n : ℕ) : orientedCompleteChainEquiv R (Equiv.refl V) n = LinearEquiv.refl R _ := by
  ext x; simp [orientedCompleteChainEquiv_def]

@[simp]
theorem orientedCompleteChainEquiv_trans (R : Type*) [CommRing R] {V V' V'' : Type*}
    [LinearOrder V] [LinearOrder V'] [LinearOrder V''] (φ : V ≃ V') (ψ : V' ≃ V'') (n : ℕ) :
    orientedCompleteChainEquiv R (φ.trans ψ) n =
      (orientedCompleteChainEquiv R φ n).trans (orientedCompleteChainEquiv R ψ n) := by
  ext x; simp [orientedCompleteChainEquiv_def]

@[simp]
theorem orientedCompleteChainEquiv_symm (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (n : ℕ) :
    (orientedCompleteChainEquiv R φ n).symm = orientedCompleteChainEquiv R φ.symm n := by
  ext x; simp [orientedCompleteChainEquiv_def]

/-- Action of `orientedCompleteChainEquiv R φ n` on a single $n$-hyperedge generator, carrying `e`
to `mapCompleteEdge φ e` with the reordering sign `Equiv.Perm.sign (mapCompleteEdgePerm φ e)`. -/
theorem orientedCompleteChainEquiv_single (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (n : ℕ)
    (e : EdgeOfDim (completeFinsetHypergraph V) n) (r : R) :
    orientedCompleteChainEquiv R φ n (Finsupp.single e r) =
      (Equiv.Perm.sign (mapCompleteEdgePerm φ e) : R) •
        Finsupp.single (mapCompleteEdge φ e) r := by
  classical
  let b : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne
  let b' : Module.Basis V' R (V' →₀ R) := Finsupp.basisSingleOne
  let e' := mapCompleteEdge φ e
  let τ := mapCompleteEdgePerm φ e
  apply (completeHyperedgeChainEquivExteriorPower V' R n).injective
  simp only [orientedCompleteChainEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, completeHyperedgeChainEquivExteriorPower_single, map_smul]
  rw [smul_comm]
  congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, extPowerEquivOfEquiv_ιMulti]
  have hfn : Finsupp.domLCongr (R := R) (M := R) φ ∘
      (b ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm ⟨e.1, e.card_eq⟩)) =
      (b' ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm ⟨e'.1, e'.card_eq⟩)) ∘ ⇑τ := by
    ext i v'
    simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, b, b',
      Finsupp.coe_basisSingleOne, Finsupp.domLCongr_single]
    dsimp only [e', τ]
    rw [orderEmbOfFin_mapCompleteEdgePerm_apply]
  rw [hfn, (exteriorPower.ιMulti R (n + 1)).map_perm, ← exteriorPower.ιMulti_family,
    ← exteriorPower.basis_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul R]

/-- Whenever `φ : V ≃ V'` is strictly monotone, `orientedCompleteChainEquiv` carries every single
hyperedge generator to its image with sign $+1$. -/
theorem orientedCompleteChainEquiv_single_of_strictMono (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] {φ : V ≃ V'} (hφ : StrictMono φ) (n : ℕ)
    (e : EdgeOfDim (completeFinsetHypergraph V) n) (r : R) :
    orientedCompleteChainEquiv R φ n (Finsupp.single e r) =
      Finsupp.single (mapCompleteEdge φ e) r := by
  rw [orientedCompleteChainEquiv_single]
  have hsm : StrictMono (mapCompleteEdgePerm φ e) := fun i j hij ↦ by
    have hlt : φ (e.1.orderEmbOfFin e.card_eq i) < φ (e.1.orderEmbOfFin e.card_eq j) :=
      hφ ((e.1.orderEmbOfFin e.card_eq).strictMono hij)
    rw [← orderEmbOfFin_mapCompleteEdgePerm_apply,
      ← orderEmbOfFin_mapCompleteEdgePerm_apply] at hlt
    exact ((mapCompleteEdge φ e).1.orderEmbOfFin (mapCompleteEdge φ e).card_eq).lt_iff_lt.mp hlt
  have hid : mapCompleteEdgePerm φ e = 1 := Equiv.ext fun i ↦ by
    have h1 := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (n + 1))))
      (by simp) (fun _ ↦ Finset.mem_univ _) hsm
    have h2 := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (n + 1))))
      (by simp) (fun _ ↦ Finset.mem_univ _) strictMono_id
    exact congrFun (h1.trans h2.symm) i
  rw [hid, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul]

private def gradedOrientedCompleteChainEquiv (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') :
    GradedHyperedgeChain (completeFinsetHypergraph V) R ≃ₗ[R]
      GradedHyperedgeChain (completeFinsetHypergraph V') R :=
  DirectSum.congrLinearEquiv (orientedCompleteChainEquiv R φ)

private lemma orientedCompleteChainEquiv_hyperedgePartialDeriv {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R (n + 1)) :
    orientedCompleteChainEquiv R φ n (hyperedgePartialDeriv v n x) =
      hyperedgePartialDeriv (φ v) n (orientedCompleteChainEquiv R φ (n + 1) x) := by
  classical
  let b : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne
  let b' : Module.Basis V' R (V' →₀ R) := Finsupp.basisSingleOne
  have hcoord : (b'.coord (φ v)).comp (Finsupp.domLCongr (R := R) (M := R) φ).toLinearMap =
      b.coord v := by
    refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
    simp [b, b', Finsupp.single_apply, φ.apply_eq_iff_eq]
  apply (completeHyperedgeChainEquivExteriorPower V' R n).injective
  simp only [orientedCompleteChainEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, completeHyperedgeChainEquivExteriorPower_hyperedgePartialDeriv]
  change extPowerEquivOfEquiv R φ (n + 1) _ = _
  rw [← LinearEquiv.coe_toLinearMap, extPowerEquivOfEquiv_toLinearMap,
    ← LinearMap.comp_apply, ← TauCeti.koszulDifferential_comp_map _ hcoord (n + 1),
    LinearMap.comp_apply, ← extPowerEquivOfEquiv_toLinearMap]
  rfl

private lemma orientedCompleteChainEquiv_hyperedgePartialDiff {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (v : V) (n : ℕ)
    (x : HyperedgeChain (completeFinsetHypergraph V) R n) :
    orientedCompleteChainEquiv R φ (n + 1) (hyperedgePartialDiff v n x) =
      hyperedgePartialDiff (φ v) n (orientedCompleteChainEquiv R φ n x) := by
  apply (completeHyperedgeChainEquivExteriorPower V' R (n + 1)).injective
  apply Subtype.ext
  simp only [orientedCompleteChainEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, completeHyperedgeChainEquivExteriorPower_hyperedgePartialDiff,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply]
  have hcoe : ∀ (m : ℕ) (z : ⋀[R]^m (V →₀ R)),
      (extPowerEquivOfEquiv R φ m z : ExteriorAlgebra R (V' →₀ R)) =
        extAlgEquivOfEquiv R φ z.1 := fun m z ↦ by
    rw [← LinearEquiv.coe_toLinearMap, extPowerEquivOfEquiv_toLinearMap, exteriorPower.coe_map,
      ← AlgEquiv.coe_toAlgHom, extAlgEquivOfEquiv_def]
  rw [hcoe, hcoe, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_mul, extAlgEquivOfEquiv_ι]
  simp

private lemma gradedOrientedCompleteChainEquiv_extLower {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V')
    (ξ : ExteriorAlgebra R (V →₀ R))
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    gradedOrientedCompleteChainEquiv R φ (extLowerHyperedgeAction ξ z) =
      extLowerHyperedgeAction (extAlgEquivOfEquiv R φ ξ)
        (gradedOrientedCompleteChainEquiv R φ z) := by
  classical
  induction ξ using CliffordAlgebra.induction generalizing z with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι m =>
    rw [extAlgEquivOfEquiv_ι, extLowerHyperedgeAction_ι, extLowerHyperedgeAction_ι]
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | single v r =>
      simp only [Finsupp.domLCongr_single, Finsupp.linearCombination_single,
        LinearMap.smul_apply, map_smul]
      congr 1
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k x =>
        rw [← DirectSum.lof_eq_of (R := R)]
        rcases k with _ | n
        · simp [gradedOrientedCompleteChainEquiv, DirectSum.coe_congrLinearEquiv]
        · simp [gradedOrientedCompleteChainEquiv, DirectSum.coe_congrLinearEquiv,
            orientedCompleteChainEquiv_hyperedgePartialDeriv]
      | add _ _ ihz₁ ihz₂ => simp only [map_add, ihz₁, ihz₂]
  | mul a b iha ihb => simp only [map_mul, end_mul_apply, iha, ihb]
  | add a b iha ihb => simp only [map_add, LinearMap.add_apply, iha, ihb]

private lemma gradedOrientedCompleteChainEquiv_extUpper {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V')
    (ω : ExteriorAlgebra R (V →₀ R))
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    gradedOrientedCompleteChainEquiv R φ (extUpperHyperedgeAction ω z) =
      extUpperHyperedgeAction (extAlgEquivOfEquiv R φ ω)
        (gradedOrientedCompleteChainEquiv R φ z) := by
  classical
  induction ω using CliffordAlgebra.induction generalizing z with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | ι m =>
    rw [extAlgEquivOfEquiv_ι, extUpperHyperedgeAction_ι, extUpperHyperedgeAction_ι]
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | single v r =>
      simp only [Finsupp.domLCongr_single, Finsupp.linearCombination_single,
        LinearMap.smul_apply, map_smul]
      congr 1
      induction z using DirectSum.induction_on with
      | zero => simp
      | of n x =>
        rw [← DirectSum.lof_eq_of (R := R)]
        simp [gradedOrientedCompleteChainEquiv, DirectSum.coe_congrLinearEquiv,
          orientedCompleteChainEquiv_hyperedgePartialDiff]
      | add _ _ ihz₁ ihz₂ => simp only [map_add, ihz₁, ihz₂]
  | mul a b iha ihb => simp only [map_mul, end_mul_apply, iha, ihb]
  | add a b iha ihb => simp only [map_add, LinearMap.add_apply, iha, ihb]

/-- Integer-graded oriented chain equivalence $\varphi_\# : R_k(\Delta[V]) \simeq_R
R_k(\Delta[V'])$ induced by `φ : V ≃ V'`. -/
def orientedCompleteIntChainEquiv (R : Type*) [CommRing R] {V V' : Type*}
    [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (k : ℤ) :
    IntHyperedgeChain (completeFinsetHypergraph V) R k ≃ₗ[R]
      IntHyperedgeChain (completeFinsetHypergraph V') R k :=
  if hk : 0 ≤ k then
    (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V) R hk).trans
      ((orientedCompleteChainEquiv R φ k.toNat).trans
        (intHyperedgeChainEquivOfNonneg (completeFinsetHypergraph V') R hk).symm)
  else
    { toFun := 0
      invFun := 0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      left_inv := fun _ ↦
        (subsingleton_intHyperedgeChain_of_neg _ R (not_le.mp hk)).elim _ _
      right_inv := fun _ ↦
        (subsingleton_intHyperedgeChain_of_neg _ R (not_le.mp hk)).elim _ _ }

@[simp]
theorem orientedCompleteIntChainEquiv_refl (R : Type*) [CommRing R] {V : Type*}
    [LinearOrder V] (k : ℤ) :
    orientedCompleteIntChainEquiv R (Equiv.refl V) k = LinearEquiv.refl R _ := by
  ext x
  simp only [orientedCompleteIntChainEquiv]
  split_ifs with hk
  · simp
  · exact DFunLike.congr_fun ((subsingleton_intHyperedgeChain_of_neg _ R (not_le.mp hk)).elim _ _) _

@[simp]
theorem orientedCompleteIntChainEquiv_trans (R : Type*) [CommRing R] {V V' V'' : Type*}
    [LinearOrder V] [LinearOrder V'] [LinearOrder V''] (φ : V ≃ V') (ψ : V' ≃ V'') (k : ℤ) :
    orientedCompleteIntChainEquiv R (φ.trans ψ) k =
      (orientedCompleteIntChainEquiv R φ k).trans (orientedCompleteIntChainEquiv R ψ k) := by
  apply LinearEquiv.ext; intro x
  simp only [orientedCompleteIntChainEquiv]
  split_ifs with hk
  · simp
  · exact (subsingleton_intHyperedgeChain_of_neg _ R (not_le.mp hk)).elim _ _

private lemma component_gradedOrientedCompleteChainEquiv {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V') (n : ℕ)
    (z : GradedHyperedgeChain (completeFinsetHypergraph V) R) :
    DirectSum.component R ℕ (fun m ↦ HyperedgeChain (completeFinsetHypergraph V') R m) n
        (gradedOrientedCompleteChainEquiv R φ z) =
      orientedCompleteChainEquiv R φ n
        (DirectSum.component R ℕ
          (fun m ↦ HyperedgeChain (completeFinsetHypergraph V) R m) n z) := by
  rfl

private lemma orientedCompleteIntChainEquiv_comp_lower {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V')
    {d : ℕ} (ξ : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    (orientedCompleteIntChainEquiv R φ l).toLinearMap.comp (completeIntExtLowerAction ξ hkl) =
      (completeIntExtLowerAction (extPowerEquivOfEquiv R φ d ξ) hkl).comp
        (orientedCompleteIntChainEquiv R φ k).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  by_cases hl : 0 ≤ l
  · have hk : 0 ≤ k := by omega
    simp only [orientedCompleteIntChainEquiv, completeIntExtLowerAction, hl, hk, ↓reduceDIte,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    congr 1
    rw [← component_gradedOrientedCompleteChainEquiv φ l.toNat,
      gradedOrientedCompleteChainEquiv_extLower φ ξ.1]
    have hξ : (extPowerEquivOfEquiv R φ d ξ : ExteriorAlgebra R (V' →₀ R)) =
        extAlgEquivOfEquiv R φ ξ.1 := by
      rw [← LinearEquiv.coe_toLinearMap, extPowerEquivOfEquiv_toLinearMap, exteriorPower.coe_map,
        ← AlgEquiv.coe_toAlgHom, extAlgEquivOfEquiv_def]
    rw [hξ]
    simp [gradedOrientedCompleteChainEquiv, DirectSum.coe_congrLinearEquiv]
  · exact (subsingleton_intHyperedgeChain_of_neg _ R (not_le.mp hl)).elim _ _

private lemma orientedCompleteIntChainEquiv_comp_upper {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] (φ : V ≃ V')
    {d : ℕ} (ω : ⋀[R]^d (V →₀ R)) {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    (orientedCompleteIntChainEquiv R φ l).toLinearMap.comp (completeIntExtUpperAction ω hkl) =
      (completeIntExtUpperAction (extPowerEquivOfEquiv R φ d ω) hkl).comp
        (orientedCompleteIntChainEquiv R φ k).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  by_cases hk : 0 ≤ k
  · have hl : 0 ≤ l := by omega
    simp only [orientedCompleteIntChainEquiv, completeIntExtUpperAction, hl, hk, ↓reduceDIte,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    congr 1
    rw [← component_gradedOrientedCompleteChainEquiv φ l.toNat,
      gradedOrientedCompleteChainEquiv_extUpper φ ω.1]
    have hω : (extPowerEquivOfEquiv R φ d ω : ExteriorAlgebra R (V' →₀ R)) =
        extAlgEquivOfEquiv R φ ω.1 := by
      rw [← LinearEquiv.coe_toLinearMap, extPowerEquivOfEquiv_toLinearMap, exteriorPower.coe_map,
        ← AlgEquiv.coe_toAlgHom, extAlgEquivOfEquiv_def]
    rw [hω]
    simp [gradedOrientedCompleteChainEquiv, DirectSum.coe_congrLinearEquiv]
  · have := subsingleton_intHyperedgeChain_of_neg (completeFinsetHypergraph V) R (not_le.mp hk)
    rw [Subsingleton.elim x 0, map_zero, map_zero]

private lemma mapsTo_orientedCompleteIntChainEquiv {R : Type*} [CommRing R]
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {H : Hypergraph V} {H' : Hypergraph V'}
    (f : HypergraphHom H H') (hbij : Function.Bijective f) (k : ℤ) :
    Set.MapsTo (orientedCompleteIntChainEquiv R (Equiv.ofBijective f hbij) k)
      (intHyperedgeSubmodule H R k) (intHyperedgeSubmodule H' R k) := by
  rw [intHyperedgeSubmodule_def, intHyperedgeSubmodule_def]
  refine mapsTo_supported_of_single (R := R) _ fun e he ↦ ?_
  have hk : 0 ≤ k := by
    by_contra hlt; exact (isEmpty_intDimEdge_of_neg (not_le.mp hlt)).false e
  let φ := Equiv.ofBijective f hbij
  simp only [orientedCompleteIntChainEquiv, hk, ↓reduceDIte, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, intHyperedgeChainEquivOfNonneg_def, Finsupp.domLCongr_single,
    orientedCompleteChainEquiv_single, map_smul, Finsupp.domLCongr_symm]
  refine Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ?_)
  change (mapCompleteEdge φ (intDimEdgeEquivOfNonneg _ hk e)).1 ∈ finEdges H'
  rw [val_mapCompleteEdge]
  refine ⟨e.nonempty.map, ?_⟩
  have hcoe : ((e.1.map φ.toEmbedding : Finset V') : Set V') = ⇑f '' (e.1 : Set V) := by
    simp [φ]
  change ((e.1.map φ.toEmbedding : Finset V') : Set V') ∈ E(H')
  rw [hcoe]
  exact f.map_edge he.2

/-- Oriented integer-graded chain map $\varphi_\# : R_k(\mathcal{H}) \to R_k(\mathcal{H}')$ induced
by a hypergraph morphism `f : HypergraphHom H H'` whose underlying vertex map is bijective. -/
def orientedIntChainMap {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {R : Type*} [CommRing R] {H : Hypergraph V} {H' : Hypergraph V'}
    (f : HypergraphHom H H') (hbij : Function.Bijective f) (k : ℤ) :
    IntHyperedgeChain H R k →ₗ[R] IntHyperedgeChain H' R k :=
  (intHyperedgeChainEquivSubmodule H' R k).symm.toLinearMap ∘ₗ
    (orientedCompleteIntChainEquiv R (Equiv.ofBijective f hbij) k).toLinearMap.restrict
      (mapsTo_orientedCompleteIntChainEquiv f hbij k) ∘ₗ
      (intHyperedgeChainEquivSubmodule H R k).toLinearMap

@[simp]
theorem intHyperedgeChainEmbed_orientedIntChainMap {V V' : Type*} [LinearOrder V] [LinearOrder V']
    {R : Type*} [CommRing R] {H : Hypergraph V} {H' : Hypergraph V'}
    (f : HypergraphHom H H') (hbij : Function.Bijective f) (k : ℤ)
    (x : IntHyperedgeChain H R k) :
    intHyperedgeChainEmbed H' R k (orientedIntChainMap (R := R) f hbij k x) =
      orientedCompleteIntChainEquiv R (Equiv.ofBijective f hbij) k
        (intHyperedgeChainEmbed H R k x) := by
  rw [intHyperedgeChainEmbed_def, intHyperedgeChainEmbed_def]
  simp [orientedIntChainMap]
  rfl

/-- Every identity hypergraph morphism has bijective underlying vertex map. -/
theorem HypergraphHom.bijective_id_hom {V : Type*} (H : Hypergraph V) :
    Function.Bijective (HypergraphHom.id H) := by
  simpa using Function.bijective_id

/-- Every edge-set inclusion morphism `HypergraphHom.ofLE h` has bijective underlying vertex map. -/
theorem HypergraphHom.bijective_ofLE {V : Type*} {H₁ H₂ : Hypergraph V} (h : E(H₁) ⊆ E(H₂)) :
    Function.Bijective (HypergraphHom.ofLE h) := by
  simpa using Function.bijective_id

/-- Composition of hypergraph morphisms with bijective vertex maps has bijective vertex map. -/
theorem HypergraphHom.bijective_comp {V V' V'' : Type*}
    {H : Hypergraph V} {H' : Hypergraph V'} {H'' : Hypergraph V''}
    {g : HypergraphHom H' H''} (hg : Function.Bijective g)
    {f : HypergraphHom H H'} (hf : Function.Bijective f) :
    Function.Bijective (g.comp f) := by
  simpa using hg.comp hf

/-- `orientedIntChainMap` preserves identity morphisms. -/
@[simp]
theorem orientedIntChainMap_id {V : Type*} [LinearOrder V] {R : Type*} [CommRing R]
    (H : Hypergraph V) (hbij : Function.Bijective (HypergraphHom.id H)) (k : ℤ) :
    orientedIntChainMap (R := R) (HypergraphHom.id H) hbij k = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective H R k
  have heq : Equiv.ofBijective ⇑(HypergraphHom.id H) hbij = Equiv.refl V := by
    ext v; rfl
  rw [intHyperedgeChainEmbed_orientedIntChainMap, heq, orientedCompleteIntChainEquiv_refl]
  rfl

/-- `orientedIntChainMap` preserves composition of bijective hypergraph morphisms. -/
theorem orientedIntChainMap_comp {V V' V'' : Type*} [LinearOrder V] [LinearOrder V']
    [LinearOrder V''] {R : Type*} [CommRing R]
    {H : Hypergraph V} {H' : Hypergraph V'} {H'' : Hypergraph V''}
    (g : HypergraphHom H' H'') (hg : Function.Bijective g)
    (f : HypergraphHom H H') (hf : Function.Bijective f)
    (hgf : Function.Bijective (g.comp f)) (k : ℤ) :
    orientedIntChainMap (R := R) (g.comp f) hgf k =
      (orientedIntChainMap (R := R) g hg k).comp (orientedIntChainMap (R := R) f hf k) := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective H'' R k
  have heq : Equiv.ofBijective ⇑(g.comp f) hgf =
      (Equiv.ofBijective ⇑f hf).trans (Equiv.ofBijective ⇑g hg) := by
    ext v; rfl
  rw [intHyperedgeChainEmbed_orientedIntChainMap, heq, orientedCompleteIntChainEquiv_trans]
  simp

/-- Under `intHyperedgeChainEmbed`, the inclusion chain map `orientedIntChainMap (ofLE h)` acts
as the identity in $R_k(\Delta[V])$. -/
theorem intHyperedgeChainEmbed_orientedIntChainMap_ofLE {V : Type*} [LinearOrder V]
    {R : Type*} [CommRing R] {H₁ H₂ : Hypergraph V} (h : E(H₁) ⊆ E(H₂))
    (hbij : Function.Bijective (HypergraphHom.ofLE h)) (k : ℤ)
    (x : IntHyperedgeChain H₁ R k) :
    intHyperedgeChainEmbed H₂ R k
        (orientedIntChainMap (R := R) (HypergraphHom.ofLE h) hbij k x) =
      intHyperedgeChainEmbed H₁ R k x := by
  have heq : Equiv.ofBijective ⇑(HypergraphHom.ofLE h) hbij = Equiv.refl V := by
    ext v; rfl
  rw [intHyperedgeChainEmbed_orientedIntChainMap, heq, orientedCompleteIntChainEquiv_refl]
  rfl

/-- On a single $k$-hyperedge generator, `orientedIntChainMap (HypergraphHom.ofLE h)` acts by
unsigned inclusion (`+1`). -/
@[simp]
theorem orientedIntChainMap_ofLE_single {V : Type*} [LinearOrder V] {R : Type*} [CommRing R]
    {H₁ H₂ : Hypergraph V} (h : E(H₁) ⊆ E(H₂))
    (hbij : Function.Bijective (HypergraphHom.ofLE h)) (k : ℤ) (e : IntDimEdge H₁ k) (r : R) :
    orientedIntChainMap (R := R) (HypergraphHom.ofLE h) hbij k
        (Finsupp.single e r) =
      Finsupp.single ⟨e.1, ⟨e.nonempty, h e.mem_edgeSet⟩, e.card_eq⟩ r := by
  let e₂ : IntDimEdge H₂ k := ⟨e.1, ⟨e.nonempty, h e.mem_edgeSet⟩, e.card_eq⟩
  change orientedIntChainMap (R := R) (HypergraphHom.ofLE h) hbij k (Finsupp.single e r) =
    Finsupp.single e₂ r
  apply intHyperedgeChainEmbed_injective H₂ R k
  rw [intHyperedgeChainEmbed_orientedIntChainMap_ofLE, intHyperedgeChainEmbed_single,
    intHyperedgeChainEmbed_single]

/-- Equivariance of `orientedIntChainMap` with `simplicialIntExtAction` under
`extPowerEquivOfEquiv`. -/
theorem orientedIntChainMap_comp_simplicialIntExtAction
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {R : Type*} [CommRing R]
    {K : PreAbstractSimplicialComplex V} {K' : PreAbstractSimplicialComplex V'}
    (f : HypergraphHom (simplicialToHypergraph K) (simplicialToHypergraph K'))
    (hbij : Function.Bijective f) {d : ℕ} (ξ : ⋀[R]^d (V →₀ R))
    {k l : ℤ} (hkl : k - (d : ℤ) = l) :
    (orientedIntChainMap (R := R) f hbij l).comp (simplicialIntExtAction K ξ hkl) =
      (simplicialIntExtAction K'
        (extPowerEquivOfEquiv R (Equiv.ofBijective f hbij) d ξ) hkl).comp
        (orientedIntChainMap (R := R) f hbij k) := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective (simplicialToHypergraph K') R l
  simpa using LinearMap.congr_fun
    (orientedCompleteIntChainEquiv_comp_lower (Equiv.ofBijective f hbij) ξ hkl)
    (intHyperedgeChainEmbed (simplicialToHypergraph K) R k x)

/-- Equivariance of `orientedIntChainMap` with `independenceIntExtAction` under
`extPowerEquivOfEquiv`. -/
theorem orientedIntChainMap_comp_independenceIntExtAction
    {V V' : Type*} [LinearOrder V] [LinearOrder V'] {R : Type*} [CommRing R]
    {L : IndependenceHypergraph V} {L' : IndependenceHypergraph V'}
    (f : HypergraphHom L.toHypergraph L'.toHypergraph)
    (hbij : Function.Bijective f) {d : ℕ} (ω : ⋀[R]^d (V →₀ R))
    {k l : ℤ} (hkl : k + (d : ℤ) = l) :
    (orientedIntChainMap (R := R) f hbij l).comp (independenceIntExtAction L ω hkl) =
      (independenceIntExtAction L'
        (extPowerEquivOfEquiv R (Equiv.ofBijective f hbij) d ω) hkl).comp
        (orientedIntChainMap (R := R) f hbij k) := by
  refine LinearMap.ext fun x ↦ ?_
  apply intHyperedgeChainEmbed_injective L'.toHypergraph R l
  simpa using LinearMap.congr_fun
    (orientedCompleteIntChainEquiv_comp_upper (Equiv.ofBijective f hbij) ω hkl)
    (intHyperedgeChainEmbed L.toHypergraph R k x)

end OrientedChainMaps

end

end Papers.arxiv_2310_13449

end
