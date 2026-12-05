module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coherent Extension of a Precise Probability and De Finetti Constriction

This module formalizes Section 2.1 (`\label{coh_ext}`, lines 313–343 and 800–802) of
`main.tex` (`arXiv:2301.05655`) inside
`namespace Papers.arxiv_2301_05655` under standard Lean axioms:

1. **De Finetti coherence and Fundamental Theorem of Probability**:
   `IsDeFinettiCoherent`, `isDeFinettiCoherent_iff_forall_exists`, `deFinettiLowerBound`,
   `deFinettiUpperBound`, `deFinettiBounds_bounds`, `deFinetti_coherent_extension_iff_mem_Icc`
   (proved via `geometric_hahn_banach_point_closed` on the compact convex hull of finite
   indicator vectors in `(Fin n → ℝ) × ℝ`), `deFinetti_determined_of_affine`, and equivalence
   with countably additive `credalLowerProb` / `credalUpperProb` on finitely many measurable
   events (`deFinettiBounds_eq_credalBounds`).
2. **Constriction under de Finetti's coherent extension**:
   `deFinetti_strictConstricts`, `deFinetti_weakConstricts`, `deFinetti_constricts_of_ne`, and the
   concrete `Fin 3` non-vacuity witness `deFinetti_nonvacuity_witness`.

## Main declarations

* `Papers.arxiv_2301_05655.IsDeFinettiCoherent`,
  `Papers.arxiv_2301_05655.isDeFinettiCoherent_def`,
  `Papers.arxiv_2301_05655.isDeFinettiCoherent_iff`,
  `Papers.arxiv_2301_05655.isDeFinettiCoherent_iff_forall_exists`.
* `Papers.arxiv_2301_05655.deFinettiLowerBound`,
  `Papers.arxiv_2301_05655.deFinettiLowerBound_def`,
  `Papers.arxiv_2301_05655.deFinettiUpperBound`,
  `Papers.arxiv_2301_05655.deFinettiUpperBound_def`,
  `Papers.arxiv_2301_05655.deFinettiLowerBound_nonneg`,
  `Papers.arxiv_2301_05655.deFinettiLowerBound_le_deFinettiUpperBound`,
  `Papers.arxiv_2301_05655.deFinettiUpperBound_le_one`,
  `Papers.arxiv_2301_05655.deFinettiBounds_bounds`.
* `Papers.arxiv_2301_05655.deFinetti_coherent_extension_iff_mem_Icc`,
  `Papers.arxiv_2301_05655.deFinetti_determined_of_affine`,
  `Papers.arxiv_2301_05655.deFinettiBounds_eq_credalBounds`.
* `Papers.arxiv_2301_05655.deFinetti_strictConstricts`,
  `Papers.arxiv_2301_05655.deFinetti_weakConstricts`,
  `Papers.arxiv_2301_05655.deFinetti_constricts_of_ne`,
  `Papers.arxiv_2301_05655.deFinetti_nonvacuity_witness`.

## Source correspondence

Corresponds to Section 2.1 (`\label{coh_ext}`, lines 313–343) and Section 6 (lines 800–802) of
`main.tex` (`arXiv:2301.05655`):

* De Finetti coherence definition (line 314): `IsDeFinettiCoherent`,
  `isDeFinettiCoherent_iff_forall_exists`.
* Theorem 1 (`\label{def_coh1}`, lines 315–325): `deFinettiLowerBound`, `deFinettiUpperBound`,
  `deFinettiBounds_bounds`, `deFinetti_coherent_extension_iff_mem_Icc`,
  `deFinetti_determined_of_affine`.
* Agreement with countably additive credal envelopes on finitely many measurable events
  (line 341): `deFinettiBounds_eq_credalBounds`.
* Theorem 2 (`\label{def_contr}`, lines 328–330 and 800–802): `deFinetti_strictConstricts`,
  `deFinetti_weakConstricts`, `deFinetti_constricts_of_ne`.
* Non-degenerate `Fin 3` non-vacuity witness for Theorems 1–2: `deFinetti_nonvacuity_witness`.

## Formalization Notes

None in this module (`[Nonempty Ω]` is stated explicitly for Theorem 1 since state spaces in the
paper are tacitly nonempty).
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Function NNReal ProbabilityTheory

/-! ### 1. De Finetti coherence and the Fundamental Theorem of Probability -/

section DeFinettiCoherence

/-- **De Finetti coherence** of probability assignments `p : Fin n → ℝ` to events
`A : Fin n → Set Ω`: for every betting stake vector `c : Fin n → ℝ`,
`0 ≤ sup_{ω ∈ Ω} ∑ i, c i * (I_{A i}(ω) - p i)`. -/
def IsDeFinettiCoherent {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ) : Prop :=
  ∀ c : Fin n → ℝ,
    0 ≤ sSup (Set.range fun ω : Ω ↦
      ∑ i : Fin n, c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i))

/-- Definitional unfolding of `IsDeFinettiCoherent`. -/
theorem isDeFinettiCoherent_def {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ) :
    IsDeFinettiCoherent A p =
      (∀ c : Fin n → ℝ, 0 ≤ sSup (Set.range fun ω : Ω ↦
        ∑ i : Fin n, c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i))) := by
  rfl

@[simp, grind =] theorem isDeFinettiCoherent_iff {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (p : Fin n → ℝ) :
    IsDeFinettiCoherent A p ↔
      ∀ c : Fin n → ℝ, 0 ≤ sSup (Set.range fun ω : Ω ↦
        ∑ i : Fin n, c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i)) := by
  rfl

private lemma finite_range_indicator_eval {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (g : (Fin n → ℝ) → ℝ) :
    (Set.range fun ω : Ω ↦ g (fun i ↦ Set.indicator (A i) (1 : Ω → ℝ) ω)).Finite := by
  let S : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ ({0, 1} : Set ℝ)
  have hS : S.Finite := Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0
  refine (hS.image g).subset ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨fun i ↦ Set.indicator (A i) (1 : Ω → ℝ) ω, ?_, rfl⟩
  intro i _
  by_cases hω : ω ∈ A i <;> simp [hω]

/-- On a nonempty state space `Ω`, de Finetti coherence holds if and only if for every bet
`c : Fin n → ℝ`, some state `ω ∈ Ω` avoids strictly negative net gain. -/
theorem isDeFinettiCoherent_iff_forall_exists {Ω : Type*} [Nonempty Ω] {n : ℕ}
    (A : Fin n → Set Ω) (p : Fin n → ℝ) :
    IsDeFinettiCoherent A p ↔
      ∀ c : Fin n → ℝ, ∃ ω : Ω,
        0 ≤ ∑ i : Fin n, c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i) := by
  rw [isDeFinettiCoherent_iff]
  refine forall_congr' fun c ↦ ?_
  let f : Ω → ℝ := fun ω ↦ ∑ i : Fin n, c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i)
  have hfin : (Set.range f).Finite :=
    finite_range_indicator_eval A fun v ↦ ∑ i : Fin n, c i * (v i - p i)
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  constructor
  · intro hs
    obtain ⟨ω, hω⟩ := hfin.isClosed.csSup_mem hne hfin.bddAbove
    rw [← hω] at hs
    exact ⟨ω, hs⟩
  · rintro ⟨ω, hω⟩
    exact hω.trans (le_csSup hfin.bddAbove ⟨ω, rfl⟩)

/-- **De Finetti coherent lower extension bound** `p'` for extending `p` on `A` to `B`:
`sup {c₀ + ∑ i, c i * p i | ∀ ω, c₀ + ∑ i, c i * I_{A i}(ω) ≤ I_B(ω)}`. -/
noncomputable def deFinettiLowerBound {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (p : Fin n → ℝ) (B : Set Ω) : ℝ :=
  sSup {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ),
    r = c₀ + ∑ i : Fin n, c i * p i ∧
    ∀ ω : Ω, c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω ≤
      Set.indicator B (1 : Ω → ℝ) ω}

/-- Definitional unfolding of `deFinettiLowerBound`. -/
theorem deFinettiLowerBound_def {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ)
    (B : Set Ω) :
    deFinettiLowerBound A p B =
      sSup {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ),
        r = c₀ + ∑ i : Fin n, c i * p i ∧
        ∀ ω : Ω, c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω ≤
          Set.indicator B (1 : Ω → ℝ) ω} := by
  rfl

/-- **De Finetti coherent upper extension bound** `p''` for extending `p` on `A` to `B`:
`inf {c₀ + ∑ i, c i * p i | ∀ ω, I_B(ω) ≤ c₀ + ∑ i, c i * I_{A i}(ω)}`. -/
noncomputable def deFinettiUpperBound {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (p : Fin n → ℝ) (B : Set Ω) : ℝ :=
  sInf {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ),
    r = c₀ + ∑ i : Fin n, c i * p i ∧
    ∀ ω : Ω, Set.indicator B (1 : Ω → ℝ) ω ≤
      c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω}

/-- Definitional unfolding of `deFinettiUpperBound`. -/
theorem deFinettiUpperBound_def {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ)
    (B : Set Ω) :
    deFinettiUpperBound A p B =
      sInf {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ),
        r = c₀ + ∑ i : Fin n, c i * p i ∧
        ∀ ω : Ω, Set.indicator B (1 : Ω → ℝ) ω ≤
          c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω} := by
  rfl

private def deFinettiLowerSet {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ)
    (B : Set Ω) : Set ℝ :=
  {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ), r = c₀ + ∑ i : Fin n, c i * p i ∧
    ∀ ω : Ω, c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω ≤
      Set.indicator B (1 : Ω → ℝ) ω}

private def deFinettiUpperSet {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ)
    (B : Set Ω) : Set ℝ :=
  {r : ℝ | ∃ (c₀ : ℝ) (c : Fin n → ℝ), r = c₀ + ∑ i : Fin n, c i * p i ∧
    ∀ ω : Ω, Set.indicator B (1 : Ω → ℝ) ω ≤
      c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω}

private lemma zero_mem_deFinettiLowerSet {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (p : Fin n → ℝ) (B : Set Ω) : (0 : ℝ) ∈ deFinettiLowerSet A p B := by
  refine ⟨0, 0, by simp, fun ω ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma one_mem_deFinettiUpperSet {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω)
    (p : Fin n → ℝ) (B : Set Ω) : (1 : ℝ) ∈ deFinettiUpperSet A p B := by
  refine ⟨1, 0, by simp, fun ω ↦ ?_⟩
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  by_cases hω : ω ∈ B <;> simp [hω]

private lemma deFinettiLowerSet_le_deFinettiUpperSet {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ deFinettiLowerSet A p B) (hr₂ : r₂ ∈ deFinettiUpperSet A p B) :
    r₁ ≤ r₂ := by
  rcases hr₁ with ⟨c₀, c, rfl, hc⟩
  rcases hr₂ with ⟨d₀, d, rfl, hd⟩
  obtain ⟨ω, hω⟩ := (isDeFinettiCoherent_iff_forall_exists A p).mp hcoh (fun i ↦ c i - d i)
  have h1 := (hc ω).trans (hd ω)
  have h2 : ∑ i : Fin n, (d i - c i) * Set.indicator (A i) (1 : Ω → ℝ) ω ≤
      ∑ i : Fin n, (d i - c i) * p i := by
    have hsum : (∑ i : Fin n, (c i - d i) * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i)) =
        (∑ i : Fin n, (d i - c i) * p i) -
          ∑ i : Fin n, (d i - c i) * Set.indicator (A i) (1 : Ω → ℝ) ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hdiff : d₀ - c₀ + ∑ i : Fin n, (d i - c i) * Set.indicator (A i) (1 : Ω → ℝ) ω =
      (d₀ + ∑ i : Fin n, d i * Set.indicator (A i) (1 : Ω → ℝ) ω) -
        (c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  have hdiffp : d₀ - c₀ + ∑ i : Fin n, (d i - c i) * p i =
      (d₀ + ∑ i : Fin n, d i * p i) - (c₀ + ∑ i : Fin n, c i * p i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  linarith

private lemma bddAbove_deFinettiLowerSet {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    BddAbove (deFinettiLowerSet A p B) :=
  ⟨1, fun _ hr ↦
    deFinettiLowerSet_le_deFinettiUpperSet hcoh B hr (one_mem_deFinettiUpperSet A p B)⟩

private lemma bddBelow_deFinettiUpperSet {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    BddBelow (deFinettiUpperSet A p B) :=
  ⟨0, fun _ hr ↦
    deFinettiLowerSet_le_deFinettiUpperSet hcoh B (zero_mem_deFinettiLowerSet A p B) hr⟩

/-- Under coherence on a nonempty `Ω`, `0 ≤ deFinettiLowerBound A p B`. -/
theorem deFinettiLowerBound_nonneg {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    0 ≤ deFinettiLowerBound A p B := by
  rw [deFinettiLowerBound_def]
  exact le_csSup (bddAbove_deFinettiLowerSet hcoh B) (zero_mem_deFinettiLowerSet A p B)

/-- Under coherence on a nonempty `Ω`, `deFinettiLowerBound A p B ≤ deFinettiUpperBound A p B`. -/
theorem deFinettiLowerBound_le_deFinettiUpperBound {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    deFinettiLowerBound A p B ≤ deFinettiUpperBound A p B := by
  rw [deFinettiLowerBound_def, deFinettiUpperBound_def]
  exact csSup_le ⟨0, zero_mem_deFinettiLowerSet A p B⟩ fun _ hr₁ ↦
    le_csInf ⟨1, one_mem_deFinettiUpperSet A p B⟩ fun _ hr₂ ↦
      deFinettiLowerSet_le_deFinettiUpperSet hcoh B hr₁ hr₂

/-- Under coherence on a nonempty `Ω`, `deFinettiUpperBound A p B ≤ 1`. -/
theorem deFinettiUpperBound_le_one {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    deFinettiUpperBound A p B ≤ 1 := by
  rw [deFinettiUpperBound_def]
  exact csInf_le (bddBelow_deFinettiUpperSet hcoh B) (one_mem_deFinettiUpperSet A p B)

/-- Combined `[0, 1]` and ordering bounds `0 ≤ p' ≤ p'' ≤ 1` for de Finetti coherent
extensions on a nonempty `Ω`. -/
theorem deFinettiBounds_bounds {Ω : Type*} [Nonempty Ω] {n : ℕ} {A : Fin n → Set Ω}
    {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) :
    0 ≤ deFinettiLowerBound A p B ∧
      deFinettiLowerBound A p B ≤ deFinettiUpperBound A p B ∧
      deFinettiUpperBound A p B ≤ 1 :=
  ⟨deFinettiLowerBound_nonneg hcoh B, deFinettiLowerBound_le_deFinettiUpperBound hcoh B,
    deFinettiUpperBound_le_one hcoh B⟩

private lemma snoc_sum_decomp {Ω : Type*} {n : ℕ} (A : Fin n → Set Ω) (p : Fin n → ℝ)
    (B : Set Ω) (q : ℝ) (c : Fin (n + 1) → ℝ) (ω : Ω) :
    (∑ j : Fin (n + 1),
      c j * (Set.indicator (@Fin.snoc n (fun _ ↦ Set Ω) A B j) (1 : Ω → ℝ) ω -
        @Fin.snoc n (fun _ ↦ ℝ) p q j)) =
      (∑ i : Fin n, c i.castSucc * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i)) +
        c (Fin.last n) * (Set.indicator B (1 : Ω → ℝ) ω - q) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private lemma strongDual_prod_fin_apply {n : ℕ}
    (f : StrongDual ℝ ((Fin n → ℝ) × ℝ)) (x : Fin n → ℝ) (y : ℝ) :
    f (x, y) = (∑ i : Fin n, f (Pi.single i 1, 0) * x i) + f (0, 1) * y := by
  have hxy : (x, y) = (∑ i : Fin n, x i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
      y • ((0 : Fin n → ℝ), (1 : ℝ)) := by
    apply Prod.ext
    · ext i
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hxy]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · exact mul_comm _ _

private lemma mem_convexHull_ind_of_mem_Icc {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) {B : Set Ω} {q : ℝ}
    (hq : q ∈ Set.Icc (deFinettiLowerBound A p B) (deFinettiUpperBound A p B)) :
    (p, q) ∈ convexHull ℝ
      (Set.range fun ω : Ω ↦
        (fun i : Fin n ↦ Set.indicator (A i) (1 : Ω → ℝ) ω,
          Set.indicator B (1 : Ω → ℝ) ω)) := by
  classical
  let v : Ω → (Fin n → ℝ) × ℝ := fun ω ↦
    (fun i ↦ Set.indicator (A i) (1 : Ω → ℝ) ω, Set.indicator B (1 : Ω → ℝ) ω)
  let K : Set ((Fin n → ℝ) × ℝ) := convexHull ℝ (Set.range v)
  by_contra hnot
  have hfin : (Set.range v).Finite := by
    let S : Set ((Fin n → ℝ) × ℝ) :=
      (Set.pi Set.univ fun _ : Fin n ↦ ({0, 1} : Set ℝ)) ×ˢ ({0, 1} : Set ℝ)
    have hS : S.Finite := (Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).prod
      ((Set.finite_singleton (1 : ℝ)).insert 0)
    refine hS.subset ?_
    rintro _ ⟨ω, rfl⟩
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · by_cases hω : ω ∈ A i <;> simp [v, hω]
    · by_cases hω : ω ∈ B <;> simp [v, hω]
  have hKcl : IsClosed K := hfin.isClosed_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hKcl hnot
  let c : Fin n → ℝ := fun i ↦ f (Pi.single i 1, 0)
  let β : ℝ := f (0, 1)
  have hlt_pq : (∑ i : Fin n, c i * p i) + β * q < u := by
    have hf := hfu
    rw [strongDual_prod_fin_apply] at hf
    exact hf
  have hlt_ω : ∀ ω : Ω,
      u < (∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) +
        β * Set.indicator B (1 : Ω → ℝ) ω := fun ω ↦ by
    have hvK : v ω ∈ K := subset_convexHull ℝ (Set.range v) ⟨ω, rfl⟩
    have hf := hfK (v ω) hvK
    rw [strongDual_prod_fin_apply] at hf
    exact hf
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have hpos : 0 < -β := neg_pos.mpr hβ
    let c₀ : ℝ := -u / (-β)
    let d : Fin n → ℝ := fun i ↦ c i / (-β)
    have hmem : c₀ + ∑ i : Fin n, d i * p i ∈ deFinettiUpperSet A p B := by
      refine ⟨c₀, d, rfl, fun ω ↦ ?_⟩
      have h1 : (-β) * Set.indicator B (1 : Ω → ℝ) ω <
          -u + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω := by
        linarith [hlt_ω ω]
      have h2 := (div_lt_div_iff_of_pos_right hpos).mpr h1
      have h3 : (-β) * Set.indicator B (1 : Ω → ℝ) ω / (-β) =
          Set.indicator B (1 : Ω → ℝ) ω := mul_div_cancel_left₀ _ hpos.ne'
      have h4 : (-u + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) / (-β) =
          c₀ + ∑ i : Fin n, d i * Set.indicator (A i) (1 : Ω → ℝ) ω := by
        simp only [c₀, d, add_div, Finset.sum_div, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    have hup : deFinettiUpperBound A p B ≤ c₀ + ∑ i : Fin n, d i * p i := by
      rw [deFinettiUpperBound_def]
      exact csInf_le (bddBelow_deFinettiUpperSet hcoh B) hmem
    have hq_gt : c₀ + ∑ i : Fin n, d i * p i < q := by
      have h1 : -u + ∑ i : Fin n, c i * p i < (-β) * q := by linarith
      have h2 := (div_lt_div_iff_of_pos_right hpos).mpr h1
      have h3 : (-β) * q / (-β) = q := mul_div_cancel_left₀ _ hpos.ne'
      have h4 : (-u + ∑ i : Fin n, c i * p i) / (-β) = c₀ + ∑ i : Fin n, d i * p i := by
        simp only [c₀, d, add_div, Finset.sum_div, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    linarith [hq.2]
  · obtain ⟨ω, hω⟩ := (isDeFinettiCoherent_iff_forall_exists A p).mp hcoh (-c)
    simp only [Pi.neg_apply] at hω
    have hω_lt := hlt_ω ω
    rw [hβ, zero_mul, add_zero] at hlt_pq hω_lt
    have h1 : (∑ i : Fin n, c i * p i) < ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω :=
      hlt_pq.trans hω_lt
    have h2 : (∑ i : Fin n, -c i * (Set.indicator (A i) (1 : Ω → ℝ) ω - p i)) =
        (∑ i : Fin n, c i * p i) - ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    linarith
  · let c₀ : ℝ := u / β
    let d : Fin n → ℝ := fun i ↦ -(c i / β)
    have hmem : c₀ + ∑ i : Fin n, d i * p i ∈ deFinettiLowerSet A p B := by
      refine ⟨c₀, d, rfl, fun ω ↦ ?_⟩
      have h1 : u - ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω <
          β * Set.indicator B (1 : Ω → ℝ) ω := by linarith [hlt_ω ω]
      have h2 := (div_lt_div_iff_of_pos_right hβ).mpr h1
      have h3 : β * Set.indicator B (1 : Ω → ℝ) ω / β = Set.indicator B (1 : Ω → ℝ) ω :=
        mul_div_cancel_left₀ _ hβ.ne'
      have h4 : (u - ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) / β =
          c₀ + ∑ i : Fin n, d i * Set.indicator (A i) (1 : Ω → ℝ) ω := by
        simp only [c₀, d, sub_div, Finset.sum_div, neg_mul]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      linarith
    have hlow : c₀ + ∑ i : Fin n, d i * p i ≤ deFinettiLowerBound A p B := by
      rw [deFinettiLowerBound_def]
      exact le_csSup (bddAbove_deFinettiLowerSet hcoh B) hmem
    have hq_lt : q < c₀ + ∑ i : Fin n, d i * p i := by
      have h1 : β * q < u - ∑ i : Fin n, c i * p i := by linarith
      have h2 := (div_lt_div_iff_of_pos_right hβ).mpr h1
      have h3 : β * q / β = q := mul_div_cancel_left₀ _ hβ.ne'
      have h4 : (u - ∑ i : Fin n, c i * p i) / β = c₀ + ∑ i : Fin n, d i * p i := by
        simp only [c₀, d, sub_div, Finset.sum_div, neg_mul]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      linarith
    linarith [hq.1]

/-- **De Finetti's Fundamental Theorem of Probability**: on a nonempty state space `Ω`, given a
coherent assignment `p` on `A : Fin n → Set Ω`, an extension `q` assigned to `B : Set Ω` keeps
`(@Fin.snoc n (fun _ ↦ Set Ω) A B, @Fin.snoc n (fun _ ↦ ℝ) p q)` coherent if and only if
`q ∈ [deFinettiLowerBound A p B, deFinettiUpperBound A p B]`. -/
theorem deFinetti_coherent_extension_iff_mem_Icc {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) (B : Set Ω) (q : ℝ) :
    IsDeFinettiCoherent (@Fin.snoc n (fun _ ↦ Set Ω) A B) (@Fin.snoc n (fun _ ↦ ℝ) p q) ↔
      q ∈ Set.Icc (deFinettiLowerBound A p B) (deFinettiUpperBound A p B) := by
  constructor
  · intro hsnoc
    have hex :=
      (isDeFinettiCoherent_iff_forall_exists
        (@Fin.snoc n (fun _ ↦ Set Ω) A B) (@Fin.snoc n (fun _ ↦ ℝ) p q)).mp hsnoc
    constructor
    · rw [deFinettiLowerBound_def]
      refine csSup_le ⟨0, zero_mem_deFinettiLowerSet A p B⟩ ?_
      rintro r ⟨c₀, c, rfl, hc⟩
      obtain ⟨ω, hω⟩ := hex (@Fin.snoc n (fun _ ↦ ℝ) c (-1))
      rw [snoc_sum_decomp] at hω
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hω
      simp_rw [mul_sub, Finset.sum_sub_distrib] at hω
      linarith [hc ω]
    · rw [deFinettiUpperBound_def]
      refine le_csInf ⟨1, one_mem_deFinettiUpperSet A p B⟩ ?_
      rintro r ⟨d₀, d, rfl, hd⟩
      obtain ⟨ω, hω⟩ := hex (@Fin.snoc n (fun _ ↦ ℝ) (-d) 1)
      rw [snoc_sum_decomp] at hω
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply] at hω
      simp_rw [neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hω
      linarith [hd ω]
  · intro hq
    rw [isDeFinettiCoherent_iff_forall_exists]
    intro c'
    have hpq := mem_convexHull_ind_of_mem_Icc hcoh hq
    rw [mem_convexHull_iff_exists_fintype] at hpq
    rcases hpq with ⟨κ, _, w, z, hw₀, hw₁, hz, hpq_eq⟩
    choose ω hω using hz
    let g : Ω → ℝ := fun x ↦
      ∑ j : Fin (n + 1),
        c' j * (Set.indicator (@Fin.snoc n (fun _ ↦ Set Ω) A B j) (1 : Ω → ℝ) x -
          @Fin.snoc n (fun _ ↦ ℝ) p q j)
    have hp_eq : ∀ i : Fin n, ∑ k : κ, w k * Set.indicator (A i) (1 : Ω → ℝ) (ω k) = p i := by
      intro i
      have hfst := congr_fun (congr_arg Prod.fst hpq_eq) i
      simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply,
        smul_eq_mul] at hfst
      simpa [← hω] using hfst
    have hq_eq : ∑ k : κ, w k * Set.indicator B (1 : Ω → ℝ) (ω k) = q := by
      have hsnd := congr_arg Prod.snd hpq_eq
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
      simpa [← hω] using hsnd
    have hsum_zero : ∑ k : κ, w k * g (ω k) = 0 := by
      have h1 : ∀ k : κ, w k * g (ω k) =
          (∑ i : Fin n, c' i.castSucc * (w k * Set.indicator (A i) (1 : Ω → ℝ) (ω k) -
            w k * p i)) +
          c' (Fin.last n) * (w k * Set.indicator B (1 : Ω → ℝ) (ω k) - w k * q) := by
        intro k
        simp only [g, snoc_sum_decomp, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        · ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_eq, hq_eq, hw₁,
        one_mul, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    by_contra hneg
    push Not at hneg
    have hlt_zero : ∑ k : κ, w k * g (ω k) < 0 := by
      have hpos_ex : ∃ k : κ, 0 < w k := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ k : κ, w k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hw₀ k)
        linarith
      rcases hpos_ex with ⟨k₀, hk₀⟩
      calc ∑ k : κ, w k * g (ω k)
          < ∑ k : κ, (0 : ℝ) :=
            Finset.sum_lt_sum
              (fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (hw₀ k) (hneg (ω k)).le)
              ⟨k₀, Finset.mem_univ k₀, mul_neg_of_pos_of_neg hk₀ (hneg (ω k₀))⟩
        _ = 0 := Finset.sum_const_zero
    linarith

/-- **Unique determination under affine dependence**: on a nonempty state space `Ω`, if `I_B` is
an affine combination `c₀ + ∑ i, c i * I_{A i}` on `Ω`, then both coherent extension bounds
`deFinettiLowerBound A p B` and `deFinettiUpperBound A p B` equal `c₀ + ∑ i, c i * p i`. -/
theorem deFinetti_determined_of_affine {Ω : Type*} [Nonempty Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) {B : Set Ω}
    (c₀ : ℝ) (c : Fin n → ℝ)
    (haff : ∀ ω : Ω, Set.indicator B (1 : Ω → ℝ) ω =
      c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) :
    deFinettiLowerBound A p B = c₀ + ∑ i : Fin n, c i * p i ∧
      deFinettiUpperBound A p B = c₀ + ∑ i : Fin n, c i * p i := by
  have hlow_mem : c₀ + ∑ i : Fin n, c i * p i ∈ deFinettiLowerSet A p B :=
    ⟨c₀, c, rfl, fun ω ↦ (haff ω).ge⟩
  have hup_mem : c₀ + ∑ i : Fin n, c i * p i ∈ deFinettiUpperSet A p B :=
    ⟨c₀, c, rfl, fun ω ↦ (haff ω).le⟩
  have hlow_ge : c₀ + ∑ i : Fin n, c i * p i ≤ deFinettiLowerBound A p B := by
    rw [deFinettiLowerBound_def]
    exact le_csSup (bddAbove_deFinettiLowerSet hcoh B) hlow_mem
  have hup_le : deFinettiUpperBound A p B ≤ c₀ + ∑ i : Fin n, c i * p i := by
    rw [deFinettiUpperBound_def]
    exact csInf_le (bddBelow_deFinettiUpperSet hcoh B) hup_mem
  have hle := deFinettiLowerBound_le_deFinettiUpperBound hcoh B
  exact ⟨by linarith, by linarith⟩

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- On measurable events `A : Fin n → Set Ω` and `B : Set Ω`, the de Finetti coherent extension
bounds `deFinettiLowerBound A p B` and `deFinettiUpperBound A p B` agree with the credal lower and
upper probabilities over all countably additive `ProbabilityMeasure Ω` matching `(A, p)`. -/
theorem deFinettiBounds_eq_credalBounds {Ω : Type*} [Nonempty Ω] [MeasurableSpace Ω] {n : ℕ}
    {A : Fin n → Set Ω} {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p)
    (hA : ∀ i, MeasurableSet (A i)) {B : Set Ω} (hB : MeasurableSet B) :
    credalLowerProb {P : ProbabilityMeasure Ω | ∀ i, (P : Measure Ω).real (A i) = p i} B =
        deFinettiLowerBound A p B ∧
      credalUpperProb {P : ProbabilityMeasure Ω | ∀ i, (P : Measure Ω).real (A i) = p i} B =
        deFinettiUpperBound A p B := by
  classical
  let 𝓟 : Set (ProbabilityMeasure Ω) :=
    {P : ProbabilityMeasure Ω | ∀ i, (P : Measure Ω).real (A i) = p i}
  have exists_match : ∀ q ∈ Set.Icc (deFinettiLowerBound A p B) (deFinettiUpperBound A p B),
      ∃ P ∈ 𝓟, (P : Measure Ω).real B = q := by
    intro q hq
    have hpq := mem_convexHull_ind_of_mem_Icc hcoh hq
    rw [mem_convexHull_iff_exists_fintype] at hpq
    rcases hpq with ⟨κ, _, w, z, hw₀, hw₁, hz, hpq_eq⟩
    choose ω hω using hz
    let F : κ → ProbabilityMeasure Ω := fun k ↦ ⟨Measure.dirac (ω k), inferInstance⟩
    let P : ProbabilityMeasure Ω := convexCombProbMeasure Finset.univ w (fun k _ ↦ hw₀ k) hw₁ F
    have hdirac : ∀ (S : Set Ω) (hS : MeasurableSet S) (k : κ),
        (F k : Measure Ω).real S = Set.indicator S (1 : Ω → ℝ) (ω k) := fun S hS k ↦ by
      rw [measureReal_def, ProbabilityMeasure.coe_mk, Measure.dirac_apply' (ω k) hS]
      by_cases hx : ω k ∈ S <;> simp [hx]
    refine ⟨P, fun i ↦ ?_, ?_⟩
    · rw [convexCombProbMeasure_real_apply]
      simp_rw [hdirac (A i) (hA i)]
      have hfst := congr_fun (congr_arg Prod.fst hpq_eq) i
      simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply,
        smul_eq_mul] at hfst
      simpa [← hω] using hfst
    · rw [convexCombProbMeasure_real_apply]
      simp_rw [hdirac B hB]
      have hsnd := congr_arg Prod.snd hpq_eq
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hsnd
      simpa [← hω] using hsnd
  have hbounds := deFinettiBounds_bounds hcoh B
  obtain ⟨P_low, hP_low_mem, hP_low_val⟩ :=
    exists_match (deFinettiLowerBound A p B) ⟨le_rfl, hbounds.2.1⟩
  obtain ⟨P_up, hP_up_mem, hP_up_val⟩ :=
    exists_match (deFinettiUpperBound A p B) ⟨hbounds.2.1, le_rfl⟩
  have h_int_comb : ∀ (P : ProbabilityMeasure Ω) (c₀ : ℝ) (c : Fin n → ℝ),
      (∀ i, (P : Measure Ω).real (A i) = p i) →
      Integrable (fun ω ↦ c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω)
        (P : Measure Ω) ∧
      ∫ ω, (c₀ + ∑ i : Fin n, c i * Set.indicator (A i) (1 : Ω → ℝ) ω) ∂(P : Measure Ω) =
        c₀ + ∑ i : Fin n, c i * p i := by
    intro P c₀ c hP
    have hind : ∀ i : Fin n,
        Integrable (fun ω ↦ c i * Set.indicator (A i) (1 : Ω → ℝ) ω) (P : Measure Ω) := fun i ↦
      ((integrable_indicator_iff (hA i)).mpr
        (integrableOn_const (hs := measure_ne_top _ _))).const_mul (c i)
    have hsum_int := integrable_finset_sum_real Finset.univ fun i _ ↦ hind i
    refine ⟨(integrable_const c₀).add hsum_int, ?_⟩
    rw [integral_add (integrable_const c₀) hsum_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_finsetSum _ fun i _ ↦ hind i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one (hA i), hP i]
  have hP_ge : ∀ P ∈ 𝓟, deFinettiLowerBound A p B ≤ (P : Measure Ω).real B := by
    intro P hP
    rw [deFinettiLowerBound_def]
    refine csSup_le ⟨0, zero_mem_deFinettiLowerSet A p B⟩ ?_
    rintro r ⟨c₀, c, rfl, hc⟩
    obtain ⟨h_int_lhs, hsum_eq⟩ := h_int_comb P c₀ c hP
    have h_int_rhs : Integrable (fun ω ↦ Set.indicator B (1 : Ω → ℝ) ω) (P : Measure Ω) :=
      (integrable_indicator_iff hB).mpr (integrableOn_const (hs := measure_ne_top _ _))
    have hmono := integral_mono h_int_lhs h_int_rhs hc
    rw [hsum_eq, integral_indicator_one hB] at hmono
    exact hmono
  have hP_le : ∀ P ∈ 𝓟, (P : Measure Ω).real B ≤ deFinettiUpperBound A p B := by
    intro P hP
    rw [deFinettiUpperBound_def]
    refine le_csInf ⟨1, one_mem_deFinettiUpperSet A p B⟩ ?_
    rintro r ⟨d₀, d, rfl, hd⟩
    obtain ⟨h_int_rhs, hsum_eq⟩ := h_int_comb P d₀ d hP
    have h_int_lhs : Integrable (fun ω ↦ Set.indicator B (1 : Ω → ℝ) ω) (P : Measure Ω) :=
      (integrable_indicator_iff hB).mpr (integrableOn_const (hs := measure_ne_top _ _))
    have hmono := integral_mono h_int_lhs h_int_rhs hd
    rw [integral_indicator_one hB, hsum_eq] at hmono
    exact hmono
  constructor
  · apply le_antisymm
    · exact (credalLowerProb_le_of_mem hP_low_mem B).trans hP_low_val.le
    · rw [credalLowerProb_eq_sInf_probValues]
      exact le_csInf ⟨_, mem_probValues_iff.mpr ⟨P_low, hP_low_mem, rfl⟩⟩ fun _ hr ↦ by
        rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩; exact hP_ge P hP
  · apply le_antisymm
    · rw [credalUpperProb_eq_sSup_probValues]
      exact csSup_le ⟨_, mem_probValues_iff.mpr ⟨P_up, hP_up_mem, rfl⟩⟩ fun _ hr ↦ by
        rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩; exact hP_le P hP
    · exact hP_up_val.ge.trans (le_credalUpperProb_of_mem hP_up_mem B)

end DeFinettiCoherence

/-! ### 2. Constriction under de Finetti's coherent extension -/

section DeFinettiConstriction

/-- Selecting `q` in the open interval `(deFinettiLowerBound A p B, deFinettiUpperBound A p B)`
strictly uniformly constricts event `B` relative to the coherent extension bounds. -/
theorem deFinetti_strictConstricts {Ω : Type*} {n : ℕ} {A : Fin n → Set Ω} {p : Fin n → ℝ}
    {B : Set Ω} {q : ℝ}
    (hq : q ∈ Set.Ioo (deFinettiLowerBound A p B) (deFinettiUpperBound A p B)) :
    StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
      (fun _ ↦ q) (fun _ ↦ q) B :=
  strictConstricts_iff.mpr hq

/-- When `deFinettiLowerBound A p B < deFinettiUpperBound A p B` and `q` is chosen at one of the
endpoints `{deFinettiLowerBound A p B, deFinettiUpperBound A p B}`, de Finetti's coherent
extension procedure weakly uniformly constricts `B`. -/
theorem deFinetti_weakConstricts {Ω : Type*} {n : ℕ} {A : Fin n → Set Ω} {p : Fin n → ℝ}
    {B : Set Ω} {q : ℝ} (hlt : deFinettiLowerBound A p B < deFinettiUpperBound A p B)
    (hq : q ∈ ({deFinettiLowerBound A p B, deFinettiUpperBound A p B} : Set ℝ)) :
    WeakConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
      (fun _ ↦ q) (fun _ ↦ q) B := by
  rw [weakConstricts_iff]
  rcases hq with rfl | rfl
  · exact Or.inr ⟨le_rfl, hlt⟩
  · exact Or.inl ⟨hlt, le_rfl⟩

/-- **Constriction under de Finetti's coherent extension**: on a nonempty state space `Ω`, given a
coherent assignment `p` on `A` and an event `B` whose coherent lower and upper bounds satisfy
`deFinettiLowerBound A p B ≠ deFinettiUpperBound A p B`, choosing `q` in the open interval
`(deFinettiLowerBound A p B, deFinettiUpperBound A p B)` strictly uniformly constricts `B`, while
choosing `q` in `{deFinettiLowerBound A p B, deFinettiUpperBound A p B}` weakly uniformly
constricts `B`. -/
theorem deFinetti_constricts_of_ne {Ω : Type*} [Nonempty Ω] {n : ℕ} {A : Fin n → Set Ω}
    {p : Fin n → ℝ} (hcoh : IsDeFinettiCoherent A p) {B : Set Ω}
    (hne : deFinettiLowerBound A p B ≠ deFinettiUpperBound A p B) (q : ℝ) :
    (q ∈ Set.Ioo (deFinettiLowerBound A p B) (deFinettiUpperBound A p B) →
      StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
        (fun _ ↦ q) (fun _ ↦ q) B) ∧
    (q ∈ ({deFinettiLowerBound A p B, deFinettiUpperBound A p B} : Set ℝ) →
      WeakConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
        (fun _ ↦ q) (fun _ ↦ q) B) :=
  ⟨deFinetti_strictConstricts,
    deFinetti_weakConstricts
      (lt_of_le_of_ne (deFinettiLowerBound_le_deFinettiUpperBound hcoh B) hne)⟩

/-- Concrete non-degenerate non-vacuity witness on `Fin 3` (`A 0 = {0}`, `p 0 = 1 / 3`,
`B = {1}`, `B' = {1, 2}`): `(A, p)` is coherent with bounds `[0, 2 / 3]` on `B`, extending by
`q = 1 / 3` preserves coherence and strictly constricts `B`, extending by `q = 0` weakly but not
strictly constricts `B`, and affine dependence `I_{B'} = 1 - I_{A 0}` pins `B'` to `2 / 3`. -/
theorem deFinetti_nonvacuity_witness :
    ∃ (A : Fin 1 → Set (Fin 3)) (p : Fin 1 → ℝ) (B B' : Set (Fin 3)),
      IsDeFinettiCoherent A p ∧
      deFinettiLowerBound A p B = 0 ∧
      deFinettiUpperBound A p B = 2 / 3 ∧
      deFinettiLowerBound A p B < deFinettiUpperBound A p B ∧
      StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
        (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) B ∧
      IsDeFinettiCoherent (@Fin.snoc 1 (fun _ ↦ Set (Fin 3)) A B)
        (@Fin.snoc 1 (fun _ ↦ ℝ) p (1 / 3)) ∧
      WeakConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
        (fun _ ↦ 0) (fun _ ↦ 0) B ∧
      ¬ StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
        (fun _ ↦ 0) (fun _ ↦ 0) B ∧
      (∀ ω : Fin 3, Set.indicator B' (1 : Fin 3 → ℝ) ω =
        1 + ∑ i : Fin 1, (-1 : ℝ) * Set.indicator (A i) (1 : Fin 3 → ℝ) ω) ∧
      deFinettiLowerBound A p B' = 2 / 3 ∧
      deFinettiUpperBound A p B' = 2 / 3 := by
  let A : Fin 1 → Set (Fin 3) := fun _ ↦ {0}
  let p : Fin 1 → ℝ := fun _ ↦ 1 / 3
  let B : Set (Fin 3) := {1}
  let B' : Set (Fin 3) := {1, 2}
  have hfin3 : ∀ ω : Fin 3, ω = 0 ∨ ω = 1 ∨ ω = 2 := fun ⟨k, hk⟩ ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hA0 : Set.indicator (A 0) (1 : Fin 3 → ℝ) 0 = 1 :=
    Set.indicator_of_mem (Set.mem_singleton (0 : Fin 3)) (1 : Fin 3 → ℝ)
  have hA1 : Set.indicator (A 0) (1 : Fin 3 → ℝ) 1 = 0 :=
    Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (by decide)) (1 : Fin 3 → ℝ)
  have hA2 : Set.indicator (A 0) (1 : Fin 3 → ℝ) 2 = 0 :=
    Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (by decide)) (1 : Fin 3 → ℝ)
  have hB0 : Set.indicator B (1 : Fin 3 → ℝ) 0 = 0 :=
    Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (by decide)) (1 : Fin 3 → ℝ)
  have hB1 : Set.indicator B (1 : Fin 3 → ℝ) 1 = 1 :=
    Set.indicator_of_mem (Set.mem_singleton (1 : Fin 3)) (1 : Fin 3 → ℝ)
  have hB2 : Set.indicator B (1 : Fin 3 → ℝ) 2 = 0 :=
    Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp (by decide)) (1 : Fin 3 → ℝ)
  have hB'0 : Set.indicator B' (1 : Fin 3 → ℝ) 0 = 0 :=
    Set.indicator_of_notMem (fun h ↦ by
      rcases Set.mem_insert_iff.mp h with h | h
      · exact absurd h (by decide)
      · exact absurd (Set.mem_singleton_iff.mp h) (by decide)) (1 : Fin 3 → ℝ)
  have hB'1 : Set.indicator B' (1 : Fin 3 → ℝ) 1 = 1 :=
    Set.indicator_of_mem (Set.mem_insert (1 : Fin 3) {2}) (1 : Fin 3 → ℝ)
  have hB'2 : Set.indicator B' (1 : Fin 3 → ℝ) 2 = 1 :=
    Set.indicator_of_mem (Set.mem_insert_of_mem 1 (Set.mem_singleton (2 : Fin 3))) (1 : Fin 3 → ℝ)
  have hcoh : IsDeFinettiCoherent A p := by
    rw [isDeFinettiCoherent_iff_forall_exists]
    intro c
    by_cases hc : 0 ≤ c 0
    · refine ⟨0, ?_⟩
      simp only [Fin.sum_univ_one, hA0, p]
      linarith
    · refine ⟨1, ?_⟩
      simp only [Fin.sum_univ_one, hA1, p]
      linarith
  have hlow : deFinettiLowerBound A p B = 0 := by
    refine le_antisymm ?_ (deFinettiLowerBound_nonneg hcoh B)
    rw [deFinettiLowerBound_def]
    refine csSup_le ⟨0, zero_mem_deFinettiLowerSet A p B⟩ ?_
    rintro r ⟨c₀, c, rfl, hc⟩
    have h0 := hc 0
    have h2 := hc 2
    simp only [Fin.sum_univ_one, hA0, hA2, hB0, hB2, mul_one, mul_zero, add_zero] at h0 h2
    simp only [Fin.sum_univ_one, p]
    linarith
  have hup : deFinettiUpperBound A p B = 2 / 3 := by
    apply le_antisymm
    · rw [deFinettiUpperBound_def]
      refine csInf_le (bddBelow_deFinettiUpperSet hcoh B) ?_
      refine ⟨1, fun _ ↦ -1, ?_, fun ω ↦ ?_⟩
      · simp only [Fin.sum_univ_one, p]
        norm_num
      · rcases hfin3 ω with rfl | rfl | rfl
        · simp only [Fin.sum_univ_one, hA0, hB0]; norm_num
        · simp only [Fin.sum_univ_one, hA1, hB1]; norm_num
        · simp only [Fin.sum_univ_one, hA2, hB2]; norm_num
    · rw [deFinettiUpperBound_def]
      refine le_csInf ⟨1, one_mem_deFinettiUpperSet A p B⟩ ?_
      rintro r ⟨c₀, c, rfl, hc⟩
      have h0 := hc 0
      have h1 := hc 1
      simp only [Fin.sum_univ_one, hA0, hA1, hB0, hB1, mul_one, mul_zero, add_zero] at h0 h1
      simp only [Fin.sum_univ_one, p]
      linarith
  have hlt : deFinettiLowerBound A p B < deFinettiUpperBound A p B := by
    rw [hlow, hup]
    norm_num
  have hstrict : StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
      (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) B :=
    deFinetti_strictConstricts (by rw [hlow, hup]; exact ⟨by norm_num, by norm_num⟩)
  have hsnoc : IsDeFinettiCoherent (@Fin.snoc 1 (fun _ ↦ Set (Fin 3)) A B)
      (@Fin.snoc 1 (fun _ ↦ ℝ) p (1 / 3)) :=
    (deFinetti_coherent_extension_iff_mem_Icc hcoh B (1 / 3)).mpr
      (by rw [hlow, hup]; exact ⟨by norm_num, by norm_num⟩)
  have hweak0 : WeakConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
      (fun _ ↦ 0) (fun _ ↦ 0) B :=
    deFinetti_weakConstricts hlt (by rw [hlow]; exact Set.mem_insert _ _)
  have hnstrict0 : ¬ StrictConstricts (deFinettiLowerBound A p) (deFinettiUpperBound A p)
      (fun _ ↦ 0) (fun _ ↦ 0) B := by
    rw [strictConstricts_iff, hlow]
    intro h
    exact lt_irrefl (0 : ℝ) h.1
  have haff : ∀ ω : Fin 3, Set.indicator B' (1 : Fin 3 → ℝ) ω =
      1 + ∑ i : Fin 1, (-1 : ℝ) * Set.indicator (A i) (1 : Fin 3 → ℝ) ω := by
    intro ω
    rcases hfin3 ω with rfl | rfl | rfl
    · simp only [Fin.sum_univ_one, hB'0, hA0]; norm_num
    · simp only [Fin.sum_univ_one, hB'1, hA1]; norm_num
    · simp only [Fin.sum_univ_one, hB'2, hA2]; norm_num
  have hdet := deFinetti_determined_of_affine hcoh 1 (fun _ ↦ -1) haff
  have hdet_val : (1 : ℝ) + ∑ i : Fin 1, (-1 : ℝ) * p i = 2 / 3 := by
    simp only [Fin.sum_univ_one, p]
    norm_num
  rw [hdet_val] at hdet
  exact ⟨A, p, B, B', hcoh, hlow, hup, hlt, hstrict, hsnoc, hweak0, hnstrict0, haff,
    hdet.1, hdet.2⟩

end DeFinettiConstriction

end Papers.arxiv_2301_05655
