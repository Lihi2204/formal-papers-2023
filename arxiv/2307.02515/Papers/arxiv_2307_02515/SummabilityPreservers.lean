module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Order.Ideal
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity

/-!
# Linear Summability Methods and Inequality Preservers

This module formalizes linear summability methods `R : D_R ⊂ X^ℕ → X` on real normed spaces,
shift-invariance, regularity, and the norm and order inequality-preservation properties used to
establish general Korovkin-type approximation theorems, together with instantiations for ordinary
norm convergence (including on `C(K, ℝ)` for compact `K`) and ideal convergence on `ℕ`.

## Main declarations

* `Papers.arxiv_2307_02515.SummabilityMethod`: linear summability method represented via its
  convergence relation `ConvergesTo : (ℕ → X) → X → Prop`, domain `domain`, and limit operator
  `lim`.
* `Papers.arxiv_2307_02515.SummabilityMethod.IsShiftInvariant`,
  `Papers.arxiv_2307_02515.SummabilityMethod.IsRegular`: shift-invariance and regularity of a
  summability method.
* `Papers.arxiv_2307_02515.SummabilityMethod.PreservesInequalities`,
  `Papers.arxiv_2307_02515.SummabilityMethod.PreservesRelaxedInequalities`,
  `Papers.arxiv_2307_02515.SummabilityMethod.PreservesOrderInequalities`,
  `Papers.arxiv_2307_02515.SummabilityMethod.PreservesRelaxedOrderInequalities`: strict and
  `ε`-relaxed norm and order squeeze-preservation properties, and their implications.
* `Papers.arxiv_2307_02515.normSummabilityMethod`: ordinary norm convergence as a regular,
  shift-invariant summability method preserving relaxed norm and order inequalities (in particular
  on `C(K, ℝ)` for compact `K`).
* `Papers.arxiv_2307_02515.idealSummabilityMethod`,
  `Papers.arxiv_2307_02515.statisticalSummabilityMethod`,
  `Papers.arxiv_2307_02515.modulusIdealSummabilityMethod`: `I`-convergence for any proper ideal
  `I : Order.Ideal (Set ℕ)` as a summability method preserving relaxed norm and order
  inequalities, regular whenever `Order.Ideal.fin ℕ ≤ I`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`, Sections 1–3):
* Section 1 & Section 2 setup (lines 120–159): `SummabilityMethod`, `SummabilityMethod.domain`,
  `SummabilityMethod.lim`, `SummabilityMethod.IsShiftInvariant`, `SummabilityMethod.IsRegular`.
* Definition 2.1 (`\label{des}`, lines 162–171): `SummabilityMethod.PreservesInequalities` and its
  `ε`-relaxed form `SummabilityMethod.PreservesRelaxedInequalities`.
* Definition 2.2 (`\label{desi}`, lines 173–182): `SummabilityMethod.PreservesOrderInequalities`
  and its `ε`-relaxed form `SummabilityMethod.PreservesRelaxedOrderInequalities`.
* Section 3, Theorem 3.1 (`\label{ideal}`, lines 358–404): `idealSummabilityMethod`,
  `idealSummabilityMethod_isRegular`, `idealSummabilityMethod_preservesInequalities`,
  `statisticalSummabilityMethod`, `modulusIdealSummabilityMethod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_02515

open Filter Set PaperLib
open scoped Topology

/-! ### Linear Summability Methods -/

section SummabilityMethod

/-- A linear summability method `R : D_R ⊂ X^ℕ → X` on a real normed space `X`, encoded via its
convergence graph `ConvergesTo x L` (`x_n →^R L`). -/
@[ext]
structure SummabilityMethod (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The `R`-convergence relation `ConvergesTo x L` meaning `R(x) = L`. -/
  ConvergesTo : (ℕ → X) → X → Prop
  /-- Uniqueness of `R`-limits. -/
  unique_limit : ∀ {x L₁ L₂}, ConvergesTo x L₁ → ConvergesTo x L₂ → L₁ = L₂
  /-- The zero sequence `R`-converges to `0`. -/
  convergesTo_zero : ConvergesTo 0 0
  /-- Additivity of `R`-convergence. -/
  convergesTo_add :
    ∀ {x y L₁ L₂}, ConvergesTo x L₁ → ConvergesTo y L₂ → ConvergesTo (x + y) (L₁ + L₂)
  /-- Real homogeneity of `R`-convergence. -/
  convergesTo_smul : ∀ (c : ℝ) {x L}, ConvergesTo x L → ConvergesTo (c • x) (c • L)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The domain `D_R ⊆ X^ℕ` of `R`-summable sequences. -/
def SummabilityMethod.domain (R : SummabilityMethod X) : Set (ℕ → X) :=
  {x | ∃ L, R.ConvergesTo x L}

/-- Definitional unfolding of `SummabilityMethod.domain`. -/
lemma SummabilityMethod.domain_def (R : SummabilityMethod X) :
    R.domain = {x | ∃ L, R.ConvergesTo x L} := rfl

/-- Membership characterization for `SummabilityMethod.domain`. -/
@[simp, grind =]
lemma SummabilityMethod.mem_domain_iff {R : SummabilityMethod X} {x : ℕ → X} :
    x ∈ R.domain ↔ ∃ L, R.ConvergesTo x L := Iff.rfl

/-- Any `R`-convergent sequence belongs to `R.domain`. -/
theorem SummabilityMethod.ConvergesTo.mem_domain {R : SummabilityMethod X} {x : ℕ → X} {L : X}
    (h : R.ConvergesTo x L) : x ∈ R.domain := ⟨L, h⟩

/-- The zero sequence belongs to `R.domain`. -/
theorem SummabilityMethod.zero_mem_domain (R : SummabilityMethod X) : (0 : ℕ → X) ∈ R.domain :=
  R.convergesTo_zero.mem_domain

/-- `R.domain` is closed under addition. -/
theorem SummabilityMethod.add_mem_domain {R : SummabilityMethod X} {x y : ℕ → X}
    (hx : x ∈ R.domain) (hy : y ∈ R.domain) : x + y ∈ R.domain := by
  obtain ⟨L₁, hL₁⟩ := hx
  obtain ⟨L₂, hL₂⟩ := hy
  exact (R.convergesTo_add hL₁ hL₂).mem_domain

/-- `R.domain` is closed under real scalar multiplication. -/
theorem SummabilityMethod.smul_mem_domain {R : SummabilityMethod X} (c : ℝ) {x : ℕ → X}
    (hx : x ∈ R.domain) : c • x ∈ R.domain := by
  obtain ⟨L, hL⟩ := hx
  exact (R.convergesTo_smul c hL).mem_domain

/-- The limit functional `R : X^ℕ → X`, returning the unique `R`-limit on `R.domain` and `0`
outside `R.domain`. -/
noncomputable def SummabilityMethod.lim (R : SummabilityMethod X) (x : ℕ → X) : X := by
  classical
  exact if hx : x ∈ R.domain then hx.choose else 0

/-- Definitional unfolding of `SummabilityMethod.lim`. -/
lemma SummabilityMethod.lim_def (R : SummabilityMethod X) (x : ℕ → X) :
    R.lim x = by classical exact if hx : x ∈ R.domain then hx.choose else 0 := rfl

/-- If `x` `R`-converges to `L`, then `R.lim x = L`. -/
theorem SummabilityMethod.lim_eq_of_convergesTo {R : SummabilityMethod X} {x : ℕ → X} {L : X}
    (h : R.ConvergesTo x L) : R.lim x = L := by
  have hx : x ∈ R.domain := ⟨L, h⟩
  rw [SummabilityMethod.lim_def, dite_eq_left hx]
  exact R.unique_limit hx.choose_spec h

/-- Outside `R.domain`, `R.lim` defaults to `0`. -/
theorem SummabilityMethod.lim_of_notMem_domain {R : SummabilityMethod X} {x : ℕ → X}
    (hx : x ∉ R.domain) : R.lim x = 0 := by
  rw [SummabilityMethod.lim_def, dite_eq_right hx]

/-- Every sequence in `R.domain` `R`-converges to `R.lim x`. -/
theorem SummabilityMethod.convergesTo_lim_of_mem_domain {R : SummabilityMethod X} {x : ℕ → X}
    (hx : x ∈ R.domain) : R.ConvergesTo x (R.lim x) := by
  obtain ⟨L, hL⟩ := hx
  rwa [R.lim_eq_of_convergesTo hL]

/-- Characterization of `R.ConvergesTo x L` in terms of `R.domain` and `R.lim`. -/
theorem SummabilityMethod.convergesTo_iff_mem_domain_and_lim_eq
    {R : SummabilityMethod X} {x : ℕ → X} {L : X} :
    R.ConvergesTo x L ↔ x ∈ R.domain ∧ R.lim x = L :=
  ⟨fun h ↦ ⟨h.mem_domain, R.lim_eq_of_convergesTo h⟩,
    fun ⟨hx, hlim⟩ ↦ hlim ▸ R.convergesTo_lim_of_mem_domain hx⟩

/-- Negation of an `R`-convergent sequence `R`-converges to the negated limit. -/
theorem SummabilityMethod.convergesTo_neg {R : SummabilityMethod X} {x : ℕ → X} {L : X}
    (h : R.ConvergesTo x L) : R.ConvergesTo (-x) (-L) := by
  simpa using R.convergesTo_smul (-1 : ℝ) h

/-- Difference of two `R`-convergent sequences `R`-converges to the difference of their limits. -/
theorem SummabilityMethod.convergesTo_sub {R : SummabilityMethod X} {x y : ℕ → X} {L₁ L₂ : X}
    (hx : R.ConvergesTo x L₁) (hy : R.ConvergesTo y L₂) : R.ConvergesTo (x - y) (L₁ - L₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact R.convergesTo_add hx (R.convergesTo_neg hy)

/-- If `R` preserves a constant vector `v`, it preserves every real scalar multiple `c • v`. -/
theorem SummabilityMethod.convergesTo_const_smul_of_const {R : SummabilityMethod X} {v : X}
    (hv : R.ConvergesTo (fun _ ↦ v) v) (c : ℝ) :
    R.ConvergesTo (fun _ ↦ c • v) (c • v) :=
  R.convergesTo_smul c hv

/-- On `ℝ`, if `R` sends the constant `1` sequence to `1`, it sends every constant sequence `c`
to `c`. -/
theorem SummabilityMethod.convergesTo_const_of_one {R : SummabilityMethod ℝ}
    (h1 : R.ConvergesTo (fun _ ↦ (1 : ℝ)) 1) (c : ℝ) :
    R.ConvergesTo (fun _ ↦ c) c := by
  simpa [Pi.smul_def] using R.convergesTo_smul c h1

/-! ### Shift-Invariance, Regularity, and Inequality Preservers -/

/-- A summability method `R` is *shift-invariant* if dropping any finite prefix `n₀` preserves
`R`-convergence and its limit. -/
def SummabilityMethod.IsShiftInvariant (R : SummabilityMethod X) : Prop :=
  ∀ {x L}, R.ConvergesTo x L → ∀ n₀ : ℕ, R.ConvergesTo (fun n ↦ x (n + n₀)) L

/-- Definitional unfolding of `SummabilityMethod.IsShiftInvariant`. -/
lemma SummabilityMethod.isShiftInvariant_def (R : SummabilityMethod X) :
    R.IsShiftInvariant =
      (∀ {x L}, R.ConvergesTo x L → ∀ n₀ : ℕ, R.ConvergesTo (fun n ↦ x (n + n₀)) L) := rfl

/-- Characterization of `SummabilityMethod.IsShiftInvariant`. -/
lemma SummabilityMethod.isShiftInvariant_iff {R : SummabilityMethod X} :
    R.IsShiftInvariant ↔
      ∀ {x L}, R.ConvergesTo x L → ∀ n₀ : ℕ, R.ConvergesTo (fun n ↦ x (n + n₀)) L := Iff.rfl

/-- A summability method `R` is *regular* if every norm-convergent sequence `R`-converges to its
norm limit. -/
def SummabilityMethod.IsRegular (R : SummabilityMethod X) : Prop :=
  ∀ {x L}, Filter.Tendsto x Filter.atTop (nhds L) → R.ConvergesTo x L

/-- Definitional unfolding of `SummabilityMethod.IsRegular`. -/
lemma SummabilityMethod.isRegular_def (R : SummabilityMethod X) :
    R.IsRegular = (∀ {x L}, Filter.Tendsto x Filter.atTop (nhds L) → R.ConvergesTo x L) := rfl

/-- Characterization of `SummabilityMethod.IsRegular`. -/
lemma SummabilityMethod.isRegular_iff {R : SummabilityMethod X} :
    R.IsRegular ↔ ∀ {x L}, Filter.Tendsto x Filter.atTop (nhds L) → R.ConvergesTo x L := Iff.rfl

/-- Every regular summability method sends constant sequences to their constant value. -/
theorem SummabilityMethod.IsRegular.convergesTo_const {R : SummabilityMethod X}
    (hR : R.IsRegular) (c : X) : R.ConvergesTo (fun _ ↦ c) c :=
  hR tendsto_const_nhds

/-- A summability method `R` *preserves inequalities* if whenever
`‖w_n - w‖ ≤ C (‖x_n - x‖ + ‖y_n - y‖ + ‖z_n - z‖)` for some `C > 0` and `x_n →^R x`,
`y_n →^R y`, `z_n →^R z`, we have `w_n →^R w`. -/
def SummabilityMethod.PreservesInequalities (R : SummabilityMethod X) : Prop :=
  ∀ {w_seq x_seq y_seq z_seq : ℕ → X} {w x y z : X} {C : ℝ},
    0 < C →
    (∀ n, ‖w_seq n - w‖ ≤ C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖)) →
    R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
    R.ConvergesTo w_seq w

/-- Definitional unfolding of `SummabilityMethod.PreservesInequalities`. -/
lemma SummabilityMethod.preservesInequalities_def (R : SummabilityMethod X) :
    R.PreservesInequalities =
      (∀ {w_seq x_seq y_seq z_seq : ℕ → X} {w x y z : X} {C : ℝ},
        0 < C →
        (∀ n, ‖w_seq n - w‖ ≤ C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖)) →
        R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
        R.ConvergesTo w_seq w) := rfl

/-- `ε`-relaxed inequality preservation: if for every `ε > 0` there is `C > 0` with
`‖w_n - w‖ ≤ ε + C (‖x_n - x‖ + ‖y_n - y‖ + ‖z_n - z‖)` for all `n`, and `x_n →^R x`,
`y_n →^R y`, `z_n →^R z`, then `w_n →^R w`. -/
def SummabilityMethod.PreservesRelaxedInequalities (R : SummabilityMethod X) : Prop :=
  ∀ {w_seq x_seq y_seq z_seq : ℕ → X} {w x y z : X},
    (∀ ε > 0, ∃ C > 0, ∀ n,
      ‖w_seq n - w‖ ≤ ε + C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖)) →
    R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
    R.ConvergesTo w_seq w

/-- Definitional unfolding of `SummabilityMethod.PreservesRelaxedInequalities`. -/
lemma SummabilityMethod.preservesRelaxedInequalities_def (R : SummabilityMethod X) :
    R.PreservesRelaxedInequalities =
      (∀ {w_seq x_seq y_seq z_seq : ℕ → X} {w x y z : X},
        (∀ ε > 0, ∃ C > 0, ∀ n,
          ‖w_seq n - w‖ ≤ ε + C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖)) →
        R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
        R.ConvergesTo w_seq w) := rfl

/-- Preserving relaxed inequalities implies preserving strict inequalities. -/
theorem SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    {R : SummabilityMethod X} (h : R.PreservesRelaxedInequalities) :
    R.PreservesInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z C hC hbound hx hy hz
  refine h (fun ε hε ↦ ⟨C, hC, fun n ↦ ?_⟩) hx hy hz
  linarith [hbound n]

end SummabilityMethod

section OrderPreservers

/-- A summability method `R` on an ordered real normed space `E` *preserves order-inequalities*
if whenever `-C • ((x_n - x) + (y_n - y) + (z_n - z)) ≤ w_n - w ≤ C • ((x_n - x) + (y_n - y) +
(z_n - z))` for some `C > 0` and `x_n →^R x`, `y_n →^R y`, `z_n →^R z`, we have `w_n →^R w`. -/
def SummabilityMethod.PreservesOrderInequalities {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PartialOrder E] (R : SummabilityMethod E) : Prop :=
  ∀ {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E} {C : ℝ},
    0 < C →
    (∀ n,
      -C • ((x_seq n - x) + (y_seq n - y) + (z_seq n - z)) ≤ w_seq n - w ∧
        w_seq n - w ≤ C • ((x_seq n - x) + (y_seq n - y) + (z_seq n - z))) →
    R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
    R.ConvergesTo w_seq w

/-- `ε`-relaxed order-inequality preservation on a normed lattice `E`. -/
def SummabilityMethod.PreservesRelaxedOrderInequalities {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] (R : SummabilityMethod E) : Prop :=
  ∀ {w_seq x_seq y_seq z_seq : ℕ → E} {w x y z : E},
    (∀ ε > 0, ∃ (u : E) (C : ℝ), ‖u‖ ≤ ε ∧ 0 < C ∧ ∀ n,
      -(u + C • (|x_seq n - x| + |y_seq n - y| + |z_seq n - z|)) ≤ w_seq n - w ∧
        w_seq n - w ≤ u + C • (|x_seq n - x| + |y_seq n - y| + |z_seq n - z|)) →
    R.ConvergesTo x_seq x → R.ConvergesTo y_seq y → R.ConvergesTo z_seq z →
    R.ConvergesTo w_seq w

/-- On an ordered real vector lattice, preserving relaxed order-inequalities implies preserving
order-inequalities. -/
theorem SummabilityMethod.PreservesRelaxedOrderInequalities.preservesOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] {R : SummabilityMethod E}
    (h : R.PreservesRelaxedOrderInequalities) : R.PreservesOrderInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z C hC hbound hx hy hz
  refine h (fun ε hε ↦ ⟨0, C, by simp [hε.le], hC, fun n ↦ ?_⟩) hx hy hz
  have hsum :
      (x_seq n - x) + (y_seq n - y) + (z_seq n - z) ≤
        |x_seq n - x| + |y_seq n - y| + |z_seq n - z| :=
    add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
  have hsmul :
      C • ((x_seq n - x) + (y_seq n - y) + (z_seq n - z)) ≤
        C • (|x_seq n - x| + |y_seq n - y| + |z_seq n - z|) :=
    smul_le_smul_of_nonneg_left hsum hC.le
  obtain ⟨hlo, hhi⟩ := hbound n
  rw [neg_smul] at hlo
  rw [zero_add]
  exact ⟨(neg_le_neg hsmul).trans hlo, hhi.trans hsmul⟩

/-- On any solid normed vector lattice, preserving relaxed norm inequalities implies preserving
relaxed order-inequalities. -/
theorem SummabilityMethod.PreservesRelaxedInequalities.preservesRelaxedOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] {R : SummabilityMethod E}
    (h : R.PreservesRelaxedInequalities) : R.PreservesRelaxedOrderInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hord hx hy hz
  refine h (fun ε hε ↦ ?_) hx hy hz
  obtain ⟨u, C, hu, hC, hbound⟩ := hord ε hε
  refine ⟨C, hC, fun n ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound n
  set M : E := u + C • (|x_seq n - x| + |y_seq n - y| + |z_seq n - z|)
  have habs : |w_seq n - w| ≤ |M| :=
    sup_le (hhi.trans (le_abs_self M)) ((neg_le.mp hlo).trans (le_abs_self M))
  calc
    ‖w_seq n - w‖ ≤ ‖M‖ := HasSolidNorm.solid habs
    _ ≤ ‖u‖ + ‖C • (|x_seq n - x| + |y_seq n - y| + |z_seq n - z|)‖ := norm_add_le _ _
    _ = ‖u‖ + C * ‖|x_seq n - x| + |y_seq n - y| + |z_seq n - z|‖ := by
      rw [norm_smul, Real.norm_of_nonneg hC.le]
    _ ≤ ε + C * (‖|x_seq n - x|‖ + ‖|y_seq n - y|‖ + ‖|z_seq n - z|‖) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ε + C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖) := by
      simp only [norm_abs_eq_norm]

/-- On any solid normed vector lattice, preserving relaxed norm inequalities implies preserving
order-inequalities. -/
theorem SummabilityMethod.PreservesRelaxedInequalities.preservesOrderInequalities_of_solid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] {R : SummabilityMethod E}
    (h : R.PreservesRelaxedInequalities) : R.PreservesOrderInequalities :=
  SummabilityMethod.PreservesRelaxedOrderInequalities.preservesOrderInequalities
    (SummabilityMethod.PreservesRelaxedInequalities.preservesRelaxedOrderInequalities h)

end OrderPreservers

/-! ### Ordinary Norm Convergence -/

section NormConvergence

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Ordinary norm convergence on a real normed space `X` as a linear summability method. -/
def normSummabilityMethod : SummabilityMethod X where
  ConvergesTo x L := Filter.Tendsto x Filter.atTop (nhds L)
  unique_limit h₁ h₂ := tendsto_nhds_unique h₁ h₂
  convergesTo_zero := tendsto_const_nhds
  convergesTo_add h₁ h₂ := h₁.add h₂
  convergesTo_smul c {_ _} h := Filter.Tendsto.const_smul h c

/-- Convergence characterization for `normSummabilityMethod`. -/
@[simp, grind =]
lemma normSummabilityMethod_convergesTo_iff {x : ℕ → X} {L : X} :
    (normSummabilityMethod X).ConvergesTo x L ↔ Filter.Tendsto x Filter.atTop (nhds L) := Iff.rfl

/-- Ordinary norm convergence is regular. -/
theorem normSummabilityMethod_isRegular : (normSummabilityMethod X).IsRegular :=
  fun h ↦ h

/-- Ordinary norm convergence is shift-invariant. -/
theorem normSummabilityMethod_isShiftInvariant : (normSummabilityMethod X).IsShiftInvariant :=
  fun hx n₀ ↦ Filter.Tendsto.comp hx (Filter.tendsto_add_atTop_nat n₀)

/-- Ordinary norm convergence preserves relaxed inequalities. -/
theorem normSummabilityMethod_preservesRelaxedInequalities :
    (normSummabilityMethod X).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz
  rw [normSummabilityMethod_convergesTo_iff, Metric.tendsto_atTop] at hx hy hz ⊢
  intro δ hδ
  obtain ⟨C, hC, hbound⟩ := hrel (δ / 3) (by positivity)
  have hη : 0 < δ / (6 * C) := by positivity
  obtain ⟨Nx, hNx⟩ := hx (δ / (6 * C)) hη
  obtain ⟨Ny, hNy⟩ := hy (δ / (6 * C)) hη
  obtain ⟨Nz, hNz⟩ := hz (δ / (6 * C)) hη
  refine ⟨max Nx (max Ny Nz), fun n hn ↦ ?_⟩
  have hxn : ‖x_seq n - x‖ < δ / (6 * C) := by
    simpa [dist_eq_norm] using hNx n (le_of_max_le_left hn)
  have hyn : ‖y_seq n - y‖ < δ / (6 * C) := by
    simpa [dist_eq_norm] using hNy n (le_of_max_le_left (le_of_max_le_right hn))
  have hzn : ‖z_seq n - z‖ < δ / (6 * C) := by
    simpa [dist_eq_norm] using hNz n (le_of_max_le_right (le_of_max_le_right hn))
  rw [dist_eq_norm]
  calc
    ‖w_seq n - w‖ ≤ δ / 3 + C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖) := hbound n
    _ < δ / 3 + C * (δ / (6 * C) + δ / (6 * C) + δ / (6 * C)) := by gcongr
    _ = 5 * δ / 6 := by field_simp; ring
    _ < δ := by linarith

/-- Ordinary norm convergence preserves inequalities. -/
theorem normSummabilityMethod_preservesInequalities :
    (normSummabilityMethod X).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (normSummabilityMethod_preservesRelaxedInequalities X)

/-- On any solid normed vector lattice `E`, ordinary norm convergence preserves relaxed
order-inequalities. -/
theorem normSummabilityMethod_preservesRelaxedOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] :
    (normSummabilityMethod E).PreservesRelaxedOrderInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesRelaxedOrderInequalities
    (normSummabilityMethod_preservesRelaxedInequalities E)

/-- On any solid normed vector lattice `E`, ordinary norm convergence preserves
order-inequalities. -/
theorem normSummabilityMethod_preservesOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] :
    (normSummabilityMethod E).PreservesOrderInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesOrderInequalities_of_solid
    (normSummabilityMethod_preservesRelaxedInequalities E)

private lemma hasSolidNorm_continuousMap_real {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    HasSolidNorm C(K, ℝ) where
  solid {f g} h := by
    rw [ContinuousMap.norm_le f (norm_nonneg g)]
    intro x
    have hx : |f x| ≤ |g x| := h x
    exact hx.trans (g.norm_coe_le_norm x)

private lemma isOrderedAddMonoid_continuousMap_real {K : Type*} [TopologicalSpace K] :
    IsOrderedAddMonoid C(K, ℝ) where
  add_le_add_left _ _ hfg h x := add_le_add_left (hfg x) (h x)

private lemma isOrderedModule_continuousMap_real {K : Type*} [TopologicalSpace K] :
    IsOrderedModule ℝ C(K, ℝ) where
  smul_le_smul_of_nonneg_left := by
    intro c hc a b hab x
    exact mul_le_mul_of_nonneg_left (hab x) hc
  smul_le_smul_of_nonneg_right := by
    intro c hc a b hab x
    exact mul_le_mul_of_nonneg_right hab (hc x)

/-- On `C(K, ℝ)` for a compact topological space `K`, ordinary norm convergence preserves
relaxed order-inequalities. -/
theorem normSummabilityMethod_preservesRelaxedOrderInequalities_continuousMap {K : Type*}
    [TopologicalSpace K] [CompactSpace K] :
    (normSummabilityMethod C(K, ℝ)).PreservesRelaxedOrderInequalities :=
  let _ : HasSolidNorm C(K, ℝ) := hasSolidNorm_continuousMap_real
  let _ : IsOrderedAddMonoid C(K, ℝ) := isOrderedAddMonoid_continuousMap_real
  let _ : IsOrderedModule ℝ C(K, ℝ) := isOrderedModule_continuousMap_real
  normSummabilityMethod_preservesRelaxedOrderInequalities

/-- On `C(K, ℝ)` for a compact topological space `K`, ordinary norm convergence preserves
order-inequalities. -/
theorem normSummabilityMethod_preservesOrderInequalities_continuousMap {K : Type*}
    [TopologicalSpace K] [CompactSpace K] :
    (normSummabilityMethod C(K, ℝ)).PreservesOrderInequalities :=
  let _ : HasSolidNorm C(K, ℝ) := hasSolidNorm_continuousMap_real
  let _ : IsOrderedAddMonoid C(K, ℝ) := isOrderedAddMonoid_continuousMap_real
  let _ : IsOrderedModule ℝ C(K, ℝ) := isOrderedModule_continuousMap_real
  normSummabilityMethod_preservesOrderInequalities

end NormConvergence

/-! ### Ideal Summability Methods -/

section IdealConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `I`-convergence induced by a proper ideal `I : Order.Ideal (Set ℕ)` as a linear summability
method: `x_n →^I L` iff `{n : ℕ | ε < ‖x n - L‖} ∈ I` for every `ε > 0`. -/
def idealSummabilityMethod (I : Order.Ideal (Set ℕ)) [I.IsProper] : SummabilityMethod X where
  ConvergesTo x L := ∀ ε > 0, {n : ℕ | ε < ‖x n - L‖} ∈ I
  unique_limit {x L₁ L₂} h₁ h₂ := by
    by_contra hne
    have hpos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hmem : {n : ℕ | ‖L₁ - L₂‖ / 3 < ‖x n - L₁‖} ∪ {n : ℕ | ‖L₁ - L₂‖ / 3 < ‖x n - L₂‖} ∈ I :=
      I.sup_mem (h₁ _ (by positivity)) (h₂ _ (by positivity))
    have huniv :
        (⊤ : Set ℕ) ⊆
          {n : ℕ | ‖L₁ - L₂‖ / 3 < ‖x n - L₁‖} ∪ {n : ℕ | ‖L₁ - L₂‖ / 3 < ‖x n - L₂‖} := by
      intro n _
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have htri : ‖L₁ - L₂‖ ≤ ‖x n - L₁‖ + ‖x n - L₂‖ := by
        calc
          ‖L₁ - L₂‖ = ‖(L₁ - x n) + (x n - L₂)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖L₁ - x n‖ + ‖x n - L₂‖ := norm_add_le _ _
          _ = ‖x n - L₁‖ + ‖x n - L₂‖ := by rw [norm_sub_rev]
      have hle : ‖L₁ - L₂‖ ≤ 2 * ‖L₁ - L₂‖ / 3 := by
        calc
          ‖L₁ - L₂‖ ≤ ‖x n - L₁‖ + ‖x n - L₂‖ := htri
          _ ≤ ‖L₁ - L₂‖ / 3 + ‖L₁ - L₂‖ / 3 := add_le_add hnot.1 hnot.2
          _ = 2 * ‖L₁ - L₂‖ / 3 := by ring
      linarith [hpos, hle]
    exact Order.Ideal.isProper_iff_top_notMem.mp inferInstance (I.lower huniv hmem)
  convergesTo_zero ε hε := by
    have hempty : {n : ℕ | ε < ‖(0 : ℕ → X) n - 0‖} = ⊥ := by
      ext n
      simp [not_lt_of_gt hε]
    rw [hempty]
    exact I.bot_mem
  convergesTo_add {x y L₁ L₂} hx hy ε hε := by
    have hmem := I.sup_mem (hx (ε / 2) (half_pos hε)) (hy (ε / 2) (half_pos hε))
    refine I.lower (fun n hn ↦ ?_) hmem
    simp only [Pi.add_apply, mem_ofPred_eq, mem_union] at hn ⊢
    by_contra hnot
    simp only [not_or, not_lt] at hnot
    have htri : ‖x n + y n - (L₁ + L₂)‖ ≤ ‖x n - L₁‖ + ‖y n - L₂‖ := by
      calc
        ‖x n + y n - (L₁ + L₂)‖ = ‖(x n - L₁) + (y n - L₂)‖ := by abel_nf
        _ ≤ ‖x n - L₁‖ + ‖y n - L₂‖ := norm_add_le _ _
    linarith [hnot.1, hnot.2]
  convergesTo_smul c {x L} hx ε hε := by
    by_cases hc : c = 0
    · subst hc
      have hempty : {n : ℕ | ε < ‖((0 : ℝ) • x) n - (0 : ℝ) • L‖} = ⊥ := by
        ext n
        simp [not_lt_of_gt hε]
      rw [hempty]
      exact I.bot_mem
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have heq : {n : ℕ | ε < ‖(c • x) n - c • L‖} = {n : ℕ | ε / ‖c‖ < ‖x n - L‖} := by
        ext n
        simp only [Pi.smul_apply, mem_ofPred_eq, ← smul_sub, norm_smul, div_lt_iff₀ hcpos]
        ring_nf
      rw [heq]
      exact hx (ε / ‖c‖) (div_pos hε hcpos)

/-- Convergence characterization for `idealSummabilityMethod`. -/
@[simp, grind =]
lemma idealSummabilityMethod_convergesTo_iff {I : Order.Ideal (Set ℕ)} [I.IsProper] {x : ℕ → X}
    {L : X} :
    (idealSummabilityMethod I).ConvergesTo x L ↔ ∀ ε > 0, {n : ℕ | ε < ‖x n - L‖} ∈ I := Iff.rfl

/-- `idealSummabilityMethod I` is regular whenever `I` is an admissible (regular) ideal containing
all finite subsets of `ℕ`. -/
theorem idealSummabilityMethod_isRegular {I : Order.Ideal (Set ℕ)} [I.IsProper]
    (hfin : Order.Ideal.fin ℕ ≤ I) : (idealSummabilityMethod (X := X) I).IsRegular := by
  intro x L hx ε hε
  rw [Metric.tendsto_atTop] at hx
  obtain ⟨N, hN⟩ := hx ε hε
  refine hfin (Order.Ideal.mem_fin_iff.mpr ((Set.finite_lt_nat N).subset fun n hn ↦ ?_))
  simp only [mem_ofPred_eq] at hn ⊢
  by_contra hle
  have hlt : ‖x n - L‖ < ε := by simpa [dist_eq_norm] using hN n (Nat.not_lt.mp hle)
  linarith

/-- For every proper ideal `I : Order.Ideal (Set ℕ)`, `idealSummabilityMethod I` preserves
relaxed norm inequalities. -/
theorem idealSummabilityMethod_preservesRelaxedInequalities (I : Order.Ideal (Set ℕ))
    [I.IsProper] : (idealSummabilityMethod (X := X) I).PreservesRelaxedInequalities := by
  intro w_seq x_seq y_seq z_seq w x y z hrel hx hy hz ε hε
  obtain ⟨C, hC, hbound⟩ := hrel (ε / 2) (half_pos hε)
  have hδ : 0 < ε / (6 * C) := by positivity
  have hmem :
      ({n : ℕ | ε / (6 * C) < ‖x_seq n - x‖} ∪ {n : ℕ | ε / (6 * C) < ‖y_seq n - y‖}) ∪
        {n : ℕ | ε / (6 * C) < ‖z_seq n - z‖} ∈ I :=
    I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ)
  refine I.lower (fun n hn ↦ ?_) hmem
  simp only [mem_ofPred_eq, mem_union] at hn ⊢
  by_contra hnot
  simp only [not_or, not_lt] at hnot
  obtain ⟨⟨hxn, hyn⟩, hzn⟩ := hnot
  have hle : ‖w_seq n - w‖ ≤ ε := by
    calc
      ‖w_seq n - w‖ ≤ ε / 2 + C * (‖x_seq n - x‖ + ‖y_seq n - y‖ + ‖z_seq n - z‖) := hbound n
      _ ≤ ε / 2 + C * (ε / (6 * C) + ε / (6 * C) + ε / (6 * C)) := by gcongr
      _ = ε := by field_simp; ring
  linarith

/-- For every proper ideal `I : Order.Ideal (Set ℕ)`, `idealSummabilityMethod I` preserves
inequalities. -/
theorem idealSummabilityMethod_preservesInequalities (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    (idealSummabilityMethod (X := X) I).PreservesInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesInequalities
    (idealSummabilityMethod_preservesRelaxedInequalities I)

/-- On any solid normed vector lattice `E`, `idealSummabilityMethod I` preserves relaxed
order-inequalities for every proper ideal `I`. -/
theorem idealSummabilityMethod_preservesRelaxedOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    (idealSummabilityMethod (X := E) I).PreservesRelaxedOrderInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesRelaxedOrderInequalities
    (idealSummabilityMethod_preservesRelaxedInequalities I)

/-- On any solid normed vector lattice `E`, `idealSummabilityMethod I` preserves
order-inequalities for every proper ideal `I`. -/
theorem idealSummabilityMethod_preservesOrderInequalities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [HasSolidNorm E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] (I : Order.Ideal (Set ℕ)) [I.IsProper] :
    (idealSummabilityMethod (X := E) I).PreservesOrderInequalities :=
  SummabilityMethod.PreservesRelaxedInequalities.preservesOrderInequalities_of_solid
    (idealSummabilityMethod_preservesRelaxedInequalities I)

/-- Statistical convergence on `X` as the summability method induced by
`Order.Ideal.statisticalIdeal`. -/
noncomputable def statisticalSummabilityMethod : SummabilityMethod X :=
  idealSummabilityMethod Order.Ideal.statisticalIdeal

/-- Statistical convergence is regular. -/
theorem statisticalSummabilityMethod_isRegular :
    (statisticalSummabilityMethod (X := X)).IsRegular :=
  idealSummabilityMethod_isRegular Order.Ideal.fin_le_statisticalIdeal

/-- Statistical convergence preserves inequalities. -/
theorem statisticalSummabilityMethod_preservesInequalities :
    (statisticalSummabilityMethod (X := X)).PreservesInequalities :=
  idealSummabilityMethod_preservesInequalities Order.Ideal.statisticalIdeal

/-- `f`-statistical convergence on `X` for an unbounded modulus function `f` as the summability
method induced by `Order.Ideal.modulusIdeal`. -/
noncomputable def modulusIdealSummabilityMethod {f : NNReal → NNReal}
    (hf : Filter.IsUnboundedModulus f) : SummabilityMethod X :=
  have : (Order.Ideal.modulusIdeal f hf).IsProper := Order.Ideal.instIsProperModulusIdeal f hf
  idealSummabilityMethod (Order.Ideal.modulusIdeal f hf)

/-- `f`-statistical convergence is regular for every unbounded modulus function `f`. -/
theorem modulusIdealSummabilityMethod_isRegular {f : NNReal → NNReal}
    (hf : Filter.IsUnboundedModulus f) :
    (modulusIdealSummabilityMethod (X := X) hf).IsRegular :=
  have : (Order.Ideal.modulusIdeal f hf).IsProper := Order.Ideal.instIsProperModulusIdeal f hf
  idealSummabilityMethod_isRegular (Order.Ideal.fin_le_modulusIdeal f hf)

/-- `f`-statistical convergence preserves inequalities for every unbounded modulus function `f`. -/
theorem modulusIdealSummabilityMethod_preservesInequalities {f : NNReal → NNReal}
    (hf : Filter.IsUnboundedModulus f) :
    (modulusIdealSummabilityMethod (X := X) hf).PreservesInequalities :=
  have : (Order.Ideal.modulusIdeal f hf).IsProper := Order.Ideal.instIsProperModulusIdeal f hf
  idealSummabilityMethod_preservesInequalities (Order.Ideal.modulusIdeal f hf)

end IdealConvergence

end Papers.arxiv_2307_02515
