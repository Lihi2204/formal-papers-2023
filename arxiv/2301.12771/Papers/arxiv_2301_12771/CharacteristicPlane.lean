module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.Hyperspace.FiniteSubset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Papers.arxiv_2301_12771.Basic
public import Papers.arxiv_2301_12771.SigmaVariety
public import TauCeti.SetTheory.Descriptive.BorelReducibility

import PaperLib.SetTheory.Descriptive.LusinNovikov
import PaperLib.Topology.Hyperspace.Polish
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Characteristic Planes, Group Action, and Borel Smoothness

Formalization of Section 2.2 (geometric description of polynomial bireducibility, action on
characteristic planes, and descriptive set-theoretic smoothness) of Riccardo Camerlo and Carla
Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 477–692).

## Main declarations

- **Characteristic planes & normalized coordinates**: `diagLine`, `charPlane`, `leftMatrix`,
  `augMatrix`, `mem_charPlane_iff_rank_augMatrix_eq_two`, `mem_charPlane_iff_forall_ge_two_eq`,
  `lambdaCoord`, `mem_charPlane_one_iff_lambdaCoord`, `existsUnique_mem_charPlane_one_zero_one`,
  `polyReducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine`,
  `iUnion_charPlane_sdiff_diagLine_eq`,
  `image_val_preimage_thetaCompMap_eq_iUnion_charPlane_sdiff_diagLine`,
  `zariskiClosure_iUnion_charPlane_sdiff_diagLine`,
  `closure_affineZariski_preimage_thetaCompMap_singleton`, `charPlane_inf_eq_diagLine_of_ne`,
  `biUnion_charPlanes_sdiff_diagLine_eq_distinctTupleSet`,
  `biUnion_charPlanes_eq_distinctTupleSet_union_diagLine`.
- **Plane family & action**: `charPlanes`, `charNumber`, `ValidPlane`, `permLinearEquiv`,
  `planeAction`, `planeAction_charPlane`, `orbit_charPlane_eq_charPlanes`,
  `erratum_action_beta_ill_defined`, `erratum_action_beta_enum_dependent`.
- **Descriptive set theory smoothness**: `FinCompactSubset`, `polyFinSetoid`,
  `polyBireducible_finCompactSubset_isSmooth`.

## Source correspondence

- `\label{eqnrank}`, Lemma (lines 514–527),
  `\label{26102022}`: `diagLine`, `charPlane`, `leftMatrix`, `augMatrix`, `rank_leftMatrix_eq_two`,
  `mem_charPlane_iff_rank_augMatrix_eq_two`, `mem_charPlane_iff_forall_ge_two_eq`,
  `polyReducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine`,
  `iUnion_charPlane_sdiff_diagLine_eq`,
  `image_val_preimage_thetaCompMap_eq_iUnion_charPlane_sdiff_diagLine`,
  `zariskiClosure_iUnion_charPlane_sdiff_diagLine`,
  `closure_affineZariski_preimage_thetaCompMap_singleton`,
  `bireducibleClass_eq_image_charPlane_sdiff_diagLine`, `charPlane_inf_eq_diagLine_of_ne`,
  `charPlane_not_le_coordEq`, `biUnion_charPlanes_sdiff_diagLine_eq_distinctTupleSet`,
  `biUnion_charPlanes_eq_distinctTupleSet_union_diagLine`.
- `\label{defexcptl}`, Lemma (lines 574–596), line 598,
  `\label{planepi}`–`\label{pointszerone}`(3): `charPlanes`, `charNumber`, `ValidPlane`,
  `planeAction`, `planeAction_charPlane`, `orbit_charPlane_eq_charPlanes`, `lambdaCoord`,
  `mem_charPlane_one_iff_lambdaCoord`, `lambdaCoord_eq_of_mem_charPlane_one`,
  `existsUnique_mem_charPlane_one_zero_one`.
- Proposition (lines 671–684): `FinCompactSubset`, `polyFinSetoid`,
  `polyBireducible_finCompactSubset_isSmooth`.

## Formalization Notes

- `main.tex` lines 570–596 (`\label{action}` and Lemma,
  `arXiv:2301.12771v1`): defining $\beta(\tau, \pi_\sigma) = \pi_{\tau \sigma}$ via left
  multiplication is neither independent of the representative $\sigma$ for a fixed enumeration
  ($B = \{0, 1, 2\}$, `erratum_action_beta_ill_defined`) nor independent of the chosen enumeration
  of $B$ ($B = \{0, 1, 3\}$, `erratum_action_beta_enum_dependent`), and line 583 writes
  $b_{\sigma\rho(j)}$ instead of $b_{\rho\sigma(j)}$. See `planeAction`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Polynomial Set
open scoped Topology

/-! ### Diagonal line, distinct tuples, and characteristic planes -/

section CharacteristicPlanes

private lemma two_le_card_fin_iff {n : ℕ} (hn : 2 ≤ n) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]

private lemma exists_perm_comp_eq {α : Type*} {n : ℕ} {a b : Fin n → α}
    (ha : Function.Injective a) (hrng : Set.range a = Set.range b) :
    ∃ σ : Equiv.Perm (Fin n), b ∘ σ = a := by
  have hmem : ∀ j : Fin n, ∃ i : Fin n, b i = a j := fun j ↦
    Set.mem_range.mp (hrng ▸ Set.mem_range_self j)
  choose σ_fun hσ using hmem
  have hinj : Function.Injective σ_fun := fun j₁ j₂ h ↦
    ha ((hσ j₁).symm.trans ((congrArg b h).trans (hσ j₂)))
  exact ⟨Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hinj), funext hσ⟩

/-- The diagonal line $r : x_1 = \dots = x_n$ in `Fin n → k`. -/
def diagLine (k : Type*) [Field k] (n : ℕ) : Submodule k (Fin n → k) :=
  Submodule.span k {fun _ ↦ 1}

lemma diagLine_def (k : Type*) [Field k] (n : ℕ) :
    diagLine k n = Submodule.span k {fun _ ↦ 1} := rfl

@[simp, grind =]
lemma mem_diagLine_iff {k : Type*} [Field k] {n : ℕ} {x : Fin n → k} :
    x ∈ diagLine k n ↔ ∃ c : k, x = fun _ ↦ c := by
  rw [diagLine_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext fun j ↦ by simpa using (congrFun hc j).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun j ↦ by simp [hc]⟩⟩

/-- Characterization of `diagLine k n` (`1 ≤ n`) by equality of all coordinates. -/
lemma mem_diagLine_iff_forall {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n) {x : Fin n → k} :
    x ∈ diagLine k n ↔ ∀ i j : Fin n, x i = x j := by
  rw [mem_diagLine_iff]
  exact ⟨fun ⟨c, hc⟩ i j ↦ by simp [hc],
    fun h ↦ ⟨x ⟨0, by omega⟩, funext fun j ↦ h j ⟨0, by omega⟩⟩⟩

/-- Dimension of `diagLine k n` when `1 ≤ n`. -/
lemma finrank_diagLine {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (diagLine k n) = 1 :=
  finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩)

/-- Any enumeration `b : Fin n → k` of `B ∈ FinSubsetSet k n` is injective. -/
lemma injective_of_range_eq_finSubsetSet {k : Type*} {n : ℕ} {B : Set k}
    (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B) :
    Function.Injective b := by
  have hfinB : Finite B := hB.1.to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  let f : Fin n → B := fun i ↦ ⟨b i, hb ▸ Set.mem_range_self i⟩
  have hsurj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨i, rfl⟩ := hb ▸ hy; exact ⟨i, rfl⟩
  have hcard : Fintype.card (Fin n) = Fintype.card B := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB.2]
  exact fun i j hij ↦ ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
    (Subtype.ext hij)

/-- Every `B ∈ FinSubsetSet k n` admits an injective enumeration `b : Fin n → k`. -/
lemma exists_enum_of_mem_finSubsetSet {k : Type*} {n : ℕ} {B : Set k}
    (hB : B ∈ FinSubsetSet k n) : ∃ b : Fin n → k, Function.Injective b ∧ Set.range b = B := by
  have hfinB : Finite B := hB.1.to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card (Fin n) = Fintype.card B := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB.2]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  refine ⟨fun i ↦ (e i : k), Subtype.coe_injective.comp e.injective, ?_⟩
  ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩

/-- Characteristic plane $\pi_\sigma$ associated to a tuple `b : Fin n → k` and permutation
`σ : Equiv.Perm (Fin n)`, defined as $\mathrm{span}_k \{1, b \circ \sigma\}$. -/
def charPlane {k : Type*} [Field k] {n : ℕ} (b : Fin n → k) (σ : Equiv.Perm (Fin n)) :
    Submodule k (Fin n → k) := Submodule.span k {fun _ ↦ 1, b ∘ σ}

lemma charPlane_def {k : Type*} [Field k] {n : ℕ} (b : Fin n → k) (σ : Equiv.Perm (Fin n)) :
    charPlane b σ = Submodule.span k {fun _ ↦ 1, b ∘ σ} := rfl

lemma diagLine_le_charPlane {k : Type*} [Field k] {n : ℕ} (b : Fin n → k)
    (σ : Equiv.Perm (Fin n)) : diagLine k n ≤ charPlane b σ :=
  Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

@[simp, grind =]
lemma charPlane_comp {k : Type*} [Field k] {n : ℕ} (b : Fin n → k) (σ ρ : Equiv.Perm (Fin n)) :
    charPlane (b ∘ ρ) σ = charPlane b (ρ * σ) := rfl

/-- Membership in `charPlane b σ` via affine combinations $c \cdot (b \circ \sigma) + c'$. -/
lemma mem_charPlane_iff {k : Type*} [Field k] {n : ℕ} {b : Fin n → k} {σ : Equiv.Perm (Fin n)}
    {x : Fin n → k} :
    x ∈ charPlane b σ ↔ ∃ c c' : k, ∀ j : Fin n, x j = c * b (σ j) + c' := by
  rw [charPlane_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨c', c, hc⟩ ↦ ⟨c, c', fun j ↦ by simpa [add_comm] using (congrFun hc j).symm⟩,
    fun ⟨c, c', h⟩ ↦ ⟨c', c, funext fun j ↦ by simp [h j, add_comm]⟩⟩

/-- Re-indexing `charPlane` along a `LinearPoly k` leaves the plane invariant. -/
@[simp, grind =]
lemma charPlane_linearPoly {k : Type*} [Field k] {n : ℕ} (L : LinearPoly k)
    (b : Fin n → k) (σ : Equiv.Perm (Fin n)) :
    charPlane (L.eval ∘ b) σ = charPlane b σ := by
  ext x; simp only [mem_charPlane_iff, Function.comp_apply, LinearPoly.eval_def]
  refine ⟨fun ⟨c, c', hc⟩ ↦ ⟨c * L.coeff, c * L.const + c', fun j ↦ by linear_combination hc j⟩,
    fun ⟨c, c', hc⟩ ↦ ⟨c * L.coeff⁻¹, c' - c * L.coeff⁻¹ * L.const, fun j ↦ ?_⟩⟩
  have hinv : L.coeff⁻¹ * L.coeff = 1 := inv_mul_cancel₀ L.coeff_ne_zero
  calc
    x j = c * b (σ j) + c' := hc j
    _ = c * (L.coeff⁻¹ * L.coeff) * b (σ j) + c' := by rw [hinv, mul_one]
    _ = c * L.coeff⁻¹ * (L.coeff * b (σ j) + L.const) + (c' - c * L.coeff⁻¹ * L.const) := by ring

/-- Every point of `charPlane b σ \ diagLine k n` comes from `b ∘ σ` via a `LinearPoly k`. -/
lemma exists_linearPoly_of_mem_charPlane_sdiff_diagLine {k : Type*} [Field k] {n : ℕ}
    {b : Fin n → k} {σ : Equiv.Perm (Fin n)} {x : Fin n → k}
    (hx : x ∈ charPlane b σ) (hx_not : x ∉ diagLine k n) :
    ∃ L : LinearPoly k, ∀ j : Fin n, L.eval (x j) = b (σ j) := by
  obtain ⟨c, c', hc⟩ := mem_charPlane_iff.mp hx
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hx_not (mem_diagLine_iff.mpr ⟨c', funext fun j ↦ by simpa using hc j⟩)
  refine ⟨⟨c⁻¹, -(c⁻¹ * c'), inv_ne_zero hc0⟩, fun j ↦ ?_⟩
  simp only [LinearPoly.eval_def, hc j]
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc0
  linear_combination b (σ j) * hinv

/-- Any point of `charPlane b σ \ diagLine k n` has pairwise distinct coordinates when `b` is
injective. -/
lemma injective_of_mem_charPlane_sdiff_diagLine {k : Type*} [Field k] {n : ℕ}
    {b : Fin n → k} (hb : Function.Injective b) {σ : Equiv.Perm (Fin n)} {x : Fin n → k}
    (hx : x ∈ charPlane b σ) (hx_not : x ∉ diagLine k n) : Function.Injective x := by
  obtain ⟨L, hL⟩ := exists_linearPoly_of_mem_charPlane_sdiff_diagLine hx hx_not
  exact fun i j hij ↦ σ.injective (hb (by rw [← hL i, ← hL j, hij]))

/-- `charPlane b σ` has dimension `2` when `2 ≤ n` and `b` is injective. -/
lemma finrank_charPlane {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) :
    Module.finrank k (charPlane b σ) = 2 := by
  let f : Fin 2 → Fin n → k := ![b ∘ σ, fun _ ↦ 1]
  have hli : LinearIndependent k f := by
    rw [linearIndependent_fin2]
    refine ⟨fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩), fun a ha ↦ ?_⟩
    exact two_le_card_fin_iff hn (σ.injective (hb
      ((congrFun ha ⟨0, by omega⟩).symm.trans (congrFun ha ⟨1, by omega⟩))))
  have hrange : Set.range f = {fun _ ↦ 1, b ∘ σ} := by
    ext v; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, f]; tauto
  rw [charPlane_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Two-column matrix `[x | 1]` used in the rank characterization of `charPlane`. -/
def leftMatrix {k : Type*} [Field k] {n : ℕ} (x : Fin n → k) : Matrix (Fin n) (Fin 2) k :=
  Matrix.of fun i j ↦ match j with | 0 => x i | 1 => 1

/-- Three-column augmented matrix `N = [x | 1 | y]` of `\label{eqnrank}`. -/
def augMatrix {k : Type*} [Field k] {n : ℕ} (x y : Fin n → k) : Matrix (Fin n) (Fin 3) k :=
  Matrix.of fun i j ↦ match j with | 0 => x i | 1 => 1 | 2 => y i

/-- If `x ∉ diagLine k n`, the two-column matrix `[x | 1]` has rank `2`. -/
lemma rank_leftMatrix_eq_two {k : Type*} [Field k] {n : ℕ} {x : Fin n → k}
    (hx_not : x ∉ diagLine k n) : (leftMatrix x).rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (leftMatrix x).col = insert x {fun _ ↦ 1} := by
    ext v; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl) <;> [left; right] <;> ext i <;> rfl,
      by rintro (rfl | rfl) <;> [left; right] <;> ext i <;> rfl⟩
  have h1ne : (fun _ : Fin n ↦ (1 : k)) ≠ 0 := fun h0 ↦ hx_not (mem_diagLine_iff.mpr
    ⟨0, funext fun i ↦ False.elim (one_ne_zero (congrFun h0 i))⟩)
  rw [hrange, Set.insert_eq, Submodule.span_union, sup_comm,
    Submodule.finrank_sup_span_singleton (by simpa [diagLine_def] using hx_not),
    finrank_span_singleton h1ne]

/-- Rank characterization `\label{eqnrank}`: for `x ∉ diagLine k n` (`2 ≤ n`, `b` injective),
`x ∈ charPlane b σ` iff `augMatrix x (b ∘ σ)` has rank `2`. -/
theorem mem_charPlane_iff_rank_augMatrix_eq_two {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) {x : Fin n → k}
    (hx_not : x ∉ diagLine k n) :
    x ∈ charPlane b σ ↔ (augMatrix x (b ∘ σ)).rank = 2 := by
  have hrange : Set.range (augMatrix x (b ∘ σ)).col = {x, fun _ ↦ 1, b ∘ σ} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, ?_⟩
    · fin_cases j <;> [left; (right; left); (right; right)] <;> rw [← hj] <;> ext i <;> rfl
    · rintro (rfl | rfl | rfl) <;> [exact ⟨0, by ext i; rfl⟩; exact ⟨1, by ext i; rfl⟩;
        exact ⟨2, by ext i; rfl⟩]
  have hS_eq : Submodule.span k (Set.range (leftMatrix x).col) =
      Submodule.span k ({x, fun _ ↦ (1 : k)} : Set (Fin n → k)) := by
    congr 1; ext v; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨by rintro (rfl | rfl) <;> [left; right] <;> ext i <;> rfl,
      by rintro (rfl | rfl) <;> [left; right] <;> ext i <;> rfl⟩
  have hdim_x : Module.finrank k (Submodule.span k ({x, fun _ ↦ (1 : k)} : Set (Fin n → k))) =
      2 := by rw [← hS_eq, ← Matrix.rank_eq_finrank_span_cols]; exact rank_leftMatrix_eq_two hx_not
  have hdim_b : Module.finrank k (charPlane b σ) = 2 := finrank_charPlane hn hb σ
  rw [Matrix.rank_eq_finrank_span_cols, hrange]
  have hspan_eq : Submodule.span k ({x, fun _ ↦ (1 : k), b ∘ σ} : Set (Fin n → k)) =
      Submodule.span k {x, fun _ ↦ 1} ⊔ charPlane b σ := by
    rw [charPlane_def, ← Submodule.span_union]; congr 1; ext v; simp; tauto
  rw [hspan_eq]
  constructor
  · intro hx
    have hle : Submodule.span k ({x, fun _ ↦ (1 : k)} : Set (Fin n → k)) ≤ charPlane b σ := by
      rw [Submodule.span_le, Set.pair_subset_iff]
      exact ⟨hx, diagLine_le_charPlane b σ (mem_diagLine_iff.mpr ⟨1, rfl⟩)⟩
    rw [sup_eq_right.mpr hle, hdim_b]
  · intro hrank
    have heq1 : charPlane b σ = Submodule.span k {x, fun _ ↦ 1} ⊔ charPlane b σ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [hdim_b, hrank])
    have heq2 : Submodule.span k ({x, fun _ ↦ (1 : k)} : Set (Fin n → k)) =
        Submodule.span k {x, fun _ ↦ 1} ⊔ charPlane b σ :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [hdim_x, hrank])
    exact (heq2.trans heq1.symm) ▸ Submodule.subset_span (Set.mem_insert x _)

/-- Defining linear equation `\label{planesn}` of `charPlane b σ` at coordinate `j : Fin n`. -/
def charPlaneEqPred {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : Fin n → k)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → k) (j : Fin n) : Prop :=
  (b (σ j) - b (σ ⟨1, by omega⟩)) * x ⟨0, by omega⟩ +
    (b (σ ⟨0, by omega⟩) - b (σ j)) * x ⟨1, by omega⟩ +
    (b (σ ⟨1, by omega⟩) - b (σ ⟨0, by omega⟩)) * x j = 0

/-- `charPlane b σ` equals the solution set of `charPlaneEqPred` for all `j : Fin n`. -/
lemma mem_charPlane_iff_forall_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) {x : Fin n → k} :
    x ∈ charPlane b σ ↔ ∀ j : Fin n, charPlaneEqPred hn b σ x j := by
  have hi : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := two_le_card_fin_iff hn
  have hne : b (σ ⟨1, by omega⟩) - b (σ ⟨0, by omega⟩) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hi (σ.injective (hb h)).symm
  rw [mem_charPlane_iff]
  constructor
  · rintro ⟨c, c', hc⟩ j
    change (b (σ j) - b (σ ⟨1, _⟩)) * x ⟨0, _⟩ + (b (σ ⟨0, _⟩) - b (σ j)) * x ⟨1, _⟩ +
      (b (σ ⟨1, _⟩) - b (σ ⟨0, _⟩)) * x j = 0
    rw [hc ⟨0, _⟩, hc ⟨1, _⟩, hc j]; ring
  · intro h
    refine ⟨(x ⟨1, by omega⟩ - x ⟨0, by omega⟩) / (b (σ ⟨1, by omega⟩) - b (σ ⟨0, by omega⟩)),
      x ⟨0, by omega⟩ - ((x ⟨1, by omega⟩ - x ⟨0, by omega⟩) /
        (b (σ ⟨1, by omega⟩) - b (σ ⟨0, by omega⟩))) * b (σ ⟨0, by omega⟩), fun j ↦ ?_⟩
    have hj := h j
    change (b (σ j) - b (σ ⟨1, _⟩)) * x ⟨0, _⟩ + (b (σ ⟨0, _⟩) - b (σ j)) * x ⟨1, _⟩ +
      (b (σ ⟨1, _⟩) - b (σ ⟨0, _⟩)) * x j = 0 at hj
    field_simp [hne]; linear_combination hj

/-- `charPlane b σ` equals the solution set of `\label{planesn}` (`2 ≤ j.val`). -/
theorem mem_charPlane_iff_forall_ge_two_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) {x : Fin n → k} :
    x ∈ charPlane b σ ↔ ∀ j : Fin n, 2 ≤ j.val → charPlaneEqPred hn b σ x j := by
  rw [mem_charPlane_iff_forall_eq hn hb σ]
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  rcases lt_or_ge j.val 2 with hlt | hge
  · by_cases h0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj]; simp only [charPlaneEqPred]; ring
    · have hj : j = ⟨1, by omega⟩ := Fin.ext (show j.val = 1 by omega)
      rw [hj]; simp only [charPlaneEqPred]; ring
  · exact h j hge

/-! ### Normalized coordinates $\lambda_j$ and Remark `\label{pointszerone}` -/

/-- Normalized coordinate $\lambda_j(b) = (b_1 - b_j)/(b_1 - b_2)$. -/
def lambdaCoord {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : Fin n → k) (j : Fin n) : k :=
  (b ⟨0, by omega⟩ - b j) / (b ⟨0, by omega⟩ - b ⟨1, by omega⟩)

lemma lambdaCoord_def {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : Fin n → k) (j : Fin n) :
    lambdaCoord hn b j = (b ⟨0, by omega⟩ - b j) / (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := rfl

@[simp, grind =]
lemma lambdaCoord_zero {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (b : Fin n → k) :
    lambdaCoord hn b ⟨0, by omega⟩ = 0 := by simp [lambdaCoord_def]

@[simp, grind =]
lemma lambdaCoord_one {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) {b : Fin n → k}
    (hb : b ⟨0, by omega⟩ ≠ b ⟨1, by omega⟩) :
    lambdaCoord hn b ⟨1, by omega⟩ = 1 := by
  simp [lambdaCoord_def, div_self (sub_ne_zero.mpr hb)]

@[simp, grind =]
lemma lambdaCoord_linearPoly {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) (L : LinearPoly k)
    (b : Fin n → k) (j : Fin n) :
    lambdaCoord hn (L.eval ∘ b) j = lambdaCoord hn b j := by
  simp only [lambdaCoord_def, Function.comp_apply, LinearPoly.eval_def]
  have hnum : L.coeff * b ⟨0, by omega⟩ + L.const - (L.coeff * b j + L.const) =
      L.coeff * (b ⟨0, by omega⟩ - b j) := by ring
  have hden : L.coeff * b ⟨0, by omega⟩ + L.const - (L.coeff * b ⟨1, by omega⟩ + L.const) =
      L.coeff * (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ L.coeff_ne_zero]

/-- For `b ∈ DistinctTupleSet k n`, the parameters $\lambda_j(b)$ (`2 ≤ j.val`) satisfy
`\label{eqlambdah}` (distinct and not in `{0, 1}`). -/
lemma mem_lambdaOpen_of_injective {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) :
    (∀ j : Fin n, 2 ≤ j.val → lambdaCoord hn b j ≠ 0 ∧ lambdaCoord hn b j ≠ 1) ∧
      ∀ i j : Fin n, 2 ≤ i.val → 2 ≤ j.val → i ≠ j →
        lambdaCoord hn b i ≠ lambdaCoord hn b j := by
  have h01 : b ⟨0, by omega⟩ - b ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ two_le_card_fin_iff hn (hb h))
  refine ⟨fun j hj ↦ ⟨div_ne_zero (sub_ne_zero.mpr fun h ↦ by
    have := hb h; simp only [Fin.ext_iff] at this; omega) h01, ?_⟩, fun i j hi hj hij hEq ↦ ?_⟩
  · simp only [lambdaCoord_def, ne_eq, div_eq_one_iff_eq h01]
    intro h
    have h1j : b ⟨1, by omega⟩ = b j := by linear_combination h
    have := hb h1j; simp only [Fin.ext_iff] at this; omega
  · simp only [lambdaCoord_def] at hEq
    have hmul := congrArg (· * (b ⟨0, by omega⟩ - b ⟨1, by omega⟩)) hEq
    simp only [div_mul_cancel₀ _ h01] at hmul
    exact hij (hb (by linear_combination -hmul))

/-- Equation `\label{sheaves}` for `charPlane b 1`: `(x j - x 0) + λ_j * (x 0 - x 1) = 0`. -/
theorem mem_charPlane_one_iff_lambdaCoord {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) {x : Fin n → k} :
    x ∈ charPlane b 1 ↔ ∀ j : Fin n,
      (x j - x ⟨0, by omega⟩) + lambdaCoord hn b j * (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) = 0 := by
  have h01 : b ⟨0, by omega⟩ - b ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ two_le_card_fin_iff hn (hb h)
  rw [mem_charPlane_iff_forall_eq hn hb 1]
  refine forall_congr' fun j ↦ ?_
  simp only [charPlaneEqPred, Equiv.Perm.one_apply, lambdaCoord_def]
  constructor <;> intro h
  · field_simp [h01]; linear_combination -h
  · field_simp [h01] at h; linear_combination -h

/-- Projectivity relation `\label{lambdax}` / `\label{pointszerone}`(3): every point `x` in
`charPlane b 1 \ diagLine k n` has the same normalized coordinates as `b`. -/
theorem lambdaCoord_eq_of_mem_charPlane_one {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} {x : Fin n → k}
    (hx : x ∈ charPlane b 1) (hx_not : x ∉ diagLine k n) (j : Fin n) :
    lambdaCoord hn x j = lambdaCoord hn b j := by
  obtain ⟨L, hL⟩ := exists_linearPoly_of_mem_charPlane_sdiff_diagLine hx hx_not
  have hcomp : b = L.eval ∘ x := funext fun i ↦ (hL i).symm
  rw [hcomp, lambdaCoord_linearPoly]

/-- Remark `\label{pointszerone}`(1): every `charPlane b 1` (`b` injective, `2 ≤ n`) contains a
unique point with `x 0 = 0` and `x 1 = 1`, namely `lambdaCoord hn b`. -/
theorem existsUnique_mem_charPlane_one_zero_one {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) :
    ∃! x : Fin n → k, x ∈ charPlane b 1 ∧ x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 1 := by
  have h01 : b ⟨0, by omega⟩ ≠ b ⟨1, by omega⟩ := fun h ↦ two_le_card_fin_iff hn (hb h)
  refine ⟨lambdaCoord hn b, ⟨(mem_charPlane_one_iff_lambdaCoord hn hb).mpr fun j ↦ ?_,
    lambdaCoord_zero hn b, lambdaCoord_one hn h01⟩, fun x ⟨hx, hx0, hx1⟩ ↦ funext fun j ↦ ?_⟩
  · rw [lambdaCoord_zero, lambdaCoord_one hn h01]; ring
  · have h := (mem_charPlane_one_iff_lambdaCoord hn hb).mp hx j
    rw [hx0, hx1] at h; linear_combination h

/-- `charPlane b 1 = charPlane b' 1` iff `lambdaCoord hn b = lambdaCoord hn b'`. -/
lemma charPlane_one_eq_iff_lambdaCoord_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b b' : Fin n → k} (hb : Function.Injective b) (hb' : Function.Injective b') :
    charPlane b 1 = charPlane b' 1 ↔ lambdaCoord hn b = lambdaCoord hn b' := by
  have h01 : b ⟨0, by omega⟩ ≠ b ⟨1, by omega⟩ := fun h ↦ two_le_card_fin_iff hn (hb h)
  constructor
  · intro heq
    have hmem_self : lambdaCoord hn b ∈ charPlane b 1 := by
      rw [mem_charPlane_one_iff_lambdaCoord hn hb]
      intro j; rw [lambdaCoord_zero, lambdaCoord_one hn h01]; ring
    have hlam : lambdaCoord hn b ∈ charPlane b' 1 := heq ▸ hmem_self
    have hx_not : lambdaCoord hn b ∉ diagLine k n := fun hd ↦ by
      have hall := (mem_diagLine_iff_forall (by omega)).mp hd ⟨0, by omega⟩ ⟨1, by omega⟩
      rw [lambdaCoord_zero, lambdaCoord_one hn h01] at hall
      exact zero_ne_one hall
    exact funext fun j ↦ (lambdaCoord_eq_of_mem_charPlane_one hn hmem_self hx_not j).symm.trans
      (lambdaCoord_eq_of_mem_charPlane_one hn hlam hx_not j)
  · intro heq; ext x
    rw [mem_charPlane_one_iff_lambdaCoord hn hb, mem_charPlane_one_iff_lambdaCoord hn hb', heq]

/-- If `lambdaCoord hn a = lambdaCoord hn b` for injective tuples `a, b`, then there exists
`L : LinearPoly k` sending `a j ↦ b j` for all `j : Fin n`. -/
lemma exists_linearPoly_of_lambdaCoord_eq {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → k} (ha : Function.Injective a) (hb : Function.Injective b)
    (heq : lambdaCoord hn a = lambdaCoord hn b) :
    ∃ L : LinearPoly k, ∀ j : Fin n, L.eval (a j) = b j := by
  have hmem : a ∈ charPlane b 1 := by
    rw [← charPlane_one_eq_iff_lambdaCoord_eq hn ha hb] at heq
    exact heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hnot : a ∉ diagLine k n := fun hd ↦ two_le_card_fin_iff hn (ha
    ((mem_diagLine_iff_forall (by omega : 1 ≤ n)).mp hd ⟨0, by omega⟩ ⟨1, by omega⟩))
  simpa using exists_linearPoly_of_mem_charPlane_sdiff_diagLine hmem hnot

/-! ### Lemma (lines 514–527) and Remark `\label{26102022}` -/

/-- Any point `x ∈ charPlane b σ \ diagLine k n` (`b` injective) has range of size `n`
polynomially bireducible to `Set.range b`. -/
lemma mem_finSubsetSet_and_polyBireducible_of_mem_charPlane_sdiff_diagLine
    {k : Type*} [Field k] {n : ℕ} {b : Fin n → k} (hb : Function.Injective b)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → k}
    (hx : x ∈ charPlane b σ) (hx_not : x ∉ diagLine k n) :
    Set.range x ∈ FinSubsetSet k n ∧ PolyBireducible (Set.range x) (Set.range b) := by
  obtain ⟨L, hL⟩ := exists_linearPoly_of_mem_charPlane_sdiff_diagLine hx hx_not
  have hx_inj : Function.Injective x := injective_of_mem_charPlane_sdiff_diagLine hb hx hx_not
  have hsmul : L • Set.range x = Set.range b := by
    rw [LinearPoly.smul_set_def]
    ext y; simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨σ j, (hL j).symm⟩
    · rintro ⟨j, rfl⟩; exact ⟨x (σ⁻¹ j), ⟨σ⁻¹ j, rfl⟩, by simpa using hL (σ⁻¹ j)⟩
  exact ⟨⟨Set.finite_range x, by rw [Set.ncard_range_of_injective hx_inj, Nat.card_fin]⟩,
    LinearPoly.polyBireducible_of_smul L hsmul⟩

private lemma mem_charPlane_of_linearPoly_comp {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {a b : Fin n → k} (ha : Function.Injective a) {L : LinearPoly k} {σ : Equiv.Perm (Fin n)}
    (hcomp : L.eval ∘ a = b ∘ σ) : a ∈ charPlane b σ ∧ a ∉ diagLine k n := by
  refine ⟨mem_charPlane_iff.mpr ⟨L.coeff⁻¹, -(L.coeff⁻¹ * L.const), fun j ↦ ?_⟩, fun hd ↦ ?_⟩
  · have h1 := congrFun hcomp j
    simp only [Function.comp_apply, LinearPoly.eval_def] at h1
    have hinv : L.coeff⁻¹ * L.coeff = 1 := inv_mul_cancel₀ L.coeff_ne_zero
    rw [← h1]
    calc
      a j = (L.coeff⁻¹ * L.coeff) * a j := by rw [hinv, one_mul]
      _ = L.coeff⁻¹ * (L.coeff * a j + L.const) + -(L.coeff⁻¹ * L.const) := by ring
  · exact two_le_card_fin_iff hn
      (ha ((mem_diagLine_iff_forall (by omega)).mp hd ⟨0, by omega⟩ ⟨1, by omega⟩))

/-- Lemma (lines 514–527): for `n ≥ 2` over an algebraically closed field of characteristic `0`,
`A ∈ FinSubsetSet k n` is polynomially reducible to `B ∈ FinSubsetSet k n` iff `A = Set.range x`
for some `x ∈ charPlane b σ \ diagLine k n`. -/
theorem polyReducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    {b : Fin n → k} (hb : Set.range b = B) (σ : Equiv.Perm (Fin n)) :
    PolyReducible A B ↔
      ∃ x : Fin n → k, x ∈ charPlane b σ ∧ x ∉ diagLine k n ∧ Set.range x = A := by
  have hb_inj := injective_of_range_eq_finSubsetSet hB hb
  constructor
  · intro hAB
    obtain ⟨L, hL⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hA hB).mp
      (polyBireducible_of_polyReducible_finSubsetSet hA hB hAB)
    obtain ⟨a, ha_inj, ha_rng⟩ := exists_enum_of_mem_finSubsetSet hA
    have hrng : Set.range (L.eval ∘ a) = Set.range b := by
      rw [Set.range_comp, ha_rng, ← LinearPoly.smul_set_def, hL, hb]
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (L.eval_injective.comp ha_inj) hrng
    let x : Fin n → k := fun j ↦ a (τ⁻¹ (σ j))
    have hcomp : L.eval ∘ x = b ∘ σ := funext fun j ↦ by
      simpa [x, Function.comp_apply] using (congrFun hτ (τ⁻¹ (σ j))).symm
    obtain ⟨hx, hx_not⟩ :=
      mem_charPlane_of_linearPoly_comp hn (ha_inj.comp (τ⁻¹.injective.comp σ.injective)) hcomp
    exact ⟨x, hx, hx_not, by
      rw [← ha_rng]; ext y; simp only [Set.mem_range, x]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨τ⁻¹ (σ j), hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ⁻¹ (τ j), by simpa using hj⟩⟩⟩
  · rintro ⟨x, hx, hx_not, rfl⟩
    exact (hb ▸ (mem_finSubsetSet_and_polyBireducible_of_mem_charPlane_sdiff_diagLine
      hb_inj hx hx_not).2).1

/-- Bireducibility form of Lemma (lines 514–527). -/
theorem polyBireducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    {b : Fin n → k} (hb : Set.range b = B) (σ : Equiv.Perm (Fin n)) :
    PolyBireducible A B ↔
      ∃ x : Fin n → k, x ∈ charPlane b σ ∧ x ∉ diagLine k n ∧ Set.range x = A := by
  rw [← polyReducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine hn hA hB hb σ]
  exact ⟨fun h ↦ h.1, fun h ↦ polyBireducible_of_polyReducible_finSubsetSet hA hB h⟩

/-- Remark `\label{26102022}`(1a): the fiber `{x ∈ DistinctTupleSet k n | Set.range x ∈ [B]}`
equals the union of `charPlane b σ \ diagLine k n` over all `σ : Equiv.Perm (Fin n)`. -/
theorem iUnion_charPlane_sdiff_diagLine_eq
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B) :
    {x : Fin n → k | x ∈ DistinctTupleSet k n ∧ PolyBireducible (Set.range x) B} =
      ⋃ σ : Equiv.Perm (Fin n), ((charPlane b σ : Set (Fin n → k)) \ diagLine k n) := by
  have hb_inj := injective_of_range_eq_finSubsetSet hB hb
  ext x; simp only [Set.mem_ofPred_eq, DistinctTupleSet.mem_iff_injective, Set.mem_iUnion,
    Set.mem_sdiff, SetLike.mem_coe]
  constructor
  · rintro ⟨hx_inj, hxB⟩
    have hxA : Set.range x ∈ FinSubsetSet k n :=
      ⟨Set.finite_range x, by rw [Set.ncard_range_of_injective hx_inj, Nat.card_fin]⟩
    obtain ⟨L, hL⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hxA hB).mp hxB
    have hrng : Set.range (L.eval ∘ x) = Set.range b := by
      rw [Set.range_comp, ← LinearPoly.smul_set_def, hL, hb]
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (L.eval_injective.comp hx_inj) hrng
    obtain ⟨hx, hx_not⟩ := mem_charPlane_of_linearPoly_comp hn hx_inj hσ.symm
    exact ⟨σ, hx, hx_not⟩
  · rintro ⟨σ, hx, hx_not⟩
    exact ⟨injective_of_mem_charPlane_sdiff_diagLine hb_inj hx hx_not,
      hb ▸ (mem_finSubsetSet_and_polyBireducible_of_mem_charPlane_sdiff_diagLine
        hb_inj hx hx_not).2⟩

/-- Remark `\label{26102022}`(1b): on `D(f_n)`, the fiber `(θ' ∘ θ)⁻¹({[B]})` embedded into
`Fin n → k` equals `⋃ σ, (charPlane b σ \ diagLine k n)` (line 533). -/
theorem image_val_preimage_thetaCompMap_eq_iUnion_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B) :
    Subtype.val '' (thetaCompMap k n ⁻¹' {SigmaFin.mk B hB}) =
      ⋃ σ : Equiv.Perm (Fin n), ((charPlane b σ : Set (Fin n → k)) \ diagLine k n) := by
  rw [← iUnion_charPlane_sdiff_diagLine_eq hn hB hb]
  ext x
  constructor
  · rintro ⟨a_raw, ha, rfl⟩
    let a : DistinctTuple k n := a_raw
    change thetaCompMap k n a = SigmaFin.mk B hB at ha
    rw [thetaCompMap_apply, thetaPrimeMap_def, SigmaFin.mk_eq_mk, coe_thetaMap] at ha
    exact ⟨a.2, ha⟩
  · rintro ⟨hx, hxB⟩
    refine ⟨DistinctTuple.mk x hx, ?_, rfl⟩
    change thetaCompMap k n (DistinctTuple.mk x hx) = SigmaFin.mk B hB
    rw [thetaCompMap_apply, thetaPrimeMap_def, SigmaFin.mk_eq_mk, coe_thetaMap]
    exact hxB

private lemma closure_affineZariski_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [Infinite k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) :
    @closure (Fin n → k) (affineZariskiTopology k (Fin n))
        ((charPlane b σ : Set (Fin n → k)) \ diagLine k n) =
      (charPlane b σ : Set (Fin n → k)) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  have hcl_W : IsClosed (charPlane b σ : Set (Fin n → k)) :=
    isClosed_affineZariski_submodule (charPlane b σ)
  have hirr_W : IsIrreducible (charPlane b σ : Set (Fin n → k)) :=
    isIrreducible_affineZariski_submodule (charPlane b σ)
  have hop_compl : IsOpen ((diagLine k n : Set (Fin n → k))ᶜ) :=
    (isClosed_affineZariski_submodule (diagLine k n)).isOpen_compl
  have hb_in : b ∘ σ ∈ (charPlane b σ : Set (Fin n → k)) \ diagLine k n :=
    ⟨Submodule.subset_span (Set.mem_insert_of_mem _ rfl), fun hd ↦
      two_le_card_fin_iff hn
        (σ.injective (hb ((mem_diagLine_iff_forall (by omega)).mp hd _ _)))⟩
  refine Subset.antisymm (closure_minimal Set.sdiff_subset hcl_W) fun x hx ↦ ?_
  by_contra hx_not
  have h1 : ((charPlane b σ : Set (Fin n → k)) ∩
      (closure ((charPlane b σ : Set (Fin n → k)) \ diagLine k n))ᶜ).Nonempty := ⟨x, hx, hx_not⟩
  have h2 : ((charPlane b σ : Set (Fin n → k)) ∩
      (diagLine k n : Set (Fin n → k))ᶜ).Nonempty := ⟨b ∘ σ, hb_in.1, hb_in.2⟩
  obtain ⟨y, hyW, hy1, hy2⟩ := hirr_W.2 _ _ isClosed_closure.isOpen_compl hop_compl h1 h2
  exact hy1 (subset_closure ⟨hyW, hy2⟩)

/-- Remark `\label{26102022}`(1c): over an infinite field `k` (`2 ≤ n`), the Zariski closure in
`Fin n → k` of `⋃ σ, (charPlane b σ \ diagLine k n)` equals `⋃ σ, charPlane b σ` (line 534). -/
theorem zariskiClosure_iUnion_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [Infinite k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) :
    MvPolynomial.zariskiClosure k
        (⋃ σ : Equiv.Perm (Fin n), ((charPlane b σ : Set (Fin n → k)) \ diagLine k n)) =
      ⋃ σ : Equiv.Perm (Fin n), (charPlane b σ : Set (Fin n → k)) := by
  let _ : TopologicalSpace (Fin n → k) := affineZariskiTopology k (Fin n)
  rw [← closure_affineZariski_eq_zariskiClosure, closure_iUnion_of_finite]
  exact iUnion_congr (closure_affineZariski_charPlane_sdiff_diagLine hn hb)

/-- Remark `\label{26102022}`(1d): the Zariski closure in `Fin n → k` of the fiber
`(θ' ∘ θ)⁻¹({[B]})` equals `⋃ σ : Equiv.Perm (Fin n), charPlane b σ` (line 534). -/
theorem closure_affineZariski_preimage_thetaCompMap_singleton
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B) :
    @closure (Fin n → k) (affineZariskiTopology k (Fin n))
        (Subtype.val '' (thetaCompMap k n ⁻¹' {SigmaFin.mk B hB})) =
      ⋃ σ : Equiv.Perm (Fin n), (charPlane b σ : Set (Fin n → k)) := by
  rw [image_val_preimage_thetaCompMap_eq_iUnion_charPlane_sdiff_diagLine hn hB hb,
    closure_affineZariski_eq_zariskiClosure]
  exact zariskiClosure_iUnion_charPlane_sdiff_diagLine hn
    (injective_of_range_eq_finSubsetSet hB hb)

/-- Remark `\label{26102022}`(2): for fixed `σ`, `{A ∈ FinSubsetSet k n | PolyBireducible A B}`
equals `{Set.range x | x ∈ charPlane b σ \ diagLine k n}`. -/
theorem bireducibleClass_eq_image_charPlane_sdiff_diagLine
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B)
    (σ : Equiv.Perm (Fin n)) :
    {A : Set k | A ∈ FinSubsetSet k n ∧ PolyBireducible A B} =
      Set.range '' ((charPlane b σ : Set (Fin n → k)) \ diagLine k n) := by
  have hb_inj := injective_of_range_eq_finSubsetSet hB hb
  ext A; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_sdiff, SetLike.mem_coe]
  exact ⟨fun ⟨hA, hAB⟩ ↦ let ⟨x, hx, hx_not, hr⟩ :=
      (polyBireducible_finSubsetSet_iff_exists_mem_charPlane_sdiff_diagLine hn hA hB hb σ).mp hAB
      ⟨x, ⟨hx, hx_not⟩, hr⟩,
    fun ⟨x, ⟨hx, hx_not⟩, hr⟩ ↦ let h :=
      mem_finSubsetSet_and_polyBireducible_of_mem_charPlane_sdiff_diagLine hb_inj hx hx_not
      ⟨hr ▸ h.1, hr ▸ hb ▸ h.2⟩⟩

/-- Remark `\label{26102022}`(3): any two distinct characteristic planes intersect precisely in
`diagLine k n`. -/
theorem charPlane_inf_eq_diagLine_of_ne {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b₁ b₂ : Fin n → k} (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hne : charPlane b₁ σ₁ ≠ charPlane b₂ σ₂) :
    charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂ = diagLine k n := by
  have hdiag_le : diagLine k n ≤ charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂ :=
    le_inf (diagLine_le_charPlane b₁ σ₁) (diagLine_le_charPlane b₂ σ₂)
  have hlt : charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂ < charPlane b₁ σ₁ := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
    exact Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right)
      ((finrank_charPlane hn hb₁ σ₁).trans (finrank_charPlane hn hb₂ σ₂).symm)
  have hdim_lt : Module.finrank k ↥(charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂) < 2 :=
    (Submodule.finrank_lt_finrank_of_lt hlt).trans_eq (finrank_charPlane hn hb₁ σ₁)
  have hdim_ge : 1 ≤ Module.finrank k ↥(charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂) :=
    (finrank_diagLine (by omega)).symm.trans_le (Submodule.finrank_mono hdiag_le)
  have hdim_eq : Module.finrank k ↥(charPlane b₁ σ₁ ⊓ charPlane b₂ σ₂) =
      Module.finrank k (diagLine k n) := by rw [finrank_diagLine (by omega)]; omega
  exact (Submodule.eq_of_le_of_finrank_eq hdiag_le hdim_eq.symm).symm

/-- Remark `\label{26102022}`(4b): no characteristic plane is contained in `{x | x j = x j'}`
for `j ≠ j'`. -/
lemma charPlane_not_le_coordEq {k : Type*} [Field k] {n : ℕ}
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n))
    {j j' : Fin n} (hjj' : j ≠ j') :
    ∃ x ∈ charPlane b σ, x j ≠ x j' :=
  ⟨b ∘ σ, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), fun h ↦ hjj' (σ.injective (hb h))⟩

end CharacteristicPlanes

/-! ### Characteristic plane family $\mathcal{F}_B$, $\chi(B)$, and action $\beta$ -/

section PlaneFamilyAndAction

/-- The family $\mathcal{F}_B$ of characteristic planes of $B$. -/
def charPlanes {k : Type*} [Field k] (n : ℕ) (B : Set k) : Set (Submodule k (Fin n → k)) :=
  {π | ∃ b : Fin n → k, Set.range b = B ∧ π = charPlane b 1}

lemma charPlanes_def {k : Type*} [Field k] (n : ℕ) (B : Set k) :
    charPlanes n B = {π | ∃ b : Fin n → k, Set.range b = B ∧ π = charPlane b 1} := rfl

@[simp, grind =]
lemma mem_charPlanes_iff {k : Type*} [Field k] {n : ℕ} {B : Set k}
    {π : Submodule k (Fin n → k)} :
    π ∈ charPlanes n B ↔ ∃ b : Fin n → k, Set.range b = B ∧ π = charPlane b 1 := Iff.rfl

/-- Remark `\label{26102022}`(4a): as `B` ranges over `FinSubsetSet k n` (`2 ≤ n`), the punctured
characteristic planes `π \ diagLine k n` (`π ∈ charPlanes n B`) cover `DistinctTupleSet k n`
(line 540). -/
theorem biUnion_charPlanes_sdiff_diagLine_eq_distinctTupleSet {k : Type*} [Field k] {n : ℕ}
    (hn : 2 ≤ n) :
    (⋃ B ∈ FinSubsetSet k n, ⋃ π ∈ charPlanes n B,
      ((π : Set (Fin n → k)) \ diagLine k n)) = DistinctTupleSet k n := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_sdiff, SetLike.mem_coe, DistinctTupleSet.mem_iff_injective]
  constructor
  · rintro ⟨B, hB, π, ⟨b, rfl, rfl⟩, hx, hx_not⟩
    exact injective_of_mem_charPlane_sdiff_diagLine
      (injective_of_range_eq_finSubsetSet hB rfl) hx hx_not
  · intro hx
    have hB : Set.range x ∈ FinSubsetSet k n :=
      ⟨Set.finite_range x, by rw [Set.ncard_range_of_injective hx, Nat.card_fin]⟩
    refine ⟨Set.range x, hB, charPlane x 1, ⟨x, rfl, rfl⟩,
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl), fun hd ↦ ?_⟩
    exact two_le_card_fin_iff hn (hx ((mem_diagLine_iff_forall (by omega)).mp hd _ _))

/-- Remark `\label{26102022}`(4a'): over an infinite field `k` (`2 ≤ n`), the union of all
characteristic planes `π ∈ charPlanes n B` as `B` ranges over `FinSubsetSet k n` equals
`DistinctTupleSet k n ∪ diagLine k n` (line 540). -/
theorem biUnion_charPlanes_eq_distinctTupleSet_union_diagLine {k : Type*} [Field k] [Infinite k]
    {n : ℕ} (hn : 2 ≤ n) :
    (⋃ B ∈ FinSubsetSet k n, ⋃ π ∈ charPlanes n B, (π : Set (Fin n → k))) =
      DistinctTupleSet k n ∪ diagLine k n := by
  ext x
  constructor
  · intro hx
    by_cases hd : x ∈ diagLine k n
    · exact Or.inr hd
    · left
      rw [← biUnion_charPlanes_sdiff_diagLine_eq_distinctTupleSet hn]
      obtain ⟨B, hB, π, hπ, hxπ⟩ := by simpa only [Set.mem_iUnion] using hx
      exact Set.mem_iUnion₂.mpr ⟨B, hB, Set.mem_iUnion₂.mpr ⟨π, hπ, hxπ, hd⟩⟩
  · rintro (hx | hd)
    · rw [← biUnion_charPlanes_sdiff_diagLine_eq_distinctTupleSet hn] at hx
      obtain ⟨B, hB, π, hπ, hxπ, _⟩ := by simpa only [Set.mem_iUnion] using hx
      exact Set.mem_iUnion₂.mpr ⟨B, hB, Set.mem_iUnion₂.mpr ⟨π, hπ, hxπ⟩⟩
    · obtain ⟨a, ha⟩ := distinctTupleSet_nonempty k n
      have ha_inj := DistinctTupleSet.mem_iff_injective.mp ha
      have hA : Set.range a ∈ FinSubsetSet k n :=
        ⟨Set.finite_range a, by rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]⟩
      exact Set.mem_iUnion₂.mpr ⟨Set.range a, hA,
        Set.mem_iUnion₂.mpr ⟨charPlane a 1, ⟨a, rfl, rfl⟩, diagLine_le_charPlane a 1 hd⟩⟩

/-- For any enumeration `b₀ : Fin n → k` of `B ∈ FinSubsetSet k n`, `charPlanes n B` equals
`Set.range (charPlane b₀)`. -/
lemma charPlanes_eq_range_charPlane {k : Type*} [Field k] {n : ℕ}
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b₀ : Fin n → k} (hb₀ : Set.range b₀ = B) :
    charPlanes n B = Set.range (charPlane b₀) := by
  ext π; simp only [mem_charPlanes_iff, Set.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (injective_of_range_eq_finSubsetSet hB hb)
      (hb.trans hb₀.symm)
    exact ⟨σ, by simp [charPlane_def, hσ]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨b₀ ∘ σ, by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hb₀], rfl⟩

/-- `charPlanes n B` depends only on the polynomial bireducibility class of `B`. -/
lemma charPlanes_eq_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    (hAB : PolyBireducible A B) : charPlanes n A = charPlanes n B := by
  obtain ⟨L, hL⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly hA hB).mp hAB
  ext π; simp only [mem_charPlanes_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨L.eval ∘ a, by rw [Set.range_comp, ha, ← LinearPoly.smul_set_def, hL],
      (charPlane_linearPoly L a 1).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨L⁻¹.eval ∘ b, by
      rw [Set.range_comp, hb, ← LinearPoly.smul_set_def, ← hL, inv_smul_smul],
      (charPlane_linearPoly L⁻¹ b 1).symm⟩

/-- Characteristic number $\chi(B) = |\mathcal{F}_B|$. -/
noncomputable def charNumber {k : Type*} [Field k] (n : ℕ) (B : Set k) : ℕ :=
  (charPlanes n B).ncard

lemma charNumber_def {k : Type*} [Field k] (n : ℕ) (B : Set k) :
    charNumber n B = (charPlanes n B).ncard := rfl

/-- `charPlanes n B` is finite for every `B ∈ FinSubsetSet k n`. -/
lemma finite_charPlanes {k : Type*} [Field k] {n : ℕ} {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    (charPlanes (k := k) n B).Finite := by
  obtain ⟨b, _, hb⟩ := exists_enum_of_mem_finSubsetSet hB
  rw [charPlanes_eq_range_charPlane hB hb]; exact Set.finite_range _

/-- `1 ≤ charNumber n B` for every `B ∈ FinSubsetSet k n`. -/
lemma one_le_charNumber {k : Type*} [Field k] {n : ℕ} {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    1 ≤ charNumber (k := k) n B := by
  obtain ⟨b, _, hb⟩ := exists_enum_of_mem_finSubsetSet hB
  rw [charNumber_def, charPlanes_eq_range_charPlane hB hb]
  exact (Set.ncard_pos (Set.finite_range _)).mpr ⟨charPlane b 1, 1, rfl⟩

/-- `charNumber n B ≤ n!` for every `B ∈ FinSubsetSet k n`. -/
lemma charNumber_le_factorial {k : Type*} [Field k] {n : ℕ} {B : Set k}
    (hB : B ∈ FinSubsetSet k n) : charNumber (k := k) n B ≤ n.factorial := by
  obtain ⟨b, _, hb⟩ := exists_enum_of_mem_finSubsetSet hB
  rw [charNumber_def, charPlanes_eq_range_charPlane hB hb]
  classical
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp [Fintype.card_perm, Fintype.card_fin])

/-- `charNumber n` is invariant under polynomial bireducibility on `FinSubsetSet k n`. -/
lemma charNumber_eq_of_polyBireducible {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {A B : Set k} (hA : A ∈ FinSubsetSet k n) (hB : B ∈ FinSubsetSet k n)
    (hAB : PolyBireducible A B) : charNumber (k := k) n A = charNumber (k := k) n B := by
  rw [charNumber_def, charNumber_def, charPlanes_eq_of_polyBireducible hA hB hAB]

/-- The sheaf $\mathcal{F}$ (line 598) of planes in $k^n$ containing `diagLine k n` and not
contained in any diagonal hyperplane $x_j = x_{j'}$ ($j \neq j'$). -/
@[ext]
structure ValidPlane (k : Type*) [Field k] (n : ℕ) where
  /-- The underlying `2`-dimensional subspace of `Fin n → k`. -/
  toSubmodule : Submodule k (Fin n → k)
  /-- Contains the diagonal line $r$. -/
  diagLine_le' : diagLine k n ≤ toSubmodule
  /-- Has dimension `2`. -/
  finrank_eq_two' : Module.finrank k toSubmodule = 2
  /-- Not contained in any diagonal hyperplane $x_j = x_{j'}$. -/
  not_le_coordEq' : ∀ j j' : Fin n, j ≠ j' → ∃ x ∈ toSubmodule, x j ≠ x j'

/-- Embed `charPlane b σ` (`2 ≤ n`, `b` injective) into `ValidPlane k n`. -/
def charPlaneToValidPlane {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) : ValidPlane k n where
  toSubmodule := charPlane b σ
  diagLine_le' := diagLine_le_charPlane b σ
  finrank_eq_two' := finrank_charPlane hn hb σ
  not_le_coordEq' _ _ h := charPlane_not_le_coordEq hb σ h

@[simp, grind =]
lemma toSubmodule_charPlaneToValidPlane {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (σ : Equiv.Perm (Fin n)) :
    (charPlaneToValidPlane hn hb σ).toSubmodule = charPlane b σ := rfl

/-- Over an infinite field `k`, every `π : ValidPlane k n` (`2 ≤ n`) is of the form
`charPlane b 1` for some `b ∈ DistinctTupleSet k n`. -/
lemma exists_charPlane_eq_of_validPlane {k : Type*} [Field k] [Infinite k] {n : ℕ} (hn : 2 ≤ n)
    (π : ValidPlane k n) :
    ∃ (b : Fin n → k) (hb : Function.Injective b), π = charPlaneToValidPlane hn hb 1 := by
  let f : {p : Fin n × Fin n // p.1 ≠ p.2} → Module.Dual k (Fin n → k) := fun p ↦
    (LinearMap.proj p.1.1 : (Fin n → k) →ₗ[k] k) - LinearMap.proj p.1.2
  have hex : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, ∃ x ∈ π.toSubmodule, f p x ≠ 0 := fun p ↦
    let ⟨x, hx, hne⟩ := π.not_le_coordEq' p.1.1 p.1.2 p.2; ⟨x, hx, sub_ne_zero.mpr hne⟩
  obtain ⟨b, hb_mem, hb_ne⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists π.toSubmodule f hex
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    by_contra hne; exact hb_ne ⟨(i, j), hne⟩ (sub_eq_zero.mpr hij)
  refine ⟨b, hb_inj, ValidPlane.ext ?_⟩
  have hle : charPlane b 1 ≤ π.toSubmodule := by
    rw [charPlane_def, Submodule.span_le, Set.pair_subset_iff]
    exact ⟨π.diagLine_le' (mem_diagLine_iff.mpr ⟨1, rfl⟩), hb_mem⟩
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_charPlane hn hb_inj 1).trans π.finrank_eq_two'.symm)).symm

/-- Linear equivalence on `Fin n → k` induced by coordinate permutation `(τ • x) j = x (τ⁻¹ j)`. -/
def permLinearEquiv (k : Type*) [Field k] {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Fin n → k) ≃ₗ[k] (Fin n → k) := LinearEquiv.funCongrLeft k k τ⁻¹

@[simp, grind =]
lemma permLinearEquiv_apply {k : Type*} [Field k] {n : ℕ} (τ : Equiv.Perm (Fin n))
    (x : Fin n → k) (j : Fin n) : permLinearEquiv k τ x j = x (τ⁻¹ j) := rfl

/-- Coordinate-permutation action $\beta$ of `Equiv.Perm (Fin n)` on `ValidPlane k n`, sending
`π` to `π.map (permLinearEquiv k τ)` (so `τ • π_σ = π_{σ * τ⁻¹}`). -/
instance instMulActionValidPlane (k : Type*) [Field k] (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (ValidPlane k n) where
  smul τ π :=
    { toSubmodule := π.toSubmodule.map (permLinearEquiv k τ : (Fin n → k) →ₗ[k] (Fin n → k))
      diagLine_le' := fun x hx ↦ by
        obtain ⟨c, rfl⟩ := mem_diagLine_iff.mp hx
        exact ⟨fun _ ↦ c, π.diagLine_le' (mem_diagLine_iff.mpr ⟨c, rfl⟩), by ext j; simp⟩
      finrank_eq_two' := by
        rw [LinearEquiv.finrank_map_eq (permLinearEquiv k τ) π.toSubmodule]; exact π.finrank_eq_two'
      not_le_coordEq' := fun j j' hjj' ↦ by
        obtain ⟨y, hy, hne⟩ := π.not_le_coordEq' (τ⁻¹ j) (τ⁻¹ j') (fun h ↦ hjj' (τ⁻¹.injective h))
        exact ⟨permLinearEquiv k τ y, Submodule.mem_map_of_mem hy, by simpa using hne⟩ }
  one_smul π := ValidPlane.ext (by
    change π.toSubmodule.map (permLinearEquiv k (1 : Equiv.Perm (Fin n)) :
      (Fin n → k) →ₗ[k] (Fin n → k)) = π.toSubmodule
    have h : (permLinearEquiv k (1 : Equiv.Perm (Fin n)) : (Fin n → k) →ₗ[k] (Fin n → k)) =
        LinearMap.id := LinearMap.ext fun x ↦ funext fun j ↦ by simp
    rw [h, Submodule.map_id])
  mul_smul τ₁ τ₂ π := ValidPlane.ext (by
    change π.toSubmodule.map (permLinearEquiv k (τ₁ * τ₂) : (Fin n → k) →ₗ[k] (Fin n → k)) =
      (π.toSubmodule.map (permLinearEquiv k τ₂ : (Fin n → k) →ₗ[k] (Fin n → k))).map
        (permLinearEquiv k τ₁ : (Fin n → k) →ₗ[k] (Fin n → k))
    have h : (permLinearEquiv k (τ₁ * τ₂) : (Fin n → k) →ₗ[k] (Fin n → k)) =
        (permLinearEquiv k τ₁ : (Fin n → k) →ₗ[k] (Fin n → k)).comp
          (permLinearEquiv k τ₂ : (Fin n → k) →ₗ[k] (Fin n → k)) :=
      LinearMap.ext fun x ↦ funext fun j ↦ by simp [mul_inv_rev]
    rw [h, Submodule.map_comp])

/-- Action `planeAction τ π` (`β`) of `Equiv.Perm (Fin n)` on `ValidPlane k n`. -/
def planeAction {k : Type*} [Field k] {n : ℕ} (τ : Equiv.Perm (Fin n)) (π : ValidPlane k n) :
    ValidPlane k n := τ • π

lemma planeAction_def {k : Type*} [Field k] {n : ℕ} (τ : Equiv.Perm (Fin n))
    (π : ValidPlane k n) : planeAction τ π = τ • π := rfl

@[simp, grind =]
lemma toSubmodule_smul_validPlane {k : Type*} [Field k] {n : ℕ} (τ : Equiv.Perm (Fin n))
    (π : ValidPlane k n) :
    (τ • π).toSubmodule =
      π.toSubmodule.map (permLinearEquiv k τ : (Fin n → k) →ₗ[k] (Fin n → k)) := rfl

/-- On characteristic planes, `planeAction τ (charPlane b σ) = charPlane b (σ * τ⁻¹)`. -/
@[simp, grind =]
theorem planeAction_charPlane {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {b : Fin n → k} (hb : Function.Injective b) (τ σ : Equiv.Perm (Fin n)) :
    planeAction τ (charPlaneToValidPlane hn hb σ) =
      charPlaneToValidPlane hn hb (σ * τ⁻¹) := by
  refine ValidPlane.ext ?_
  rw [planeAction_def, toSubmodule_smul_validPlane, toSubmodule_charPlaneToValidPlane,
    toSubmodule_charPlaneToValidPlane, charPlane_def, charPlane_def, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl | rfl, rfl⟩
    · left; ext j; simp
    · right; ext j; simp
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ 1, Or.inl rfl, by ext j; simp⟩
    · exact ⟨b ∘ σ, Or.inr rfl, by ext j; simp⟩

/-- The orbit of `charPlaneToValidPlane hn hb 1` under `Equiv.Perm (Fin n)` maps onto
`charPlanes n B` under `ValidPlane.toSubmodule`. -/
theorem orbit_charPlane_eq_charPlanes {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) {b : Fin n → k} (hb : Set.range b = B) :
    ValidPlane.toSubmodule ''
      MulAction.orbit (Equiv.Perm (Fin n))
        (charPlaneToValidPlane hn (injective_of_range_eq_finSubsetSet hB hb) 1) =
      charPlanes n B := by
  have hb_inj := injective_of_range_eq_finSubsetSet hB hb
  rw [charPlanes_eq_range_charPlane hB hb]
  ext π; simp only [Set.mem_image, MulAction.mem_orbit_iff, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    rw [← planeAction_def, planeAction_charPlane, one_mul, toSubmodule_charPlaneToValidPlane]
    exact ⟨τ⁻¹, rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ⁻¹ • charPlaneToValidPlane hn hb_inj 1, ⟨σ⁻¹, rfl⟩, ?_⟩
    rw [← planeAction_def, planeAction_charPlane, one_mul, inv_inv,
      toSubmodule_charPlaneToValidPlane]

/-- Single-enumeration counterexample to representative-independence of `\eqref{action}` (lines
570–596, `arXiv:2301.12771v1`): for `b = ![0, 1, 2]` (`B = {0, 1, 2}`), `σ = 1` and `σ' = swap 0 2`
satisfy `charPlane b 1 = charPlane b σ'`, yet for `τ = swap 0 1` we have
`charPlane b (τ * 1) ≠ charPlane b (τ * σ')`. -/
theorem erratum_action_beta_ill_defined (k : Type*) [Field k] [CharZero k] :
    let b : Fin 3 → k := ![0, 1, 2]
    let σ' : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    Set.range b ∈ FinSubsetSet k 3 ∧
      charPlane b 1 = charPlane b σ' ∧
      charPlane b (τ * 1) ≠ charPlane b (τ * σ') := by
  intro b σ' τ
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hB : Set.range b ∈ FinSubsetSet k 3 :=
    ⟨Set.finite_range b, by rw [Set.ncard_range_of_injective hb_inj, Nat.card_fin]⟩
  have hrev : b ∘ σ' = (⟨-1, 2, by norm_num⟩ : LinearPoly k).eval ∘ b := funext fun i ↦ by
    fin_cases i
    · have h : σ' 0 = 2 := by decide
      change b (σ' 0) = (-1 : k) * b 0 + 2; rw [h]; simp [b]
    · have h : σ' 1 = 1 := by decide
      change b (σ' 1) = (-1 : k) * b 1 + 2; rw [h]; simp [b]; norm_num
    · have h : σ' 2 = 0 := by decide
      change b (σ' 2) = (-1 : k) * b 2 + 2; rw [h]; simp [b]
  have heq_plane : charPlane b 1 = charPlane b σ' := by
    change charPlane b 1 = charPlane (b ∘ σ') 1
    rw [hrev, charPlane_linearPoly]
  refine ⟨hB, heq_plane, fun heq ↦ ?_⟩
  rw [mul_one] at heq
  have hL : b ∘ τ = ![1, 0, 2] := funext fun i ↦ by
    fin_cases i
    · have h : τ 0 = 1 := by decide
      change b (τ 0) = 1; rw [h]; rfl
    · have h : τ 1 = 0 := by decide
      change b (τ 1) = 0; rw [h]; rfl
    · have h : τ 2 = 2 := by decide
      change b (τ 2) = 2; rw [h]; rfl
  have hR : b ∘ (τ * σ') = ![2, 0, 1] := funext fun i ↦ by
    fin_cases i
    · have h : (τ * σ') 0 = 2 := by decide
      change b ((τ * σ') 0) = 2; rw [h]; rfl
    · have h : (τ * σ') 1 = 0 := by decide
      change b ((τ * σ') 1) = 0; rw [h]; rfl
    · have h : (τ * σ') 2 = 1 := by decide
      change b ((τ * σ') 2) = 1; rw [h]; rfl
  have h1 : charPlane b τ = charPlane (b ∘ τ) 1 := rfl
  have h2 : charPlane b (τ * σ') = charPlane (b ∘ (τ * σ')) 1 := rfl
  rw [h1, h2, charPlane_one_eq_iff_lambdaCoord_eq (by decide : 2 ≤ 3)
    (hb_inj.comp τ.injective) (hb_inj.comp (τ * σ').injective), hL, hR] at heq
  have h2_eq := congrFun heq 2
  simp [lambdaCoord_def] at h2_eq
  norm_num at h2_eq

/-- Counterexample showing that defining `β(τ, π_σ) = π_{τ * σ}` via left multiplication depends
on the enumeration of `B = {0, 1, 3}` over any characteristic-zero field `k`. -/
theorem erratum_action_beta_enum_dependent (k : Type*) [Field k] [CharZero k] :
    let b : Fin 3 → k := ![0, 1, 3]
    let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let b' : Fin 3 → k := b ∘ ρ
    charPlane b (τ * ρ) ≠ charPlane b' τ := by
  intro b ρ τ b' heq
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hL : b ∘ (τ * ρ) = ![3, 0, 1] := funext fun i ↦ by
    fin_cases i
    · have h : (τ * ρ) 0 = 2 := by decide
      change b ((τ * ρ) 0) = 3; rw [h]; rfl
    · have h : (τ * ρ) 1 = 0 := by decide
      change b ((τ * ρ) 1) = 0; rw [h]; rfl
    · have h : (τ * ρ) 2 = 1 := by decide
      change b ((τ * ρ) 2) = 1; rw [h]; rfl
  have hR : b ∘ (ρ * τ) = ![1, 3, 0] := funext fun i ↦ by
    fin_cases i
    · have h : (ρ * τ) 0 = 1 := by decide
      change b ((ρ * τ) 0) = 1; rw [h]; rfl
    · have h : (ρ * τ) 1 = 2 := by decide
      change b ((ρ * τ) 1) = 3; rw [h]; rfl
    · have h : (ρ * τ) 2 = 0 := by decide
      change b ((ρ * τ) 2) = 0; rw [h]; rfl
  have h1 : charPlane b (τ * ρ) = charPlane (b ∘ (τ * ρ)) 1 := rfl
  have h2 : charPlane b' τ = charPlane (b ∘ (ρ * τ)) 1 := rfl
  rw [h1, h2, charPlane_one_eq_iff_lambdaCoord_eq (by decide : 2 ≤ 3)
    (hb_inj.comp (τ * ρ).injective) (hb_inj.comp (ρ * τ).injective), hL, hR] at heq
  have h2_eq := congrFun heq 2
  simp [lambdaCoord_def] at h2_eq
  norm_num at h2_eq

end PlaneFamilyAndAction

/-! ### Descriptive set theory smoothness (Proposition, lines 671–684) -/

section DescriptiveSmoothness

/-- The $F_\sigma$ subset $Fin = \bigcup_{n \in \mathbb{N}} \mathcal{P}_n$ inside the compact
hyperspace `TopologicalSpace.Compacts k`, equipped with the Vietoris subspace topology and its
Borel $\sigma$-algebra. -/
@[ext]
structure FinCompactSubset (k : Type*) [TopologicalSpace k] where
  /-- The underlying compact subset in `TopologicalSpace.Compacts k`. -/
  toCompacts : TopologicalSpace.Compacts k
  /-- Finiteness witness for the compact subset. -/
  finite' : (toCompacts : Set k).Finite

namespace FinCompactSubset

section Basics

variable {k : Type*} [TopologicalSpace k]

instance : SetLike (FinCompactSubset k) k where
  coe K := (K.toCompacts : Set k)
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact SetLike.coe_injective h

@[simp, grind =] lemma coe_toCompacts (K : FinCompactSubset k) :
    (K.toCompacts : Set k) = (K : Set k) := rfl

lemma finite (K : FinCompactSubset k) : (K : Set k).Finite := K.finite'

instance : TopologicalSpace (FinCompactSubset k) :=
  TopologicalSpace.induced FinCompactSubset.toCompacts inferInstance

noncomputable instance : MeasurableSpace (FinCompactSubset k) :=
  borel (FinCompactSubset k)

instance : BorelSpace (FinCompactSubset k) := ⟨rfl⟩

lemma isEmbedding_toCompacts :
    Topology.IsEmbedding (FinCompactSubset.toCompacts (k := k)) where
  eq_induced := rfl
  injective K₁ K₂ h := by cases K₁; cases K₂; cases h; rfl

@[fun_prop]
lemma continuous_toCompacts : Continuous (FinCompactSubset.toCompacts (k := k)) :=
  isEmbedding_toCompacts.continuous

lemma range_toCompacts_eq :
    Set.range (FinCompactSubset.toCompacts (k := k)) =
      ⋃ n : ℕ, TopologicalSpace.Compacts.finiteStratum k n := by
  ext K; simp only [Set.mem_range, Set.mem_iUnion, TopologicalSpace.Compacts.mem_finiteStratum_iff]
  constructor
  · rintro ⟨K', rfl⟩; exact ⟨(K' : Set k).ncard, K'.finite, le_rfl⟩
  · rintro ⟨_, hfin, _⟩; exact ⟨⟨K, hfin⟩, rfl⟩

end Basics

section Polish

variable {k : Type*} [TopologicalSpace k] [PolishSpace k]

instance : SecondCountableTopology (FinCompactSubset k) :=
  isEmbedding_toCompacts.toIsInducing.secondCountableTopology

instance : StandardBorelSpace (FinCompactSubset k) := by
  let mC : MeasurableSpace (TopologicalSpace.Compacts k) := borel (TopologicalSpace.Compacts k)
  have hB : BorelSpace (TopologicalSpace.Compacts k) := ⟨rfl⟩
  have hmeas_rng : MeasurableSet (Set.range (FinCompactSubset.toCompacts (k := k))) := by
    rw [range_toCompacts_eq]
    exact MeasurableSet.iUnion fun n ↦
      (TopologicalSpace.Compacts.isClosed_finiteStratum (X := k) (n := n)).measurableSet
  exact (isEmbedding_toCompacts.measurableEmbedding hmeas_rng).standardBorel

private lemma measurable_ncard :
    Measurable (fun K : FinCompactSubset k ↦ (K : Set k).ncard) := by
  intro s _
  have hpre_s : (fun K : FinCompactSubset k ↦ (K : Set k).ncard) ⁻¹' s =
      ⋃ (m : ℕ) (_ : m ∈ s), (fun K : FinCompactSubset k ↦ (K : Set k).ncard) ⁻¹' {m} := by
    ext K; simp
  rw [hpre_s]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hpre : (fun K : FinCompactSubset k ↦ (K : Set k).ncard) ⁻¹' {m} =
      (FinCompactSubset.toCompacts ⁻¹' TopologicalSpace.Compacts.finiteStratum k m) ∩
      (if m = 0 then Set.univ
        else (FinCompactSubset.toCompacts ⁻¹'
          TopologicalSpace.Compacts.finiteStratum k (m - 1))ᶜ) := by
    ext K; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
    split_ifs with hm0
    · subst hm0; simp [TopologicalSpace.Compacts.mem_finiteStratum_iff, K.finite]
    · simp only [Set.mem_compl_iff, Set.mem_preimage,
        TopologicalSpace.Compacts.mem_finiteStratum_iff, coe_toCompacts, K.finite, true_and,
        not_le]; omega
  rw [hpre]
  refine ((TopologicalSpace.Compacts.isClosed_finiteStratum.preimage
    continuous_toCompacts).measurableSet).inter ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (TopologicalSpace.Compacts.isClosed_finiteStratum.preimage
      continuous_toCompacts).isOpen_compl.measurableSet

variable [MeasurableSpace k] [BorelSpace k]

private noncomputable def toBorelFinset (K : FinCompactSubset k) : Descriptive.BorelFinset k :=
  ⟨K.finite.toFinset⟩

private lemma measurable_toBorelFinset : Measurable (toBorelFinset (k := k)) := by
  refine Descriptive.measurable_borelFinset_of_measurableSet_mem ?_ ?_
  · have hclosed : IsClosed {p : FinCompactSubset k × k | p.2 ∈ toBorelFinset p.1} := by
      have heq : {p : FinCompactSubset k × k | p.2 ∈ toBorelFinset p.1} =
          (Prod.map FinCompactSubset.toCompacts id) ⁻¹'
            TopologicalSpace.Compacts.incidenceSet k := by
        ext ⟨K, x⟩; change x ∈ K.finite.toFinset ↔ x ∈ (K.toCompacts : Set k)
        simp [Set.Finite.mem_toFinset]
      exact heq ▸ TopologicalSpace.Compacts.isClosed_incidenceSet.preimage
        (continuous_toCompacts.prodMap continuous_id)
    exact hclosed.measurableSet
  · have heq : (fun K : FinCompactSubset k ↦ (toBorelFinset K).card) =
        fun K : FinCompactSubset k ↦ (K : Set k).ncard := funext fun K ↦ by
      change K.finite.toFinset.card = (K : Set k).ncard
      exact (Set.ncard_eq_toFinset_card (K : Set k) K.finite).symm
    exact heq ▸ measurable_ncard

end Polish

end FinCompactSubset

/-- Polynomial bireducibility as a `Setoid` on `FinCompactSubset k`. -/
def polyFinSetoid (k : Type*) [Field k] [TopologicalSpace k] : Setoid (FinCompactSubset k) where
  r K₁ K₂ := PolyBireducible (K₁ : Set k) (K₂ : Set k)
  iseqv := ⟨fun K ↦ PolyBireducible.refl (K : Set k), fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma polyFinSetoid_iff {k : Type*} [Field k] [TopologicalSpace k] (K₁ K₂ : FinCompactSubset k) :
    polyFinSetoid k K₁ K₂ ↔ PolyBireducible (K₁ : Set k) (K₂ : Set k) := Iff.rfl

private noncomputable def borelTuple {k : Type*} [TopologicalSpace k] [PolishSpace k]
    [MeasurableSpace k] [BorelSpace k] [Nonempty k] (n : ℕ) (K : FinCompactSubset k) : Fin n → k :=
  fun i ↦ Descriptive.finsetBorelElem i.1 (FinCompactSubset.toBorelFinset K)

private lemma measurable_borelTuple {k : Type*} [TopologicalSpace k] [PolishSpace k]
    [MeasurableSpace k] [BorelSpace k] [Nonempty k] (n : ℕ) :
    Measurable (borelTuple (k := k) n) :=
  measurable_pi_iff.mpr fun i ↦
    (Descriptive.measurable_finsetBorelElem i.1).comp FinCompactSubset.measurable_toBorelFinset

private lemma borelTuple_injective_and_range {k : Type*} [TopologicalSpace k] [PolishSpace k]
    [MeasurableSpace k] [BorelSpace k] [Nonempty k] {n : ℕ} {K : FinCompactSubset k}
    (hK : (K : Set k).ncard = n) :
    Function.Injective (borelTuple n K) ∧ Set.range (borelTuple n K) = (K : Set k) := by
  let _ : LinearOrder k := Descriptive.borelLinearOrder k
  have hcard : (FinCompactSubset.toBorelFinset K).card = n := by
    change K.finite.toFinset.card = n
    rw [← Set.ncard_eq_toFinset_card _ K.finite, hK]
  constructor
  · intro i j hij
    have hi : i.1 < (FinCompactSubset.toBorelFinset K).card := hcard ▸ i.2
    have hj : j.1 < (FinCompactSubset.toBorelFinset K).card := hcard ▸ j.2
    simp only [borelTuple, Descriptive.finsetBorelElem_eq_orderEmbOfFin hi,
      Descriptive.finsetBorelElem_eq_orderEmbOfFin hj] at hij
    have heq := (K.finite.toFinset.orderEmbOfFin rfl).injective hij
    exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val heq)
  · ext x; rw [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact K.finite.mem_toFinset.mp (Descriptive.mem_iff_exists_finsetBorelElem.mpr
        ⟨i.1, hcard ▸ i.2, rfl⟩)
    · intro hx
      obtain ⟨i, hi, heq⟩ := Descriptive.mem_iff_exists_finsetBorelElem.mp
        (K.finite.mem_toFinset.mpr hx)
      exact ⟨⟨i, hcard ▸ hi⟩, heq⟩

private def lambdaVec {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n) (b : Fin n → k) :
    Fin (n - 2) → k :=
  fun j ↦ lambdaCoord (by omega : 2 ≤ n) b ⟨j.1 + 2, by omega⟩

private lemma measurable_lambdaVec {k : Type*} [Field k] [MeasurableSpace k]
    [MeasurableAdd₂ k] [MeasurableNeg k] [MeasurableMul₂ k] [MeasurableInv k]
    {n : ℕ} (hn : 3 ≤ n) : Measurable (lambdaVec (k := k) hn) :=
  measurable_pi_iff.mpr fun j ↦
    ((measurable_pi_apply (⟨0, by omega⟩ : Fin n)).sub
      (measurable_pi_apply (⟨j.1 + 2, by omega⟩ : Fin n))).div
    ((measurable_pi_apply (⟨0, by omega⟩ : Fin n)).sub
      (measurable_pi_apply (⟨1, by omega⟩ : Fin n)))

private lemma lambdaVec_eq_iff_lambdaCoord_eq {k : Type*} [Field k] {n : ℕ} (hn : 3 ≤ n)
    {a b : Fin n → k} (ha : Function.Injective a) (hb : Function.Injective b) :
    lambdaVec hn a = lambdaVec hn b ↔
      lambdaCoord (by omega : 2 ≤ n) a = lambdaCoord (by omega : 2 ≤ n) b := by
  refine ⟨fun heq ↦ funext fun j ↦ ?_, fun heq ↦ funext fun j ↦ congrFun heq ⟨j.1 + 2, by omega⟩⟩
  rcases lt_or_ge j.1 2 with hlt | hge
  · by_cases h0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj, lambdaCoord_zero, lambdaCoord_zero]
    · have hj : j = ⟨1, by omega⟩ := Fin.ext (show j.1 = 1 by omega)
      rw [hj, lambdaCoord_one (by omega) fun h ↦ two_le_card_fin_iff (by omega) (ha h),
        lambdaCoord_one (by omega) fun h ↦ two_le_card_fin_iff (by omega) (hb h)]
  · have hj : (⟨j.1 - 2 + 2, by omega⟩ : Fin n) = j := Fin.ext (show j.1 - 2 + 2 = j.1 by omega)
    have h := congrFun heq ⟨j.1 - 2, by omega⟩
    change lambdaCoord (by omega : 2 ≤ n) a ⟨j.1 - 2 + 2, _⟩ =
      lambdaCoord (by omega : 2 ≤ n) b ⟨j.1 - 2 + 2, _⟩ at h
    rwa [hj] at h

private lemma measurable_borelMin_range_finite {X Y ι : Type*} [Finite ι] [Nonempty ι]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : ι → X → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x : X ↦ Descriptive.borelMin (Set.range fun i : ι ↦ f i x)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let S : ι → Set X := fun i ↦
    {x : X | (∀ j : ι, Descriptive.BorelLE (f i x) (f j x)) ∧ ∀ j : ι, e j < e i → f j x ≠ f i x}
  have hS_meas : ∀ i : ι, MeasurableSet (S i) := fun i ↦ by
    rw [show S i = (⋂ j : ι, {x | Descriptive.BorelLE (f i x) (f j x)}) ∩
        (⋂ j : ι, {x | e j < e i → f j x ≠ f i x}) by ext x; simp [S]]
    refine (MeasurableSet.iInter fun j ↦ (hf i).measurableSet_borelLE (hf j)).inter
      (MeasurableSet.iInter fun j ↦ ?_)
    by_cases hlt : e j < e i
    · have heq : {x : X | e j < e i → f j x ≠ f i x} = {x : X | f j x = f i x}ᶜ := by
        ext x; simp [hlt]
      rw [heq]; exact ((hf j).measurableSet_eq_of_standardBorel (hf i)).compl
    · simp [hlt]
  have hcover : ∀ x : X, ∃ i : ι, x ∈ S i := fun x ↦ by
    have hne : (Set.range fun j : ι ↦ f j x).Nonempty := ⟨f (Classical.arbitrary ι) x, ⟨_, rfl⟩⟩
    obtain ⟨j₀, hj₀⟩ := Descriptive.borelMin_mem hne (Set.finite_range _)
    classical
    let p : ℕ → Prop := fun m ↦ ∃ hm : m < Fintype.card ι,
      f (e.symm ⟨m, hm⟩) x = Descriptive.borelMin (Set.range fun j ↦ f j x)
    have hex : ∃ m, p m := ⟨(e j₀).1, (e j₀).2, by simpa using hj₀⟩
    obtain ⟨hm₀, hmin_eq⟩ := Nat.find_spec hex
    refine ⟨e.symm ⟨Nat.find hex, hm₀⟩, fun j ↦ ?_, fun j hij hEq ↦ ?_⟩
    · rw [hmin_eq]
      exact Descriptive.borelLE_borelMin hne (Set.finite_range _) (Set.mem_range_self j)
    · have hle : Nat.find hex ≤ (e j).1 :=
        Nat.find_min' hex ⟨(e j).2, by simpa using hEq.trans hmin_eq⟩
      simp only [Equiv.apply_symm_apply] at hij; exact absurd hle (not_le_of_gt hij)
  intro B hB
  have hpre : (fun x : X ↦ Descriptive.borelMin (Set.range fun i : ι ↦ f i x)) ⁻¹' B =
      ⋃ i : ι, S i ∩ (f i ⁻¹' B) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hxB ↦ let ⟨i, hi⟩ := hcover x; ⟨i, hi, ?_⟩, fun ⟨i, hi, hxB⟩ ↦ ?_⟩
    · rwa [Descriptive.borelMin_eq_of_mem_of_forall_borelLE (Set.mem_range_self i)
        (by rintro _ ⟨j, rfl⟩; exact hi.1 j)] at hxB
    · rwa [Descriptive.borelMin_eq_of_mem_of_forall_borelLE (Set.mem_range_self i)
        (by rintro _ ⟨j, rfl⟩; exact hi.1 j)]
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (hS_meas i).inter (hf i hB)

private noncomputable def stratumClassifier {k : Type*} [Field k] [TopologicalSpace k]
    [PolishSpace k] [MeasurableSpace k] [BorelSpace k] (n : ℕ) (K : FinCompactSubset k) : ℝ :=
  if hn : 3 ≤ n then
    MeasureTheory.embeddingReal (Fin (n - 2) → k)
      (Descriptive.borelMin (Set.range fun σ : Equiv.Perm (Fin n) ↦
        lambdaVec hn (borelTuple n K ∘ σ)))
  else 0

private lemma measurable_stratumClassifier {k : Type*} [Field k] [TopologicalSpace k]
    [PolishSpace k] [MeasurableSpace k] [BorelSpace k] [MeasurableAdd₂ k] [MeasurableNeg k]
    [MeasurableMul₂ k] [MeasurableInv k] (n : ℕ) :
    Measurable (stratumClassifier (k := k) n) := by
  by_cases hn : 3 ≤ n
  · have hfn : stratumClassifier (k := k) n = fun K ↦
        MeasureTheory.embeddingReal (Fin (n - 2) → k)
          (Descriptive.borelMin (Set.range fun σ : Equiv.Perm (Fin n) ↦
            lambdaVec hn (borelTuple n K ∘ σ))) := funext fun K ↦ by simp [stratumClassifier, hn]
    rw [hfn]
    have hf : ∀ σ : Equiv.Perm (Fin n),
        Measurable (fun K : FinCompactSubset k ↦ lambdaVec hn (borelTuple n K ∘ σ)) := fun σ ↦
      (measurable_lambdaVec hn).comp
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (σ j)).comp (measurable_borelTuple n))
    exact (MeasureTheory.measurable_embeddingReal (Fin (n - 2) → k)).comp
      (measurable_borelMin_range_finite _ hf)
  · have hfn : stratumClassifier (k := k) n = fun _ ↦ 0 :=
      funext fun K ↦ by simp [stratumClassifier, hn]
    rw [hfn]; exact measurable_const

private lemma stratumClassifier_eq_iff {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [TopologicalSpace k] [PolishSpace k] [MeasurableSpace k] [BorelSpace k]
    {n : ℕ} (hn : 3 ≤ n) {K₁ K₂ : FinCompactSubset k}
    (hK₁ : (K₁ : Set k).ncard = n) (hK₂ : (K₂ : Set k).ncard = n) :
    stratumClassifier n K₁ = stratumClassifier n K₂ ↔
      PolyBireducible (K₁ : Set k) (K₂ : Set k) := by
  simp only [stratumClassifier, hn, ↓reduceDIte]
  rw [(MeasureTheory.measurableEmbedding_embeddingReal (Fin (n - 2) → k)).injective.eq_iff]
  let f₁ : Equiv.Perm (Fin n) → Fin (n - 2) → k := fun σ ↦ lambdaVec hn (borelTuple n K₁ ∘ σ)
  let f₂ : Equiv.Perm (Fin n) → Fin (n - 2) → k := fun σ ↦ lambdaVec hn (borelTuple n K₂ ∘ σ)
  obtain ⟨h₁_inj, h₁_rng⟩ := borelTuple_injective_and_range hK₁
  obtain ⟨h₂_inj, h₂_rng⟩ := borelTuple_injective_and_range hK₂
  constructor
  · intro heq
    obtain ⟨σ₁, hσ₁⟩ := Descriptive.borelMin_mem
      (⟨f₁ 1, 1, rfl⟩ : (Set.range f₁).Nonempty) (Set.finite_range f₁)
    obtain ⟨σ₂, hσ₂⟩ := Descriptive.borelMin_mem
      (⟨f₂ 1, 1, rfl⟩ : (Set.range f₂).Nonempty) (Set.finite_range f₂)
    have hlam := (lambdaVec_eq_iff_lambdaCoord_eq hn (h₁_inj.comp σ₁.injective)
      (h₂_inj.comp σ₂.injective)).mp (hσ₁.trans (heq.trans hσ₂.symm))
    obtain ⟨L, hL⟩ := exists_linearPoly_of_lambdaCoord_eq (by omega)
      (h₁_inj.comp σ₁.injective) (h₂_inj.comp σ₂.injective) hlam
    refine LinearPoly.polyBireducible_of_smul L ?_
    rw [LinearPoly.smul_set_def, ← h₁_rng, ← h₂_rng]
    ext y; simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨σ₂ (σ₁⁻¹ j), by simpa using (hL (σ₁⁻¹ j)).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨borelTuple n K₁ (σ₁ (σ₂⁻¹ j)), ⟨σ₁ (σ₂⁻¹ j), rfl⟩, by simpa using hL (σ₂⁻¹ j)⟩
  · intro hbi
    obtain ⟨L, hL⟩ := (polyBireducible_finSubsetSet_iff_exists_linearPoly
      ⟨K₁.finite, hK₁⟩ ⟨K₂.finite, hK₂⟩).mp hbi
    have hsub : ∀ {A B : FinCompactSubset k}, (A : Set k).ncard = n → (B : Set k).ncard = n →
        ∀ L₀ : LinearPoly k, L₀ • (A : Set k) = (B : Set k) →
        ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n),
          lambdaVec hn (borelTuple n A ∘ σ) = lambdaVec hn (borelTuple n B ∘ τ) := by
      intro A B hA hB L₀ hL₀ σ
      obtain ⟨hA_inj, hA_rng⟩ := borelTuple_injective_and_range hA
      obtain ⟨_, hB_rng⟩ := borelTuple_injective_and_range hB
      have hrng : Set.range (L₀.eval ∘ (borelTuple n A ∘ σ)) = Set.range (borelTuple n B) := by
        rw [Set.range_comp, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hA_rng,
          ← LinearPoly.smul_set_def, hL₀, hB_rng]
      obtain ⟨τ, hτ⟩ := exists_perm_comp_eq (L₀.eval_injective.comp (hA_inj.comp σ.injective)) hrng
      exact ⟨τ, by rw [hτ]; ext m; simp [lambdaVec]⟩
    have hset_eq : Set.range f₁ = Set.range f₂ := by
      ext v; simp only [Set.mem_range]
      exact ⟨fun ⟨σ, hσ⟩ ↦ let ⟨τ, hτ⟩ := hsub hK₁ hK₂ L hL σ; ⟨τ, hτ.symm.trans hσ⟩,
        fun ⟨τ, hτ⟩ ↦ let ⟨σ, hσ⟩ := hsub hK₂ hK₁ L⁻¹ (by rw [← hL, inv_smul_smul]) τ
          ⟨σ, hσ.symm.trans hτ⟩⟩
    exact congrArg Descriptive.borelMin hset_eq

/-- Proposition (lines 671–684): if `k` carries a Polish topology with respect to which the field
operations are Borel, then `polyFinSetoid k` (`≡_p` restricted to finite subsets in the Vietoris
hyperspace) is a smooth equivalence relation. -/
theorem polyBireducible_finCompactSubset_isSmooth {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [TopologicalSpace k] [PolishSpace k] [MeasurableSpace k] [BorelSpace k]
    [MeasurableAdd₂ k] [MeasurableNeg k] [MeasurableMul₂ k] [MeasurableInv k] :
    Setoid.IsSmooth (polyFinSetoid k) := by
  let Φ : FinCompactSubset k → ℕ × ℝ := fun K ↦
    ((K : Set k).ncard, stratumClassifier (K : Set k).ncard K)
  have hΦ_meas : Measurable Φ := by
    refine FinCompactSubset.measurable_ncard.prodMk fun B hB ↦ ?_
    have hpre : (fun K : FinCompactSubset k ↦ stratumClassifier (K : Set k).ncard K) ⁻¹' B =
        ⋃ n : ℕ, ((fun K : FinCompactSubset k ↦ (K : Set k).ncard) ⁻¹' {n}) ∩
          (stratumClassifier n ⁻¹' B) := by ext K; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (FinCompactSubset.measurable_ncard (measurableSet_singleton n)).inter
        (measurable_stratumClassifier n hB)
  have hred : (polyFinSetoid k).BorelReducible (⊥ : Setoid (ℕ × ℝ)) := by
    rw [Setoid.borelReducible_iff]
    refine ⟨Φ, hΦ_meas, fun K₁ K₂ ↦ ?_⟩
    simp only [polyFinSetoid_iff, Setoid.bot_def, Prod.mk.injEq, Φ]
    constructor
    · intro hbi
      have hcard := hbi.ncard_eq
      refine ⟨hcard, ?_⟩
      by_cases hn : 3 ≤ (K₁ : Set k).ncard
      · rw [← hcard]; exact (stratumClassifier_eq_iff hn rfl hcard.symm).mpr hbi
      · simp [stratumClassifier, hn, ← hcard]
    · rintro ⟨hcard, hcls⟩
      rcases le_or_gt 3 (K₁ : Set k).ncard with hn | hlt
      · rw [← hcard] at hcls; exact (stratumClassifier_eq_iff hn rfl hcard.symm).mp hcls
      · have hK₂c : ∀ m, (K₁ : Set k).ncard = m → (K₂ : Set k).ncard = m := fun m hm ↦
          hcard.symm.trans hm
        rcases Nat.lt_trichotomy (K₁ : Set k).ncard 1 with h0 | h1 | hgt1
        · have h1c : (K₁ : Set k).ncard = 0 := by omega
          rw [(Set.ncard_eq_zero K₁.finite).mp h1c,
            (Set.ncard_eq_zero K₂.finite).mp (hK₂c 0 h1c)]
          exact PolyBireducible.refl ∅
        · exact ⟨polyReducible_finSubsetSet_one ⟨K₁.finite, h1⟩ ⟨K₂.finite, hK₂c 1 h1⟩,
            polyReducible_finSubsetSet_one ⟨K₂.finite, hK₂c 1 h1⟩ ⟨K₁.finite, h1⟩⟩
        · have h2c : (K₁ : Set k).ncard = 2 := by omega
          exact polyBireducible_of_finSubsetSet_two ⟨K₁.finite, h2c⟩ ⟨K₂.finite, hK₂c 2 h2c⟩
  exact hred.isSmooth ((Setoid.isSmooth_bot_iff (X := ℕ × ℝ)).mpr inferInstance)

end DescriptiveSmoothness

end Papers.arxiv_2301_12771
