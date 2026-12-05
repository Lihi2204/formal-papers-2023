module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_04378.ZeroSets

/-!
# Cross-Neighborhood Cellular Automaton Growth Dynamics

Cross-neighborhoods, full-lattice growth, $0$-boundary growth on domains $S$ and square boxes
$B_n = [0, n - 1]^2$, periodic-boundary growth on $B_n$, and structural solidification,
monotonicity, stabilization, and semigroup properties:

1. **Cross neighborhoods and counts**: `crossHorizNhd`, `crossVertNhd`, `crossNhd`,
   `crossHorizCount`, `crossVertCount`, translation and transpose symmetries, and the bootstrap
   specialization `notMem_bootstrapZeroSet_crossCount_iff`.
2. **Full-lattice, $0$-boundary, and periodic growth**: `crossStep`, `crossGrowth`,
   `crossGrowthInf`, `crossGrowthOn`, `crossGrowthOnInf`, `latticeBox2D`, `IsBoxSpannedAt`,
   `IsBoxSpanned`, `crossPeriodicStep`, `crossGrowthPeriodic`, `crossGrowthPeriodicInf`.
3. **Structural properties**: solidification, monotonicity in $\xi_0$, domain, and $\mathcal{Z}$,
   periodic domination over $0$-boundary, stabilization by time $n^2$, and semigroup laws.

## Main declarations

- `Papers.arxiv_2305_04378.crossHorizNhd`, `Papers.arxiv_2305_04378.crossVertNhd`,
  `Papers.arxiv_2305_04378.crossNhd`, `Papers.arxiv_2305_04378.crossHorizCount`,
  `Papers.arxiv_2305_04378.crossVertCount`.
- `Papers.arxiv_2305_04378.crossStep`, `Papers.arxiv_2305_04378.crossGrowth`,
  `Papers.arxiv_2305_04378.crossGrowthInf`, `Papers.arxiv_2305_04378.crossGrowthOn`,
  `Papers.arxiv_2305_04378.crossGrowthOnInf`.
- `Papers.arxiv_2305_04378.latticeBox2D`, `Papers.arxiv_2305_04378.IsBoxSpannedAt`,
  `Papers.arxiv_2305_04378.IsBoxSpanned`, `Papers.arxiv_2305_04378.crossGrowthPeriodic`,
  `Papers.arxiv_2305_04378.crossGrowthPeriodicInf`.
- `Papers.arxiv_2305_04378.crossGrowthOnInf_latticeBox2D_eq`,
  `Papers.arxiv_2305_04378.crossGrowthPeriodicInf_eq`,
  `Papers.arxiv_2305_04378.crossGrowthOn_subset_crossGrowthPeriodic`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-intro}` (`\label{xi-rule}`, lines 280–305): cross neighborhoods, growth rule,
  solidification, monotonicity, $0$-boundary dynamics on $S$ and $B_n$, and spanning.
- `\label{sec-prelim}` (lines 612–621): periodic-boundary dynamics on $B_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open scoped Finset

/-! ### Cross neighborhoods and growth dynamics -/

section CrossDynamics

/-- Horizontal cross-neighborhood arm $\{(x_1 + i, x_2) : -\rho \le i \le \rho\}$ around $x$. -/
def crossHorizNhd (ρ : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun i ↦ (x.1 + i, x.2)

theorem crossHorizNhd_def (ρ : ℕ) (x : ℤ × ℤ) :
    crossHorizNhd ρ x = (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun i ↦ (x.1 + i, x.2) := by rfl

/-- Vertical cross-neighborhood arm $\{(x_1, x_2 + j) : -\rho \le j \le \rho\}$ around $x$. -/
def crossVertNhd (ρ : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun j ↦ (x.1, x.2 + j)

theorem crossVertNhd_def (ρ : ℕ) (x : ℤ × ℤ) :
    crossVertNhd ρ x = (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun j ↦ (x.1, x.2 + j) := by rfl

/-- Full cross neighborhood $\mathcal{N}_x = \mathcal{N}_x^h \cup \mathcal{N}_x^v$ around $x$. -/
def crossNhd (ρ : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) := crossHorizNhd ρ x ∪ crossVertNhd ρ x

theorem crossNhd_def (ρ : ℕ) (x : ℤ × ℤ) :
    crossNhd ρ x = crossHorizNhd ρ x ∪ crossVertNhd ρ x := by rfl

@[simp, grind =] theorem mem_crossHorizNhd {ρ : ℕ} {x y : ℤ × ℤ} :
    y ∈ crossHorizNhd ρ x ↔ |y.1 - x.1| ≤ (ρ : ℤ) ∧ y.2 = x.2 := by
  simp only [crossHorizNhd, Finset.mem_image, Finset.mem_Icc, Prod.ext_iff, abs_le]
  exact ⟨fun ⟨i, ⟨h1, h2⟩, hy1, hy2⟩ ↦ ⟨⟨by omega, by omega⟩, hy2.symm⟩,
    fun ⟨⟨h1, h2⟩, hy2⟩ ↦ ⟨y.1 - x.1, ⟨h1, h2⟩, by omega, hy2.symm⟩⟩

@[simp, grind =] theorem mem_crossVertNhd {ρ : ℕ} {x y : ℤ × ℤ} :
    y ∈ crossVertNhd ρ x ↔ y.1 = x.1 ∧ |y.2 - x.2| ≤ (ρ : ℤ) := by
  simp only [crossVertNhd, Finset.mem_image, Finset.mem_Icc, Prod.ext_iff, abs_le]
  exact ⟨fun ⟨j, ⟨h1, h2⟩, hy1, hy2⟩ ↦ ⟨hy1.symm, ⟨by omega, by omega⟩⟩,
    fun ⟨hy1, ⟨h1, h2⟩⟩ ↦ ⟨y.2 - x.2, ⟨h1, h2⟩, hy1.symm, by omega⟩⟩

theorem mem_crossNhd_iff_or {ρ : ℕ} {x y : ℤ × ℤ} :
    y ∈ crossNhd ρ x ↔ y ∈ crossHorizNhd ρ x ∨ y ∈ crossVertNhd ρ x := by
  rw [crossNhd_def]; exact Finset.mem_union

@[simp, grind =] theorem mem_crossNhd {ρ : ℕ} {x y : ℤ × ℤ} :
    y ∈ crossNhd ρ x ↔
      (|y.1 - x.1| ≤ (ρ : ℤ) ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ |y.2 - x.2| ≤ (ρ : ℤ)) := by
  rw [mem_crossNhd_iff_or, mem_crossHorizNhd, mem_crossVertNhd]

@[simp] theorem card_crossHorizNhd (ρ : ℕ) (x : ℤ × ℤ) : #(crossHorizNhd ρ x) = 2 * ρ + 1 := by
  rw [crossHorizNhd, Finset.card_image_of_injective _ (fun i j h ↦ by injection h; omega),
    Int.card_Icc]; omega

@[simp] theorem card_crossVertNhd (ρ : ℕ) (x : ℤ × ℤ) : #(crossVertNhd ρ x) = 2 * ρ + 1 := by
  rw [crossVertNhd, Finset.card_image_of_injective _ (fun i j h ↦ by injection h; omega),
    Int.card_Icc]; omega

@[simp] theorem crossHorizNhd_inter_crossVertNhd (ρ : ℕ) (x : ℤ × ℤ) :
    crossHorizNhd ρ x ∩ crossVertNhd ρ x = {x} := by
  ext ⟨y₁, y₂⟩; rcases x with ⟨x₁, x₂⟩
  simp only [Finset.mem_inter, mem_crossHorizNhd, mem_crossVertNhd, Finset.mem_singleton,
    Prod.mk.injEq, abs_le]; omega

/-- Number $|\mathcal{N}_x^h \cap A|$ of occupied sites in the horizontal arm of $x$. -/
noncomputable def crossHorizCount (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) : ℕ :=
  ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard

theorem crossHorizCount_def (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossHorizCount ρ x A = ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard := by rfl

/-- Number $|\mathcal{N}_x^v \cap A|$ of occupied sites in the vertical arm of $x$. -/
noncomputable def crossVertCount (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) : ℕ :=
  ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard

theorem crossVertCount_def (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossVertCount ρ x A = ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard := by rfl

theorem crossHorizCount_mono (ρ : ℕ) (x : ℤ × ℤ) {A B : Set (ℤ × ℤ)} (h : A ⊆ B) :
    crossHorizCount ρ x A ≤ crossHorizCount ρ x B := by
  rw [crossHorizCount_def, crossHorizCount_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ h)
    ((crossHorizNhd ρ x).finite_toSet.inter_of_left B)

theorem crossVertCount_mono (ρ : ℕ) (x : ℤ × ℤ) {A B : Set (ℤ × ℤ)} (h : A ⊆ B) :
    crossVertCount ρ x A ≤ crossVertCount ρ x B := by
  rw [crossVertCount_def, crossVertCount_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ h)
    ((crossVertNhd ρ x).finite_toSet.inter_of_left B)

theorem crossHorizCount_congr {ρ : ℕ} {x : ℤ × ℤ} {A B : Set (ℤ × ℤ)}
    (h : ∀ y ∈ crossHorizNhd ρ x, y ∈ A ↔ y ∈ B) :
    crossHorizCount ρ x A = crossHorizCount ρ x B := by
  rw [crossHorizCount_def, crossHorizCount_def]; congr 1; ext y
  exact and_congr_right fun hy ↦ h y hy

theorem crossVertCount_congr {ρ : ℕ} {x : ℤ × ℤ} {A B : Set (ℤ × ℤ)}
    (h : ∀ y ∈ crossVertNhd ρ x, y ∈ A ↔ y ∈ B) :
    crossVertCount ρ x A = crossVertCount ρ x B := by
  rw [crossVertCount_def, crossVertCount_def]; congr 1; ext y
  exact and_congr_right fun hy ↦ h y hy

@[simp] theorem crossHorizCount_swap_image (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossHorizCount ρ x.swap (Prod.swap '' A) = crossVertCount ρ x A := by
  have hinj : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  have hnhd : (crossHorizNhd ρ x.swap : Set (ℤ × ℤ)) =
      Prod.swap '' (crossVertNhd ρ x : Set (ℤ × ℤ)) := by
    ext y; exact ⟨fun hy ↦ ⟨y.swap, by simpa [and_comm] using hy, Prod.swap_swap y⟩,
      fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by simpa [and_comm] using hz⟩
  rw [crossHorizCount_def, hnhd, ← Set.image_inter hinj, Set.ncard_image_of_injective _ hinj,
    crossVertCount_def]

@[simp] theorem crossVertCount_swap_image (ρ : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossVertCount ρ x.swap (Prod.swap '' A) = crossHorizCount ρ x A := by
  simpa [Set.image_image] using (crossHorizCount_swap_image ρ x.swap (Prod.swap '' A)).symm

theorem crossHorizCount_add_image (ρ : ℕ) (x v : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossHorizCount ρ (x + v) ((· + v) '' A) = crossHorizCount ρ x A := by
  have hinj : Function.Injective (· + v : ℤ × ℤ → ℤ × ℤ) := add_left_injective v
  have hnhd : (crossHorizNhd ρ (x + v) : Set (ℤ × ℤ)) =
      (· + v) '' (crossHorizNhd ρ x : Set (ℤ × ℤ)) := by
    ext y; refine ⟨fun hy ↦ ⟨y - v, ?_, sub_add_cancel y v⟩, ?_⟩
    · simp only [Finset.mem_coe, mem_crossHorizNhd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, abs_le] at hy ⊢; omega
    · rintro ⟨z, hz, rfl⟩
      simp only [Finset.mem_coe, mem_crossHorizNhd, Prod.fst_add, Prod.snd_add, abs_le] at hz ⊢
      omega
  rw [crossHorizCount_def, hnhd, ← Set.image_inter hinj, Set.ncard_image_of_injective _ hinj,
    crossHorizCount_def]

theorem crossVertCount_add_image (ρ : ℕ) (x v : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossVertCount ρ (x + v) ((· + v) '' A) = crossVertCount ρ x A := by
  have hcomm : Prod.swap '' ((· + v) '' A) = (· + v.swap) '' (Prod.swap '' A) := by
    ext z; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a.swap, ⟨a, ha, rfl⟩, h⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a + v, ⟨a, ha, rfl⟩, h⟩⟩
  rw [← crossHorizCount_swap_image ρ (x + v), hcomm, show (x + v).swap = x.swap + v.swap from rfl,
    crossHorizCount_add_image, crossHorizCount_swap_image]

/-- Bootstrap percolation specialization: for $x \notin A$, its count pair lies outside
`bootstrapZeroSet r` iff at least $r$ sites of $\mathcal{N}_x$ lie in $A$. -/
theorem notMem_bootstrapZeroSet_crossCount_iff {ρ r : ℕ} {x : ℤ × ℤ} {A : Set (ℤ × ℤ)}
    (hx : x ∉ A) :
    (crossHorizCount ρ x A, crossVertCount ρ x A) ∉ bootstrapZeroSet r ↔
      r ≤ ((crossNhd ρ x : Set (ℤ × ℤ)) ∩ A).ncard := by
  have hunion : ((crossNhd ρ x : Set (ℤ × ℤ)) ∩ A) =
      ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A) ∪ ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A) := by
    rw [crossNhd_def, Finset.coe_union, Set.union_inter_distrib_right]
  have hdisj : Disjoint ((crossHorizNhd ρ x : Set (ℤ × ℤ)) ∩ A)
      ((crossVertNhd ρ x : Set (ℤ × ℤ)) ∩ A) := by
    rw [Set.disjoint_left]; rintro y ⟨hyh, hyA⟩ ⟨hyv, _⟩
    have hyx : y ∈ crossHorizNhd ρ x ∩ crossVertNhd ρ x := Finset.mem_inter.mpr ⟨hyh, hyv⟩
    rw [crossHorizNhd_inter_crossVertNhd, Finset.mem_singleton] at hyx; exact hx (hyx ▸ hyA)
  rw [hunion, Set.ncard_union_eq hdisj ((crossHorizNhd ρ x).finite_toSet.inter_of_left A)
    ((crossVertNhd ρ x).finite_toSet.inter_of_left A), ← crossHorizCount_def, ← crossVertCount_def,
    mem_bootstrapZeroSet, not_lt]

/-- One step of the full-lattice cross-neighborhood growth rule on $\mathbb{Z}^2$. -/
def crossStep (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  A ∪ {x | (crossHorizCount ρ x A, crossVertCount ρ x A) ∉ Z}

theorem crossStep_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) :
    crossStep Z ρ A = A ∪ {x | (crossHorizCount ρ x A, crossVertCount ρ x A) ∉ Z} := by rfl

@[simp, grind =] theorem mem_crossStep {Z : Set (ℕ × ℕ)} {ρ : ℕ} {A : Set (ℤ × ℤ)} {x : ℤ × ℤ} :
    x ∈ crossStep Z ρ A ↔ x ∈ A ∨ (crossHorizCount ρ x A, crossVertCount ρ x A) ∉ Z := by
  exact Iff.rfl

/-- Full-lattice cross-neighborhood growth $\xi_t \subseteq \mathbb{Z}^2$ starting from $\xi_0$. -/
def crossGrowth (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → Set (ℤ × ℤ)
  | 0 => ξ₀
  | t + 1 => crossStep Z ρ (crossGrowth Z ρ ξ₀ t)

@[simp] theorem crossGrowth_zero (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowth Z ρ ξ₀ 0 = ξ₀ := by rfl

@[simp] theorem crossGrowth_succ (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth Z ρ ξ₀ (t + 1) = crossStep Z ρ (crossGrowth Z ρ ξ₀ t) := by rfl

/-- Final occupied set $\xi_\infty = \bigcup_{t \ge 0} \xi_t$ of full-lattice growth. -/
def crossGrowthInf (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  ⋃ t : ℕ, crossGrowth Z ρ ξ₀ t

theorem crossGrowthInf_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthInf Z ρ ξ₀ = ⋃ t : ℕ, crossGrowth Z ρ ξ₀ t := by rfl

@[simp, grind =] theorem mem_crossGrowthInf {Z : Set (ℕ × ℕ)} {ρ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    {x : ℤ × ℤ} : x ∈ crossGrowthInf Z ρ ξ₀ ↔ ∃ t : ℕ, x ∈ crossGrowth Z ρ ξ₀ t := by
  rw [crossGrowthInf_def]; exact Set.mem_iUnion

/-- Cross-neighborhood growth on a domain $S \subseteq \mathbb{Z}^2$ with $0$-boundary. -/
def crossGrowthOn (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) : ℕ → Set (ℤ × ℤ)
  | 0 => ξ₀ ∩ S
  | t + 1 => crossStep Z ρ (crossGrowthOn Z ρ S ξ₀ t) ∩ S

@[simp] theorem crossGrowthOn_zero (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthOn Z ρ S ξ₀ 0 = ξ₀ ∩ S := by rfl

@[simp] theorem crossGrowthOn_succ (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ S ξ₀ (t + 1) = crossStep Z ρ (crossGrowthOn Z ρ S ξ₀ t) ∩ S := by rfl

/-- Final occupied set $\bigcup_{t \ge 0} \xi_t^S$ of $0$-boundary growth on $S$. -/
def crossGrowthOnInf (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  ⋃ t : ℕ, crossGrowthOn Z ρ S ξ₀ t

theorem crossGrowthOnInf_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthOnInf Z ρ S ξ₀ = ⋃ t : ℕ, crossGrowthOn Z ρ S ξ₀ t := by rfl

@[simp, grind =] theorem mem_crossGrowthOnInf {Z : Set (ℕ × ℕ)} {ρ : ℕ} {S ξ₀ : Set (ℤ × ℤ)}
    {x : ℤ × ℤ} : x ∈ crossGrowthOnInf Z ρ S ξ₀ ↔ ∃ t : ℕ, x ∈ crossGrowthOn Z ρ S ξ₀ t := by
  rw [crossGrowthOnInf_def]; exact Set.mem_iUnion

/-- Discrete square box $B_n = [0, n - 1]^2 \subseteq \mathbb{Z}^2$. -/
def latticeBox2D (n : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

theorem latticeBox2D_def (n : ℕ) :
    latticeBox2D n = Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n := by rfl

@[simp, grind =] theorem mem_latticeBox2D {n : ℕ} {x : ℤ × ℤ} :
    x ∈ latticeBox2D n ↔ (0 ≤ x.1 ∧ x.1 < (n : ℤ)) ∧ 0 ≤ x.2 ∧ x.2 < (n : ℤ) := by
  simp [latticeBox2D]

@[simp] theorem card_latticeBox2D (n : ℕ) : #(latticeBox2D n) = n ^ 2 := by simp [latticeBox2D, sq]

/-- The box $B_n$ is spanned at time $t$ (with $0$-boundary) if $\xi_t^{B_n} = B_n$. -/
def IsBoxSpannedAt (Z : Set (ℕ × ℕ)) (ρ n t : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t = (latticeBox2D n : Set (ℤ × ℤ))

theorem isBoxSpannedAt_def (Z : Set (ℕ × ℕ)) (ρ n t : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsBoxSpannedAt Z ρ n t ξ₀ =
      (crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t =
        (latticeBox2D n : Set (ℤ × ℤ))) := by
  rfl

/-- The box $B_n$ is spanned (with $0$-boundary) if $\xi_\infty^{B_n} = B_n$. -/
def IsBoxSpanned (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  crossGrowthOnInf Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ = (latticeBox2D n : Set (ℤ × ℤ))

theorem isBoxSpanned_def (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    IsBoxSpanned Z ρ n ξ₀ =
      (crossGrowthOnInf Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ =
        (latticeBox2D n : Set (ℤ × ℤ))) := by
  rfl

/-- Periodic horizontal cross-neighborhood arm on $B_n$ with coordinates reduced modulo $n$. -/
def crossPeriodicHorizNhd (ρ n : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun i ↦ ((x.1 + i).emod n, x.2.emod n)

theorem crossPeriodicHorizNhd_def (ρ n : ℕ) (x : ℤ × ℤ) : crossPeriodicHorizNhd ρ n x =
    (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun i ↦ ((x.1 + i).emod n, x.2.emod n) := by rfl

/-- Periodic vertical cross-neighborhood arm on $B_n$ with coordinates reduced modulo $n$. -/
def crossPeriodicVertNhd (ρ n : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun j ↦ (x.1.emod n, (x.2 + j).emod n)

theorem crossPeriodicVertNhd_def (ρ n : ℕ) (x : ℤ × ℤ) : crossPeriodicVertNhd ρ n x =
    (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun j ↦ (x.1.emod n, (x.2 + j).emod n) := by rfl

/-- Periodic horizontal occupation count on $B_n$. -/
noncomputable def crossPeriodicHorizCount (ρ n : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) : ℕ :=
  ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ A).ncard

theorem crossPeriodicHorizCount_def (ρ n : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossPeriodicHorizCount ρ n x A =
      ((crossPeriodicHorizNhd ρ n x : Set (ℤ × ℤ)) ∩ A).ncard := by rfl

/-- Periodic vertical occupation count on $B_n$. -/
noncomputable def crossPeriodicVertCount (ρ n : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) : ℕ :=
  ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ A).ncard

theorem crossPeriodicVertCount_def (ρ n : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossPeriodicVertCount ρ n x A =
      ((crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) ∩ A).ncard := by rfl

/-- One step of periodic-boundary cross-neighborhood growth on $B_n$. -/
def crossPeriodicStep (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (A : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  (A ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪ {x ∈ (latticeBox2D n : Set (ℤ × ℤ)) |
    (crossPeriodicHorizCount ρ n x A, crossPeriodicVertCount ρ n x A) ∉ Z}

theorem crossPeriodicStep_def (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (A : Set (ℤ × ℤ)) :
    crossPeriodicStep Z ρ n A = (A ∩ (latticeBox2D n : Set (ℤ × ℤ))) ∪
      {x ∈ (latticeBox2D n : Set (ℤ × ℤ)) |
        (crossPeriodicHorizCount ρ n x A, crossPeriodicVertCount ρ n x A) ∉ Z} := by rfl

/-- Periodic-boundary cross-neighborhood growth on $B_n$ starting from $\xi_0$. -/
def crossGrowthPeriodic (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : ℕ → Set (ℤ × ℤ)
  | 0 => ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ))
  | t + 1 => crossPeriodicStep Z ρ n (crossGrowthPeriodic Z ρ n ξ₀ t)

@[simp] theorem crossGrowthPeriodic_zero (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthPeriodic Z ρ n ξ₀ 0 = ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) := by rfl

@[simp] theorem crossGrowthPeriodic_succ (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthPeriodic Z ρ n ξ₀ (t + 1) =
      crossPeriodicStep Z ρ n (crossGrowthPeriodic Z ρ n ξ₀ t) := by rfl

/-- Final occupied set of periodic-boundary growth on $B_n$. -/
def crossGrowthPeriodicInf (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  ⋃ t : ℕ, crossGrowthPeriodic Z ρ n ξ₀ t

theorem crossGrowthPeriodicInf_def (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthPeriodicInf Z ρ n ξ₀ = ⋃ t : ℕ, crossGrowthPeriodic Z ρ n ξ₀ t := by rfl

@[simp, grind =] theorem mem_crossGrowthPeriodicInf {Z : Set (ℕ × ℕ)} {ρ n : ℕ}
    {ξ₀ : Set (ℤ × ℤ)} {x : ℤ × ℤ} :
    x ∈ crossGrowthPeriodicInf Z ρ n ξ₀ ↔ ∃ t : ℕ, x ∈ crossGrowthPeriodic Z ρ n ξ₀ t := by
  rw [crossGrowthPeriodicInf_def]; exact Set.mem_iUnion

end CrossDynamics

/-! ### Solidification, monotonicity, stabilization, and semigroup laws -/

section BasicDynamicsProperties

theorem subset_crossStep (Z : Set (ℕ × ℕ)) (ρ : ℕ) (A : Set (ℤ × ℤ)) : A ⊆ crossStep Z ρ A := by
  rw [crossStep_def]; exact Set.subset_union_left

/-- Solidification: full-lattice occupied sets grow monotonically in time. -/
theorem crossGrowth_mono_time (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (crossGrowth Z ρ ξ₀) :=
  monotone_nat_of_le_succ fun t ↦ subset_crossStep Z ρ (crossGrowth Z ρ ξ₀ t)

theorem crossGrowth_subset_crossGrowthInf (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth Z ρ ξ₀ t ⊆ crossGrowthInf Z ρ ξ₀ := by
  rw [crossGrowthInf_def]; exact Set.subset_iUnion (crossGrowth Z ρ ξ₀) t

theorem crossGrowthOn_subset (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ S ξ₀ t ⊆ S := by cases t <;> exact Set.inter_subset_right

theorem crossGrowthOnInf_subset (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthOnInf Z ρ S ξ₀ ⊆ S := by
  rw [crossGrowthOnInf_def]; exact Set.iUnion_subset (crossGrowthOn_subset Z ρ S ξ₀)

/-- Solidification for $0$-boundary dynamics on $S$. -/
theorem crossGrowthOn_mono_time (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) :
    Monotone (crossGrowthOn Z ρ S ξ₀) :=
  monotone_nat_of_le_succ fun t _ hx ↦
    ⟨subset_crossStep Z ρ _ hx, crossGrowthOn_subset Z ρ S ξ₀ t hx⟩

theorem crossGrowthPeriodic_subset (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthPeriodic Z ρ n ξ₀ t ⊆ (latticeBox2D n : Set (ℤ × ℤ)) := by
  cases t with
  | zero => exact Set.inter_subset_right
  | succ t =>
    rw [crossGrowthPeriodic_succ, crossPeriodicStep_def]
    exact fun _ hx ↦ hx.elim And.right And.left

theorem crossGrowthPeriodicInf_subset (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthPeriodicInf Z ρ n ξ₀ ⊆ (latticeBox2D n : Set (ℤ × ℤ)) := by
  rw [crossGrowthPeriodicInf_def]; exact Set.iUnion_subset (crossGrowthPeriodic_subset Z ρ n ξ₀)

/-- Solidification for periodic-boundary dynamics on $B_n$. -/
theorem crossGrowthPeriodic_mono_time (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    Monotone (crossGrowthPeriodic Z ρ n ξ₀) :=
  monotone_nat_of_le_succ fun t _ hx ↦ by
    rw [crossGrowthPeriodic_succ, crossPeriodicStep_def]
    exact Or.inl ⟨hx, crossGrowthPeriodic_subset Z ρ n ξ₀ t hx⟩

theorem crossStep_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    {A B : Set (ℤ × ℤ)} (hAB : A ⊆ B) : crossStep Z ρ A ⊆ crossStep Z ρ B :=
  fun x hx ↦ hx.elim (fun h ↦ Or.inl (hAB h)) fun h ↦ Or.inr fun hmem ↦
    h (hZ (Prod.mk_le_mk.mpr ⟨crossHorizCount_mono ρ x hAB, crossVertCount_mono ρ x hAB⟩) hmem)

/-- Monotonicity of full-lattice growth in $\xi_0$ when $\mathcal{Z}$ is a lower set. -/
theorem crossGrowth_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (t : ℕ) :
    crossGrowth Z ρ ξ₀ t ⊆ crossGrowth Z ρ ξ₀' t := by
  induction t with | zero => exact h | succ _ ih => exact crossStep_mono hZ ρ ih

theorem crossGrowthInf_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') : crossGrowthInf Z ρ ξ₀ ⊆ crossGrowthInf Z ρ ξ₀' := by
  rw [crossGrowthInf_def, crossGrowthInf_def]
  exact Set.iUnion_mono fun t ↦ crossGrowth_mono hZ ρ h t

theorem crossGrowthOn_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ) (S : Set (ℤ × ℤ))
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (t : ℕ) :
    crossGrowthOn Z ρ S ξ₀ t ⊆ crossGrowthOn Z ρ S ξ₀' t := by
  induction t with
  | zero => exact Set.inter_subset_inter_left S h
  | succ _ ih => exact Set.inter_subset_inter_left S (crossStep_mono hZ ρ ih)

theorem crossGrowthOnInf_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ) (S : Set (ℤ × ℤ))
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') :
    crossGrowthOnInf Z ρ S ξ₀ ⊆ crossGrowthOnInf Z ρ S ξ₀' := by
  rw [crossGrowthOnInf_def, crossGrowthOnInf_def]
  exact Set.iUnion_mono fun t ↦ crossGrowthOn_mono hZ ρ S h t

theorem crossGrowthPeriodic_mono {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ n : ℕ)
    {ξ₀ ξ₀' : Set (ℤ × ℤ)} (h : ξ₀ ⊆ ξ₀') (t : ℕ) :
    crossGrowthPeriodic Z ρ n ξ₀ t ⊆ crossGrowthPeriodic Z ρ n ξ₀' t := by
  induction t with
  | zero => exact Set.inter_subset_inter_left _ h
  | succ _ ih =>
    rw [crossGrowthPeriodic_succ, crossGrowthPeriodic_succ, crossPeriodicStep_def,
      crossPeriodicStep_def]
    rintro x (hx | ⟨hxB, hx⟩)
    · exact Or.inl ⟨ih hx.1, hx.2⟩
    · refine Or.inr ⟨hxB, fun hmem ↦ hx (hZ (Prod.mk_le_mk.mpr ⟨?_, ?_⟩) hmem)⟩
      · rw [crossPeriodicHorizCount_def, crossPeriodicHorizCount_def]
        exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
          ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left _)
      · rw [crossPeriodicVertCount_def, crossPeriodicVertCount_def]
        exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ ih)
          ((crossPeriodicVertNhd ρ n x).finite_toSet.inter_of_left _)

theorem isUpperSet_mem_crossGrowth {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    (x : ℤ × ℤ) (t : ℕ) : IsUpperSet {ξ₀ : Set (ℤ × ℤ) | x ∈ crossGrowth Z ρ ξ₀ t} :=
  fun _ _ h hx ↦ crossGrowth_mono hZ ρ h t hx

theorem isUpperSet_isBoxSpannedAt {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ n t : ℕ) :
    IsUpperSet {ξ₀ : Set (ℤ × ℤ) | IsBoxSpannedAt Z ρ n t ξ₀} := by
  intro ξ₀ ξ₀' h hspan; rw [Set.mem_ofPred_eq, isBoxSpannedAt_def] at hspan ⊢
  exact Set.Subset.antisymm (crossGrowthOn_subset Z ρ _ ξ₀' t)
    (hspan.symm.subset.trans (crossGrowthOn_mono hZ ρ (latticeBox2D n : Set (ℤ × ℤ)) h t))

theorem isUpperSet_isBoxSpanned {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ n : ℕ) :
    IsUpperSet {ξ₀ : Set (ℤ × ℤ) | IsBoxSpanned Z ρ n ξ₀} := by
  intro ξ₀ ξ₀' h hspan; rw [Set.mem_ofPred_eq, isBoxSpanned_def] at hspan ⊢
  exact Set.Subset.antisymm (crossGrowthOnInf_subset Z ρ _ ξ₀')
    (hspan.symm.subset.trans (crossGrowthOnInf_mono hZ ρ (latticeBox2D n : Set (ℤ × ℤ)) h))

/-- Antitonicity of `crossGrowth` in the zero-set $\mathcal{Z}$. -/
theorem crossGrowth_anti_zeroSet {Z₁ Z₂ : Set (ℕ × ℕ)} (hZ₁ : IsLowerSet Z₁) (hZ : Z₁ ⊆ Z₂)
    (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowth Z₂ ρ ξ₀ t ⊆ crossGrowth Z₁ ρ ξ₀ t := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ _ ih =>
    exact Set.Subset.trans (fun _ hx ↦ hx.elim Or.inl fun h2 ↦ Or.inr fun h1 ↦ h2 (hZ h1))
      (crossStep_mono hZ₁ ρ ih)

/-- Domain monotonicity of $0$-boundary growth: enlarging $S$ enlarges $\xi_t^S$. -/
theorem crossGrowthOn_mono_domain {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    {S S' : Set (ℤ × ℤ)} (hSS' : S ⊆ S') (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ S ξ₀ t ⊆ crossGrowthOn Z ρ S' ξ₀ t := by
  induction t with
  | zero => exact Set.inter_subset_inter_right ξ₀ hSS'
  | succ _ ih => exact Set.inter_subset_inter (crossStep_mono hZ ρ ih) hSS'

theorem crossGrowthOn_subset_crossGrowth {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) (ρ : ℕ)
    (S ξ₀ : Set (ℤ × ℤ)) (t : ℕ) : crossGrowthOn Z ρ S ξ₀ t ⊆ crossGrowth Z ρ ξ₀ t := by
  induction t with
  | zero => exact Set.inter_subset_left
  | succ _ ih => exact Set.inter_subset_left.trans (crossStep_mono hZ ρ ih)

theorem crossPeriodicVertCount_eq_swap (ρ n : ℕ) (x : ℤ × ℤ) (A : Set (ℤ × ℤ)) :
    crossPeriodicVertCount ρ n x A = crossPeriodicHorizCount ρ n x.swap (Prod.swap '' A) := by
  have hinj : Function.Injective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_injective
  have hnhd : (crossPeriodicVertNhd ρ n x : Set (ℤ × ℤ)) =
      Prod.swap '' (crossPeriodicHorizNhd ρ n x.swap : Set (ℤ × ℤ)) := by
    ext y; simp only [Finset.mem_coe, crossPeriodicVertNhd_def, crossPeriodicHorizNhd_def,
      Finset.mem_image, Set.mem_image]
    exact ⟨fun ⟨j, hj, hy⟩ ↦ ⟨y.swap, ⟨j, hj, by rw [← hy]; rfl⟩, Prod.swap_swap y⟩,
      fun ⟨_, ⟨j, hj, hz⟩, hzy⟩ ↦ ⟨j, hj, by rw [← hzy, ← hz]; rfl⟩⟩
  have hA : A = Prod.swap '' (Prod.swap '' A) := by simp [Set.image_image]
  rw [crossPeriodicVertCount_def, hnhd, hA, ← Set.image_inter hinj,
    Set.ncard_image_of_injective _ hinj, ← hA, crossPeriodicHorizCount_def]

private lemma crossHorizCount_le_periodic_of_subset_box {ρ n : ℕ} {x : ℤ × ℤ}
    {A B : Set (ℤ × ℤ)} (hA : A ⊆ (latticeBox2D n : Set (ℤ × ℤ))) (hAB : A ⊆ B) :
    crossHorizCount ρ x A ≤ crossPeriodicHorizCount ρ n x B := by
  rw [crossHorizCount_def, crossPeriodicHorizCount_def]
  refine Set.ncard_le_ncard ?_ ((crossPeriodicHorizNhd ρ n x).finite_toSet.inter_of_left B)
  rintro y ⟨hyh, hyA⟩; have hyB : y ∈ latticeBox2D n := hA hyA
  rw [Finset.mem_coe, crossHorizNhd_def, Finset.mem_image] at hyh; obtain ⟨i, hi, rfl⟩ := hyh
  rw [mem_latticeBox2D] at hyB
  refine ⟨Finset.mem_coe.mpr ?_, hAB hyA⟩
  rw [crossPeriodicHorizNhd_def]
  refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
  ext <;> [exact Int.emod_eq_of_lt hyB.1.1 hyB.1.2; exact Int.emod_eq_of_lt hyB.2.1 hyB.2.2]

/-- Periodic boundary on $B_n$ dominates $0$-boundary on $B_n$ for any lower set $\mathcal{Z}$. -/
theorem crossGrowthOn_subset_crossGrowthPeriodic {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) (t : ℕ) :
    crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t ⊆ crossGrowthPeriodic Z ρ n ξ₀ t := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih =>
    have hsubA := crossGrowthOn_subset Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t
    have hsubSwap : Prod.swap '' crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ t ⊆
        (latticeBox2D n : Set (ℤ × ℤ)) := by
      rintro _ ⟨y, hy, rfl⟩; have hyB := hsubA hy; simpa [and_comm] using hyB
    rw [crossGrowthOn_succ, crossGrowthPeriodic_succ, crossPeriodicStep_def]
    rintro x ⟨hx | hx, hxB⟩
    · exact Or.inl ⟨ih hx, hxB⟩
    · refine Or.inr ⟨hxB, fun hmem ↦ hx (hZ (Prod.mk_le_mk.mpr
        ⟨crossHorizCount_le_periodic_of_subset_box hsubA ih, ?_⟩) hmem)⟩
      rw [← crossHorizCount_swap_image, crossPeriodicVertCount_eq_swap]
      exact crossHorizCount_le_periodic_of_subset_box hsubSwap (Set.image_mono ih)

private lemma iUnion_eq_of_step_subset_finset {f : Set (ℤ × ℤ) → Set (ℤ × ℤ)}
    {u : ℕ → Set (ℤ × ℤ)} {F : Finset (ℤ × ℤ)} (hstep : ∀ t, u (t + 1) = f (u t))
    (hmono : Monotone u) (hsub : ∀ t, u t ⊆ (F : Set (ℤ × ℤ))) : (⋃ t : ℕ, u t) = u #F := by
  have hex : ∃ s ≤ #F, u s = u (s + 1) := by
    by_contra hno; push Not at hno
    have hlt : ∀ k ≤ #F + 1, k ≤ (u k).ncard := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hssub := ssubset_of_subset_of_ne (hmono (Nat.le_succ k)) (hno k (by omega))
        have h1 := Set.ncard_lt_ncard hssub (F.finite_toSet.subset (hsub (k + 1)))
        have h2 := ih (by omega)
        exact Nat.lt_of_le_of_lt h2 h1
    have h1 := hlt (#F + 1) le_rfl
    have h2 : (u (#F + 1)).ncard ≤ #F := by
      simpa using Set.ncard_le_ncard (hsub (#F + 1)) F.finite_toSet
    omega
  obtain ⟨s, hs, hfix⟩ := hex
  have hconst : ∀ k, u (s + k) = u s := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [← add_assoc, hstep, ih, ← hstep, hfix]
  have hF : u #F = u s := by simpa [Nat.add_sub_of_le hs] using hconst (#F - s)
  refine Set.Subset.antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.subset_iUnion u #F)
  by_cases hts : t ≤ #F
  · exact hmono hts
  · rw [show u t = u s by simpa [Nat.add_sub_of_le (by omega : s ≤ t)] using hconst (t - s), ← hF]

/-- Finite-box stabilization: $0$-boundary growth on $B_n$ stabilizes by time $n^2$. -/
theorem crossGrowthOnInf_latticeBox2D_eq (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthOnInf Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ =
      crossGrowthOn Z ρ (latticeBox2D n : Set (ℤ × ℤ)) ξ₀ (n ^ 2) := by
  simpa [crossGrowthOnInf_def, card_latticeBox2D] using
    iUnion_eq_of_step_subset_finset (f := fun A ↦ crossStep Z ρ A ∩ (latticeBox2D n : Set (ℤ × ℤ)))
      (fun _ ↦ rfl) (crossGrowthOn_mono_time Z ρ _ ξ₀) (crossGrowthOn_subset Z ρ _ ξ₀)

theorem isBoxSpanned_iff_isBoxSpannedAt_sq {Z : Set (ℕ × ℕ)} {ρ n : ℕ} {ξ₀ : Set (ℤ × ℤ)} :
    IsBoxSpanned Z ρ n ξ₀ ↔ IsBoxSpannedAt Z ρ n (n ^ 2) ξ₀ := by
  rw [isBoxSpanned_def, isBoxSpannedAt_def, crossGrowthOnInf_latticeBox2D_eq]

/-- Finite-box stabilization: periodic-boundary growth on $B_n$ stabilizes by time $n^2$. -/
theorem crossGrowthPeriodicInf_eq (Z : Set (ℕ × ℕ)) (ρ n : ℕ) (ξ₀ : Set (ℤ × ℤ)) :
    crossGrowthPeriodicInf Z ρ n ξ₀ = crossGrowthPeriodic Z ρ n ξ₀ (n ^ 2) := by
  simpa [crossGrowthPeriodicInf_def, card_latticeBox2D] using
    iUnion_eq_of_step_subset_finset (f := crossPeriodicStep Z ρ n) (fun _ ↦ rfl)
      (crossGrowthPeriodic_mono_time Z ρ n ξ₀) (crossGrowthPeriodic_subset Z ρ n ξ₀)

/-- Semigroup property of full-lattice cross-neighborhood growth. -/
theorem crossGrowth_add (Z : Set (ℕ × ℕ)) (ρ : ℕ) (ξ₀ : Set (ℤ × ℤ)) (s t : ℕ) :
    crossGrowth Z ρ (crossGrowth Z ρ ξ₀ s) t = crossGrowth Z ρ ξ₀ (s + t) := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [crossGrowth_succ, ih, ← Nat.add_assoc, crossGrowth_succ]

/-- Semigroup property of $0$-boundary cross-neighborhood growth on $S$. -/
theorem crossGrowthOn_add (Z : Set (ℕ × ℕ)) (ρ : ℕ) (S ξ₀ : Set (ℤ × ℤ)) (s t : ℕ) :
    crossGrowthOn Z ρ S (crossGrowthOn Z ρ S ξ₀ s) t = crossGrowthOn Z ρ S ξ₀ (s + t) := by
  induction t with
  | zero => exact Set.inter_eq_self_of_subset_left (crossGrowthOn_subset Z ρ S ξ₀ s)
  | succ _ ih => rw [crossGrowthOn_succ, ih, ← Nat.add_assoc, crossGrowthOn_succ]

end BasicDynamicsProperties

end Papers.arxiv_2305_04378
