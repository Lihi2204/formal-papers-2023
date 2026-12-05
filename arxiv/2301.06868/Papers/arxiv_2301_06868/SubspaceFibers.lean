module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, "Expansivity and periodicity
   in algebraic subshifts", arXiv:2301.06868 (v1), https://arxiv.org/abs/2301.06868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Papers.arxiv_2301_06868.Defs

/-!
# Single-Tile Translational Tilings, Lee Spheres, and Subspace Fibers

Formalization of single-tile translational tilings of $\mathbb{Z}^d$, the Lee ($\ell_1$) sphere
$B_r^d$, subspace fibers $f \restriction S$ of multivariate Laurent polynomials along a linear
subspace $S \subseteq \mathbb{R}^d$, the $S$-fiber subring and restricted ideals
$I \restriction S$, monomial-generation criteria for $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$,
and explicit fiber-generation constructions for missing-corner boxes in $\mathbb{Z}^3$ and
radius-$2$ Lee spheres $B_2^d$ and $B_2^3$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_06868.tileCharPoly`, `Papers.arxiv_2301_06868.onesConfig`,
  `Papers.arxiv_2301_06868.IsBinaryConfig`, `Papers.arxiv_2301_06868.IsTilingBy`,
  `Papers.arxiv_2301_06868.tilingsBy`, `Papers.arxiv_2301_06868.leeSphere`:
  characteristic polynomial $f_D$, uniform configuration $\mathbf{1}$, tiling subshift $T_D$,
  and $B_r^d$.
- `Papers.arxiv_2301_06868.subspaceGrid`, `Papers.arxiv_2301_06868.IsSubspaceFiber`,
  `Papers.arxiv_2301_06868.restrictToSubspace`,
  `Papers.arxiv_2301_06868.subspaceFiberSubring`,
  `Papers.arxiv_2301_06868.restrictIdealToSubspace`,
  `Papers.arxiv_2301_06868.restrictIdealAsFiberIdeal`,
  `Papers.arxiv_2301_06868.sliceFiber`: lattice points $\mathbb{Z}^d \cap S$, $S$-fibers,
  restriction $f \restriction S$, $S$-fiber ring, restricted ideals $I \restriction S$, and
  monomial-generation criteria.
- `Papers.arxiv_2301_06868.missingCornerBox`,
  `Papers.arxiv_2301_06868.exists_mem_span_tileCharPoly_missingCornerBox_inter_eq_zero`,
  `Papers.arxiv_2301_06868.allOnesEuclidean`,
  `Papers.arxiv_2301_06868.exists_mem_span_tileCharPoly_leeSphere_two_allOnes_inter_eq_zero`,
  `Papers.arxiv_2301_06868.exists_mem_span_tileCharPoly_leeSphere_three_two_inter_eq_zero`.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 3 (`\label{sec:tiling}`, lines 356–375, 404–408): $f_D$, $\mathbf{1}$, $T_D$, $B_r^d$.
- Section 4, Subsection "Fibers" (lines 715–742): $S$-fibers, $f \restriction S$,
  $I \restriction S$.
- Example 4 (`\label{ex:missingcorner}`, lines 752–791), Example 5 (`\label{ex:ex4}`,
  lines 793–820), and Example 6 (`\label{ex:ex8}`, lines 833–880).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06868

open Combinatorics.Grid Finset Function Ideal Set Topology
open scoped BigOperators InnerProductSpace Pointwise

variable {d : ℕ}

/-! ### Translational tilings by a single tile and Lee spheres -/

@[simp] private lemma coeff_monomialC (u v : Grid d) (a : ℂ) :
    (monomialC d u a).coeff v = if u = v then a else 0 := by
  change (AddMonoidAlgebra.single u a).coeff v = _
  simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp] private lemma coeff_uMonomialC (u v : Grid d) :
    (uMonomialC d u).coeff v = if u = v then 1 else 0 := coeff_monomialC u v 1

private lemma monomialC_zero_one : monomialC d 0 1 = 1 := AddMonoidAlgebra.one_def.symm

private lemma coeff_sum_monomialC {α : Type*} (s : Finset α) (g : α → Grid d) (a : α → ℂ)
    (u : Grid d) :
    (∑ x ∈ s, monomialC d (g x) (a x)).coeff u = ∑ x ∈ s, if g x = u then a x else 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hxs ih =>
    rw [Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih,
      coeff_monomialC, Finset.sum_cons]

/-- Characteristic Laurent polynomial $f_D(\vec{x}) = \sum_{\vec{u} \in D} \vec{x}^{\vec{u}}$. -/
noncomputable def tileCharPoly (D : Finset (Grid d)) : LaurentPolyC d := ∑ u ∈ D, uMonomialC d u
lemma tileCharPoly_def (D : Finset (Grid d)) : tileCharPoly D = ∑ u ∈ D, uMonomialC d u := by rfl
@[simp, grind =] lemma coeff_tileCharPoly (D : Finset (Grid d)) (u : Grid d) :
    (tileCharPoly D).coeff u = if u ∈ D then 1 else 0 := by
  rw [tileCharPoly_def]; change (∑ v ∈ D, monomialC d v 1).coeff u = _
  rw [coeff_sum_monomialC]; simp
@[simp] lemma polySupport_tileCharPoly (D : Finset (Grid d)) :
    polySupport (tileCharPoly D) = D := by ext u; simp [mem_polySupport_iff, coeff_tileCharPoly]

/-- Uniform all-ones configuration $\mathbf{1} : \mathbb{Z}^d \to \mathbb{Z}$. -/
def onesConfig (d : ℕ) : IntConfig d := fun _ ↦ 1
lemma onesConfig_def (d : ℕ) : onesConfig d = fun _ ↦ 1 := by rfl
@[simp, grind =] lemma onesConfig_apply (u : Grid d) : onesConfig d u = 1 := by rfl

/-- An integer configuration $c : \mathbb{Z}^d \to \mathbb{Z}$ is binary if
$c(u) \in \{0, 1\}$. -/
def IsBinaryConfig (c : IntConfig d) : Prop := ∀ u : Grid d, c u = 0 ∨ c u = 1
lemma isBinaryConfig_def (c : IntConfig d) :
    IsBinaryConfig c ↔ ∀ u : Grid d, c u = 0 ∨ c u = 1 := by rfl
@[simp, grind =] lemma isBinaryConfig_iff {c : IntConfig d} :
    IsBinaryConfig c ↔ ∀ u : Grid d, c u = 0 ∨ c u = 1 := by rfl

/-- A configuration $c$ tiles $\mathbb{Z}^d$ by $D$ if $c$ is binary and $f_D c = \mathbf{1}$. -/
def IsTilingBy (D : Finset (Grid d)) (c : IntConfig d) : Prop :=
  IsBinaryConfig c ∧ convolveC (tileCharPoly D) c = intToComplexConfig (onesConfig d)
lemma isTilingBy_def (D : Finset (Grid d)) (c : IntConfig d) : IsTilingBy D c ↔
    IsBinaryConfig c ∧ convolveC (tileCharPoly D) c = intToComplexConfig (onesConfig d) := by rfl
@[simp, grind =] lemma isTilingBy_iff {D : Finset (Grid d)} {c : IntConfig d} : IsTilingBy D c ↔
    IsBinaryConfig c ∧ convolveC (tileCharPoly D) c = intToComplexConfig (onesConfig d) := by rfl

/-- The set $T_D \subseteq \{0, 1\}^{\mathbb{Z}^d}$ of translational tilings by $D$. -/
def tilingsBy (D : Finset (Grid d)) : Set (IntConfig d) := {c | IsTilingBy D c}
lemma tilingsBy_def (D : Finset (Grid d)) : tilingsBy D = {c | IsTilingBy D c} := by rfl
@[simp, grind =] lemma mem_tilingsBy_iff {D : Finset (Grid d)} {c : IntConfig d} :
    c ∈ tilingsBy D ↔ IsTilingBy D c := by rfl

lemma convolveC_tileCharPoly_apply (D : Finset (Grid d)) (c : IntConfig d) (u : Grid d) :
    convolveC (tileCharPoly D) c u = ((∑ v ∈ D, c (u - v) : ℤ) : ℂ) := by
  have hsupp : (tileCharPoly D).coeff.support = D := polySupport_tileCharPoly D
  rw [convolveC_apply, hsupp, Int.cast_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [coeff_tileCharPoly, hv]

/-- Characterization of `IsTilingBy D c` via $\sum_{\vec{v} \in D} c_{\vec{u} - \vec{v}} = 1$. -/
theorem isTilingBy_iff_sum_eq_one {D : Finset (Grid d)} {c : IntConfig d} :
    IsTilingBy D c ↔ IsBinaryConfig c ∧ ∀ u : Grid d, ∑ v ∈ D, c (u - v) = 1 := by
  rw [isTilingBy_iff, and_congr_right_iff]; intro _
  simp only [funext_iff, convolveC_tileCharPoly_apply, intToComplexConfig_apply, onesConfig_apply]
  exact forall_congr' fun _ ↦ by exact_mod_cast Iff.rfl

/-- The characteristic polynomial $f_D$ is a periodizer of every tiling by $D$. -/
theorem tileCharPoly_mem_periodizerIdeal_of_isTilingBy {D : Finset (Grid d)} {c : IntConfig d}
    (hc : IsTilingBy D c) : tileCharPoly D ∈ periodizerIdeal c := by
  rw [mem_periodizerIdeal_iff, hc.2]
  change IsStronglyPeriodic (fun _ : Grid d ↦ ((1 : ℤ) : ℂ)); exact isStronglyPeriodic_const _

/-- The characteristic polynomial $f_D$ belongs to $\mathrm{Per}(T_D)$. -/
theorem tileCharPoly_mem_subshiftPeriodizerIdeal (D : Finset (Grid d)) :
    tileCharPoly D ∈ subshiftPeriodizerIdeal (tilingsBy D) :=
  mem_subshiftPeriodizerIdeal_iff.mpr fun _ hc ↦
    mem_periodizerIdeal_iff.mp (tileCharPoly_mem_periodizerIdeal_of_isTilingBy hc)

/-- A configuration tiles by $D$ iff it is binary and every $(-D)$-window has a unique $1$. -/
theorem isTilingBy_iff_unique_one_in_neg_tile {D : Finset (Grid d)} {c : IntConfig d} :
    IsTilingBy D c ↔ IsBinaryConfig c ∧ ∀ u : Grid d, ∃! v, v ∈ D ∧ c (u - v) = 1 := by
  classical
  rw [isTilingBy_iff_sum_eq_one, and_congr_right_iff]; intro hbin; refine forall_congr' fun u ↦ ?_
  have hsum : ∑ v ∈ D, c (u - v) = ((D.filter (fun v ↦ c (u - v) = 1)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases hbin (u - v) with h0 | h1 <;> [simp [h0]; simp [h1]]
  rw [hsum, Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, hv, huniq⟩ ↦ ⟨v, Finset.ext fun w ↦ ?_⟩⟩
  · have hmem : v ∈ D.filter (fun v ↦ c (u - v) = 1) := hv ▸ Finset.mem_singleton_self v
    refine ⟨v, Finset.mem_filter.mp hmem, fun w hw ↦ ?_⟩
    have hw' : w ∈ D.filter (fun v ↦ c (u - v) = 1) := Finset.mem_filter.mpr hw
    simpa [hv] using hw'
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun h ↦ h ▸ hv⟩

/-- The tiling set $T_D$ uses a finite alphabet ($\subseteq \{0, 1\}$). -/
theorem hasFiniteAlphabet_tilingsBy (D : Finset (Grid d)) : HasFiniteAlphabet (tilingsBy D) := by
  refine (Set.Finite.insert 0 (Set.finite_singleton (1 : ℤ))).subset fun a ha ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at ha
  rcases ha with ⟨c, hc, u, rfl⟩; exact hc.1 u

/-- The tiling set $T_D$ is translation-invariant. -/
theorem mapsTo_translate_tilingsBy (D : Finset (Grid d)) (t : Grid d) :
    MapsTo (translate t) (tilingsBy D) (tilingsBy D) := by
  intro c hc; rw [mem_tilingsBy_iff, isTilingBy_iff_sum_eq_one] at hc ⊢
  exact ⟨fun u ↦ by simpa [translate_apply] using hc.1 (u + t),
    fun u ↦ by simpa [translate_apply, sub_add_eq_add_sub] using hc.2 (u + t)⟩

/-- The tiling set $T_D$ is topologically closed in $\mathbb{Z}^{\mathbb{Z}^d}$. -/
theorem isClosed_tilingsBy (D : Finset (Grid d)) : IsClosed (tilingsBy D) := by
  rw [tilingsBy_def]; simp only [isTilingBy_iff_sum_eq_one, isBinaryConfig_iff, Set.ofPred_and,
    Set.ofPred_forall, Set.ofPred_or]
  exact IsClosed.inter
    (isClosed_iInter fun u ↦ (isClosed_eq (continuous_apply u) continuous_const).union
      (isClosed_eq (continuous_apply u) continuous_const))
    (isClosed_iInter fun u ↦ isClosed_eq (by continuity) continuous_const)

/-- The tiling subshift $T_D$ has low pattern complexity on $-D$:
$|\mathcal{L}_{-D}(T_D)| \le |-D|$. -/
theorem hasLowComplexitySubshiftOn_tilingsBy (D : Finset (Grid d)) :
    HasLowComplexitySubshiftOn (tilingsBy D) (D.image (- ·)) := by
  classical
  let negD : Finset (Grid d) := D.image (- ·)
  let patOf : Grid d → (negD → ℤ) := fun v w ↦ if -w.1 = v then 1 else 0
  have hsub : subshiftShapePatterns (tilingsBy D) negD ⊆ ↑(D.image patOf) := by
    rintro p hp; rcases mem_subshiftShapePatterns_iff.mp hp with ⟨c, hc, hp⟩
    rcases mem_shapePatterns_iff.mp hp with ⟨t, ht⟩
    rw [mem_tilingsBy_iff, isTilingBy_iff_unique_one_in_neg_tile] at hc
    rcases hc.2 t with ⟨v, ⟨hvD, hvt⟩, huniq⟩
    rw [Finset.mem_coe, Finset.mem_image]; refine ⟨v, hvD, funext fun w ↦ ?_⟩; rw [← ht w]
    have hwD : -w.1 ∈ D := by
      rcases Finset.mem_image.mp w.2 with ⟨v', hv', hEq⟩; simpa [← hEq] using hv'
    have hsub_eq : w.1 + t = t - (-w.1) := by abel
    rw [hsub_eq]; dsimp [patOf]; split_ifs with h; · rw [h, hvt]
    exact (hc.1 (t - (-w.1))).elim (·.symm) fun h1 ↦ False.elim (h (huniq (-w.1) ⟨hwD, h1⟩))
  refine ⟨(Finset.finite_toSet (D.image patOf)).subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le.trans (Finset.card_image_of_injective D neg_injective).symm.le))

/-- The $d$-dimensional radius-$r$ Lee ($\ell_1$) sphere
$B_r^d = \{\vec{u} \in \mathbb{Z}^d \mid \sum_{i=1}^d |u_i| \le r\}$. -/
abbrev leeSphere (d r : ℕ) : Finset (Grid d) := Combinatorics.Grid.intL1Ball (0 : Grid d) r

@[grind =] lemma mem_leeSphere_iff {r : ℕ} {u : Grid d} :
    u ∈ leeSphere d r ↔ Combinatorics.Grid.intL1Norm u ≤ r := by
  rw [leeSphere, Combinatorics.Grid.mem_intL1Ball, Combinatorics.Grid.intL1Dist_zero_left]

/-! ### Subspace fibers and monomial generation criteria -/

/-- Integer grid points $\mathbb{Z}^d \cap S$ lying in a linear subspace $S \subseteq
\mathbb{R}^d$. -/
def subspaceGrid (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (Grid d) :=
  {u : Grid d | gridToEuclidean u ∈ S}
lemma subspaceGrid_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceGrid S = {u : Grid d | gridToEuclidean u ∈ S} := by rfl
@[simp, grind =] lemma mem_subspaceGrid_iff {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {u : Grid d} : u ∈ subspaceGrid S ↔ gridToEuclidean u ∈ S := by rfl
lemma zero_mem_subspaceGrid (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (0 : Grid d) ∈ subspaceGrid S := by simp [subspaceGrid]
lemma add_mem_subspaceGrid {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u v : Grid d}
    (hu : u ∈ subspaceGrid S) (hv : v ∈ subspaceGrid S) :
    u + v ∈ subspaceGrid S := by simpa [subspaceGrid] using S.add_mem hu hv
lemma neg_mem_subspaceGrid_iff {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u : Grid d} :
    -u ∈ subspaceGrid S ↔ u ∈ subspaceGrid S := by simp [subspaceGrid]
lemma add_mem_subspaceGrid_iff_right {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u v : Grid d}
    (hu : u ∈ subspaceGrid S) :
    u + v ∈ subspaceGrid S ↔ v ∈ subspaceGrid S := by simp [subspaceGrid, S.add_mem_iff_right hu]

/-- A Laurent polynomial $f$ is an $S$-fiber if $\mathrm{Supp}(f) \subseteq S$. -/
def IsSubspaceFiber (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d) : Prop :=
  (↑(polySupport f) : Set (Grid d)) ⊆ subspaceGrid S
lemma isSubspaceFiber_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d) :
    IsSubspaceFiber S f ↔ (↑(polySupport f) : Set (Grid d)) ⊆ subspaceGrid S := by rfl
@[simp, grind =] lemma isSubspaceFiber_iff {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {f : LaurentPolyC d} :
    IsSubspaceFiber S f ↔ (↑(polySupport f) : Set (Grid d)) ⊆ subspaceGrid S := by rfl

/-- Restriction $f \restriction S = \sum_{\vec{u} \in \mathrm{Supp}(f) \cap S} f_{\vec{u}}
\vec{x}^{\vec{u}}$ of a Laurent polynomial $f$ to a linear subspace $S$. -/
noncomputable def restrictToSubspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) : LaurentPolyC d :=
  ∑ u ∈ @Finset.filter _ (· ∈ subspaceGrid S) (Classical.decPred _) (polySupport f),
    monomialC d u (f.coeff u)
lemma restrictToSubspace_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d) :
    restrictToSubspace S f =
      ∑ u ∈ @Finset.filter _ (· ∈ subspaceGrid S) (Classical.decPred _) (polySupport f),
        monomialC d u (f.coeff u) := by rfl
@[simp, grind =] lemma restrictToSubspace_apply (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) (u : Grid d) : (restrictToSubspace S f).coeff u =
      @ite ℂ (u ∈ subspaceGrid S) (Classical.dec _) (f.coeff u) 0 := by
  classical
  rw [restrictToSubspace_def, coeff_sum_monomialC]
  simp only [Finset.sum_ite_eq', Finset.mem_filter, mem_polySupport_iff]
  by_cases hu : u ∈ subspaceGrid S <;> by_cases hfu : f.coeff u = 0 <;> simp [hu, hfu]
@[simp] lemma polySupport_restrictToSubspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) : polySupport (restrictToSubspace S f) =
      @Finset.filter _ (· ∈ subspaceGrid S) (Classical.decPred _) (polySupport f) := by
  classical ext u; simp [mem_polySupport_iff, restrictToSubspace_apply, and_comm]
lemma isSubspaceFiber_restrictToSubspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) : IsSubspaceFiber S (restrictToSubspace S f) := by
  classical
  intro u hu; rw [Finset.mem_coe, polySupport_restrictToSubspace, Finset.mem_filter] at hu
  exact hu.2
@[simp] lemma restrictToSubspace_eq_self_iff {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {f : LaurentPolyC d} : restrictToSubspace S f = f ↔ IsSubspaceFiber S f := by
  classical
  refine ⟨fun h ↦ h ▸ isSubspaceFiber_restrictToSubspace S f, fun hf ↦ ?_⟩
  ext u; rw [restrictToSubspace_apply]; split_ifs with hu; · rfl
  symm; by_contra hne; exact hu (hf (by simpa [mem_polySupport_iff] using hne))
@[simp] lemma restrictToSubspace_zero (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    restrictToSubspace S 0 = 0 := by ext u; simp [restrictToSubspace_apply]
@[simp] lemma restrictToSubspace_one (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    restrictToSubspace S 1 = 1 := by
  ext u; rw [restrictToSubspace_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  by_cases hu : u = 0; · subst hu; simp
  have h0u : (0 : Grid d) ≠ u := Ne.symm hu; simp [h0u]
@[simp] lemma restrictToSubspace_add (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f g : LaurentPolyC d) :
    restrictToSubspace S (f + g) = restrictToSubspace S f + restrictToSubspace S g := by
  classical
  ext u; simp only [restrictToSubspace_apply, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply]; split_ifs <;> ring
@[simp] lemma restrictToSubspace_neg (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) : restrictToSubspace S (-f) = -restrictToSubspace S f := by
  classical
  ext u; simp only [restrictToSubspace_apply, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
    Pi.neg_apply]; split_ifs <;> ring
@[simp] lemma restrictToSubspace_sub (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f g : LaurentPolyC d) :
    restrictToSubspace S (f - g) = restrictToSubspace S f - restrictToSubspace S g := by
  classical
  ext u; simp only [restrictToSubspace_apply, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
    Pi.sub_apply]; split_ifs <;> ring

private lemma restrictToSubspace_single (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (v : Grid d) (a : ℂ) : restrictToSubspace S (AddMonoidAlgebra.single v a) =
      @ite (LaurentPolyC d) (v ∈ subspaceGrid S) (Classical.dec _)
        (AddMonoidAlgebra.single v a) 0 := by
  classical
  ext u; simp only [restrictToSubspace_apply, apply_ite (fun p : LaurentPolyC d ↦ p.coeff u),
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, AddMonoidAlgebra.coeff_zero]
  by_cases hu : u ∈ subspaceGrid S <;> by_cases hv : v ∈ subspaceGrid S <;>
    by_cases hvu : v = u <;> subst_vars <;> simp_all

private lemma restrict_mul_restrict_left (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (h g : LaurentPolyC d) : restrictToSubspace S (restrictToSubspace S h * g) =
      restrictToSubspace S h * restrictToSubspace S g := by
  classical
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
  | single v a =>
    rw [restrictToSubspace_single]; split_ifs with hv
    · induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
      | single w b =>
        rw [AddMonoidAlgebra.single_mul_single, restrictToSubspace_single,
          restrictToSubspace_single, add_mem_subspaceGrid_iff_right hv]
        split_ifs <;> simp [AddMonoidAlgebra.single_mul_single]
    · simp

/-- Multiplying on the left by an $S$-fiber commutes with restriction to $S$. -/
theorem restrictToSubspace_mul_of_isSubspaceFiber {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {h : LaurentPolyC d} (hh : IsSubspaceFiber S h) (g : LaurentPolyC d) :
    restrictToSubspace S (h * g) = h * restrictToSubspace S g := by
  have hEq := restrict_mul_restrict_left S h g
  rwa [restrictToSubspace_eq_self_iff.mpr hh] at hEq

lemma isSubspaceFiber_zero (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsSubspaceFiber S 0 := by rw [← restrictToSubspace_eq_self_iff, restrictToSubspace_zero]
lemma isSubspaceFiber_one (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    IsSubspaceFiber S 1 := by rw [← restrictToSubspace_eq_self_iff, restrictToSubspace_one]
lemma IsSubspaceFiber.add {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f g : LaurentPolyC d}
    (hf : IsSubspaceFiber S f) (hg : IsSubspaceFiber S g) : IsSubspaceFiber S (f + g) := by
  rw [← restrictToSubspace_eq_self_iff] at hf hg ⊢; rw [restrictToSubspace_add, hf, hg]
lemma IsSubspaceFiber.neg {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f : LaurentPolyC d}
    (hf : IsSubspaceFiber S f) : IsSubspaceFiber S (-f) := by
  rw [← restrictToSubspace_eq_self_iff] at hf ⊢; rw [restrictToSubspace_neg, hf]
lemma IsSubspaceFiber.sub {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f g : LaurentPolyC d}
    (hf : IsSubspaceFiber S f) (hg : IsSubspaceFiber S g) : IsSubspaceFiber S (f - g) := by
  rw [← restrictToSubspace_eq_self_iff] at hf hg ⊢; rw [restrictToSubspace_sub, hf, hg]
lemma IsSubspaceFiber.mul {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f g : LaurentPolyC d}
    (hf : IsSubspaceFiber S f) (hg : IsSubspaceFiber S g) : IsSubspaceFiber S (f * g) := by
  rw [← restrictToSubspace_eq_self_iff] at hg ⊢
  rw [restrictToSubspace_mul_of_isSubspaceFiber hf, hg]

/-- The subring $\{f \mid \mathrm{Supp}(f) \subseteq S\}$ of $S$-fibers in
$\mathbb{C}[\vec{x}^{\pm 1}]$. -/
noncomputable def subspaceFiberSubring (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    Subring (LaurentPolyC d) where
  carrier := {f : LaurentPolyC d | IsSubspaceFiber S f}
  mul_mem' hf hg := hf.mul hg
  one_mem' := isSubspaceFiber_one S
  add_mem' hf hg := hf.add hg
  zero_mem' := isSubspaceFiber_zero S
  neg_mem' hf := hf.neg
@[simp, grind =] lemma mem_subspaceFiberSubring_iff {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {f : LaurentPolyC d} : f ∈ subspaceFiberSubring S ↔ IsSubspaceFiber S f := by rfl

/-- The set $I \restriction S = \{f \restriction S \mid f \in I\}$ of $S$-fibers of an ideal
$I$. -/
noncomputable def restrictIdealToSubspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (I : Ideal (LaurentPolyC d)) : Set (LaurentPolyC d) :=
  restrictToSubspace S '' (I : Set (LaurentPolyC d))
lemma restrictIdealToSubspace_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (I : Ideal (LaurentPolyC d)) :
    restrictIdealToSubspace S I = restrictToSubspace S '' (I : Set (LaurentPolyC d)) := by rfl
@[simp, grind =] lemma mem_restrictIdealToSubspace_iff
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {I : Ideal (LaurentPolyC d)}
    {g : LaurentPolyC d} :
    g ∈ restrictIdealToSubspace S I ↔ ∃ f ∈ I, restrictToSubspace S f = g := by rfl

/-- The set $I \restriction S$ packaged as an ideal of the ring `subspaceFiberSubring S` of
$S$-fibers. -/
noncomputable def restrictIdealAsFiberIdeal (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (I : Ideal (LaurentPolyC d)) : Ideal (subspaceFiberSubring S) where
  carrier := {g : subspaceFiberSubring S | (g : LaurentPolyC d) ∈ restrictIdealToSubspace S I}
  zero_mem' := ⟨0, I.zero_mem, restrictToSubspace_zero S⟩
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, hEq₁⟩ ⟨f₂, hf₂, hEq₂⟩
    exact ⟨f₁ + f₂, I.add_mem hf₁ hf₂, by simp [restrictToSubspace_add, hEq₁, hEq₂]⟩
  smul_mem' := by
    rintro h g ⟨f, hf, hEq⟩
    exact ⟨(h : LaurentPolyC d) * f, I.mul_mem_left _ hf, by
      change restrictToSubspace S ((h : LaurentPolyC d) * f) =
        (h : LaurentPolyC d) * (g : LaurentPolyC d)
      rw [restrictToSubspace_mul_of_isSubspaceFiber h.2, hEq]⟩
@[simp, grind =] lemma mem_restrictIdealAsFiberIdeal_iff
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {I : Ideal (LaurentPolyC d)}
    {g : subspaceFiberSubring S} :
    g ∈ restrictIdealAsFiberIdeal S I ↔
      (g : LaurentPolyC d) ∈ restrictIdealToSubspace S I := by rfl

/-- `restrictIdealAsFiberIdeal S I` is the whole $S$-fiber ring iff $1 \in I \restriction S$. -/
theorem restrictIdealAsFiberIdeal_eq_top_iff (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (I : Ideal (LaurentPolyC d)) :
    restrictIdealAsFiberIdeal S I = ⊤ ↔ (1 : LaurentPolyC d) ∈ restrictIdealToSubspace S I := by
  rw [Ideal.eq_top_iff_one, mem_restrictIdealAsFiberIdeal_iff, OneMemClass.coe_one]

/-- Translated $S$-fiber slice $(\vec{x}^{\vec{u}} f(\vec{x})) \restriction S$. -/
noncomputable def sliceFiber (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d)
    (u : Grid d) : LaurentPolyC d := restrictToSubspace S (uMonomialC d u * f)
lemma sliceFiber_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d)
    (u : Grid d) : sliceFiber S f u = restrictToSubspace S (uMonomialC d u * f) := by rfl
@[simp, grind =] lemma sliceFiber_apply (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (f : LaurentPolyC d) (u v : Grid d) : (sliceFiber S f u).coeff v =
      @ite ℂ (v ∈ subspaceGrid S) (Classical.dec _) (f.coeff (v - u)) 0 := by
  rw [sliceFiber_def, restrictToSubspace_apply, coeff_uMonomialC_mul]
lemma sliceFiber_mem_restrictIdealToSubspace (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {I : Ideal (LaurentPolyC d)} {f : LaurentPolyC d} (hf : f ∈ I) (u : Grid d) :
    sliceFiber S f u ∈ restrictIdealToSubspace S I :=
  ⟨uMonomialC d u * f, I.mul_mem_left _ hf, sliceFiber_def S f u ▸ rfl⟩

private lemma polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d) :
    ↑(polySupport f) ∩ subspaceGrid S = {0} ↔
      f.coeff 0 ≠ 0 ∧ ∀ z ∈ subspaceGrid S, z ≠ 0 → f.coeff z = 0 := by
  rw [Set.ext_iff]
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_polySupport_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨((h 0).mpr rfl).1, fun z hzS hz0 ↦ ?_⟩, fun ⟨hf0, hfz⟩ z ↦ ?_⟩
  · by_contra hfz; exact hz0 ((h z).mp ⟨hfz, hzS⟩)
  · refine ⟨fun ⟨hfz', hzS⟩ ↦ by_contra fun hz0 ↦ hfz' (hfz z hzS hz0), ?_⟩
    rintro rfl; exact ⟨hf0, zero_mem_subspaceGrid S⟩

/-- Criterion for $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$ via $f \restriction S = c \ne 0$. -/
theorem polySupport_inter_subspaceGrid_eq_singleton_zero_iff
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (f : LaurentPolyC d) :
    ↑(polySupport f) ∩ subspaceGrid S = {0} ↔
      ∃ c : ℂ, c ≠ 0 ∧ restrictToSubspace S f = monomialC d 0 c := by
  classical
  rw [polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff]
  refine ⟨fun ⟨hf0, hfz⟩ ↦ ⟨f.coeff 0, hf0, ?_⟩, fun ⟨c, hc, hEq⟩ ↦ ⟨?_, fun z hzS hz0 ↦ ?_⟩⟩
  · ext z; rw [restrictToSubspace_apply, coeff_monomialC]
    by_cases hz0 : z = 0; · subst hz0; simp
    have h0z : (0 : Grid d) ≠ z := Ne.symm hz0
    simp only [h0z, ↓reduceIte, ite_eq_right_iff]; exact fun hzS ↦ hfz z hzS hz0
  · have h0 := congrArg (fun p : LaurentPolyC d ↦ p.coeff 0) hEq
    simp only [restrictToSubspace_apply, zero_mem_subspaceGrid, ↓reduceIte, coeff_monomialC] at h0
    exact h0 ▸ hc
  · have hz := congrArg (fun p : LaurentPolyC d ↦ p.coeff z) hEq
    have h0z : (0 : Grid d) ≠ z := Ne.symm hz0
    simpa [restrictToSubspace_apply, hzS, coeff_monomialC, h0z] using hz

/-- $1 \in I \restriction S$ iff some $f \in I$ has $\mathrm{Supp}(f) \cap S = \{\vec{0}\}$. -/
theorem one_mem_restrictIdealToSubspace_iff (S : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (I : Ideal (LaurentPolyC d)) : (1 : LaurentPolyC d) ∈ restrictIdealToSubspace S I ↔
      ∃ f ∈ I, ↑(polySupport f) ∩ subspaceGrid S = {0} := by
  rw [mem_restrictIdealToSubspace_iff]
  refine ⟨fun ⟨f, hfI, hf1⟩ ↦ ⟨f, hfI,
    (polySupport_inter_subspaceGrid_eq_singleton_zero_iff S f).mpr ⟨1, one_ne_zero,
      by simpa [monomialC_zero_one] using hf1⟩⟩, ?_⟩
  rintro ⟨f, hfI, hf⟩
  rcases (polySupport_inter_subspaceGrid_eq_singleton_zero_iff S f).mp hf with ⟨c, hc, hEq⟩
  refine ⟨monomialC d 0 c⁻¹ * f, I.mul_mem_left _ hfI, ?_⟩
  have hfib : IsSubspaceFiber S (monomialC d 0 c⁻¹) := by
    intro u hu; have hu0 : (0 : Grid d) = u ∧ c⁻¹ ≠ 0 := by simpa [mem_polySupport_iff] using hu
    rw [← hu0.1]; exact zero_mem_subspaceGrid S
  rw [restrictToSubspace_mul_of_isSubspaceFiber hfib, hEq]
  change AddMonoidAlgebra.single (0 : Grid d) c⁻¹ * AddMonoidAlgebra.single (0 : Grid d) c = 1
  rw [AddMonoidAlgebra.single_mul_single, add_zero, inv_mul_cancel₀ hc, AddMonoidAlgebra.one_def]

lemma inner_gridToEuclidean (u : EuclideanSpace ℝ (Fin d)) (z : Grid d) :
    inner ℝ u (gridToEuclidean z) = ∑ i : Fin d, u i * (z i : ℝ) := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

lemma mem_subspaceGrid_orthogonalHyperplane_iff {u : EuclideanSpace ℝ (Fin d)} {z : Grid d} :
    z ∈ subspaceGrid (orthogonalHyperplane u) ↔ ∑ i : Fin d, u i * (z i : ℝ) = 0 := by
  rw [mem_subspaceGrid_iff, mem_orthogonalHyperplane_iff, inner_gridToEuclidean]

private lemma coeff_sum_uMonomialC_mul_tileCharPoly {α : Type*} (s : Finset α) (g : α → Grid d)
    (D : Finset (Grid d)) (z : Grid d) :
    ((∑ x ∈ s, uMonomialC d (g x)) * tileCharPoly D).coeff z =
      ∑ x ∈ s, if z - g x ∈ D then (1 : ℂ) else 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hxs ih =>
    rw [Finset.sum_cons, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih,
      coeff_uMonomialC_mul, coeff_tileCharPoly, Finset.sum_cons]

/-- A point $\vec{v}_0 \in D$ with unique $\langle \vec{u}, \vec{v}_0 \rangle$ yields
$f \in (f_D)$ with $\mathrm{Supp}(f) \cap \langle \vec{u} \rangle^\perp = \{\vec{0}\}$. -/
theorem exists_mem_span_tileCharPoly_inter_eq_zero_of_unique_inner {D : Finset (Grid d)}
    {u : EuclideanSpace ℝ (Fin d)} {v₀ : Grid d} (hv₀ : v₀ ∈ D)
    (huniq : ∀ w ∈ D, ∑ i : Fin d, u i * (w i : ℝ) = ∑ i : Fin d, u i * (v₀ i : ℝ) → w = v₀) :
    ∃ f ∈ Ideal.span {tileCharPoly D},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  refine ⟨uMonomialC d (-v₀) * tileCharPoly D,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  rw [polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff]
  refine ⟨by simp [coeff_uMonomialC_mul, hv₀], fun z hzS hz0 ↦ ?_⟩
  rw [coeff_uMonomialC_mul, sub_neg_eq_add, coeff_tileCharPoly, ite_eq_right_iff]
  intro hmem; rw [mem_subspaceGrid_iff, mem_orthogonalHyperplane_iff] at hzS
  have hsum : ∑ i : Fin d, u i * ((z + v₀) i : ℝ) = ∑ i : Fin d, u i * (v₀ i : ℝ) := by
    rw [← inner_gridToEuclidean, ← inner_gridToEuclidean, gridToEuclidean_add, inner_add_right,
      hzS, zero_add]
  exact False.elim (hz0 (by simpa using huniq (z + v₀) hmem hsum))

/-! ### Missing-corner parallelepiped fibers -/

/-- Upper corner vector $(n_1, n_2, n_3) \in \mathbb{Z}^3$. -/
def boxCorner3D (n₁ n₂ n₃ : ℕ) : Grid 3 := ![(n₁ : ℤ), (n₂ : ℤ), (n₃ : ℤ)]
lemma boxCorner3D_def (n₁ n₂ n₃ : ℕ) :
    boxCorner3D n₁ n₂ n₃ = ![(n₁ : ℤ), (n₂ : ℤ), (n₃ : ℤ)] := by rfl

/-- Full integer box $\{1, \dots, n_1\} \times \{1, \dots, n_2\} \times \{1, \dots, n_3\}$. -/
def fullBox3D (n₁ n₂ n₃ : ℕ) : Finset (Grid 3) :=
  Fintype.piFinset (![Finset.Icc (1 : ℤ) n₁, Finset.Icc (1 : ℤ) n₂, Finset.Icc (1 : ℤ) n₃])
lemma fullBox3D_def (n₁ n₂ n₃ : ℕ) : fullBox3D n₁ n₂ n₃ =
    Fintype.piFinset
      (![Finset.Icc (1 : ℤ) n₁, Finset.Icc (1 : ℤ) n₂, Finset.Icc (1 : ℤ) n₃]) := by rfl
@[simp, grind =] lemma mem_fullBox3D_iff {n₁ n₂ n₃ : ℕ} {v : Grid 3} :
    v ∈ fullBox3D n₁ n₂ n₃ ↔ ∀ i : Fin 3, 1 ≤ v i ∧ v i ≤ boxCorner3D n₁ n₂ n₃ i := by
  simp only [fullBox3D_def, boxCorner3D_def, Fintype.mem_piFinset]
  exact forall_congr' fun i ↦ by fin_cases i <;> simp

/-- The $n_1 \times n_2 \times n_3$ integer box missing the corner $(n_1, n_2, n_3)$. -/
def missingCornerBox (n₁ n₂ n₃ : ℕ) : Finset (Grid 3) :=
  (fullBox3D n₁ n₂ n₃).erase (boxCorner3D n₁ n₂ n₃)
lemma missingCornerBox_def (n₁ n₂ n₃ : ℕ) :
    missingCornerBox n₁ n₂ n₃ = (fullBox3D n₁ n₂ n₃).erase (boxCorner3D n₁ n₂ n₃) := by rfl
@[simp, grind =] lemma mem_missingCornerBox_iff {n₁ n₂ n₃ : ℕ} {v : Grid 3} :
    v ∈ missingCornerBox n₁ n₂ n₃ ↔ v ≠ boxCorner3D n₁ n₂ n₃ ∧ v ∈ fullBox3D n₁ n₂ n₃ := by
  rw [missingCornerBox_def, Finset.mem_erase]

private lemma two_le_boxCorner {n₁ n₂ n₃ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    (i : Fin 3) : 2 ≤ boxCorner3D n₁ n₂ n₃ i := by
  fin_cases i <;> simp [boxCorner3D_def] <;> omega

private lemma fin3_cases {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (i : Fin 3) : i = i₀ ∨ i = i₁ ∨ i = i₂ := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i <;>
    first | contradiction | decide

private lemma forall_fin3 {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {P : Fin 3 → Prop} (h0 : P i₀) (h1 : P i₁) (h2 : P i₂) (i : Fin 3) : P i := by
  rcases fin3_cases h01 h02 h12 i with rfl | rfl | rfl <;> assumption

private lemma sum_fin3 {M : Type*} [AddCommMonoid M] {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁)
    (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (f : Fin 3 → M) : ∑ i : Fin 3, f i = f i₀ + f i₁ + f i₂ := by
  have huniv : ({i₀, i₁, i₂} : Finset (Fin 3)) = Finset.univ := by
    ext i; simp [fin3_cases h01 h02 h12 i]
  rw [← huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, add_assoc]

private lemma grid3_ext {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {v w : Grid 3} : v = w ↔ v i₀ = w i₀ ∧ v i₁ = w i₁ ∧ v i₂ = w i₂ :=
  ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ funext (forall_fin3 h01 h02 h12 h0 h1 h2)⟩

private lemma sign_term_nonneg {a b : ℝ} {n w : ℤ} (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    0 ≤ a * b * ((w : ℝ) - ((if 0 < a * b then 1 else n : ℤ) : ℝ)) := by
  have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hwn' : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  split_ifs with hpos <;> push_cast <;> nlinarith

private lemma eq_of_sign_term_zero {a b : ℝ} {n w : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h0 : a * b * ((w : ℝ) - ((if 0 < a * b then 1 else n : ℤ) : ℝ)) = 0) :
    w = (if 0 < a * b then 1 else n) :=
  by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero ha hb))

private lemma missingCorner_all_ne {n₁ n₂ n₃ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    {u : EuclideanSpace ℝ (Fin 3)} (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 ≠ 0) :
    ∃ f ∈ Ideal.span {tileCharPoly (missingCornerBox n₁ n₂ n₃)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  have hN := two_le_boxCorner hn₁ hn₂ hn₃; let N := boxCorner3D n₁ n₂ n₃
  let y₁ : ℤ := if 0 < u 0 * u 1 then 1 else N 1; let y₂ : ℤ := if 0 < u 0 * u 2 then 1 else N 2
  let v₀ : Grid 3 := ![1, y₁, y₂]
  have hv₀0 : v₀ 0 = 1 := rfl; have hv₀1 : v₀ 1 = y₁ := rfl; have hv₀2 : v₀ 2 = y₂ := rfl
  refine exists_mem_span_tileCharPoly_inter_eq_zero_of_unique_inner (v₀ := v₀) ?_ ?_
  · rw [mem_missingCornerBox_iff, mem_fullBox3D_iff]
    refine ⟨fun h ↦ by have := congrFun h 0; dsimp [v₀] at this; have := hN 0; omega, fun i ↦ ?_⟩
    fin_cases i <;> dsimp [v₀, y₁, y₂, N] <;> try split_ifs
    all_goals (have := hN 0; have := hN 1; have := hN 2; omega)
  · intro w hw hEq; rw [mem_missingCornerBox_iff, mem_fullBox3D_iff] at hw
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hv₀0, hv₀1, hv₀2, Int.cast_one, mul_one] at hEq
    have hmul : u 0 * u 0 * ((w 0 : ℝ) - 1) + u 0 * u 1 * ((w 1 : ℝ) - (y₁ : ℝ)) +
        u 0 * u 2 * ((w 2 : ℝ) - (y₂ : ℝ)) = 0 := by linear_combination u 0 * hEq
    have ht0 : 0 ≤ u 0 * u 0 * ((w 0 : ℝ) - 1) :=
      mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (hw.2 0).1))
    have ht1 : 0 ≤ u 0 * u 1 * ((w 1 : ℝ) - (y₁ : ℝ)) := sign_term_nonneg (hw.2 1).1 (hw.2 1).2
    have ht2 : 0 ≤ u 0 * u 2 * ((w 2 : ℝ) - (y₂ : ℝ)) := sign_term_nonneg (hw.2 2).1 (hw.2 2).2
    have hw0 : w 0 = 1 := by
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp
        (by linarith : u 0 * u 0 * ((w 0 : ℝ) - 1) = 0)).resolve_left (mul_ne_zero hu0 hu0))
    have hw1 : w 1 = y₁ := eq_of_sign_term_zero hu0 hu1
      (by linarith : u 0 * u 1 * ((w 1 : ℝ) - (y₁ : ℝ)) = 0)
    have hw2 : w 2 = y₂ := eq_of_sign_term_zero hu0 hu2
      (by linarith : u 0 * u 2 * ((w 2 : ℝ) - (y₂ : ℝ)) = 0)
    ext i; fin_cases i <;> [exact hw0; exact hw1; exact hw2]

private lemma missingCorner_two_zero {n₁ n₂ n₃ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    {u : EuclideanSpace ℝ (Fin 3)} {i₀ i₁ i₂ : Fin 3} (hu0 : u i₀ ≠ 0) (hu1 : u i₁ = 0)
    (hu2 : u i₂ = 0) (h01 : i₀ ≠ i₁ := by decide) (h02 : i₀ ≠ i₂ := by decide)
    (h12 : i₁ ≠ i₂ := by decide) :
    ∃ f ∈ Ideal.span {tileCharPoly (missingCornerBox n₁ n₂ n₃)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  have hN := two_le_boxCorner hn₁ hn₂ hn₃; let N := boxCorner3D n₁ n₂ n₃
  let v₀ : Grid 3 := Function.update N i₀ 1; let D := missingCornerBox n₁ n₂ n₃
  refine ⟨(uMonomialC 3 (-v₀) - uMonomialC 3 (-N)) * tileCharPoly D,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  rw [polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff]
  have hv₀D : v₀ ∈ D := by
    rw [mem_missingCornerBox_iff, mem_fullBox3D_iff]
    refine ⟨fun h ↦ by have := congrFun h i₀; simp [v₀] at this; have := hN i₀; omega, fun i ↦ ?_⟩
    by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [v₀, N, *] <;> have := hN i <;> omega
  have hND : N ∉ D := by simp [D, N]
  refine ⟨by simp [sub_mul, coeff_uMonomialC_mul, hv₀D, hND], fun z hzS hz0 ↦ ?_⟩
  rw [mem_subspaceGrid_orthogonalHyperplane_iff, sum_fin3 h01 h02 h12, hu1, hu2] at hzS
  have hzi₀ : z i₀ = 0 := by
    exact_mod_cast (mul_eq_zero.mp (by linarith : u i₀ * (z i₀ : ℝ) = 0)).resolve_left hu0
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_uMonomialC_mul,
    coeff_uMonomialC_mul, sub_neg_eq_add, sub_neg_eq_add, coeff_tileCharPoly, coeff_tileCharPoly,
    sub_eq_zero]
  have hiff : z + v₀ ∈ D ↔ z + N ∈ D := by
    dsimp only [D]
    rw [mem_missingCornerBox_iff, mem_missingCornerBox_iff, mem_fullBox3D_iff, mem_fullBox3D_iff]
    have hzv₀_ne : z + v₀ ≠ N := by
      intro h; have := congrFun h i₀; simp [v₀, N, hzi₀] at this; have := hN i₀; omega
    have hzN_ne : z + N ≠ N := fun h ↦ hz0 (by simpa [N] using h)
    refine and_congr ⟨fun _ ↦ hzN_ne, fun _ ↦ hzv₀_ne⟩ (forall_congr' (forall_fin3 h01 h02 h12 ?_
      (by simp [v₀, N, h01.symm]) (by simp [v₀, N, h02.symm])))
    simp only [Pi.add_apply, v₀, N, Function.update_self, hzi₀, zero_add]; have := hN i₀; omega
  simp [hiff]

private lemma missingCorner_one_zero {n₁ n₂ n₃ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃)
    {u : EuclideanSpace ℝ (Fin 3)} {i₀ i₁ i₂ : Fin 3} (hu0 : u i₀ ≠ 0) (hu1 : u i₁ ≠ 0)
    (hu2 : u i₂ = 0) (h01 : i₀ ≠ i₁ := by decide) (h02 : i₀ ≠ i₂ := by decide)
    (h12 : i₁ ≠ i₂ := by decide) :
    ∃ f ∈ Ideal.span {tileCharPoly (missingCornerBox n₁ n₂ n₃)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  classical
  have hN := two_le_boxCorner hn₁ hn₂ hn₃
  let N := boxCorner3D n₁ n₂ n₃; let B := fullBox3D n₁ n₂ n₃; let D := missingCornerBox n₁ n₂ n₃
  let y₀ : ℤ := if 0 < u i₀ * u i₁ then 1 else N i₁
  let v₀ : Grid 3 := Function.update (Function.update N i₀ 1) i₁ y₀
  have hy₀_bounds : 1 ≤ y₀ ∧ y₀ ≤ N i₁ := by
    dsimp only [y₀, N]; split_ifs <;> have := hN i₁ <;> omega
  have hxy_uniq (x y : ℤ) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hyn : y ≤ N i₁)
      (hEq : u i₀ * (x : ℝ) + u i₁ * (y : ℝ) = u i₀ * 1 + u i₁ * (y₀ : ℝ)) : x = 1 ∧ y = y₀ := by
    have hmul : u i₀ * u i₀ * ((x : ℝ) - 1) + u i₀ * u i₁ * ((y : ℝ) - (y₀ : ℝ)) = 0 := by
      linear_combination u i₀ * hEq
    have ht0 : 0 ≤ u i₀ * u i₀ * ((x : ℝ) - 1) :=
      mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hx1))
    have ht1 : 0 ≤ u i₀ * u i₁ * ((y : ℝ) - (y₀ : ℝ)) := sign_term_nonneg hy1 hyn
    have hx := (mul_eq_zero.mp (by linarith : u i₀ * u i₀ * ((x : ℝ) - 1) = 0)).resolve_left
      (mul_ne_zero hu0 hu0)
    exact ⟨by exact_mod_cast sub_eq_zero.mp hx, eq_of_sign_term_zero hu0 hu1 (by linarith)⟩
  let Q : Finset (Grid 3) := B.filter fun v ↦
    v i₂ = N i₂ ∧ u i₀ * (v i₀ : ℝ) + u i₁ * (v i₁ : ℝ) = u i₀ * (N i₀ : ℝ) + u i₁ * (N i₁ : ℝ)
  let P : LaurentPolyC 3 := (∑ v ∈ Q, uMonomialC 3 (v - N - v₀)) - uMonomialC 3 (-N)
  refine ⟨P * tileCharPoly D,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  rw [polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff]
  have hcoeff (z : Grid 3) (hzS : z ∈ subspaceGrid (orthogonalHyperplane u)) :
      (P * tileCharPoly D).coeff z = if z = 0 then 1 else 0 := by
    rw [mem_subspaceGrid_orthogonalHyperplane_iff, sum_fin3 h01 h02 h12, hu2, zero_mul,
      add_zero] at hzS
    dsimp only [P]; rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      coeff_sum_uMonomialC_mul_tileCharPoly, coeff_uMonomialC_mul, sub_neg_eq_add,
      coeff_tileCharPoly]
    let v_z : Grid 3 := Function.update (z + N) i₂ (N i₂)
    have hvzQ (hzNB : z + N ∈ B) : v_z ∈ Q := by
      dsimp only [Q, B] at hzNB ⊢; rw [mem_fullBox3D_iff] at hzNB
      rw [Finset.mem_filter, mem_fullBox3D_iff]
      refine ⟨forall_fin3 h01 h02 h12 (by simpa [v_z, h02] using hzNB i₀)
        (by simpa [v_z, h12] using hzNB i₁)
        (by simp only [v_z, N, Function.update_self]; have := hN i₂; omega), by simp [v_z], ?_⟩
      simp only [v_z, Function.update_of_ne h02, Function.update_of_ne h12, Pi.add_apply]
      push_cast; linarith
    have hterm (v : Grid 3) (hv : v ∈ Q) : z - (v - N - v₀) ∈ D ↔ v = v_z ∧ z + N ∈ B := by
      dsimp only [Q, D, B] at hv ⊢; rw [Finset.mem_filter, mem_fullBox3D_iff] at hv
      rw [mem_missingCornerBox_iff, mem_fullBox3D_iff, mem_fullBox3D_iff]
      rcases hv with ⟨hvB, hvi₂, hv_in⟩
      have hw0 : (z - (v - N - v₀)) i₀ = z i₀ - v i₀ + N i₀ + 1 := by simp [v₀, h01]; ring
      have hw1 : (z - (v - N - v₀)) i₁ = z i₁ - v i₁ + N i₁ + y₀ := by simp [v₀]; ring
      have hw2 : (z - (v - N - v₀)) i₂ = z i₂ + N i₂ := by simp [v₀, hvi₂, h02.symm, h12.symm]
      refine ⟨fun ⟨_, hwB⟩ ↦ ?_, ?_⟩
      · have hEq : u i₀ * ((z - (v - N - v₀)) i₀ : ℝ) + u i₁ * ((z - (v - N - v₀)) i₁ : ℝ) =
            u i₀ * 1 + u i₁ * (y₀ : ℝ) := by rw [hw0, hw1]; push_cast; linarith
        have hxy := hxy_uniq _ _ (hwB i₀).1 (hwB i₁).1 (hwB i₁).2 hEq; rw [hw0, hw1] at hxy
        have hv_eq : v = v_z := (grid3_ext h01 h02 h12).mpr
          ⟨by simp [v_z, h02]; omega, by simp [v_z, h12]; omega, by simp [v_z, hvi₂]⟩
        exact ⟨hv_eq, forall_fin3 h01 h02 h12 (by simpa [hv_eq, v_z, h02] using hvB i₀)
          (by simpa [hv_eq, v_z, h12] using hvB i₁) (by simpa [hw2] using hwB i₂)⟩
      · rintro ⟨rfl, hzNB⟩
        have hw0' : (z - (v_z - N - v₀)) i₀ = 1 := by rw [hw0]; simp [v_z, h02]
        have hw1' : (z - (v_z - N - v₀)) i₁ = y₀ := by rw [hw1]; simp [v_z, h12]
        exact ⟨fun hEq ↦ by have := hw0' ▸ congrFun hEq i₀; have := hN i₀; omega,
          forall_fin3 h01 h02 h12 (by rw [hw0']; have := hN i₀; omega)
            (by rw [hw1']; exact hy₀_bounds) (by rw [hw2]; exact hzNB i₂)⟩
    have hsum_Q : (∑ v ∈ Q, if z - (v - N - v₀) ∈ D then (1 : ℂ) else 0) =
        if z + N ∈ B then 1 else 0 := by
      trans ∑ v ∈ Q, if v = v_z ∧ z + N ∈ B then (1 : ℂ) else 0
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [hterm v hv]
      · by_cases hB : z + N ∈ B <;> [simp [hB, hvzQ hB]; simp [hB]]
    rw [hsum_Q]; simp only [D, B, N, mem_missingCornerBox_iff]
    have h0box : boxCorner3D n₁ n₂ n₃ ∈ fullBox3D n₁ n₂ n₃ :=
      mem_fullBox3D_iff.mpr fun i ↦ by have := hN i; omega
    have hne_iff : z + boxCorner3D n₁ n₂ n₃ ≠ boxCorner3D n₁ n₂ n₃ ↔ z ≠ 0 :=
      not_congr ⟨fun h ↦ by simpa using h, fun h ↦ by simp [h]⟩
    by_cases hz : z = 0; · subst hz; simp [h0box]
    by_cases hbox : z + boxCorner3D n₁ n₂ n₃ ∈ fullBox3D n₁ n₂ n₃ <;> simp [hz, hbox, hne_iff]
  exact ⟨by rw [hcoeff 0 (zero_mem_subspaceGrid _)]; simp,
    fun z hzS hz0 ↦ by rw [hcoeff z hzS]; simp [hz0]⟩

/-- For $n_1, n_2, n_3 \ge 2$ and every $\vec{u} \neq \vec{0}$ in $\mathbb{R}^3$, $(f_D)$ of
`missingCornerBox` contains $f$ with
$\mathrm{Supp}(f) \cap \langle \vec{u} \rangle^\perp = \{\vec{0}\}$. -/
theorem exists_mem_span_tileCharPoly_missingCornerBox_inter_eq_zero {n₁ n₂ n₃ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∃ f ∈ Ideal.span {tileCharPoly (missingCornerBox n₁ n₂ n₃)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> by_cases h2 : u 2 = 0 <;>
    [ (exfalso; apply hu; ext i; fin_cases i <;> assumption);
      exact missingCorner_two_zero hn₁ hn₂ hn₃ h2 h0 h1;
      exact missingCorner_two_zero hn₁ hn₂ hn₃ h1 h0 h2;
      exact missingCorner_one_zero hn₁ hn₂ hn₃ h1 h2 h0;
      exact missingCorner_two_zero hn₁ hn₂ hn₃ h0 h1 h2;
      exact missingCorner_one_zero hn₁ hn₂ hn₃ h0 h2 h1;
      exact missingCorner_one_zero hn₁ hn₂ hn₃ h0 h1 h2;
      exact missingCorner_all_ne hn₁ hn₂ hn₃ h0 h1 h2 ]

/-! ### Radius-two Lee sphere fibers along the all-ones direction -/

/-- The all-ones vector $(1, 1, \dots, 1) \in \mathbb{R}^d$. -/
noncomputable def allOnesEuclidean (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1)
lemma allOnesEuclidean_def (d : ℕ) :
    allOnesEuclidean d = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ 1) := by rfl
@[simp, grind =] lemma allOnesEuclidean_apply (i : Fin d) : allOnesEuclidean d i = 1 := by rfl
lemma allOnesEuclidean_ne_zero (hd : 0 < d) : allOnesEuclidean d ≠ 0 := by
  intro h; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h; simp at h0

private lemma intL1Norm_stdBasisInt (i : Fin d) :
    Combinatorics.Grid.intL1Norm (stdBasisInt d i) = 1 := by
  change Combinatorics.Grid.intL1Norm (Combinatorics.Grid.intAxisPoint d i 1) = 1; simp

private lemma intL1Norm_add_stdBasisInt (z : Grid d) (k : Fin d) :
    Combinatorics.Grid.intL1Norm (z + stdBasisInt d k) + (z k).natAbs =
      Combinatorics.Grid.intL1Norm z + (z k + 1).natAbs := by
  have h (i : Fin d) :
      ((z + stdBasisInt d k) i).natAbs + (if i = k then (z k).natAbs else 0) =
        (z i).natAbs + (if i = k then (z k + 1).natAbs else 0) := by
    by_cases hik : i = k <;> [subst hik; skip] <;> simp [stdBasisInt_apply, *, add_comm]
  simpa [Combinatorics.Grid.intL1Norm_def, Finset.sum_add_distrib] using
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ h i

/-- For $d \ge 2$ and $S = \langle (1, \dots, 1) \rangle^\perp$, $(f_{B_2^d})$ contains $f$ with
$\mathrm{Supp}(f) \cap S = \{\vec{0}\}$. -/
theorem exists_mem_span_tileCharPoly_leeSphere_two_allOnes_inter_eq_zero (hd : 2 ≤ d) :
    ∃ f ∈ Ideal.span {tileCharPoly (leeSphere d 2)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane (allOnesEuclidean d)) = {0} := by
  let D := leeSphere d 2
  let P : LaurentPolyC d := (∑ k : Fin d, uMonomialC d (-stdBasisInt d k)) - 1
  refine ⟨P * tileCharPoly D,
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  rw [polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff]
  have hcoeff (z : Grid d) : (P * tileCharPoly D).coeff z =
      (∑ k : Fin d,
        if Combinatorics.Grid.intL1Norm (z + stdBasisInt d k) ≤ 2 then (1 : ℂ) else 0) -
        (if Combinatorics.Grid.intL1Norm z ≤ 2 then 1 else 0) := by
    dsimp only [P]; rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
      Pi.sub_apply, coeff_sum_uMonomialC_mul_tileCharPoly, coeff_tileCharPoly]
    simp [D, sub_neg_eq_add]
  refine ⟨?_, fun z hzS hz0 ↦ ?_⟩
  · rw [hcoeff 0]; simp only [zero_add, intL1Norm_stdBasisInt, Nat.reduceLeDiff, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Combinatorics.Grid.intL1Norm_zero, Nat.zero_le]
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
  · rw [mem_subspaceGrid_orthogonalHyperplane_iff] at hzS
    have hsum_z : ∑ i : Fin d, z i = 0 := by
      exact_mod_cast (by simpa [allOnesEuclidean_apply] using hzS :
        ((∑ i : Fin d, z i : ℤ) : ℝ) = 0)
    have hdiff_sum :
        ∑ i : Fin d, (((z i).natAbs : ℤ) - z i) = (Combinatorics.Grid.intL1Norm z : ℤ) := by
      rw [Finset.sum_sub_distrib, hsum_z, sub_zero, Combinatorics.Grid.intL1Norm_def,
        Nat.cast_sum]
    have hterm_nonneg (i : Fin d) : 0 ≤ ((z i).natAbs : ℤ) - z i := by omega
    have hdist_even : (Combinatorics.Grid.intL1Norm z : ℤ) =
        2 * ∑ i : Fin d, (if z i < 0 then -z i else 0) := by
      rw [← hdiff_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
    have hdist_pos : 0 < Combinatorics.Grid.intL1Norm z :=
      Nat.pos_of_ne_zero (mt Combinatorics.Grid.intL1Norm_eq_zero_iff.mp hz0)
    rw [hcoeff z, sub_eq_zero]; by_cases hle2 : Combinatorics.Grid.intL1Norm z ≤ 2
    · have hdist2 : Combinatorics.Grid.intL1Norm z = 2 := by omega
      simp only [hle2, ↓reduceIte]
      have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, z k₀ < 0 := by
        by_contra hall; push Not at hall
        have hzero : (Combinatorics.Grid.intL1Norm z : ℤ) = 0 := by
          rw [hdist_even, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]; simp [not_lt.mpr (hall i)]
        omega
      have hk₀_uniq (k : Fin d) : z k < 0 ↔ k = k₀ := by
        refine ⟨fun hk ↦ ?_, fun h ↦ h ▸ hk₀⟩; by_contra hne
        have := Finset.add_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ k)
          (Finset.mem_univ k₀) hne; omega
      have hiff (k : Fin d) :
          Combinatorics.Grid.intL1Norm (z + stdBasisInt d k) ≤ 2 ↔ k = k₀ := by
        have := intL1Norm_add_stdBasisInt z k; rw [← hk₀_uniq k]; omega
      have hsum_eq : (∑ k : Fin d,
          if Combinatorics.Grid.intL1Norm (z + stdBasisInt d k) ≤ 2 then (1 : ℂ) else 0) =
          ∑ k : Fin d, if k = k₀ then (1 : ℂ) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ by simp [hiff k]
      rw [hsum_eq, Finset.sum_ite_eq']; simp
    · simp only [hle2, ↓reduceIte]; apply Finset.sum_eq_zero; intro k _
      have := intL1Norm_add_stdBasisInt z k
      have hnot : ¬ Combinatorics.Grid.intL1Norm (z + stdBasisInt d k) ≤ 2 := by omega
      simp [hnot]

/-! ### Radius-two three-dimensional Lee sphere fibers for all planes -/

private lemma coeff_add_mul_right (f g h : LaurentPolyC d) (z : Grid d) :
    ((f + g) * h).coeff z = (f * h).coeff z + (g * h).coeff z := by simp [add_mul]

private lemma coeff_sub_mul_right (f g h : LaurentPolyC d) (z : Grid d) :
    ((f - g) * h).coeff z = (f * h).coeff z - (g * h).coeff z := by simp [sub_mul]

private lemma leeSphere32_ordered {u : EuclideanSpace ℝ (Fin 3)} {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hge01 : |u i₁| ≤ |u i₀|)
    (hge12 : |u i₂| ≤ |u i₁|) (hpos0 : 0 < |u i₀|) :
    ∃ f ∈ Ideal.span {tileCharPoly (leeSphere 3 2)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  let D := leeSphere 3 2; let ε : Fin 3 → ℤ := fun i ↦ if 0 ≤ u i then 1 else -1
  have hε (i : Fin 3) : ε i = 1 ∨ ε i = -1 := by dsimp [ε]; split_ifs <;> simp
  have hε_mul (i : Fin 3) (x : ℤ) : u i * (x : ℝ) = |u i| * ((ε i * x : ℤ) : ℝ) := by
    dsimp [ε]; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;>
      push_cast <;> ring
  have hzero_iff (z : Grid 3) :
      z = 0 ↔ ε i₀ * z i₀ = 0 ∧ ε i₁ * z i₁ = 0 ∧ ε i₂ * z i₂ = 0 := by
    rw [grid3_ext h01 h02 h12]
    rcases hε i₀ with h0 | h0 <;> rcases hε i₁ with h1 | h1 <;> rcases hε i₂ with h2 | h2 <;>
      simp [h0, h1, h2]
  have hsub_iff (z : Grid 3) : z ∈ subspaceGrid (orthogonalHyperplane u) ↔
      |u i₀| * ((ε i₀ * z i₀ : ℤ) : ℝ) + |u i₁| * ((ε i₁ * z i₁ : ℤ) : ℝ) +
        |u i₂| * ((ε i₂ * z i₂ : ℤ) : ℝ) = 0 := by
    rw [mem_subspaceGrid_orthogonalHyperplane_iff, sum_fin3 h01 h02 h12, hε_mul i₀, hε_mul i₁,
      hε_mul i₂]
  let sh (a₀ a₁ a₂ : ℤ) : Grid 3 :=
    a₀ • (ε i₀ • stdBasisInt 3 i₀) + a₁ • (ε i₁ • stdBasisInt 3 i₁) +
      a₂ • (ε i₂ • stdBasisInt 3 i₂)
  let m (a₀ a₁ a₂ : ℤ) : LaurentPolyC 3 := uMonomialC 3 (-sh a₀ a₁ a₂)
  have hcoeff_sh (a₀ a₁ a₂ : ℤ) (z : Grid 3) : (m a₀ a₁ a₂ * tileCharPoly D).coeff z =
      if (ε i₀ * z i₀ + a₀).natAbs + (ε i₁ * z i₁ + a₁).natAbs + (ε i₂ * z i₂ + a₂).natAbs ≤ 2
      then (1 : ℂ) else 0 := by
    dsimp only [m]; rw [coeff_uMonomialC_mul, sub_neg_eq_add, coeff_tileCharPoly]
    have hc (i : Fin 3) (a : ℤ) (h : (sh a₀ a₁ a₂) i = a * ε i) :
        ((z + sh a₀ a₁ a₂) i).natAbs = (ε i * z i + a).natAbs := by
      rw [Pi.add_apply, h]; rcases hε i with hi | hi <;> simp [hi]; omega
    simp only [D, mem_leeSphere_iff, Combinatorics.Grid.intL1Norm_def, sum_fin3 h01 h02 h12,
      hc i₀ a₀ (by simp [sh, stdBasisInt_apply, h01, h02]),
      hc i₁ a₁ (by simp [sh, stdBasisInt_apply, h01.symm, h12]),
      hc i₂ a₂ (by simp [sh, stdBasisInt_apply, h02.symm, h12.symm])]
  have hge2 : 0 ≤ |u i₂| := abs_nonneg _
  have mk_wit (P : LaurentPolyC 3) (h0 : (P * tileCharPoly D).coeff 0 ≠ 0)
      (hz : ∀ z : Grid 3, |u i₀| * ((ε i₀ * z i₀ : ℤ) : ℝ) + |u i₁| * ((ε i₁ * z i₁ : ℤ) : ℝ) +
        |u i₂| * ((ε i₂ * z i₂ : ℤ) : ℝ) = 0 →
        ¬ (ε i₀ * z i₀ = 0 ∧ ε i₁ * z i₁ = 0 ∧ ε i₂ * z i₂ = 0) →
        (P * tileCharPoly D).coeff z = 0) :
      ∃ f ∈ Ideal.span {tileCharPoly D},
        ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} :=
    ⟨P * tileCharPoly D, Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)),
      (polySupport_inter_subspaceGrid_eq_singleton_zero_iff_coeff _ _).mpr ⟨h0, fun z hzS hz0 ↦
        hz z ((hsub_iff z).mp hzS) (mt (hzero_iff z).mpr hz0)⟩⟩
  by_cases hlt01 : |u i₁| < |u i₀|
  · refine mk_wit (m 2 0 0) (by rw [hcoeff_sh]; simp) fun z hzS hz0' ↦ ?_
    rw [hcoeff_sh, ite_eq_right_iff]; intro hle; exfalso; apply hz0'
    set z₀ := ε i₀ * z i₀; set z₁ := ε i₁ * z i₁; set z₂ := ε i₂ * z i₂
    have hb0 : ((z₁.natAbs : ℤ) : ℝ) + ((z₂.natAbs : ℤ) : ℝ) ≤ -(z₀ : ℝ) := by
      exact_mod_cast (by omega : (z₁.natAbs : ℤ) + (z₂.natAbs : ℤ) ≤ -z₀)
    have hb1 : (z₁ : ℝ) ≤ ((z₁.natAbs : ℤ) : ℝ) := by exact_mod_cast (by omega : z₁ ≤ z₁.natAbs)
    have hb2 : (z₂ : ℝ) ≤ ((z₂.natAbs : ℤ) : ℝ) := by exact_mod_cast (by omega : z₂ ≤ z₂.natAbs)
    have hz₁0R : (0 : ℝ) ≤ ((z₁.natAbs : ℤ) : ℝ) := by positivity
    have hz₂0R : (0 : ℝ) ≤ ((z₂.natAbs : ℤ) : ℝ) := by positivity
    have hz₀ : z₀ = 0 := by exact_mod_cast (by nlinarith : (z₀ : ℝ) = 0)
    omega
  · have heq01 : |u i₀| = |u i₁| := le_antisymm (not_lt.mp hlt01) hge01
    by_cases hlt12 : |u i₂| < |u i₁|
    · by_cases hpos2 : 0 < |u i₂|
      · refine mk_wit (m 0 2 0 - m (-1) 2 1)
          (by simp [coeff_sub_mul_right, hcoeff_sh]) fun z hzS hz0' ↦ ?_
        rw [heq01] at hzS; rw [coeff_sub_mul_right, hcoeff_sh, hcoeff_sh]
        set z₀ := ε i₀ * z i₀; set z₁ := ε i₁ * z i₁; set z₂ := ε i₂ * z i₂
        have h1 : ¬ (z₀ + z₁ + z₂ ≤ 0 ∧ z₀ + z₁ ≤ 0 ∧ ¬ (z₀ + z₁ = 0 ∧ z₂ = 0)) := by
          rintro ⟨ha, hb, hc⟩; apply hc
          have ha' : (z₀ : ℝ) + (z₁ : ℝ) + (z₂ : ℝ) ≤ 0 := by exact_mod_cast ha
          have hb' : (z₀ : ℝ) + (z₁ : ℝ) ≤ 0 := by exact_mod_cast hb
          exact ⟨by exact_mod_cast (by nlinarith : (z₀ : ℝ) + (z₁ : ℝ) = 0),
            by exact_mod_cast (by nlinarith : (z₂ : ℝ) = 0)⟩
        have h2 : ¬ (z₀ + z₁ + z₂ = 0 ∧ z₀ + z₁ = 1) := by
          rintro ⟨ha, hb⟩
          have ha' : (z₀ : ℝ) + (z₁ : ℝ) + (z₂ : ℝ) = 0 := by exact_mod_cast ha
          have hb' : (z₀ : ℝ) + (z₁ : ℝ) = 1 := by exact_mod_cast hb
          nlinarith
        split_ifs <;> first | (ring; done) | (exfalso; omega)
      · have heq2 : |u i₂| = 0 := le_antisymm (not_lt.mp hpos2) hge2
        let P : LaurentPolyC 3 := m 0 0 0 - m 1 1 0 - (m 2 0 0 + m 2 0 (-1) + m 2 0 (-2) -
          m 2 (-1) (-1) + (m 2 0 2 + m 2 0 1 + m 2 0 0 - m 2 (-1) 1))
        have hP0 : (P * tileCharPoly D).coeff 0 ≠ 0 := by
          dsimp only [P]
          simp only [coeff_sub_mul_right, coeff_add_mul_right, hcoeff_sh]
          norm_num
        refine mk_wit P hP0 fun z hzS hz0' ↦ ?_; rw [heq01, heq2] at hzS; dsimp only [P]
        simp only [coeff_sub_mul_right, coeff_add_mul_right, hcoeff_sh]
        set z₀ := ε i₀ * z i₀; set z₁ := ε i₁ * z i₁; set z₂ := ε i₂ * z i₂
        have hz01 : z₁ = -z₀ := by
          have : (z₀ : ℝ) + (z₁ : ℝ) = 0 := by nlinarith
          have : z₀ + z₁ = 0 := by exact_mod_cast this
          omega
        clear_value z₀ z₁ z₂; rw [hz01]
        by_cases hout : (z₀ < -2 ∨ 1 < z₀) ∨ (z₂ < -2 ∨ 2 < z₂)
        · have hf (Q : Prop) [Decidable Q] (h : ¬ Q) : (if Q then (1 : ℂ) else 0) = 0 := by
            simp [h]
          rw [hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega),
            hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega), hf _ (by omega)]
          norm_num
        · rcases (by omega : z₀ = -2 ∨ z₀ = -1 ∨ z₀ = 0 ∨ z₀ = 1) with rfl | rfl | rfl | rfl <;>
            rcases (by omega : z₂ = -2 ∨ z₂ = -1 ∨ z₂ = 0 ∨ z₂ = 1 ∨ z₂ = 2) with
              rfl | rfl | rfl | rfl | rfl <;>
            first | (norm_num; done) | (exfalso; omega)
    · have heq12 : |u i₁| = |u i₂| := le_antisymm (not_lt.mp hlt12) hge12
      let P : LaurentPolyC 3 := m 1 0 0 + m 0 1 0 + m 0 0 1 - m 0 0 0
      have hP0 : (P * tileCharPoly D).coeff 0 ≠ 0 := by
        dsimp only [P]; simp only [coeff_sub_mul_right, coeff_add_mul_right, hcoeff_sh]; norm_num
      refine mk_wit P hP0 fun z hzS hz0' ↦ ?_; rw [heq01, heq12] at hzS; dsimp only [P]
      simp only [coeff_sub_mul_right, coeff_add_mul_right, hcoeff_sh]
      set z₀ := ε i₀ * z i₀; set z₁ := ε i₁ * z i₁; set z₂ := ε i₂ * z i₂
      have hz012 : z₀ + z₁ + z₂ = 0 := by
        exact_mod_cast (by nlinarith : (z₀ : ℝ) + (z₁ : ℝ) + (z₂ : ℝ) = 0)
      split_ifs <;> first | (ring; done) | (exfalso; omega)

/-- For every $\vec{u} \neq \vec{0}$ in $\mathbb{R}^3$, $(f_{B_2^3})$ contains $f$ with
$\mathrm{Supp}(f) \cap \langle \vec{u} \rangle^\perp = \{\vec{0}\}$. -/
theorem exists_mem_span_tileCharPoly_leeSphere_three_two_inter_eq_zero
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∃ f ∈ Ideal.span {tileCharPoly (leeSphere 3 2)},
      ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
  have hrun (i₀ i₁ i₂ : Fin 3) (hge01 : |u i₁| ≤ |u i₀|) (hge12 : |u i₂| ≤ |u i₁|)
      (h01 : i₀ ≠ i₁ := by decide) (h02 : i₀ ≠ i₂ := by decide) (h12 : i₁ ≠ i₂ := by decide) :
      ∃ f ∈ Ideal.span {tileCharPoly (leeSphere 3 2)},
        ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0} := by
    have hpos0 : 0 < |u i₀| := by
      by_contra h; apply hu; ext i
      have hi : |u i| ≤ |u i₀| := forall_fin3 h01 h02 h12 (P := fun j ↦ |u j| ≤ |u i₀|)
        le_rfl hge01 (hge12.trans hge01) i
      exact abs_eq_zero.mp (le_antisymm (hi.trans (not_lt.mp h)) (abs_nonneg _))
    exact leeSphere32_ordered h01 h02 h12 hge01 hge12 hpos0
  rcases le_total |u 0| |u 1| with h01 | h10 <;>
    rcases le_total |u 1| |u 2| with h12 | h21 <;>
    rcases le_total |u 0| |u 2| with h02 | h20 <;>
    [ exact hrun 2 1 0 h12 h01; exact hrun 2 1 0 h12 h01;
      exact hrun 1 2 0 h21 h02; exact hrun 1 0 2 h01 h20;
      exact hrun 2 0 1 h02 h10; exact hrun 0 2 1 h20 h12;
      exact hrun 0 1 2 h10 h21; exact hrun 0 1 2 h10 h21 ]

/-- For $n_1, n_2, n_3 \ge 2$ and every $\vec{u} \neq \vec{0}$ in $\mathbb{R}^3$, the
$\langle \vec{u} \rangle^\perp$-fibers of $f_D$ for $D = \mathrm{missingCornerBox}(n_1, n_2, n_3)$
generate $1$. -/
theorem one_mem_restrictIdealToSubspace_tileCharPoly_missingCornerBox {n₁ n₂ n₃ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (1 : LaurentPolyC 3) ∈ restrictIdealToSubspace (orthogonalHyperplane u)
      (Ideal.span {tileCharPoly (missingCornerBox n₁ n₂ n₃)}) :=
  (one_mem_restrictIdealToSubspace_iff _ _).mpr
    (exists_mem_span_tileCharPoly_missingCornerBox_inter_eq_zero hn₁ hn₂ hn₃ hu)

/-- For $d \ge 2$, the $\langle (1, \dots, 1) \rangle^\perp$-fibers of $f_{B_2^d}$ generate $1$. -/
theorem one_mem_restrictIdealToSubspace_tileCharPoly_leeSphere_two_allOnes (hd : 2 ≤ d) :
    (1 : LaurentPolyC d) ∈ restrictIdealToSubspace (orthogonalHyperplane (allOnesEuclidean d))
      (Ideal.span {tileCharPoly (leeSphere d 2)}) :=
  (one_mem_restrictIdealToSubspace_iff _ _).mpr
    (exists_mem_span_tileCharPoly_leeSphere_two_allOnes_inter_eq_zero hd)

/-- For every $\vec{u} \neq \vec{0}$ in $\mathbb{R}^3$, the $\langle \vec{u} \rangle^\perp$-fibers
of $f_{B_2^3}$ generate $1$. -/
theorem one_mem_restrictIdealToSubspace_tileCharPoly_leeSphere_three_two
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    (1 : LaurentPolyC 3) ∈ restrictIdealToSubspace (orthogonalHyperplane u)
      (Ideal.span {tileCharPoly (leeSphere 3 2)}) :=
  (one_mem_restrictIdealToSubspace_iff _ _).mpr
    (exists_mem_span_tileCharPoly_leeSphere_three_two_inter_eq_zero hu)

end Papers.arxiv_2301_06868
