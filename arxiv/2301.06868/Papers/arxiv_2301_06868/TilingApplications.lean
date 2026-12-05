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

public import PaperLib.Combinatorics.Grid.GolombWelch
public import Papers.arxiv_2301_06868.SubspaceFibers
public import Papers.arxiv_2301_06868.SubshiftTheory

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Single-Tile Tilings: SFT Structure, Reflections, Prime Tiles, and Examples

Formalization of the single-tile translational tiling applications of Jarkko Kari,
*Expansivity and periodicity in algebraic subshifts* (`arXiv:2301.06868v1`), proved under
standard Lean axioms.

## Main declarations

- Canonical `Subshift` and SFT structure of $T_D$: `binaryAlphabet`, `tilingsSubshift`,
  `subshiftToIntSet_tilingsSubshift`, `allowedTilingPatterns`,
  `tilingsSubshift_eq_allowedShapeSubshift`, `isOfFiniteType_tilingsSubshift`,
  `card_allowedTilingPatterns`, `hasLowComplexitySubshiftOn_tilingsSubshift`.
- Szegedy reflection $T_{-D} = T_D$: `tilingsBy_neg_eq`,
  `tileCharPoly_neg_mem_subshiftPeriodizerIdeal`.
- Prime-cardinality tilings and sharp counterexamples: `tileCharPolyZ`,
  `intToComplexPoly_tileCharPolyZ`, `isPeriodicWith_prime_mul_sub_of_isTilingBy`,
  `isPeriodic_of_isTilingBy_prime_card`,
  `isStronglyPeriodic_of_isTilingBy_prime_card_of_span_eq_top`,
  `isStronglyPeriodic_of_isTilingBy_prime_card_dim_le_one`,
  `exists_not_isStronglyPeriodic_tiling_prime_card_two`,
  `not_forall_isStronglyPeriodic_of_isTilingBy_prime_card`.
- Examples 1 and 3 (`squareTile2D`, `fourTile3D`): `liftSquareToFourTile`,
  `isTilingBy_liftSquareToFourTile_of_isTilingBy`, `isPeriodicWith_liftSquareToFourTile`,
  `liftSquareToFourTile_slice`, `not_isStronglyPeriodic_liftSquareToFourTile`,
  `shiftedRowSquareTiling`, `exists_not_isStronglyPeriodic_tiling_fourTile3D`,
  `isStronglyPeriodic_orbitClosure_of_isTilingBy_fourTile3D_of_periodic`.
- Example 2 and Remark 2 (Golomb–Welch): `isTilingBy_iff_isGridTiling`,
  `isStronglyPeriodic_iff_isStronglyPeriodicGridSet`,
  `exists_stronglyPeriodic_tiling_leeSphere_of_le_two`,
  `exists_stronglyPeriodic_tiling_leeSphere_one`,
  `not_forall_tilingsBy_leeSphere_two_empty_of_two_le_five`,
  `weakGolombWelchConjectureAt_iff_no_stronglyPeriodic_tiling`,
  `strongGolombWelchConjectureAt_iff_tilingsBy_empty`,
  `weakGolombWelchConjectureAt_two_iff_strong_of_fiber_gen`.
- Section 4 fiber bridge and Examples 4, 5, and 6:
  `one_mem_restrictIdealToSubspace_of_linear_comb_sliceFiber`,
  `tilingsBy_missingCornerBox_finite_and_stronglyPeriodic`,
  `isStronglyPeriodic_of_periodized_by_missingCornerBox`,
  `isExpansiveSubspace_tilingsBy_leeSphere_two_allOnes`,
  `tilingsBy_leeSphere_three_two_finite_and_stronglyPeriodic`,
  `isStronglyPeriodic_of_periodized_by_leeSphere_three_two`.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 3 (`\label{sec:tiling}`, lines 373–437): SFT and low-complexity structure of $T_D$
  (lines 373–374), Example 1 (`\label{ex:ex1}`, lines 386–400), Example 2 (`\label{ex:ex2}`,
  lines 402–419), prime-cardinality tiling periodicity and Szegedy reflection $T_D = T_{-D}$
  (lines 434–437).
- Section 4 (`\label{sec:expansivity}`, lines 527–541, 735–880): Example 3 (lines 527–541),
  fiber linear-combination criterion (lines 735–741), Example 4 (`\label{ex:missingcorner}`,
  lines 752–791), Example 5 (`\label{ex:ex4}`, lines 793–820), Remark 2 (lines 821–826), and
  Example 6 (`\label{ex:ex8}`, lines 833–880).

## Formalization Notes

- At `DLT_arXiv.tex:434` (`arXiv:2301.06868v1`), the text states without a full-rank or
  one-dimensional restriction that whenever $|D|$ is prime, every tiling by $D$ is strongly
  periodic. In dimensions $d \ge 2$, a prime-cardinality tile lying in a proper affine subspace
  need only produce periodicity along differences of tile elements
  (`isPeriodicWith_prime_mul_sub_of_isTilingBy`, `isPeriodic_of_isTilingBy_prime_card`);
  strong periodicity holds when the shifted tile spans $\mathbb{R}^d$
  (`isStronglyPeriodic_of_isTilingBy_prime_card_of_span_eq_top`) or when $d \le 1$
  (`isStronglyPeriodic_of_isTilingBy_prime_card_dim_le_one`), and fails already for the
  $1 \times 2$ domino in $\mathbb{Z}^2$ (`exists_not_isStronglyPeriodic_tiling_prime_card_two`,
  `not_forall_isStronglyPeriodic_of_isTilingBy_prime_card`).
- At `DLT_arXiv.tex:830` (`arXiv:2301.06868v1`), following Example 5 (`\label{ex:ex4}`, whose
  standing assumption is $d \ge 2$), the prose states that $B_2^d$ does not tile $\mathbb{Z}^d$
  for $d \le 5$, whereas $B_2^d$ admits strongly periodic tilings for $d \le 2$ (as noted at
  `DLT_arXiv.tex:411` and formalized in `exists_stronglyPeriodic_tiling_leeSphere_of_le_two`,
  refuting emptiness over $2 \le d \le 5$ in
  `not_forall_tilingsBy_leeSphere_two_empty_of_two_le_five`; the intended range is $3 \le d \le 5$).
-/

public section

namespace Papers.arxiv_2301_06868

open Combinatorics.Grid Finset Function Ideal Set SymbolicDynamics.FullShift Topology
open scoped BigOperators InnerProductSpace Pointwise

variable {d : ℕ}

/-! ### Canonical `Subshift` and SFT property of $T_D$ -/

/-- The binary alphabet $\{0, 1\} \subseteq \mathbb{Z}$. -/
def binaryAlphabet : Set ℤ := {0, 1}

/-- Definitional expansion of `binaryAlphabet`. -/
lemma binaryAlphabet_def : binaryAlphabet = ({0, 1} : Set ℤ) := by rfl

/-- Membership characterization for `binaryAlphabet`. -/
@[simp, grind =] lemma mem_binaryAlphabet_iff {z : ℤ} :
    z ∈ binaryAlphabet ↔ z = 0 ∨ z = 1 := by
  rw [binaryAlphabet_def]; simp

/-- Local `Inhabited` instance for `binaryAlphabet` (default element `0`). -/
local instance instInhabitedBinaryAlphabet : Inhabited binaryAlphabet :=
  ⟨⟨0, mem_binaryAlphabet_iff.mpr (Or.inl rfl)⟩⟩

private lemma finite_binaryAlphabet : Finite binaryAlphabet := by
  rw [binaryAlphabet_def]
  exact (Set.Finite.insert (0 : ℤ) (Set.finite_singleton 1)).to_subtype

/-- The tiling subshift $T_D \subseteq \{0, 1\}^{\mathbb{Z}^d}$ packaged as a canonical
`SymbolicDynamics.FullShift.Subshift`. -/
def tilingsSubshift (D : Finset (Grid d)) : Subshift binaryAlphabet (Grid d) where
  carrier := alphabetConfigToInt ⁻¹' tilingsBy D
  isClosed := (isClosed_tilingsBy D).preimage continuous_alphabetConfigToInt
  mapsTo g c hc := by
    rw [Set.mem_preimage, ← translate_alphabetConfigToInt]
    exact mapsTo_translate_tilingsBy D g hc

/-- Definitional expansion of `tilingsSubshift`. -/
lemma tilingsSubshift_def (D : Finset (Grid d)) :
    (tilingsSubshift D : Set (Grid d → binaryAlphabet)) =
      alphabetConfigToInt ⁻¹' tilingsBy D := by rfl

/-- Membership characterization for `tilingsSubshift`. -/
@[simp, grind =] lemma mem_tilingsSubshift_iff {D : Finset (Grid d)}
    {c : Grid d → binaryAlphabet} :
    c ∈ tilingsSubshift D ↔ IsTilingBy D (alphabetConfigToInt c) := by
  rw [← SetLike.mem_coe, tilingsSubshift_def, Set.mem_preimage, mem_tilingsBy_iff]

/-- Embedding `tilingsSubshift D` into $\mathbb{Z}^{\mathbb{Z}^d}$ recovers `tilingsBy D`. -/
@[simp] theorem subshiftToIntSet_tilingsSubshift (D : Finset (Grid d)) :
    subshiftToIntSet (tilingsSubshift D) = tilingsBy D := by
  ext c
  rw [mem_subshiftToIntSet_iff, mem_tilingsBy_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mem_tilingsSubshift_iff.mp hx
  · intro hc
    have hbin := isBinaryConfig_iff.mp (isTilingBy_iff.mp hc).1
    let x : Grid d → binaryAlphabet := fun u ↦ ⟨c u, mem_binaryAlphabet_iff.mpr (hbin u)⟩
    have hx_eq : alphabetConfigToInt x = c := by ext u; simp [x]
    refine ⟨x, mem_tilingsSubshift_iff.mpr ?_, hx_eq⟩
    rwa [hx_eq]

/-- Allowed $(-D)$-patterns for tilings by $D$: maps $(-D) \to \{0, 1\}$ with a unique $1$. -/
def allowedTilingPatterns (D : Finset (Grid d)) :
    Set (↥(D.image (-·)) → binaryAlphabet) :=
  {p | ∃! w : ↥(D.image (-·)), (p w).1 = 1}

/-- Definitional expansion of `allowedTilingPatterns`. -/
lemma allowedTilingPatterns_def (D : Finset (Grid d)) :
    allowedTilingPatterns D = {p | ∃! w : ↥(D.image (-·)), (p w).1 = 1} := by rfl

/-- Membership characterization for `allowedTilingPatterns`. -/
@[simp, grind =] lemma mem_allowedTilingPatterns_iff {D : Finset (Grid d)}
    {p : ↥(D.image (-·)) → binaryAlphabet} :
    p ∈ allowedTilingPatterns D ↔ ∃! w : ↥(D.image (-·)), (p w).1 = 1 := by
  rw [allowedTilingPatterns_def]; rfl

/-- The tiling subshift $T_D$ equals the allowed-pattern SFT on window $-D$. -/
theorem tilingsSubshift_eq_allowedShapeSubshift (D : Finset (Grid d)) :
    tilingsSubshift D = allowedShapeSubshift (D.image (-·)) (allowedTilingPatterns D) := by
  ext c
  rw [mem_tilingsSubshift_iff, mem_allowedShapeSubshift_iff,
    isTilingBy_iff_unique_one_in_neg_tile]
  have hbin : IsBinaryConfig (alphabetConfigToInt c) := isBinaryConfig_iff.mpr fun u ↦ by
    rw [alphabetConfigToInt_apply]; exact mem_binaryAlphabet_iff.mp (c u).2
  refine ⟨fun ⟨_, huniq⟩ t ↦ ?_, fun hpat ↦ ⟨hbin, fun t ↦ ?_⟩⟩
  · obtain ⟨v, ⟨hvD, hvt⟩, hv_uniq⟩ := huniq t
    refine ⟨⟨-v, Finset.mem_image.mpr ⟨v, hvD, rfl⟩⟩, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm] using hvt
    · intro w hw
      rcases Finset.mem_image.mp w.2 with ⟨v', hv', hw_eq⟩
      apply Subtype.ext
      have hv'_eq : v' = v := hv_uniq v' ⟨hv', by
        simpa [← hw_eq, sub_eq_add_neg, add_comm] using hw⟩
      rw [← hw_eq, hv'_eq]
  · obtain ⟨w₀, hw₀, hw₀_uniq⟩ := hpat t
    rcases Finset.mem_image.mp w₀.2 with ⟨v₀, hv₀, hv₀_eq⟩
    refine ⟨v₀, ⟨hv₀, ?_⟩, fun v ⟨hvD, hvt⟩ ↦ ?_⟩
    · simpa [alphabetConfigToInt_apply, sub_eq_add_neg, add_comm, hv₀_eq] using hw₀
    · have hw_eq : (⟨-v, Finset.mem_image.mpr ⟨v, hvD, rfl⟩⟩ : ↥(D.image (-·))) = w₀ :=
        hw₀_uniq _ (by simpa [alphabetConfigToInt_apply, sub_eq_add_neg, add_comm] using hvt)
      have hneg := congrArg (fun x : ↥(D.image (-·)) ↦ -x.1) hw_eq
      dsimp only at hneg
      rw [neg_neg, ← hv₀_eq, neg_neg] at hneg
      exact hneg

/-- Every single-tile tiling subshift $T_D$ is a subshift of finite type. -/
theorem isOfFiniteType_tilingsSubshift (D : Finset (Grid d)) :
    Subshift.IsOfFiniteType (tilingsSubshift D) := by
  have : Finite binaryAlphabet := finite_binaryAlphabet
  rw [tilingsSubshift_eq_allowedShapeSubshift]
  exact isOfFiniteType_allowedShapeSubshift (D.image (-·)) (allowedTilingPatterns D)

/-- There are precisely $|-D|$ allowed $(-D)$-patterns in $T_D$. -/
theorem card_allowedTilingPatterns (D : Finset (Grid d)) :
    (allowedTilingPatterns D).ncard = (D.image (-·)).card := by
  classical
  let negD : Finset (Grid d) := D.image (-·)
  let pat : ↥negD → (↥negD → binaryAlphabet) := fun w u ↦
    if u = w then ⟨1, mem_binaryAlphabet_iff.mpr (Or.inr rfl)⟩
    else ⟨0, mem_binaryAlphabet_iff.mpr (Or.inl rfl)⟩
  have hrange : Set.range pat = allowedTilingPatterns D := by
    ext p
    simp only [Set.mem_range]
    rw [mem_allowedTilingPatterns_iff]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w, by simp [pat], fun u hu ↦ ?_⟩
      by_contra hne
      simp [pat, hne] at hu
    · rintro ⟨w, hw1, huniq⟩
      refine ⟨w, funext fun u ↦ Subtype.ext ?_⟩
      dsimp only [pat]
      split_ifs with huw
      · subst huw; exact hw1.symm
      · rcases mem_binaryAlphabet_iff.mp (p u).2 with h0 | h1
        · exact h0.symm
        · exact False.elim (huw (huniq u h1))
  have hinj : Injective pat := by
    intro w₁ w₂ h
    have hval := congrArg (fun q ↦ (q w₁).1) h
    by_contra hne
    simp [pat, hne] at hval
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Every single-tile tiling subshift $T_D$ has low pattern complexity on $-D$. -/
theorem hasLowComplexitySubshiftOn_tilingsSubshift (D : Finset (Grid d)) :
    HasLowComplexitySubshiftOn (subshiftToIntSet (tilingsSubshift D)) (D.image (-·)) := by
  have : Finite binaryAlphabet := finite_binaryAlphabet
  rw [tilingsSubshift_eq_allowedShapeSubshift]
  exact hasLowComplexitySubshiftOn_allowedShapeSubshift (card_allowedTilingPatterns D).le

/-! ### Szegedy reflection invariance $T_{-D} = T_D$ -/

private lemma tilingsBy_subset_tilingsBy_neg (D : Finset (Grid d)) :
    tilingsBy D ⊆ tilingsBy (D.image (-·)) := by
  intro c hc
  rw [mem_tilingsBy_iff, isTilingBy_iff_sum_eq_one] at hc ⊢
  rcases hc with ⟨hbin, hsum⟩
  have hbin' := isBinaryConfig_iff.mp hbin
  refine ⟨hbin, fun y ↦ ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | hD
  · have h0 := hsum 0
    simp at h0
  · let g : Grid d → ℤ := fun u ↦ ∑ v ∈ D, c (u + v)
    have hnonneg : ∀ x : Grid d, 0 ≤ c x := fun x ↦ by
      rcases hbin' x with h0 | h1 <;> omega
    have hg_le : ∀ u : Grid d, g u ≤ 1 := by
      intro u
      by_contra hgt
      have hge2 : 2 ≤ ∑ v ∈ D, c (u + v) := by dsimp [g] at hgt; omega
      let S := D.filter (fun v ↦ c (u + v) = 1)
      have hcard_eq : ∑ v ∈ D, c (u + v) = (S.card : ℤ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases hbin' (u + v) with h0 | h1 <;> [simp [h0]; simp [h1]]
      have hS_gt : 1 < S.card := by omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hS_gt
      rw [Finset.mem_filter] at hv₁ hv₂
      let x := u + v₁ + v₂
      have hx1 : x - v₂ = u + v₁ := by dsimp [x]; abel
      have hx2 : x - v₁ = u + v₂ := by dsimp [x]; abel
      have hle_sum : c (x - v₁) + c (x - v₂) ≤ ∑ v ∈ D, c (x - v) :=
        Finset.add_le_sum (fun v _ ↦ hnonneg (x - v)) hv₁.1 hv₂.1 hne
      rw [hx1, hx2, hv₁.2, hv₂.2, hsum x] at hle_sum
      omega
    have hdouble : ∀ u : Grid d, ∑ v ∈ D, g (u - v) = (D.card : ℤ) := by
      intro u
      calc
        ∑ v ∈ D, g (u - v) = ∑ v ∈ D, ∑ w ∈ D, c ((u - v) + w) := rfl
        _ = ∑ w ∈ D, ∑ v ∈ D, c ((u + w) - v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [sub_add_eq_add_sub, add_sub_right_comm]
        _ = ∑ _w ∈ D, (1 : ℤ) := Finset.sum_congr rfl fun w _ ↦ hsum (u + w)
        _ = (D.card : ℤ) := by simp
    have hdiff_zero : ∀ u : Grid d, ∑ v ∈ D, (1 - g (u - v)) = 0 := by
      intro u
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hdouble u, sub_self]
    have hg_eq1 : ∀ u : Grid d, ∀ v ∈ D, g (u - v) = 1 := by
      intro u v hv
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        sub_nonneg.mpr (hg_le (u - w))).mp (hdiff_zero u) v hv
      omega
    obtain ⟨v₀, hv₀⟩ := hD
    have hy : g y = 1 := by
      simpa [add_sub_cancel_right] using hg_eq1 (y + v₀) v₀ hv₀
    rw [Finset.sum_image (f := fun v' ↦ c (y - v')) (fun _ _ _ _ h ↦ neg_injective h)]
    simpa [sub_neg_eq_add] using hy

/-- Szegedy reflection invariance: a configuration tiles $\mathbb{Z}^d$ by $-D$ if and only
if it tiles $\mathbb{Z}^d$ by $D$, i.e., $T_{-D} = T_D$. -/
theorem tilingsBy_neg_eq (D : Finset (Grid d)) : tilingsBy (D.image (-·)) = tilingsBy D := by
  refine Subset.antisymm ?_ (tilingsBy_subset_tilingsBy_neg D)
  have hneg : (D.image (-·)).image (-·) = D := by
    rw [Finset.image_image]
    simp
  simpa [hneg] using tilingsBy_subset_tilingsBy_neg (D.image (-·))

/-- Reflected characteristic polynomial $f_{-D}$ belongs to $\mathrm{Per}(T_D)$. -/
theorem tileCharPoly_neg_mem_subshiftPeriodizerIdeal (D : Finset (Grid d)) :
    tileCharPoly (D.image (-·)) ∈ subshiftPeriodizerIdeal (tilingsBy D) := by
  rw [← tilingsBy_neg_eq D]
  exact tileCharPoly_mem_subshiftPeriodizerIdeal (D.image (-·))

/-! ### Prime-cardinality tilings and sharp counterexample -/

/-- The integer characteristic Laurent polynomial
$f_D(\vec{x}) = \sum_{\vec{u} \in D} \vec{x}^{\vec{u}} \in \mathbb{Z}[\vec{x}^{\pm 1}]$. -/
noncomputable def tileCharPolyZ (D : Finset (Grid d)) : LaurentPolynomialZ d :=
  ∑ u ∈ D, LaurentPolynomialZ.uMonomial d u

/-- Definitional expansion of `tileCharPolyZ`. -/
lemma tileCharPolyZ_def (D : Finset (Grid d)) :
    tileCharPolyZ D = ∑ u ∈ D, LaurentPolynomialZ.uMonomial d u := by rfl

/-- Mapping `tileCharPolyZ D` into $\mathbb{C}[\vec{x}^{\pm 1}]$ yields `tileCharPoly D`. -/
@[simp] theorem intToComplexPoly_tileCharPolyZ (D : Finset (Grid d)) :
    intToComplexPoly d (tileCharPolyZ D) = tileCharPoly D := by
  rw [tileCharPolyZ_def, tileCharPoly_def, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ intToComplexPoly_uMonomial u

private lemma convolveZ_apply_local (f : LaurentPolynomialZ d) (c : IntConfig d) (u : Grid d) :
    convolveZ f c u = ∑ v ∈ f.coeff.support, f.coeff v * c (u - v) := by
  change convolve f c u = _
  exact convolve_apply f c u

private lemma convolveZ_tileCharPolyZ_eq_ones {D : Finset (Grid d)} {c : IntConfig d}
    (hc : c ∈ tilingsBy D) : convolveZ (tileCharPolyZ D) c = onesConfig d := by
  apply intToComplexConfig_injective
  rw [← convolveC_intToComplexPoly, intToComplexPoly_tileCharPolyZ]
  exact (isTilingBy_iff.mp (mem_tilingsBy_iff.mp hc)).2

private lemma convolve_sum_left {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra R (Grid d)) (c : Grid d → R) :
    convolve (∑ i ∈ s, f i) c = ∑ i ∈ s, convolve (f i) c := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, convolve_add_left, ih]

private lemma convolveZ_tileCharPolyZ_pow {D : Finset (Grid d)} {c : IntConfig d}
    (hc : c ∈ tilingsBy D) (m : ℕ) (u : Grid d) :
    convolveZ (tileCharPolyZ D ^ (m + 1)) c u = (D.card : ℤ) ^ m := by
  induction m generalizing u with
  | zero =>
    rw [pow_zero, pow_one, convolveZ_tileCharPolyZ_eq_ones hc, onesConfig_apply]
  | succ m ih =>
    have hmul : convolveZ (tileCharPolyZ D ^ (m + 1 + 1)) c =
        convolve (tileCharPolyZ D) (convolveZ (tileCharPolyZ D ^ (m + 1)) c) := by
      rw [pow_succ']
      exact convolve_mul (tileCharPolyZ D) (tileCharPolyZ D ^ (m + 1)) c
    rw [hmul, convolve_apply]
    have hconst : ∑ v ∈ (tileCharPolyZ D).coeff.support,
        (tileCharPolyZ D).coeff v * convolveZ (tileCharPolyZ D ^ (m + 1)) c (u - v) =
        ∑ v ∈ (tileCharPolyZ D).coeff.support, (tileCharPolyZ D).coeff v * (D.card : ℤ) ^ m :=
      Finset.sum_congr rfl fun v _ ↦ by rw [ih (u - v)]
    rw [hconst, ← Finset.sum_mul]
    have hsupp : (tileCharPolyZ D).coeff.support = D := by
      change polySupport (tileCharPolyZ D) = D
      rw [← polySupport_intToComplexPoly, intToComplexPoly_tileCharPolyZ,
        polySupport_tileCharPoly]
    have hcoeff : ∀ v ∈ D, (tileCharPolyZ D).coeff v = 1 := fun v hv ↦ by
      apply Int.cast_injective (α := ℂ)
      rw [← intToComplexPoly_apply_coeff, intToComplexPoly_tileCharPolyZ, coeff_tileCharPoly]
      simp [hv]
    have hsum1 : ∑ v ∈ (tileCharPolyZ D).coeff.support, (tileCharPolyZ D).coeff v =
        (D.card : ℤ) := by
      rw [hsupp, Finset.sum_congr rfl hcoeff, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, pow_succ']

private lemma modPrime_reduction_pow {p : ℕ} (hp : Nat.Prime p) (D : Finset (Grid d)) :
    ∀ u : Grid d,
      (p : ℤ) ∣ (tileCharPolyZ D ^ p -
        ∑ v ∈ D, LaurentPolynomialZ.uMonomial d ((p : ℤ) • v)).coeff u := by
  have : Fact p.Prime := ⟨hp⟩
  let R := AddMonoidAlgebra (ZMod p) (Grid d)
  let red : LaurentPolynomialZ d →+* R :=
    AddMonoidAlgebra.liftNCRingHom (Int.castRingHom R)
      (AddMonoidAlgebra.of (ZMod p) (Grid d)) (fun _ _ ↦ Commute.all _ _)
  have hred_coeff : ∀ (f : LaurentPolynomialZ d) (u : Grid d),
      (red f).coeff u = (f.coeff u : ZMod p) := by
    intro f u
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g ihf ihg =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ihf, ihg,
        AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]
    | single v a =>
      dsimp only [red]
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      change ((a : R) * AddMonoidAlgebra.single v (1 : ZMod p)).coeff u =
        ((AddMonoidAlgebra.single v a : LaurentPolynomialZ d).coeff u : ZMod p)
      have hmul : (a : R) * AddMonoidAlgebra.single v (1 : ZMod p) =
          AddMonoidAlgebra.single v (a : ZMod p) := by
        change AddMonoidAlgebra.single (0 : Grid d) (a : ZMod p) *
            AddMonoidAlgebra.single v (1 : ZMod p) =
          AddMonoidAlgebra.single v (a : ZMod p)
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [hmul]
      simp [Finsupp.single_apply, apply_ite Int.cast]
  have hnatCast : ∀ n : ℕ, (n : R) = AddMonoidAlgebra.single (0 : Grid d) (n : ZMod p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ih, AddMonoidAlgebra.one_def,
        ← AddMonoidAlgebra.single_add, Nat.cast_add, Nat.cast_one]
  have : CharP R p := ⟨fun n ↦ by
    rw [hnatCast n]
    constructor
    · intro h
      have h0 := congrArg (fun x : R ↦ x.coeff 0) h
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
      exact (ZMod.natCast_eq_zero_iff n p).mp h0
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
      simp⟩
  have hsingle_pow : ∀ (v : Grid d) (k : ℕ),
      (AddMonoidAlgebra.single v (1 : ZMod p) : R) ^ k =
        AddMonoidAlgebra.single ((k : ℤ) • v) (1 : ZMod p) := by
    intro v k
    induction k with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]
  have hred_eq : red (tileCharPolyZ D ^ p) =
      red (∑ v ∈ D, LaurentPolynomialZ.uMonomial d ((p : ℤ) • v)) := by
    rw [map_pow, tileCharPolyZ_def, map_sum, map_sum]
    have hterm : ∀ v : Grid d, red (LaurentPolynomialZ.uMonomial d v) =
        AddMonoidAlgebra.single v (1 : ZMod p) := fun v ↦ by
      rw [LaurentPolynomialZ.uMonomial_def, LaurentPolynomialZ.monomialZ_def]
      dsimp only [red]
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      rw [map_one, one_mul]
      rfl
    simp_rw [hterm, sum_pow_char, hsingle_pow]
  intro u
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hred_coeff, map_sub, hred_eq, sub_self,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- **Prime-cardinality periodicity**: if $|D|$ is prime and $c \in T_D$, then for every pair
$\vec{v}_1, \vec{v}_2 \in D$, $|D|(\vec{v}_1 - \vec{v}_2)$ is a period of $c$. -/
theorem isPeriodicWith_prime_mul_sub_of_isTilingBy {D : Finset (Grid d)}
    (hp : Nat.Prime D.card) {c : IntConfig d} (hc : c ∈ tilingsBy D)
    {v₁ v₂ : Grid d} (hv₁ : v₁ ∈ D) (hv₂ : v₂ ∈ D) :
    IsPeriodicWith c ((D.card : ℤ) • (v₁ - v₂)) := by
  let p := D.card
  let F : LaurentPolynomialZ d := ∑ v ∈ D, LaurentPolynomialZ.uMonomial d ((p : ℤ) • v)
  have hdvd_diff : ∀ u : Grid d, (p : ℤ) ∣ convolveZ (tileCharPolyZ D ^ p - F) c u := by
    intro u
    rw [convolveZ_apply_local]
    exact Finset.dvd_sum fun v _ ↦ dvd_mul_of_dvd_left (modPrime_reduction_pow hp D v) _
  have hdvd_pow : ∀ u : Grid d, (p : ℤ) ∣ convolveZ (tileCharPolyZ D ^ p) c u := by
    intro u
    have hpm1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
    have hne0 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    nth_rw 2 [hpm1]
    rw [convolveZ_tileCharPolyZ_pow hc (p - 1) u]
    exact dvd_pow_self (p : ℤ) hne0
  have hF_eval : ∀ u : Grid d, convolveZ F c u = ∑ v ∈ D, c (u - (p : ℤ) • v) := by
    intro u
    change convolve (∑ v ∈ D, LaurentPolynomialZ.uMonomial d ((p : ℤ) • v)) c u = _
    rw [convolve_sum_left, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LaurentPolynomialZ.uMonomial_def, LaurentPolynomialZ.monomialZ_def, convolve_single,
      one_mul]
  have hdvd_F : ∀ u : Grid d, (p : ℤ) ∣ ∑ v ∈ D, c (u - (p : ℤ) • v) := by
    intro u
    rw [← hF_eval u]
    have hsub := Int.dvd_sub (hdvd_pow u) (hdvd_diff u)
    have hcon : convolveZ (tileCharPolyZ D ^ p) c u - convolveZ (tileCharPolyZ D ^ p - F) c u =
        convolveZ F c u := by
      change convolve (tileCharPolyZ D ^ p) c u - convolve (tileCharPolyZ D ^ p - F) c u =
        convolve F c u
      rw [convolve_sub_left, Pi.sub_apply]
      ring
    rwa [hcon] at hsub
  have hall_eq : ∀ u : Grid d, ∀ w₁ ∈ D, ∀ w₂ ∈ D,
      c (u - (p : ℤ) • w₁) = c (u - (p : ℤ) • w₂) := by
    intro u w₁ hw₁ w₂ hw₂
    have hbin' := isBinaryConfig_iff.mp (isTilingBy_iff.mp (mem_tilingsBy_iff.mp hc)).1
    have hbin : ∀ x : Grid d, 0 ≤ c x ∧ c x ≤ 1 := fun x ↦ by
      rcases hbin' x with h0 | h1 <;> omega
    have hge0 : 0 ≤ ∑ v ∈ D, c (u - (p : ℤ) • v) :=
      Finset.sum_nonneg fun v _ ↦ (hbin _).1
    have hle_p : ∑ v ∈ D, c (u - (p : ℤ) • v) ≤ (p : ℤ) := by
      simpa [p] using Finset.sum_le_card_nsmul D (fun v ↦ c (u - (p : ℤ) • v)) 1
        fun v _ ↦ (hbin _).2
    rcases hdvd_F u with ⟨q, hq⟩
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hpq0 : 0 ≤ (p : ℤ) * q := hq ▸ hge0
    have hpqp : (p : ℤ) * q ≤ (p : ℤ) := hq ▸ hle_p
    have hq_nonneg : 0 ≤ q := by
      by_contra h
      have hmul := mul_le_mul_of_nonneg_left (by omega : q ≤ -1) hp_pos.le
      linarith
    have hq_le1 : q ≤ 1 := by
      by_contra h
      have hmul := mul_le_mul_of_nonneg_left (by omega : 2 ≤ q) hp_pos.le
      linarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · rw [mul_zero] at hq
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ (hbin _).1).mp hq
      rw [hz w₁ hw₁, hz w₂ hw₂]
    · rw [mul_one] at hq
      have hsub_sum : ∑ v ∈ D, (1 - c (u - (p : ℤ) • v)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hq, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr (hbin _).2).mp hsub_sum
      have h1 := hz w₁ hw₁
      have h2 := hz w₂ hw₂
      omega
  rw [isPeriodicWith_iff]
  intro x
  have h := hall_eq (x + (p : ℤ) • v₁) v₂ hv₂ v₁ hv₁
  have h1 : x + (p : ℤ) • v₁ - (p : ℤ) • v₂ = x + (p : ℤ) • (v₁ - v₂) := by
    rw [smul_sub, add_sub_assoc]
  have h2 : x + (p : ℤ) • v₁ - (p : ℤ) • v₁ = x := add_sub_cancel_right x _
  rwa [h1, h2] at h

/-- Every tiling of $\mathbb{Z}^d$ by a tile of prime cardinality is periodic. -/
theorem isPeriodic_of_isTilingBy_prime_card {D : Finset (Grid d)} (hp : Nat.Prime D.card)
    {c : IntConfig d} (hc : c ∈ tilingsBy D) : IsPeriodic c := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hp.one_lt
  refine ⟨(D.card : ℤ) • (v₁ - v₂), fun h0 ↦ ?_,
    isPeriodicWith_prime_mul_sub_of_isTilingBy hp hc hv₁ hv₂⟩
  have hsub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcast_ne : (D.card : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  exact hsub_ne (smul_eq_zero.mp h0 |>.resolve_left hcast_ne)

/-- If $|D|$ is prime and the translated tile $D - \vec{v}_0$ spans $\mathbb{R}^d$, then every
tiling $c \in T_D$ is strongly periodic. -/
theorem isStronglyPeriodic_of_isTilingBy_prime_card_of_span_eq_top {D : Finset (Grid d)}
    (hp : Nat.Prime D.card) {v₀ : Grid d} (hv₀ : v₀ ∈ D)
    (hspan : Submodule.span ℝ ((fun v ↦ gridToReal (v - v₀)) '' (↑D : Set (Grid d))) = ⊤)
    {c : IntConfig d} (hc : c ∈ tilingsBy D) : IsStronglyPeriodic c := by
  classical
  let S : Set (Fin d → ℝ) := (fun v ↦ gridToReal (v - v₀)) '' (↑D : Set (Grid d))
  obtain ⟨b, hb_sub, hb_span, hb_lin⟩ := exists_linearIndependent ℝ S
  have hS_fin : S.Finite := D.finite_toSet.image _
  have hb_fin : b.Finite := hS_fin.subset hb_sub
  let _ : Fintype b := hb_fin.fintype
  have hcard : Fintype.card b = d := by
    have hsp : Submodule.span ℝ (Set.range ((↑) : b → Fin d → ℝ)) = ⊤ := by
      simpa [Subtype.range_coe_subtype] using hb_span.trans hspan
    have hrank := finrank_span_eq_card hb_lin
    rw [hsp, finrank_top, Module.finrank_fin_fun] at hrank
    exact hrank.symm
  let e : b ≃ Fin d := Fintype.equivFinOfCardEq hcard
  have hex : ∀ i : Fin d, ∃ v ∈ D, gridToReal (v - v₀) = (e.symm i).1 := fun i ↦ by
    obtain ⟨v, hvD, hv_eq⟩ := hb_sub (e.symm i).2
    exact ⟨v, Finset.mem_coe.mp hvD, hv_eq⟩
  choose w hwD hw_eq using hex
  let t : Fin d → Grid d := fun i ↦ (D.card : ℤ) • (w i - v₀)
  refine ⟨t, ?_, fun i ↦ isPeriodicWith_prime_mul_sub_of_isTilingBy hp hc (hwD i) hv₀⟩
  have hlin_b : LinearIndependent ℝ (fun i : Fin d ↦ gridToReal (w i - v₀)) := by
    have hfun : (fun i : Fin d ↦ gridToReal (w i - v₀)) = ((↑) : b → Fin d → ℝ) ∘ e.symm :=
      funext hw_eq
    rw [hfun]
    exact hb_lin.comp e.symm e.symm.injective
  have ht_eq : (fun i : Fin d ↦ gridToReal (t i)) =
      (fun i : Fin d ↦ (D.card : ℝ) • gridToReal (w i - v₀)) :=
    funext fun i ↦ by
      dsimp only [t]
      rw [gridToReal_smul]
      simp
  rw [ht_eq]
  let u : ℝˣ := Units.mk0 (D.card : ℝ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact hlin_b.units_smul (fun _ ↦ u)

/-- In dimension $d \le 1$, every tiling by a tile of prime cardinality is strongly periodic. -/
theorem isStronglyPeriodic_of_isTilingBy_prime_card_dim_le_one {d : ℕ} (hd : d ≤ 1)
    {D : Finset (Grid d)} (hp : Nat.Prime D.card) {c : IntConfig d} (hc : c ∈ tilingsBy D) :
    IsStronglyPeriodic c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact isStronglyPeriodic_iff_exists_coord_period.mpr
      ⟨1, Nat.one_pos, fun i ↦ Fin.elim0 i⟩
  · obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hp.one_lt
    refine isStronglyPeriodic_of_isTilingBy_prime_card_of_span_eq_top hp hv₂ ?_ hc
    apply Submodule.eq_top_of_finrank_eq
    have hle : Module.finrank ℝ
        (Submodule.span ℝ ((fun v ↦ gridToReal (v - v₂)) '' (↑D : Set (Grid 1)))) ≤ 1 := by
      simpa using Submodule.finrank_le
        (Submodule.span ℝ ((fun v ↦ gridToReal (v - v₂)) '' (↑D : Set (Grid 1))))
    have hv₁_mem : gridToReal (v₁ - v₂) ∈
        Submodule.span ℝ ((fun v ↦ gridToReal (v - v₂)) '' (↑D : Set (Grid 1))) :=
      Submodule.subset_span ⟨v₁, Finset.mem_coe.mpr hv₁, rfl⟩
    have hv₁_ne : gridToReal (v₁ - v₂) ≠ 0 :=
      gridToReal_eq_zero_iff.not.mpr (sub_ne_zero.mpr hne)
    have : Nontrivial
        ↥(Submodule.span ℝ ((fun v ↦ gridToReal (v - v₂)) '' (↑D : Set (Grid 1)))) :=
      ⟨⟨⟨gridToReal (v₁ - v₂), hv₁_mem⟩, 0, fun h ↦ hv₁_ne (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank ℝ
        (Submodule.span ℝ ((fun v ↦ gridToReal (v - v₂)) '' (↑D : Set (Grid 1)))) :=
      Module.finrank_pos
    have hfin1 : Module.finrank ℝ (Fin 1 → ℝ) = 1 := Module.finrank_fin_fun ℝ
    omega

/-- Sharp counterexample in dimension $2$: the $1 \times 2$ domino $D = \{(0, 0), (1, 0)\}$
has prime cardinality $2$, yet admits a non-strongly-periodic tiling of $\mathbb{Z}^2$. -/
theorem exists_not_isStronglyPeriodic_tiling_prime_card_two :
    Nat.Prime ({![0, 0], ![1, 0]} : Finset (Grid 2)).card ∧
      ∃ c ∈ tilingsBy ({![0, 0], ![1, 0]} : Finset (Grid 2)), ¬ IsStronglyPeriodic c := by
  let D : Finset (Grid 2) := {![0, 0], ![1, 0]}
  change Nat.Prime D.card ∧ ∃ c ∈ tilingsBy D, ¬ IsStronglyPeriodic c
  have hne : (![0, 0] : Grid 2) ≠ ![1, 0] := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hcard : D.card = 2 := by
    dsimp [D]
    rw [Finset.card_pair hne]
  let c : IntConfig 2 := fun x ↦
    if (if x 1 = 0 then x 0 % 2 = 1 else x 0 % 2 = 0) then 1 else 0
  have hc_til : c ∈ tilingsBy D := by
    rw [mem_tilingsBy_iff, isTilingBy_iff_sum_eq_one, isBinaryConfig_iff]
    refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
    · dsimp only [c]; split_ifs <;> simp
    · dsimp only [D]
      rw [Finset.sum_pair hne]
      have h0 : (u - (![0, 0] : Grid 2)) 0 = u 0 ∧ (u - (![0, 0] : Grid 2)) 1 = u 1 := by simp
      have h1 : (u - (![1, 0] : Grid 2)) 0 = u 0 - 1 ∧ (u - (![1, 0] : Grid 2)) 1 = u 1 := by
        simp
      have hmod : (u 0 % 2 = 0 ∧ (u 0 - 1) % 2 = 1) ∨ (u 0 % 2 = 1 ∧ (u 0 - 1) % 2 = 0) := by
        omega
      dsimp only [c]
      rw [h0.1, h0.2, h1.1, h1.2]
      by_cases hy : u 1 = 0 <;> rcases hmod with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [hy, ha, hb]
  have hc_not : ¬ IsStronglyPeriodic c := by
    intro hsp
    obtain ⟨k, hk_pos, hper⟩ := exists_coord_period_of_isStronglyPeriodic hsp
    have hk := isPeriodicWith_iff.mp (hper 1) ![1, 0]
    have hadd : ![1, 0] + (k : ℤ) • stdBasisInt 2 1 = ![1, (k : ℤ)] := by
      ext i; fin_cases i <;> simp [stdBasisInt_apply]
    rw [hadd] at hk
    have hk0 : k ≠ 0 := hk_pos.ne'
    have hv1 : c ![1, (k : ℤ)] = 0 := by simp [c, hk0]
    have hv0 : c ![1, 0] = 1 := by simp [c]
    omega
  exact ⟨by rw [hcard]; exact Nat.prime_two, c, hc_til, hc_not⟩

/-- In positive dimension $d \ge 1$, it does not hold in general that every tiling by a finite
tile of prime cardinality is strongly periodic. -/
theorem not_forall_isStronglyPeriodic_of_isTilingBy_prime_card :
    ¬ ∀ (d : ℕ) [NeZero d] (D : Finset (Grid d)),
      Nat.Prime D.card → ∀ c ∈ tilingsBy D, IsStronglyPeriodic c := by
  intro h
  obtain ⟨hp, c, hc, hnot⟩ := exists_not_isStronglyPeriodic_tiling_prime_card_two
  exact hnot (h 2 ({![0, 0], ![1, 0]}) hp c hc)

/-! ### Examples 1 and 3: $2 \times 2$ square lift and $4$-tile in $\mathbb{Z}^3$ -/

/-- The $2 \times 2$ square tile $S = \{0, 1\}^2 \subseteq \mathbb{Z}^2$. -/
def squareTile2D : Finset (Grid 2) := {![0, 0], ![0, 1], ![1, 0], ![1, 1]}

/-- Definitional expansion of `squareTile2D`. -/
lemma squareTile2D_def :
    squareTile2D = ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Grid 2)) := by rfl

/-- The $4$-element 3D corner tile $D = \{(0,0,0), (1,0,0), (0,1,0), (0,0,1)\}$. -/
def fourTile3D : Finset (Grid 3) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}

/-- Definitional expansion of `fourTile3D`. -/
lemma fourTile3D_def :
    fourTile3D = ({![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Finset (Grid 3)) := by rfl

/-- Lifting a 2D configuration $a$ to 3D via $c(x_0, x_1, x_2) = a(x_0 + x_2, x_1 + x_2)$. -/
def liftSquareToFourTile (a : IntConfig 2) : IntConfig 3 :=
  fun x ↦ a ![x 0 + x 2, x 1 + x 2]

/-- Definitional expansion of `liftSquareToFourTile`. -/
lemma liftSquareToFourTile_def (a : IntConfig 2) :
    liftSquareToFourTile a = fun x ↦ a ![x 0 + x 2, x 1 + x 2] := by rfl

/-- Coordinatewise evaluation of `liftSquareToFourTile`. -/
@[simp, grind =] lemma liftSquareToFourTile_apply (a : IntConfig 2) (x : Grid 3) :
    liftSquareToFourTile a x = a ![x 0 + x 2, x 1 + x 2] := by rfl

/-- Lifting a 2D tiling by `squareTile2D` produces a 3D tiling by `fourTile3D`. -/
theorem isTilingBy_liftSquareToFourTile_of_isTilingBy {a : IntConfig 2}
    (ha : IsTilingBy squareTile2D a) :
    IsTilingBy fourTile3D (liftSquareToFourTile a) := by
  rw [isTilingBy_iff_sum_eq_one] at ha ⊢
  refine ⟨isBinaryConfig_iff.mpr fun u ↦ (isBinaryConfig_iff.mp ha.1) _, fun u ↦ ?_⟩
  let y : Grid 2 := ![u 0 + u 2, u 1 + u 2]
  have hsum4 : ∑ v ∈ fourTile3D, liftSquareToFourTile a (u - v) =
      liftSquareToFourTile a (u - ![0, 0, 0]) + liftSquareToFourTile a (u - ![1, 0, 0]) +
      liftSquareToFourTile a (u - ![0, 1, 0]) + liftSquareToFourTile a (u - ![0, 0, 1]) := by
    rw [fourTile3D_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hsumS : ∑ w ∈ squareTile2D, a (y - w) =
      a (y - ![0, 0]) + a (y - ![0, 1]) + a (y - ![1, 0]) + a (y - ![1, 1]) := by
    rw [squareTile2D_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have e0 : liftSquareToFourTile a (u - ![0, 0, 0]) = a (y - ![0, 0]) := by
    rw [liftSquareToFourTile_apply]
    exact congrArg a (by ext i; fin_cases i <;> simp [y])
  have e1 : liftSquareToFourTile a (u - ![1, 0, 0]) = a (y - ![1, 0]) := by
    rw [liftSquareToFourTile_apply]
    exact congrArg a (by ext i; fin_cases i <;> simp [y]; ring)
  have e2 : liftSquareToFourTile a (u - ![0, 1, 0]) = a (y - ![0, 1]) := by
    rw [liftSquareToFourTile_apply]
    exact congrArg a (by ext i; fin_cases i <;> simp [y]; ring)
  have e3 : liftSquareToFourTile a (u - ![0, 0, 1]) = a (y - ![1, 1]) := by
    rw [liftSquareToFourTile_apply]
    exact congrArg a (by ext i; fin_cases i <;> simp [y] <;> ring)
  rw [hsum4, e0, e1, e2, e3]
  have hy1 := ha.2 y
  rw [hsumS] at hy1
  linarith

/-- Every lifted configuration `liftSquareToFourTile a` is $(1, 1, -1)$-periodic. -/
theorem isPeriodicWith_liftSquareToFourTile (a : IntConfig 2) :
    IsPeriodicWith (liftSquareToFourTile a) ![1, 1, -1] := by
  rw [isPeriodicWith_iff]
  intro x
  rw [liftSquareToFourTile_apply, liftSquareToFourTile_apply]
  exact congrArg a (by ext i; fin_cases i <;> simp <;> ring)

/-- The $x_2 = 0$ slice of `liftSquareToFourTile a` equals $a$. -/
theorem liftSquareToFourTile_slice (a : IntConfig 2) (x₀ x₁ : ℤ) :
    liftSquareToFourTile a ![x₀, x₁, 0] = a ![x₀, x₁] := by
  simp [liftSquareToFourTile_apply]

/-- Lifting preserves non-strong-periodicity. -/
theorem not_isStronglyPeriodic_liftSquareToFourTile {a : IntConfig 2}
    (ha : ¬ IsStronglyPeriodic a) :
    ¬ IsStronglyPeriodic (liftSquareToFourTile a) := by
  intro hsp
  obtain ⟨k, hk_pos, hper⟩ := exists_coord_period_of_isStronglyPeriodic hsp
  apply ha
  refine isStronglyPeriodic_iff_exists_coord_period.mpr ⟨k, hk_pos, fun i ↦ ?_⟩
  rw [isPeriodicWith_iff]
  intro x
  have hx_eq : x = ![x 0, x 1] := by ext j; fin_cases j <;> rfl
  fin_cases i
  · change a (x + (k : ℤ) • stdBasisInt 2 0) = a x
    have h3 := isPeriodicWith_iff.mp (hper 0) ![x 0, x 1, 0]
    have hadd3 : ![x 0, x 1, 0] + (k : ℤ) • stdBasisInt 3 0 = ![x 0 + (k : ℤ), x 1, 0] := by
      ext j; fin_cases j <;> simp [stdBasisInt_apply]
    have hadd2 : x + (k : ℤ) • stdBasisInt 2 0 = ![x 0 + (k : ℤ), x 1] := by
      ext j; fin_cases j <;> simp [stdBasisInt_apply]
    rw [hadd3, liftSquareToFourTile_slice, liftSquareToFourTile_slice] at h3
    rw [hadd2, h3, ← hx_eq]
  · change a (x + (k : ℤ) • stdBasisInt 2 1) = a x
    have h3 := isPeriodicWith_iff.mp (hper 1) ![x 0, x 1, 0]
    have hadd3 : ![x 0, x 1, 0] + (k : ℤ) • stdBasisInt 3 1 = ![x 0, x 1 + (k : ℤ), 0] := by
      ext j; fin_cases j <;> simp [stdBasisInt_apply]
    have hadd2 : x + (k : ℤ) • stdBasisInt 2 1 = ![x 0, x 1 + (k : ℤ)] := by
      ext j; fin_cases j <;> simp [stdBasisInt_apply]
    rw [hadd3, liftSquareToFourTile_slice, liftSquareToFourTile_slice] at h3
    rw [hadd2, h3, ← hx_eq]

/-- Shifted-row tiling of $\mathbb{Z}^2$ by $2 \times 2$ squares: row $x_1 = 0$ is shifted by
$1$ horizontally relative to all other even rows $x_1 = 2m \neq 0$. -/
def shiftedRowSquareTiling : IntConfig 2 := fun x ↦
  if x 1 % 2 = 0 ∧ (if x 1 = 0 then x 0 % 2 = 1 else x 0 % 2 = 0) then 1 else 0

/-- Definitional expansion of `shiftedRowSquareTiling`. -/
lemma shiftedRowSquareTiling_def : shiftedRowSquareTiling = fun x : Grid 2 ↦
    if x 1 % 2 = 0 ∧ (if x 1 = 0 then x 0 % 2 = 1 else x 0 % 2 = 0) then 1 else 0 := by rfl

/-- Evaluation of `shiftedRowSquareTiling`. -/
@[simp, grind =] lemma shiftedRowSquareTiling_apply (x : Grid 2) :
    shiftedRowSquareTiling x =
      if x 1 % 2 = 0 ∧ (if x 1 = 0 then x 0 % 2 = 1 else x 0 % 2 = 0) then 1 else 0 := by rfl

/-- `shiftedRowSquareTiling` is a valid tiling of $\mathbb{Z}^2$ by `squareTile2D`. -/
theorem shiftedRowSquareTiling_mem_tilingsBy_squareTile2D :
    shiftedRowSquareTiling ∈ tilingsBy squareTile2D := by
  rw [mem_tilingsBy_iff, isTilingBy_iff_sum_eq_one, isBinaryConfig_iff]
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [shiftedRowSquareTiling_apply]; split_ifs <;> simp
  · rw [squareTile2D_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [shiftedRowSquareTiling_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    have hx : (u 0 % 2 = 0 ∧ (u 0 - 1) % 2 = 1) ∨ (u 0 % 2 = 1 ∧ (u 0 - 1) % 2 = 0) := by omega
    have hy : (u 1 % 2 = 0 ∧ (u 1 - 1) % 2 = 1) ∨ (u 1 % 2 = 1 ∧ (u 1 - 1) % 2 = 0) := by omega
    rcases hy with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
    · have hu1m : u 1 - 1 ≠ 0 := by omega
      by_cases hu1 : u 1 = 0 <;> rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
        simp [hy0, hy1, hu1, hu1m, hx0, hx1]
    · have hu1_ne : u 1 ≠ 0 := by omega
      by_cases hu1m : u 1 - 1 = 0 <;> rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ <;>
        simp [hy0, hy1, hu1_ne, hu1m, hx0, hx1]

/-- `shiftedRowSquareTiling` is not strongly periodic. -/
theorem not_isStronglyPeriodic_shiftedRowSquareTiling :
    ¬ IsStronglyPeriodic shiftedRowSquareTiling := by
  intro hsp
  obtain ⟨k, hk_pos, hper⟩ := exists_coord_period_of_isStronglyPeriodic hsp
  have hk := isPeriodicWith_iff.mp (hper 1) ![1, 0]
  have hadd : ![1, 0] + (k : ℤ) • stdBasisInt 2 1 = ![1, (k : ℤ)] := by
    ext i; fin_cases i <;> simp [stdBasisInt_apply]
  rw [hadd] at hk
  have hk0 : k ≠ 0 := hk_pos.ne'
  have hv1 : shiftedRowSquareTiling ![1, (k : ℤ)] = 0 := by simp [hk0]
  have hv0 : shiftedRowSquareTiling ![1, 0] = 1 := by simp
  omega

/-- The 3D tile `fourTile3D` admits tilings of $\mathbb{Z}^3$ that are not strongly periodic. -/
theorem exists_not_isStronglyPeriodic_tiling_fourTile3D :
    ∃ c ∈ tilingsBy fourTile3D, ¬ IsStronglyPeriodic c :=
  ⟨liftSquareToFourTile shiftedRowSquareTiling,
    mem_tilingsBy_iff.mpr (isTilingBy_liftSquareToFourTile_of_isTilingBy
      (mem_tilingsBy_iff.mp shiftedRowSquareTiling_mem_tilingsBy_squareTile2D)),
    not_isStronglyPeriodic_liftSquareToFourTile not_isStronglyPeriodic_shiftedRowSquareTiling⟩

private lemma isDeterministicInDir_of_unique_extreme_tile {X : Set (IntConfig d)}
    {D : Finset (Grid d)} (hX_pos : tileCharPoly D ∈ subshiftPeriodizerIdeal X)
    (hX_neg : tileCharPoly (D.image (-·)) ∈ subshiftPeriodizerIdeal X)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hext : (∃ v ∈ D, ∀ w ∈ D, w ≠ v →
        inner ℝ (gridToEuclidean v) u < inner ℝ (gridToEuclidean w) u) ∨
      (∃ v ∈ D, ∀ w ∈ D, w ≠ v →
        inner ℝ (gridToEuclidean w) u < inner ℝ (gridToEuclidean v) u)) :
    IsDeterministicInDir X u := by
  rcases hext with ⟨v, hvD, hmin⟩ | ⟨v, hvD, hmax⟩
  · refine isDeterministicInDir_of_periodizer_corner
      ((subshiftPeriodizerIdeal X).mul_mem_left (uMonomialC d (-v)) hX_pos)
      ?_ hu ?_
    · rw [mem_polySupport_iff, coeff_uMonomialC_mul, zero_sub, neg_neg, coeff_tileCharPoly]
      simp [hvD]
    · intro z hz hz0
      rw [mem_polySupport_iff, coeff_uMonomialC_mul, sub_neg_eq_add, coeff_tileCharPoly] at hz
      have hzv : z + v ∈ D := by by_contra hnot; simp [hnot] at hz
      have hne : z + v ≠ v := by simpa using hz0
      have hlt := hmin (z + v) hzv hne
      rw [mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero]
      have hadd : inner ℝ (gridToEuclidean (z + v)) u =
          inner ℝ (gridToEuclidean z) u + inner ℝ (gridToEuclidean v) u := by
        rw [gridToEuclidean_add, inner_add_left]
      linarith
  · refine isDeterministicInDir_of_periodizer_corner
      ((subshiftPeriodizerIdeal X).mul_mem_left (uMonomialC d v) hX_neg)
      ?_ hu ?_
    · rw [mem_polySupport_iff, coeff_uMonomialC_mul, zero_sub, coeff_tileCharPoly]
      simp [Finset.mem_image.mpr ⟨v, hvD, rfl⟩]
    · intro z hz hz0
      rw [mem_polySupport_iff, coeff_uMonomialC_mul, coeff_tileCharPoly] at hz
      have hzv : z - v ∈ D.image (-·) := by by_contra hnot; simp [hnot] at hz
      rcases Finset.mem_image.mp hzv with ⟨w, hwD, hw_eq⟩
      have hzw : z = v - w := by
        have := congrArg (· + v) hw_eq.symm
        simpa [sub_add_cancel, sub_eq_neg_add] using this
      have hw_ne : w ≠ v := fun h ↦ hz0 (by simp [hzw, h])
      have hlt := hmax w hwD hw_ne
      rw [mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero, hzw,
        gridToEuclidean_sub, inner_sub_left]
      linarith

private lemma unique_extreme_fourTile3D_of_sum_zero {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) (hsum : u 0 + u 1 + u 2 = 0) :
    (∃ v ∈ fourTile3D, ∀ w ∈ fourTile3D, w ≠ v →
        inner ℝ (gridToEuclidean v) u < inner ℝ (gridToEuclidean w) u) ∨
      (∃ v ∈ fourTile3D, ∀ w ∈ fourTile3D, w ≠ v →
        inner ℝ (gridToEuclidean w) u < inner ℝ (gridToEuclidean v) u) := by
  have hmem : (![0, 0, 0] : Grid 3) ∈ fourTile3D ∧ (![1, 0, 0] : Grid 3) ∈ fourTile3D ∧
      (![0, 1, 0] : Grid 3) ∈ fourTile3D ∧ (![0, 0, 1] : Grid 3) ∈ fourTile3D := by
    rw [fourTile3D_def]; decide
  have h000 : inner ℝ (gridToEuclidean (![0, 0, 0] : Grid 3)) u = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [gridToEuclidean_apply]
  have h100 : inner ℝ (gridToEuclidean (![1, 0, 0] : Grid 3)) u = u 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [gridToEuclidean_apply]
  have h010 : inner ℝ (gridToEuclidean (![0, 1, 0] : Grid 3)) u = u 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [gridToEuclidean_apply]
  have h001 : inner ℝ (gridToEuclidean (![0, 0, 1] : Grid 3)) u = u 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [gridToEuclidean_apply]
  have hw_cases : ∀ w ∈ fourTile3D,
      w = ![0, 0, 0] ∨ w = ![1, 0, 0] ∨ w = ![0, 1, 0] ∨ w = ![0, 0, 1] := by
    intro w hw; rw [fourTile3D_def] at hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hw)))
  have hnot0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
    hu (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
  rcases lt_trichotomy (u 0) 0 with h0n | h0z | h0p <;>
    rcases lt_trichotomy (u 1) 0 with h1n | h1z | h1p <;>
    rcases lt_trichotomy (u 2) 0 with h2n | h2z | h2p
  all_goals first
    | (exfalso; linarith)
    | (exfalso; exact hnot0 ⟨h0z, h1z, h2z⟩)
    | (refine Or.inl ⟨![1, 0, 0], hmem.2.1, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h100]; simp [h000, h010, h001]; linarith))
    | (refine Or.inr ⟨![1, 0, 0], hmem.2.1, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h100]; simp [h000, h010, h001]; linarith))
    | (refine Or.inl ⟨![0, 1, 0], hmem.2.2.1, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h010]; simp [h000, h100, h001]; linarith))
    | (refine Or.inr ⟨![0, 1, 0], hmem.2.2.1, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h010]; simp [h000, h100, h001]; linarith))
    | (refine Or.inl ⟨![0, 0, 1], hmem.2.2.2, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h001]; simp [h000, h100, h010]; linarith))
    | (refine Or.inr ⟨![0, 0, 1], hmem.2.2.2, fun w hw hne ↦ ?_⟩;
        rcases hw_cases w hw with rfl | rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | (rw [h001]; simp [h000, h100, h010]; linarith))

private lemma isDeterministicInDir_of_diffBinomialC_mem_periodizer {X : Set (IntConfig d)}
    {s : Grid d} (hs_ne : s ≠ 0) (hs_per : diffBinomialC d s ∈ subshiftPeriodizerIdeal X)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hs_pos : 0 < inner ℝ (gridToEuclidean s) u) :
    IsDeterministicInDir X u := by
  have hcoeff (v : Grid d) : (diffBinomialC d s).coeff v =
      (if s = v then (1 : ℂ) else 0) - (if (0 : Grid d) = v then 1 else 0) := by
    rw [diffBinomialC_def, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    change (AddMonoidAlgebra.single s (1 : ℂ)).coeff v -
      (AddMonoidAlgebra.single (0 : Grid d) (1 : ℂ)).coeff v = _
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine isDeterministicInDir_of_periodizer_corner hs_per ?_ hu fun v hv hv0 ↦ ?_
  · rw [mem_polySupport_iff, hcoeff 0]; simp [hs_ne]
  · rw [mem_polySupport_iff, hcoeff v] at hv
    have hvs : v = s := by
      by_contra hne
      simp [Ne.symm hne, Ne.symm hv0] at hv
    rw [hvs, mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero]
    exact hs_pos

/-- Every `fourTile3D`-tiling $c$ with a diagonal period $k(1, 1, 1)$ ($k > 0$) has a finite,
strongly periodic orbit closure $\overline{\mathcal{O}(c)}$, and in particular $c$ itself is
strongly periodic. -/
theorem isStronglyPeriodic_orbitClosure_of_isTilingBy_fourTile3D_of_periodic {c : IntConfig 3}
    (hc : c ∈ tilingsBy fourTile3D) {k : ℕ} (hk : 0 < k)
    (hper : IsPeriodicWith c ((k : ℤ) • ![1, 1, 1])) :
    ∀ c' ∈ orbitClosure c, IsStronglyPeriodic c' := by
  let X := orbitClosure c
  have hc_fin : IsFinitaryConfig c := (hasFiniteAlphabet_tilingsBy fourTile3D).isFinitaryConfig hc
  have hX_pos : tileCharPoly fourTile3D ∈ subshiftPeriodizerIdeal X :=
    periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure c
      (tileCharPoly_mem_periodizerIdeal_of_isTilingBy (mem_tilingsBy_iff.mp hc))
  have hX_neg : tileCharPoly (fourTile3D.image (-·)) ∈ subshiftPeriodizerIdeal X :=
    periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure c
      (mem_subshiftPeriodizerIdeal_iff.mp
        (tileCharPoly_neg_mem_subshiftPeriodizerIdeal fourTile3D) c hc)
  let t : Grid 3 := (k : ℤ) • ![1, 1, 1]
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0
    simp only [t, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Pi.zero_apply] at h
    omega
  have ht_per : diffBinomialC 3 t ∈ subshiftPeriodizerIdeal X := by
    apply subshiftAnnihilatorIdeal_le_subshiftPeriodizerIdeal X
    rw [subshiftAnnihilatorIdeal_orbitClosure, mem_annihilatorIdeal_iff,
      convolveC_diffBinomialC_eq_zero_iff]
    exact hper
  have hnt_per : diffBinomialC 3 (-t) ∈ subshiftPeriodizerIdeal X := by
    have heq : diffBinomialC 3 (-t) = -uMonomialC 3 (-t) * diffBinomialC 3 t := by
      rw [diffBinomialC_def, diffBinomialC_def]
      have hmul : uMonomialC 3 (-t) * uMonomialC 3 t = 1 := by
        rw [uMonomialC_mul, neg_add_cancel, uMonomialC_zero]
      calc
        uMonomialC 3 (-t) - 1 = uMonomialC 3 (-t) - uMonomialC 3 (-t) * uMonomialC 3 t := by
          rw [hmul]
        _ = -uMonomialC 3 (-t) * (uMonomialC 3 t - 1) := by ring
    rw [heq]
    exact (subshiftPeriodizerIdeal X).mul_mem_left _ ht_per
  refine (finite_of_isDeterministicInEveryDir (isClosed_orbitClosure c)
    (mapsTo_translate_orbitClosure c) (hasFiniteAlphabet_orbitClosure hc_fin)
    fun u hu ↦ ?_).2
  by_cases hdot : inner ℝ (gridToEuclidean t) u = 0
  · have hsum0 : u 0 + u 1 + u 2 = 0 := by
      have h1 : inner ℝ (gridToEuclidean t) u = (k : ℝ) * (u 0 + u 1 + u 2) := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [t, gridToEuclidean_apply]
        ring
      rw [h1, mul_eq_zero] at hdot
      exact hdot.resolve_left (Nat.cast_ne_zero.mpr hk.ne')
    exact isDeterministicInDir_of_unique_extreme_tile hX_pos hX_neg hu
      (unique_extreme_fourTile3D_of_sum_zero hu hsum0)
  · rcases lt_or_gt_of_ne hdot with hneg | hpos
    · refine isDeterministicInDir_of_diffBinomialC_mem_periodizer (neg_ne_zero.mpr ht_ne)
        hnt_per hu ?_
      rw [gridToEuclidean_neg, inner_neg_left, neg_pos]
      exact hneg
    · exact isDeterministicInDir_of_diffBinomialC_mem_periodizer ht_ne ht_per hu hpos

/-! ### Example 2 and Remark 2: Lee-sphere tilings and Golomb–Welch equivalence -/

private noncomputable def indicatorConfig (C : Set (Grid d)) : IntConfig d :=
  fun x ↦ @ite ℤ (x ∈ C) (Classical.propDecidable _) 1 0

private lemma indicatorConfig_apply (C : Set (Grid d)) (x : Grid d) :
    indicatorConfig C x = @ite ℤ (x ∈ C) (Classical.propDecidable _) 1 0 := by rfl

private lemma isBinaryConfig_indicatorConfig (C : Set (Grid d)) :
    IsBinaryConfig (indicatorConfig C) := by
  rw [isBinaryConfig_iff]
  intro x
  rw [indicatorConfig_apply]
  split_ifs <;> simp

private lemma setOf_indicatorConfig_eq_one (C : Set (Grid d)) :
    {x : Grid d | indicatorConfig C x = 1} = C := by
  ext x
  rw [Set.mem_ofPred_eq, indicatorConfig_apply]
  split_ifs with hx <;> simp [hx]

/-- Equivalence between `IsTilingBy D c` and `Combinatorics.Grid.IsGridTiling D {x | c x = 1}`
for binary configurations. -/
theorem isTilingBy_iff_isGridTiling {D : Finset (Grid d)} {c : IntConfig d} :
    IsTilingBy D c ↔
      IsBinaryConfig c ∧ Combinatorics.Grid.IsGridTiling D {x : Grid d | c x = 1} :=
  by rw [isTilingBy_iff_unique_one_in_neg_tile, Combinatorics.Grid.isGridTiling_iff]; rfl

private lemma intAxisPoint_eq_smul_stdBasisInt (d : ℕ) (i : Fin d) (m : ℤ) :
    intAxisPoint d i m = m • stdBasisInt d i := by
  ext j
  rw [intAxisPoint_apply, Pi.smul_apply, smul_eq_mul, stdBasisInt_apply]
  split_ifs <;> simp

/-- Equivalence between strong periodicity of a binary configuration $c$ and
`Combinatorics.Grid.IsStronglyPeriodicGridSet {x | c x = 1}`. -/
theorem isStronglyPeriodic_iff_isStronglyPeriodicGridSet {c : IntConfig d}
    (hc : IsBinaryConfig c) :
    IsStronglyPeriodic c ↔
      Combinatorics.Grid.IsStronglyPeriodicGridSet {x : Grid d | c x = 1} := by
  have hbin := isBinaryConfig_iff.mp hc
  rw [isStronglyPeriodic_iff_exists_coord_period, isStronglyPeriodicGridSet_iff]
  refine exists_congr fun k ↦ and_congr Iff.rfl ?_
  rw [isLatticePeriodic_iff, forall_comm]
  refine forall_congr' fun i ↦ ?_
  rw [isPeriodicWith_iff]
  constructor
  · intro h x
    simp only [Set.mem_ofPred_eq, intAxisPoint_eq_smul_stdBasisInt, h x]
  · intro h x
    have hiff := h x
    rw [intAxisPoint_eq_smul_stdBasisInt] at hiff
    simp only [Set.mem_ofPred_eq] at hiff
    rcases hbin (x + (k : ℤ) • stdBasisInt d i) with h0 | h1 <;>
      rcases hbin x with g0 | g1 <;> simp_all

private lemma isTilingBy_indicatorConfig_iff {D : Finset (Grid d)} {C : Set (Grid d)} :
    IsTilingBy D (indicatorConfig C) ↔ Combinatorics.Grid.IsGridTiling D C := by
  rw [isTilingBy_iff_isGridTiling, setOf_indicatorConfig_eq_one]
  exact and_iff_right (isBinaryConfig_indicatorConfig C)

private lemma isStronglyPeriodic_indicatorConfig_iff {C : Set (Grid d)} :
    IsStronglyPeriodic (indicatorConfig C) ↔ Combinatorics.Grid.IsStronglyPeriodicGridSet C := by
  rw [isStronglyPeriodic_iff_isStronglyPeriodicGridSet (isBinaryConfig_indicatorConfig C),
    setOf_indicatorConfig_eq_one]

/-- Golomb–Welch low-dimension Lee-sphere tiling theorem: for $d \le 2$ and all
$r \in \mathbb{N}$, $B_r^d$ admits a strongly periodic tiling of $\mathbb{Z}^d$. -/
theorem exists_stronglyPeriodic_tiling_leeSphere_of_le_two {d : ℕ} (hd : d ≤ 2) (r : ℕ) :
    ∃ c ∈ tilingsBy (leeSphere d r), IsStronglyPeriodic c := by
  obtain ⟨C, htil, hsp⟩ := exists_stronglyPeriodic_gridTiling_intL1Ball_of_le_two hd r
  exact ⟨indicatorConfig C, mem_tilingsBy_iff.mpr (isTilingBy_indicatorConfig_iff.mpr htil),
    isStronglyPeriodic_indicatorConfig_iff.mpr hsp⟩

/-- Golomb–Welch radius-$1$ Lee-sphere tiling theorem: for every $d \in \mathbb{N}$, $B_1^d$
admits a strongly periodic tiling of $\mathbb{Z}^d$. -/
theorem exists_stronglyPeriodic_tiling_leeSphere_one (d : ℕ) :
    ∃ c ∈ tilingsBy (leeSphere d 1), IsStronglyPeriodic c := by
  obtain ⟨C, htil, hsp⟩ := exists_stronglyPeriodic_gridTiling_intL1Ball_one d
  exact ⟨indicatorConfig C, mem_tilingsBy_iff.mpr (isTilingBy_indicatorConfig_iff.mpr htil),
    isStronglyPeriodic_indicatorConfig_iff.mpr hsp⟩

/-- The tiling subshift $T_{B_2^2}$ of radius-$2$ Lee-sphere tilings in $\mathbb{Z}^2$ is
non-empty. -/
theorem tilingsBy_leeSphere_two_nonempty : (tilingsBy (leeSphere 2 2)).Nonempty :=
  let ⟨c, hc, _⟩ := exists_stronglyPeriodic_tiling_leeSphere_of_le_two (d := 2) (by omega) 2
  ⟨c, hc⟩

/-- The radius-$2$ Lee sphere $B_2^d$ does not have an empty tiling subshift across all
dimensions $2 \le d \le 5$, since $B_2^2$ admits a strongly periodic tiling of $\mathbb{Z}^2$. -/
theorem not_forall_tilingsBy_leeSphere_two_empty_of_two_le_five :
    ¬ ∀ d : ℕ, 2 ≤ d → d ≤ 5 → tilingsBy (leeSphere d 2) = ∅ := by
  intro h
  obtain ⟨c, hc⟩ := tilingsBy_leeSphere_two_nonempty
  rw [h 2 (by omega) (by omega)] at hc
  exact Set.notMem_empty c hc

/-- `WeakGolombWelchConjectureAt d r` holds iff `tilingsBy (leeSphere d r)` contains no
strongly periodic configuration. -/
theorem weakGolombWelchConjectureAt_iff_no_stronglyPeriodic_tiling (d r : ℕ) :
    Combinatorics.Grid.WeakGolombWelchConjectureAt d r ↔
      ¬ ∃ c ∈ tilingsBy (leeSphere d r), IsStronglyPeriodic c := by
  rw [weakGolombWelchConjectureAt_iff]
  refine not_congr ⟨fun ⟨C, htil, hsp⟩ ↦ ?_, fun ⟨c, hc, hsp⟩ ↦ ?_⟩
  · exact ⟨indicatorConfig C, mem_tilingsBy_iff.mpr (isTilingBy_indicatorConfig_iff.mpr htil),
      isStronglyPeriodic_indicatorConfig_iff.mpr hsp⟩
  · have hc' := isTilingBy_iff_isGridTiling.mp (mem_tilingsBy_iff.mp hc)
    exact ⟨{x | c x = 1}, hc'.2, (isStronglyPeriodic_iff_isStronglyPeriodicGridSet hc'.1).mp hsp⟩

/-- `StrongGolombWelchConjectureAt d r` holds iff `tilingsBy (leeSphere d r) = ∅`. -/
theorem strongGolombWelchConjectureAt_iff_tilingsBy_empty (d r : ℕ) :
    Combinatorics.Grid.StrongGolombWelchConjectureAt d r ↔ tilingsBy (leeSphere d r) = ∅ := by
  rw [strongGolombWelchConjectureAt_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h c hc ↦ h ⟨{x | c x = 1},
    (isTilingBy_iff_isGridTiling.mp (mem_tilingsBy_iff.mp hc)).2⟩,
    fun h ⟨C, htil⟩ ↦ h (indicatorConfig C)
      (mem_tilingsBy_iff.mpr (isTilingBy_indicatorConfig_iff.mpr htil))⟩

private lemma supp_inter_zero_elim
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f : LaurentPolyC d}
    (hf : ↑(polySupport f) ∩ subspaceGrid S = {0}) :
    (0 : Grid d) ∈ polySupport f ∧ ∀ v ∈ polySupport f, gridToEuclidean v ∈ S ↔ v = 0 := by
  refine ⟨?_, fun v hv ↦ ⟨fun hvS ↦ ?_, fun hv0 ↦ by simp [hv0]⟩⟩
  · have hmem : (0 : Grid d) ∈ (↑(polySupport f) : Set (Grid d)) ∩ subspaceGrid S :=
      hf ▸ Set.mem_singleton 0
    exact Finset.mem_coe.mp hmem.1
  · have hmem : v ∈ (↑(polySupport f) : Set (Grid d)) ∩ subspaceGrid S :=
      ⟨Finset.mem_coe.mpr hv, mem_subspaceGrid_iff.mpr hvS⟩
    rwa [hf, Set.mem_singleton_iff] at hmem

/-- If the $S$-fibers of $f_{B_2^d}$ generate $1$ for every hyperplane
$S = \langle \vec{u} \rangle^\perp$, then every tiling by $B_2^d$ is strongly periodic and the
weak and strong Golomb–Welch conjectures at $(d, 2)$ are equivalent. -/
theorem weakGolombWelchConjectureAt_two_iff_strong_of_fiber_gen {d : ℕ}
    (hfiber : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      (1 : LaurentPolyC d) ∈ restrictIdealToSubspace (orthogonalHyperplane u)
        (Ideal.span {tileCharPoly (leeSphere d 2)})) :
    (∀ c ∈ tilingsBy (leeSphere d 2), IsStronglyPeriodic c) ∧
      (Combinatorics.Grid.WeakGolombWelchConjectureAt d 2 ↔
        Combinatorics.Grid.StrongGolombWelchConjectureAt d 2) := by
  have hall : ∀ c ∈ tilingsBy (leeSphere d 2), IsStronglyPeriodic c := by
    refine (finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero
      (isClosed_tilingsBy (leeSphere d 2)) (mapsTo_translate_tilingsBy (leeSphere d 2))
      (hasFiniteAlphabet_tilingsBy (leeSphere d 2)) fun u hu ↦ ?_).2
    obtain ⟨f, hf_span, hf_supp⟩ :=
      (one_mem_restrictIdealToSubspace_iff (orthogonalHyperplane u)
        (Ideal.span {tileCharPoly (leeSphere d 2)})).mp (hfiber u hu)
    have hle : Ideal.span {tileCharPoly (leeSphere d 2)} ≤
        subshiftPeriodizerIdeal (tilingsBy (leeSphere d 2)) :=
      Ideal.span_le.mpr fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸
        tileCharPoly_mem_subshiftPeriodizerIdeal (leeSphere d 2)
    obtain ⟨h0, hiff⟩ := supp_inter_zero_elim hf_supp
    exact ⟨f, hle hf_span, h0, hiff⟩
  refine ⟨hall, weakGolombWelchConjectureAt_iff_strong_of_all_stronglyPeriodic fun C hC ↦ ?_⟩
  exact isStronglyPeriodic_indicatorConfig_iff.mp
    (hall (indicatorConfig C) (mem_tilingsBy_iff.mpr (isTilingBy_indicatorConfig_iff.mpr hC)))

/-! ### Section 4 fiber bridge and Examples 4, 5, and 6 -/

private lemma restrictToSubspace_sum {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {ι : Type*} (s : Finset ι) (g : ι → LaurentPolyC d) :
    restrictToSubspace S (∑ i ∈ s, g i) = ∑ i ∈ s, restrictToSubspace S (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, restrictToSubspace_add, ih]

private lemma isSubspaceFiber_monomialC {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {v : Grid d} (hv : v ∈ subspaceGrid S) (a : ℂ) :
    IsSubspaceFiber S (monomialC d v a) := by
  rw [isSubspaceFiber_iff]
  intro w hw
  rw [Finset.mem_coe, mem_polySupport_iff] at hw
  change (AddMonoidAlgebra.single v a).coeff w ≠ 0 at hw
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  by_cases hvw : v = w
  · rwa [← hvw]
  · simp [hvw] at hw

/-- If a finite $S$-fiber-ring linear combination of translated $S$-slices
`sliceFiber S f (u i)` equals a non-zero monomial $a \vec{x}^{\vec{v}}$ with
$\vec{v} \in \mathbb{Z}^d \cap S$, then $1 \in (f) \restriction S$. -/
theorem one_mem_restrictIdealToSubspace_of_linear_comb_sliceFiber
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {f : LaurentPolyC d}
    {ι : Type*} (s : Finset ι) (c : ι → subspaceFiberSubring S) (u : ι → Grid d)
    {v : Grid d} {a : ℂ} (ha : a ≠ 0) (hv : v ∈ subspaceGrid S)
    (hcomb : (∑ i ∈ s, (c i : LaurentPolyC d) * sliceFiber S f (u i)) = monomialC d v a) :
    (1 : LaurentPolyC d) ∈ restrictIdealToSubspace S (Ideal.span {f}) := by
  let g : LaurentPolyC d := ∑ i ∈ s, (c i : LaurentPolyC d) * (uMonomialC d (u i) * f)
  have hg_mem : g ∈ Ideal.span {f} := Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f)))
  have hg_res : restrictToSubspace S g = monomialC d v a := by
    dsimp only [g]
    rw [restrictToSubspace_sum, ← hcomb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [restrictToSubspace_mul_of_isSubspaceFiber (mem_subspaceFiberSubring_iff.mp (c i).2),
      sliceFiber_def]
  let h : LaurentPolyC d := monomialC d (-v) a⁻¹
  have hh_fib : IsSubspaceFiber S h :=
    isSubspaceFiber_monomialC (neg_mem_subspaceGrid_iff.mpr hv) a⁻¹
  refine mem_restrictIdealToSubspace_iff.mpr ⟨h * g, Ideal.mul_mem_left _ _ hg_mem, ?_⟩
  rw [restrictToSubspace_mul_of_isSubspaceFiber hh_fib, hg_res]
  change AddMonoidAlgebra.single (-v) a⁻¹ * AddMonoidAlgebra.single v a = 1
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ ha,
    AddMonoidAlgebra.one_def]

private lemma finite_and_stronglyPeriodic_tilingsBy_of_supp_inter {D : Finset (Grid d)}
    (hinter : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ∃ f ∈ Ideal.span {tileCharPoly D},
        ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0}) :
    (tilingsBy D).Finite ∧ ∀ c ∈ tilingsBy D, IsStronglyPeriodic c := by
  have hle : Ideal.span {tileCharPoly D} ≤ subshiftPeriodizerIdeal (tilingsBy D) :=
    Ideal.span_le.mpr fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸
      tileCharPoly_mem_subshiftPeriodizerIdeal D
  refine finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero
    (isClosed_tilingsBy D) (mapsTo_translate_tilingsBy D) (hasFiniteAlphabet_tilingsBy D)
    fun u hu ↦ ?_
  obtain ⟨f, hf_span, hf_supp⟩ := hinter u hu
  obtain ⟨h0, hiff⟩ := supp_inter_zero_elim hf_supp
  exact ⟨f, hle hf_span, h0, hiff⟩

private lemma isStronglyPeriodic_of_tileCharPoly_mem_periodizer_of_supp_inter
    {D : Finset (Grid d)}
    (hinter : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
      ∃ f ∈ Ideal.span {tileCharPoly D},
        ↑(polySupport f) ∩ subspaceGrid (orthogonalHyperplane u) = {0})
    {c : IntConfig d} (hc : IsFinitaryConfig c) (hper : tileCharPoly D ∈ periodizerIdeal c) :
    IsStronglyPeriodic c := by
  have hle : Ideal.span {tileCharPoly D} ≤ subshiftPeriodizerIdeal (orbitClosure c) :=
    Ideal.span_le.mpr fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸
      periodizerIdeal_le_subshiftPeriodizerIdeal_orbitClosure c hper
  refine (finite_and_stronglyPeriodic_of_periodizer_supp_inter_hyperplane_eq_zero
    (isClosed_orbitClosure c) (mapsTo_translate_orbitClosure c)
    (hasFiniteAlphabet_orbitClosure hc) fun u hu ↦ ?_).2 c (mem_orbitClosure_self c)
  obtain ⟨f, hf_span, hf_supp⟩ := hinter u hu
  obtain ⟨h0, hiff⟩ := supp_inter_zero_elim hf_supp
  exact ⟨f, hle hf_span, h0, hiff⟩

/-- For $n_1, n_2, n_3 \ge 2$, the set of tilings of $\mathbb{Z}^3$ by the missing-corner
parallelepiped `missingCornerBox n₁ n₂ n₃` is finite and consists solely of strongly periodic
tilings. -/
theorem tilingsBy_missingCornerBox_finite_and_stronglyPeriodic {n₁ n₂ n₃ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) :
    (tilingsBy (missingCornerBox n₁ n₂ n₃)).Finite ∧
      ∀ c ∈ tilingsBy (missingCornerBox n₁ n₂ n₃), IsStronglyPeriodic c :=
  finite_and_stronglyPeriodic_tilingsBy_of_supp_inter fun _ hu ↦
    exists_mem_span_tileCharPoly_missingCornerBox_inter_eq_zero hn₁ hn₂ hn₃ hu

/-- Every finitary 3D configuration periodized by `tileCharPoly (missingCornerBox n₁ n₂ n₃)`
($n_1, n_2, n_3 \ge 2$) is strongly periodic. -/
theorem isStronglyPeriodic_of_periodized_by_missingCornerBox {n₁ n₂ n₃ : ℕ}
    (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂) (hn₃ : 2 ≤ n₃) {c : IntConfig 3}
    (hc : IsFinitaryConfig c)
    (hper : tileCharPoly (missingCornerBox n₁ n₂ n₃) ∈ periodizerIdeal c) :
    IsStronglyPeriodic c :=
  isStronglyPeriodic_of_tileCharPoly_mem_periodizer_of_supp_inter
    (fun _ hu ↦ exists_mem_span_tileCharPoly_missingCornerBox_inter_eq_zero hn₁ hn₂ hn₃ hu)
    hc hper

/-- For every $d \ge 2$, the hyperplane $\langle (1, \dots, 1) \rangle^\perp$ is an expansive
subspace for the tiling subshift $T_{B_2^d}$. -/
theorem isExpansiveSubspace_tilingsBy_leeSphere_two_allOnes {d : ℕ} (hd : 2 ≤ d) :
    IsExpansiveSubspace (tilingsBy (leeSphere d 2))
      (orthogonalHyperplane (allOnesEuclidean d)) := by
  obtain ⟨f, hf_span, hf_supp⟩ :=
    exists_mem_span_tileCharPoly_leeSphere_two_allOnes_inter_eq_zero hd
  have hle : Ideal.span {tileCharPoly (leeSphere d 2)} ≤
      subshiftPeriodizerIdeal (tilingsBy (leeSphere d 2)) :=
    Ideal.span_le.mpr fun p hp ↦ (Set.mem_singleton_iff.mp hp) ▸
      tileCharPoly_mem_subshiftPeriodizerIdeal (leeSphere d 2)
  obtain ⟨h0, hiff⟩ := supp_inter_zero_elim hf_supp
  exact isExpansiveSubspace_of_periodizer_supp_inter_eq_zero (isClosed_tilingsBy (leeSphere d 2))
    (mapsTo_translate_tilingsBy (leeSphere d 2)) (hasFiniteAlphabet_tilingsBy (leeSphere d 2))
    (allOnesEuclidean_ne_zero (by omega)) rfl (hle hf_span) h0 hiff

/-- The Lee-sphere tiling subshift $T_{B_2^3}$ is finite and consists solely of strongly periodic
configurations. -/
theorem tilingsBy_leeSphere_three_two_finite_and_stronglyPeriodic :
    (tilingsBy (leeSphere 3 2)).Finite ∧
      ∀ c ∈ tilingsBy (leeSphere 3 2), IsStronglyPeriodic c :=
  finite_and_stronglyPeriodic_tilingsBy_of_supp_inter fun _ hu ↦
    exists_mem_span_tileCharPoly_leeSphere_three_two_inter_eq_zero hu

/-- Every finitary 3D configuration periodized by $f_{B_2^3}$ is strongly periodic. -/
theorem isStronglyPeriodic_of_periodized_by_leeSphere_three_two {c : IntConfig 3}
    (hc : IsFinitaryConfig c) (hper : tileCharPoly (leeSphere 3 2) ∈ periodizerIdeal c) :
    IsStronglyPeriodic c :=
  isStronglyPeriodic_of_tileCharPoly_mem_periodizer_of_supp_inter
    (fun _ hu ↦ exists_mem_span_tileCharPoly_leeSphere_three_two_inter_eq_zero hu)
    hc hper

end Papers.arxiv_2301_06868
