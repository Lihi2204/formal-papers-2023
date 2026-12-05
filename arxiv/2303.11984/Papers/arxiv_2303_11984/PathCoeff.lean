module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11984.SplittingTerm
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Path Polyhedral Join Coefficients, Summands, and Recursive Splitting

Integer binomial coefficients (`L184`), Theorem 1.3 multiplicities (`pathCoeff`), wedge index
recursion (`stepIdxEquiv`), and the recursive homotopy equivalence `\eqref{recursive}` (`L841-852`)
for polyhedral joins over independence complexes of path graphs from Kengo Okura, *On the Homotopy
Type of the Polyhedral Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.zChoose`, `Papers.arxiv_2303_11984.pathCoeff`,
  `Papers.arxiv_2303_11984.pathSummand`, `Papers.arxiv_2303_11984.PathWedgeIdx`,
  `Papers.arxiv_2303_11984.pathWedgeFamily`: integer-indexed binomial coefficients, Theorem 1.3
  multiplicities, summand types, and finite wedge-sum indices.
- `Papers.arxiv_2303_11984.pathPolyhedralJoin_step`: recursive splitting `\eqref{recursive}` for
  `Z*(I(L_{n+3}); X)` (`n ≥ 1`).

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, `L184`, `L841-870`, `L918-930`).

## Formalization notes

None.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u v w

private lemma compactSpace_of_cw_pc {A : Type*} [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CompactSpace A :=
  isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set A)))

/-- Integer-indexed binomial coefficient returning `0` whenever `q < 0` or `p < q` (`L184`). -/
@[expose] def zChoose (p q : ℤ) : ℕ :=
  if 0 ≤ q ∧ q ≤ p then Nat.choose p.toNat q.toNat else 0

/-- Definitional formula for `zChoose`. -/
theorem zChoose_def (p q : ℤ) :
    zChoose p q = if 0 ≤ q ∧ q ≤ p then Nat.choose p.toNat q.toNat else 0 := rfl

/-- `zChoose p q` vanishes when `q < 0`. -/
@[simp] theorem zChoose_of_neg {p q : ℤ} (hq : q < 0) : zChoose p q = 0 := by
  rw [zChoose_def]; split_ifs <;> first | rfl | omega

/-- `zChoose p q` vanishes when `p < q`. -/
@[simp] theorem zChoose_of_lt {p q : ℤ} (h : p < q) : zChoose p q = 0 := by
  rw [zChoose_def]; split_ifs <;> first | rfl | omega

/-- On nonnegative integers, `zChoose` agrees with `Nat.choose`. -/
@[simp] theorem zChoose_nat (m n : ℕ) : zChoose m n = Nat.choose m n := by
  rw [zChoose_def]; split_ifs
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Pascal identity for `zChoose` when `0 ≤ p`. -/
theorem zChoose_succ_succ {p : ℤ} (hp : 0 ≤ p) (q : ℤ) :
    zChoose (p + 1) (q + 1) = zChoose p q + zChoose p (q + 1) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rcases lt_trichotomy q (-1) with hq | rfl | hq
  · rw [zChoose_of_neg (by omega), zChoose_of_neg (by omega), zChoose_of_neg (by omega)]
  · rw [show (-1 : ℤ) + 1 = 0 by ring, zChoose_of_neg (q := -1) (by omega), zero_add]
    have hm1 : (0 : ℤ) ≤ ↑m + 1 := by omega
    have hm0 : (0 : ℤ) ≤ ↑m := by omega
    simp [zChoose_def, hm1, hm0]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
      zChoose_nat, zChoose_nat, zChoose_nat, Nat.choose_succ_succ, add_comm]

/-- Symmetry identity `zChoose p q = zChoose p (p - q)` for `0 ≤ p`. -/
theorem zChoose_symm {p : ℤ} (hp : 0 ≤ p) (q : ℤ) : zChoose p q = zChoose p (p - q) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  by_cases hq : 0 ≤ q ∧ q ≤ (m : ℤ)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hq.1
    rw [show (m : ℤ) - (k : ℤ) = ((m - k : ℕ) : ℤ) by omega,
      zChoose_nat, zChoose_nat, Nat.choose_symm (by omega)]
  · rw [zChoose_def, zChoose_def]; split_ifs <;> first | rfl | omega

lemma bounds_of_zChoose_pos {p q : ℤ} (h : 0 < zChoose p q) : 0 ≤ q ∧ q ≤ p := by
  rw [zChoose_def] at h; split_ifs at h with hq <;> first | exact hq | omega

/-- Multiplicity coefficient `N_n(k, r) = zChoose (k + 1) (n - 2k - 3r + 1) * choose (k + r) r`
from Theorem 1.3 (`L179`, `L860`). -/
@[expose] def pathCoeff (n k r : ℕ) : ℕ :=
  zChoose ((k : ℤ) + 1) ((n : ℤ) - 2 * k - 3 * r + 1) * Nat.choose (k + r) r

/-- Definitional formula for `pathCoeff`. -/
theorem pathCoeff_def (n k r : ℕ) :
    pathCoeff n k r =
      zChoose ((k : ℤ) + 1) ((n : ℤ) - 2 * k - 3 * r + 1) * Nat.choose (k + r) r := rfl

lemma bounds_of_pathCoeff_pos {n k r : ℕ} (h : 0 < pathCoeff n k r) :
    2 * k + 3 * r ≤ n + 1 ∧ n ≤ 3 * (k + r) := by
  have hz := bounds_of_zChoose_pos (Nat.pos_of_mul_pos_right h); omega

lemma pathCoeff_step (n k r : ℕ) :
    (if 0 < r then pathCoeff n k (r - 1) else 0) +
      (if 0 < k then pathCoeff n (k - 1) r else 0) +
      (if 0 < k then pathCoeff (n + 1) (k - 1) r else 0) = pathCoeff (n + 3) k r := by
  rcases k with _ | k' <;> rcases r with _ | r'
  · simp only [pathCoeff_def, lt_self_iff_false, ↓reduceIte, add_zero, Nat.cast_zero, mul_zero,
      sub_zero, Nat.choose_zero_right, mul_one]
    exact (zChoose_of_lt (by omega : ((0 : ℕ) : ℤ) + 1 < ↑(n + 3) + 1)).symm
  · simp only [pathCoeff_def, lt_self_iff_false, ↓reduceIte, Nat.zero_lt_succ,
      Nat.add_sub_cancel, zero_add, Nat.choose_self, mul_one, Nat.cast_zero, mul_zero, sub_zero]
    exact congrArg (zChoose 1 ·) (by push_cast; ring)
  · simp only [pathCoeff_def, lt_self_iff_false, ↓reduceIte, Nat.zero_lt_succ,
      Nat.add_sub_cancel, zero_add, Nat.add_zero, Nat.choose_zero_right, mul_one, Nat.cast_zero,
      mul_zero, sub_zero]
    conv_rhs =>
      rw [show ((n + 3 : ℕ) : ℤ) - 2 * ↑(k' + 1) + 1 = ((n : ℤ) - 2 * k' + 1) + 1 by
          push_cast; ring,
        show ((k' + 1 : ℕ) : ℤ) + 1 = ((k' : ℤ) + 1) + 1 by push_cast; ring,
        zChoose_succ_succ (by omega)]
    exact congrArg (zChoose ((k' : ℤ) + 1) ((n : ℤ) - 2 * k' + 1) + zChoose ((k' : ℤ) + 1) ·)
      (by push_cast; ring)
  · have hsum : pathCoeff n k' (r' + 1) + pathCoeff (n + 1) k' (r' + 1) =
        zChoose (((k' + 1 : ℕ) : ℤ) + 1)
          (((n + 3 : ℕ) : ℤ) - 2 * ↑(k' + 1) - 3 * ↑(r' + 1) + 1) *
          Nat.choose (k' + r' + 1) (r' + 1) := by
      simp only [pathCoeff_def]
      rw [show k' + (r' + 1) = k' + r' + 1 by ring, ← add_mul,
        show ((n + 1 : ℕ) : ℤ) - 2 * k' - 3 * ↑(r' + 1) + 1 =
          ((n : ℤ) - 2 * k' - 3 * ↑(r' + 1) + 1) + 1 by push_cast; ring,
        ← zChoose_succ_succ (by omega : 0 ≤ (k' : ℤ) + 1)]
      congr 2; push_cast; ring
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel]
    rw [add_assoc, hsum]
    simp only [pathCoeff_def]
    rw [show (n : ℤ) - 2 * ↑(k' + 1) - 3 * ↑r' + 1 =
        ((n + 3 : ℕ) : ℤ) - 2 * ↑(k' + 1) - 3 * ↑(r' + 1) + 1 by push_cast; ring,
      show k' + 1 + r' = k' + r' + 1 by ring, ← mul_add,
      show k' + 1 + (r' + 1) = (k' + r' + 1) + 1 by ring,
      Nat.choose_succ_succ (k' + r' + 1) r']

/-- Wedge summand `Σ^r X^{*k}` appearing in Theorem 1.3. -/
@[expose] def pathSummand (X : Type u) (k r : ℕ) : Type u :=
  TopJoin.iterSuspension r (TopJoin.joinPow X k)

/-- Definitional formula for `pathSummand`. -/
theorem pathSummand_def (X : Type u) (k r : ℕ) :
    pathSummand X k r = TopJoin.iterSuspension r (TopJoin.joinPow X k) := rfl

/-- Topological space instance on `pathSummand X k r`. -/
scoped instance instTopologicalSpacePathSummand (X : Type u) [TopologicalSpace X] (k r : ℕ) :
    TopologicalSpace (pathSummand X k r) :=
  inferInstanceAs (TopologicalSpace (TopJoin.iterSuspension r (TopJoin.joinPow X k)))

scoped instance instT2SpacePathSummand (X : Type u) [TopologicalSpace X] [T2Space X] (k r : ℕ) :
    T2Space (pathSummand X k r) := iterSuspension_t2Space _ r

scoped instance instCompactSpacePathSummand (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (k r : ℕ) : CompactSpace (pathSummand X k r) := iterSuspension_compactSpace _ r

/-- Finite CW complex structure on `pathSummand X k r`. -/
@[instance_reducible]
def instCWComplexUnivPathSummand (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (k r : ℕ) :
    CWComplex (univ : Set (pathSummand X k r)) :=
  have _ := compactSpace_of_cw_pc (A := X)
  let _ := joinPowCW X k; have _ := joinPowFin X k
  iterSuspensionCW (TopJoin.joinPow X k) r

attribute [scoped instance] instCWComplexUnivPathSummand

scoped instance instFinitePathSummand (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (k r : ℕ) :
    RelCWComplex.Finite (univ : Set (pathSummand X k r)) :=
  have _ := compactSpace_of_cw_pc (A := X)
  Topology.RelCWComplex.finite_of_isCompact isCompact_univ

lemma pathSummand_north_mem_skeletonLT_one {X : Type u} [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (k r : ℕ) :
    (TauCeti.UnreducedSuspension.north : pathSummand X k (r + 1)) ∈
      skeletonLT (univ : Set (pathSummand X k (r + 1))) 1 :=
  have _ := compactSpace_of_cw_pc (A := X)
  let _ := joinPowCW X k; have _ := joinPowFin X k
  iterSuspension_north_mem_skeletonLT_one (TopJoin.joinPow X k) r

lemma pathSummand_nonempty {X : Type u} [Nonempty X] {k r : ℕ} (h : 1 ≤ k + r) :
    Nonempty (pathSummand X k r) := by
  cases r with
  | zero => exact joinPow_nonempty k h
  | succ _ => exact ⟨TauCeti.UnreducedSuspension.north⟩

lemma pathSummand_pathConnectedSpace {X : Type u} [TopologicalSpace X]
    [Nonempty X] {k r : ℕ} (h : 2 ≤ k + r) :
    PathConnectedSpace (pathSummand X k r) := by
  rcases r with _ | _ | r
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    have _ := joinPow_nonempty (X := X) (k' + 1) (by omega)
    change PathConnectedSpace (TopJoin.joinPow X k); rw [hk']; exact TopJoin.instPathConnectedSpace
  · have _ : Nonempty (TopJoin.iterSuspension 0 (TopJoin.joinPow X k)) :=
      joinPow_nonempty (X := X) k (by omega)
    exact TauCeti.UnreducedSuspension.instPathConnectedSpace
  · exact iterSuspension_pathConnectedSpace_of_two_le (r + 2) (by omega)

/-- Reindexing homeomorphism for `pathSummand`. -/
def pathSummandCast {X : Type u} [TopologicalSpace X] {k₁ k₂ r₁ r₂ : ℕ}
    (hk : k₁ = k₂) (hr : r₁ = r₂) : pathSummand X k₁ r₁ ≃ₜ pathSummand X k₂ r₂ :=
  hk ▸ hr ▸ Homeomorph.refl _

/-- Absorption homeomorphism `pathSummand X k r * X ≃ₜ pathSummand X (k + 1) r`. -/
def pathSummand_join_homeomorph (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (k r : ℕ) : TopJoin (pathSummand X k r) X ≃ₜ pathSummand X (k + 1) r :=
  (TopJoin.iterSuspensionJoinLeftHomeomorph (X := TopJoin.joinPow X k) (Y := X) r).symm.trans
    (TopJoin.iterSuspensionHomeomorphCongr (TopJoin.joinPowSuccHomeomorph X k).symm r)

/-- Sphere identification `Σ^r PEmpty ≃ₜ ULift S^{r - 1}`. -/
def iterSuspension_pempty_homeomorph_sphere (r : ℕ) :
    TopJoin.iterSuspension r PEmpty.{u + 1} ≃ₜ
      ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :=
  (TopJoin.iterSuspensionHomeomorphJoinSphereULift r).trans TopJoin.homeomorphEmptyLeft

/-- Finite index type `Σ p : Fin (n + 2) × Fin (n + 2), Fin (pathCoeff n p.1 p.2)` enumerating
all wedge summands in Theorem 1.3 for `n ≥ 4` (with `pathCoeff n k r = 0` outside bounds). -/
@[expose] def PathWedgeIdx (n : ℕ) : Type :=
  Σ p : Fin (n + 2) × Fin (n + 2), Fin (pathCoeff n p.1 p.2)

/-- `Fintype` instance on `PathWedgeIdx n`. -/
scoped instance instFintypePathWedgeIdx (n : ℕ) : Fintype (PathWedgeIdx n) :=
  inferInstanceAs (Fintype (Σ p : Fin (n + 2) × Fin (n + 2), Fin (pathCoeff n p.1 p.2)))

lemma pathWedgeIdx_ext {n : ℕ} {a b : PathWedgeIdx n}
    (h1 : a.1.1.1 = b.1.1.1) (h2 : a.1.2.1 = b.1.2.1) (h3 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨⟨ka, ra⟩, ja⟩; rcases b with ⟨⟨kb, rb⟩, jb⟩
  dsimp only at h1 h2 h3; obtain rfl := Fin.ext h1; obtain rfl := Fin.ext h2
  exact congrArg _ (Fin.ext h3)

lemma pathWedgeIdx_nonempty {n : ℕ} (hn : 1 ≤ n) : Nonempty (PathWedgeIdx n) := by
  let k₀ : ℕ := (n - 1) / 3 + 1
  have hpos : 0 < pathCoeff n k₀ 0 := by
    rw [pathCoeff_def, Nat.add_zero, Nat.choose_zero_right, mul_one, zChoose_def]
    have hq1 : 0 ≤ (n : ℤ) - 2 * k₀ - 3 * (0 : ℕ) + 1 := by omega
    have hq2 : (n : ℤ) - 2 * k₀ - 3 * (0 : ℕ) + 1 ≤ (k₀ : ℤ) + 1 := by omega
    simp only [hq1, hq2, and_self, ↓reduceIte]; exact Nat.choose_pos (by omega)
  exact ⟨⟨(⟨k₀, by omega⟩, ⟨0, by omega⟩), ⟨0, hpos⟩⟩⟩

/-- Indexed family of wedge summands `pathSummand X p.1 p.2` for Theorem 1.3 (`n ≥ 4`). -/
@[expose] def pathWedgeFamily (X : Type u) (n : ℕ) (i : PathWedgeIdx n) : Type u :=
  pathSummand X i.1.1 i.1.2

/-- Topological space instance on `pathWedgeFamily X n i`. -/
scoped instance instTopologicalSpacePathWedgeFamily (X : Type u) [TopologicalSpace X] (n : ℕ)
    (i : PathWedgeIdx n) : TopologicalSpace (pathWedgeFamily X n i) :=
  instTopologicalSpacePathSummand X i.1.1 i.1.2

scoped instance instT2SpacePathWedgeFamily (X : Type u) [TopologicalSpace X] [T2Space X] (n : ℕ)
    (i : PathWedgeIdx n) : T2Space (pathWedgeFamily X n i) :=
  instT2SpacePathSummand X i.1.1 i.1.2

scoped instance instCompactSpacePathWedgeFamily (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) (i : PathWedgeIdx n) : CompactSpace (pathWedgeFamily X n i) :=
  instCompactSpacePathSummand X i.1.1 i.1.2

/-- Finite CW complex structure on `pathWedgeFamily X n i`. -/
@[instance_reducible]
def instCWComplexUnivPathWedgeFamily (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (n : ℕ)
    (i : PathWedgeIdx n) : CWComplex (univ : Set (pathWedgeFamily X n i)) :=
  instCWComplexUnivPathSummand X i.1.1 i.1.2

attribute [scoped instance] instCWComplexUnivPathWedgeFamily

scoped instance instFinitePathWedgeFamily (X : Type u) [TopologicalSpace X] [T2Space X]
    [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)] (n : ℕ)
    (i : PathWedgeIdx n) : RelCWComplex.Finite (univ : Set (pathWedgeFamily X n i)) :=
  instFinitePathSummand X i.1.1 i.1.2

lemma pathWedgeIdx_one_le {n : ℕ} (_hn : 1 ≤ n) (i : PathWedgeIdx n) :
    1 ≤ i.1.1.1 + i.1.2.1 := by
  have ⟨_, h2⟩ := bounds_of_pathCoeff_pos (Fin.pos i.2); omega

lemma pathWedgeIdx_two_le {n : ℕ} (hn : 4 ≤ n) (i : PathWedgeIdx n) :
    2 ≤ i.1.1.1 + i.1.2.1 := by
  have ⟨_, h2⟩ := bounds_of_pathCoeff_pos (Fin.pos i.2); omega

private lemma step_lt_left (n k r j : ℕ) (hj : j < pathCoeff n k r) :
    j < pathCoeff (n + 3) k (r + 1) := by
  have h := pathCoeff_step n k (r + 1)
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at h; omega

private lemma step_lt_mid (n k r j : ℕ) (hj : j < pathCoeff n k r) :
    (if 0 < r then pathCoeff n (k + 1) (r - 1) else 0) + j < pathCoeff (n + 3) (k + 1) r := by
  have h := pathCoeff_step n (k + 1) r
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at h; omega

private lemma step_lt_right (n k r j : ℕ) (hj : j < pathCoeff (n + 1) k r) :
    (if 0 < r then pathCoeff n (k + 1) (r - 1) else 0) + pathCoeff n k r + j <
      pathCoeff (n + 3) (k + 1) r := by
  have h := pathCoeff_step n (k + 1) r
  simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at h; omega

private def stepTo (n : ℕ) :
    (PathWedgeIdx n ⊕ PathWedgeIdx n) ⊕ PathWedgeIdx (n + 1) → PathWedgeIdx (n + 3)
  | .inl (.inl y) =>
      let k := y.1.1; let r := y.1.2; let j := y.2
      have := bounds_of_pathCoeff_pos (Fin.pos j)
      ⟨(⟨k.1, by omega⟩, ⟨r.1 + 1, by omega⟩), ⟨j.1, step_lt_left n k.1 r.1 j.1 j.isLt⟩⟩
  | .inl (.inr y) =>
      let k := y.1.1; let r := y.1.2; let j := y.2
      have := bounds_of_pathCoeff_pos (Fin.pos j)
      ⟨(⟨k.1 + 1, by omega⟩, ⟨r.1, by omega⟩),
        ⟨(if 0 < r.1 then pathCoeff n (k.1 + 1) (r.1 - 1) else 0) + j.1,
          step_lt_mid n k.1 r.1 j.1 j.isLt⟩⟩
  | .inr y =>
      let k := y.1.1; let r := y.1.2; let j := y.2
      have := bounds_of_pathCoeff_pos (Fin.pos j)
      ⟨(⟨k.1 + 1, by omega⟩, ⟨r.1, by omega⟩),
        ⟨(if 0 < r.1 then pathCoeff n (k.1 + 1) (r.1 - 1) else 0) + pathCoeff n k.1 r.1 + j.1,
          step_lt_right n k.1 r.1 j.1 j.isLt⟩⟩

private lemma stepTo_inj (n : ℕ) : Function.Injective (stepTo n) := by
  intro x y h
  have hk := congrArg (fun z : PathWedgeIdx (n + 3) ↦ z.1.1.1) h
  have hr := congrArg (fun z : PathWedgeIdx (n + 3) ↦ z.1.2.1) h
  have hj := congrArg (fun z : PathWedgeIdx (n + 3) ↦ z.2.1) h
  rcases x with (a | a) | a <;> rcases y with (b | b) | b <;>
    dsimp only [stepTo] at hk hr hj
  · exact congrArg (Sum.inl ∘ Sum.inl) (pathWedgeIdx_ext hk (by omega) hj)
  · exfalso; have ha := a.2.isLt
    have hpos : 0 < b.1.2.1 := by omega
    have hpc : pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) = pathCoeff n a.1.1.1 a.1.2.1 := by
      rw [← hk, show b.1.2.1 - 1 = a.1.2.1 by omega]
    simp only [hpos, ↓reduceIte, hpc] at hj; omega
  · exfalso; have ha := a.2.isLt
    have hpos : 0 < b.1.2.1 := by omega
    have hpc : pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) = pathCoeff n a.1.1.1 a.1.2.1 := by
      rw [← hk, show b.1.2.1 - 1 = a.1.2.1 by omega]
    simp only [hpos, ↓reduceIte, hpc] at hj; omega
  · exfalso; have hb := b.2.isLt
    have hpos : 0 < a.1.2.1 := by omega
    have hpc : pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) = pathCoeff n b.1.1.1 b.1.2.1 := by
      rw [hk, show a.1.2.1 - 1 = b.1.2.1 by omega]
    simp only [hpos, ↓reduceIte, hpc] at hj; omega
  · have hite : (if 0 < a.1.2.1 then pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) else 0) =
        (if 0 < b.1.2.1 then pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) else 0) := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    rw [hite] at hj
    exact congrArg (Sum.inl ∘ Sum.inr) (pathWedgeIdx_ext (by omega) hr (by omega))
  · exfalso; have ha := a.2.isLt
    have hite : (if 0 < a.1.2.1 then pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) else 0) =
        (if 0 < b.1.2.1 then pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) else 0) := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    have hpc : pathCoeff n b.1.1.1 b.1.2.1 = pathCoeff n a.1.1.1 a.1.2.1 := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    rw [hite, hpc] at hj; omega
  · exfalso; have hb := b.2.isLt
    have hpos : 0 < a.1.2.1 := by omega
    have hpc : pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) = pathCoeff n b.1.1.1 b.1.2.1 := by
      rw [hk, show a.1.2.1 - 1 = b.1.2.1 by omega]
    simp only [hpos, ↓reduceIte, hpc] at hj; omega
  · exfalso; have hb := b.2.isLt
    have hite : (if 0 < a.1.2.1 then pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) else 0) =
        (if 0 < b.1.2.1 then pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) else 0) := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    have hpc : pathCoeff n a.1.1.1 a.1.2.1 = pathCoeff n b.1.1.1 b.1.2.1 := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    rw [hite, hpc] at hj; omega
  · have hite : (if 0 < a.1.2.1 then pathCoeff n (a.1.1.1 + 1) (a.1.2.1 - 1) else 0) =
        (if 0 < b.1.2.1 then pathCoeff n (b.1.1.1 + 1) (b.1.2.1 - 1) else 0) := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    have hpc : pathCoeff n a.1.1.1 a.1.2.1 = pathCoeff n b.1.1.1 b.1.2.1 := by
      rw [show a.1.1.1 = b.1.1.1 by omega, hr]
    rw [hite, hpc] at hj
    exact congrArg Sum.inr (pathWedgeIdx_ext (by omega) hr (by omega))

private lemma pathCoeff_eq_zero_of_le {m k r : ℕ} (h : m + 2 ≤ k ∨ m + 2 ≤ r) :
    pathCoeff m k r = 0 := by
  by_contra h0
  have := bounds_of_pathCoeff_pos (Nat.pos_of_ne_zero h0); omega

private lemma card_pathWedgeIdx_eq_range (m N : ℕ) (hN : m + 2 ≤ N) :
    Fintype.card (PathWedgeIdx m) =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, pathCoeff m k r := by
  change Fintype.card (Σ p : Fin (m + 2) × Fin (m + 2), Fin (pathCoeff m p.1 p.2)) = _
  rw [Fintype.card_sigma, Fintype.sum_prod_type]
  simp_rw [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ r : Fin (m + 2), pathCoeff m k r) (m + 2)]
  rw [Finset.sum_congr rfl fun k _ ↦
    Fin.sum_univ_eq_sum_range (fun r ↦ pathCoeff m k r) (m + 2)]
  rw [← Finset.sum_subset (Finset.range_mono hN) (fun k _ hk ↦ by
    refine Finset.sum_eq_zero fun r _ ↦ pathCoeff_eq_zero_of_le (Or.inl ?_)
    simp only [Finset.mem_range, not_lt] at hk; exact hk)]
  refine Finset.sum_congr rfl fun k _ ↦
    Finset.sum_subset (f := fun r ↦ pathCoeff m k r) (Finset.range_mono hN) (fun r _ hr ↦ by
      refine pathCoeff_eq_zero_of_le (Or.inr ?_)
      simp only [Finset.mem_range, not_lt] at hr; exact hr)

private lemma stepTo_card (n : ℕ) :
    Fintype.card ((PathWedgeIdx n ⊕ PathWedgeIdx n) ⊕ PathWedgeIdx (n + 1)) =
      Fintype.card (PathWedgeIdx (n + 3)) := by
  rw [Fintype.card_sum, Fintype.card_sum, card_pathWedgeIdx_eq_range n (n + 5) (by omega),
    card_pathWedgeIdx_eq_range (n + 1) (n + 5) (by omega),
    card_pathWedgeIdx_eq_range (n + 3) (n + 5) (by omega)]
  have hR (k : ℕ) : ∑ r ∈ Finset.range (n + 5), pathCoeff n k r =
      ∑ r ∈ Finset.range (n + 5), (if 0 < r then pathCoeff n k (r - 1) else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun r ↦ if 0 < r then pathCoeff n k (r - 1)
      else 0) (n + 4)]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.zero_lt_succ, Nat.add_sub_cancel]
    rw [pathCoeff_eq_zero_of_le (Or.inr (by omega)), add_zero]
  have hK (m : ℕ) (hm : m + 2 ≤ n + 4) :
      ∑ k ∈ Finset.range (n + 5), ∑ r ∈ Finset.range (n + 5), pathCoeff m k r =
      ∑ k ∈ Finset.range (n + 5), ∑ r ∈ Finset.range (n + 5),
        (if 0 < k then pathCoeff m (k - 1) r else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k ↦ ∑ r ∈ Finset.range (n + 5),
      if 0 < k then pathCoeff m (k - 1) r else 0) (n + 4)]
    simp only [lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero,
      Nat.zero_lt_succ, Nat.add_sub_cancel]
    rw [Finset.sum_eq_zero (fun r _ ↦ pathCoeff_eq_zero_of_le (Or.inl (by omega))), add_zero]
  conv_lhs =>
    arg 1; arg 1; rw [Finset.sum_congr rfl fun k _ ↦ hR k]
  conv_lhs =>
    arg 1; arg 2; rw [hK n (by omega)]
  conv_lhs =>
    arg 2; rw [hK (n + 1) (by omega)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ pathCoeff_step n k r

/-- Index equivalence underlying the Pascal-identity step in Theorem 1.3 (`L918-930`). -/
def stepIdxEquiv (n : ℕ) :
    (PathWedgeIdx n ⊕ PathWedgeIdx n) ⊕ PathWedgeIdx (n + 1) ≃ PathWedgeIdx (n + 3) :=
  Equiv.ofBijective (stepTo n)
    ((Fintype.bijective_iff_injective_and_card (stepTo n)).2 ⟨stepTo_inj n, stepTo_card n⟩)

lemma stepIdxEquiv_inl_inl (n : ℕ) (a : PathWedgeIdx n) :
    (stepIdxEquiv n (.inl (.inl a))).1.1.1 = a.1.1.1 ∧
      (stepIdxEquiv n (.inl (.inl a))).1.2.1 = a.1.2.1 + 1 := ⟨rfl, rfl⟩

lemma stepIdxEquiv_inl_inr (n : ℕ) (a : PathWedgeIdx n) :
    (stepIdxEquiv n (.inl (.inr a))).1.1.1 = a.1.1.1 + 1 ∧
      (stepIdxEquiv n (.inl (.inr a))).1.2.1 = a.1.2.1 := ⟨rfl, rfl⟩

lemma stepIdxEquiv_inr (n : ℕ) (b : PathWedgeIdx (n + 1)) :
    (stepIdxEquiv n (.inr b)).1.1.1 = b.1.1.1 + 1 ∧
      (stepIdxEquiv n (.inr b)).1.2.1 = b.1.2.1 := ⟨rfl, rfl⟩

/-- Homeomorphism identifying `Z*(M.map e; Y)` with `Z*(M; Y ∘ e)` for a bijection `e`. -/
def polyhedralJoinEmptySubcomplex_equiv_homeomorph {ι₁ : Type w} {ι₂ : Type v}
    [Finite ι₁] [Finite ι₂] [DecidableEq ι₂] (M : PreAbstractSimplicialComplex ι₁)
    (e : ι₁ ≃ ι₂) (Y : ι₂ → Type u) [∀ j, TopologicalSpace (Y j)] [∀ j, T2Space (Y j)]
    [hCW : ∀ j, CWComplex (univ : Set (Y j))] [hFin : ∀ j, RelCWComplex.Finite (univ : Set (Y j))] :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.map e) Y) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex M fun i ↦ Y (e i)) := by
  have hImg : (IndexedTopJoin.equivHomeomorph (Y := Y) e) ''
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex M fun i ↦ Y (e i) :
        Set (IndexedTopJoin fun i ↦ Y (e i))) =
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.map e) Y : Set (IndexedTopJoin Y)) := by
    ext y
    rw [← (IndexedTopJoin.equivHomeomorph (Y := Y) e).apply_symm_apply y,
      (IndexedTopJoin.equivHomeomorph (Y := Y) e).injective.mem_set_image]
    generalize (IndexedTopJoin.equivHomeomorph (Y := Y) e).symm y = z
    simp only [IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex,
      IndexedTopJoin.mem_polyhedralJoinEmpty_iff]
    have hsupp : (IndexedTopJoin.equivHomeomorph (Y := Y) e z).support = z.support.image e := by
      ext k; obtain ⟨i, rfl⟩ := e.surjective k
      simp [IndexedTopJoin.mem_support_iff, IndexedTopJoin.weight_equivHomeomorph,
        Finset.mem_image, e.injective.eq_iff]
    rw [hsupp, mem_map_iff]
    exact ⟨fun hz ↦ ⟨z.support, hz, rfl⟩,
      fun ⟨_, hτ, hEq⟩ ↦ (Finset.image_inj e.injective).1 hEq ▸ hτ⟩
  exact (((IndexedTopJoin.equivHomeomorph (Y := Y) e).image _).trans
    (Homeomorph.setCongr hImg)).symm

/-- Homeomorphism identifying `Z*(M.map f; Y)` with `Z*(M; Y ∘ f)` for an injection `f`. -/
def polyhedralJoinEmptySubcomplex_map_homeomorph {ι₁ ι₂ : Type w} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₂] (M : PreAbstractSimplicialComplex ι₁) {f : ι₁ → ι₂}
    (hf : Function.Injective f) (Y : ι₂ → Type u) [∀ j, TopologicalSpace (Y j)]
    [∀ j, T2Space (Y j)] [hCW : ∀ j, CWComplex (univ : Set (Y j))]
    [hFin : ∀ j, RelCWComplex.Finite (univ : Set (Y j))] :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (M.map f) Y) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex M fun i ↦ Y (f i)) := by
  classical
  let κ := {j : ι₂ // j ∉ Set.range f}
  let eSplit : ι₁ ⊕ κ ≃ ι₂ :=
    { toFun := Sum.elim f Subtype.val
      invFun := fun j ↦ if hj : j ∈ Set.range f then .inl hj.choose else .inr ⟨j, hj⟩
      left_inv := fun
        | .inl i => by have hi : f i ∈ Set.range f := ⟨i, rfl⟩; simp [hi, hf hi.choose_spec]
        | .inr ⟨j, hj⟩ => by simp [hj]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ Set.range f
        · simp [hj, hj.choose_spec]
        · simp [hj] }
  have hMapEq : (M.join (⊥ : PreAbstractSimplicialComplex κ)).map eSplit = M.map f := by
    refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
    · obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.1 hσ
      obtain ⟨hτne, hL, hR⟩ := mem_join_iff.1 hτ
      have hR0 : τ.toRight = ∅ := hR.resolve_right fun h ↦ absurd h (Set.notMem_empty _)
      have hLne : τ.toLeft.Nonempty := by
        by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
        obtain ⟨x, hx⟩ := hτne; rcases x with i | j
        · exact absurd (Finset.mem_toLeft.2 hx) (h0 ▸ Finset.notMem_empty i)
        · exact absurd (Finset.mem_toRight.2 hx) (hR0 ▸ Finset.notMem_empty j)
      refine mem_map_iff.2 ⟨τ.toLeft, hL.resolve_left (Finset.Nonempty.ne_empty hLne), ?_⟩
      ext k; simp only [Finset.mem_image]; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨Sum.inl i, Finset.mem_toLeft.1 hi, rfl⟩
      · rintro ⟨x, hx, hxk⟩; rcases x with i | j
        · exact ⟨i, Finset.mem_toLeft.2 hx, hxk⟩
        · exact absurd (Finset.mem_toRight.2 hx) (hR0 ▸ Finset.notMem_empty j)
    · obtain ⟨τ₀, hτ₀, rfl⟩ := mem_map_iff.1 hσ
      refine mem_map_iff.2 ⟨τ₀.image Sum.inl, mem_join_iff.2
        ⟨(M.isRelLowerSet_faces hτ₀).1.image _, Or.inr (by
          convert hτ₀; ext i; simp [Finset.mem_toLeft]), Or.inl (by
          ext j; simp [Finset.mem_toRight])⟩, by ext k; simp [eSplit]⟩
  let _ : IsEmpty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
      (⊥ : PreAbstractSimplicialComplex κ) fun j ↦ Y (eSplit (.inr j))) :=
    ⟨fun x ↦ by have hx := x.2; simp at hx⟩
  exact ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
    (IndexedTopJoin.polyhedralJoinEmptySubcomplex · Y) hMapEq))).symm.trans
    (polyhedralJoinEmptySubcomplex_equiv_homeomorph (M.join ⊥) eSplit Y)).trans
    ((IndexedTopJoin.polyhedralJoinEmptySubcomplexJoinHomeomorph M
      (⊥ : PreAbstractSimplicialComplex κ)
      (X := fun s ↦ Y (eSplit s))).symm.trans TopJoin.homeomorphEmptyRight)

private lemma zero_mem_pathGraph_indepComplex {m : ℕ} :
    ({(0 : Fin (m + 1))} : Finset (Fin (m + 1))) ∈
      (SimpleGraph.pathGraph (m + 1)).indepComplex.toPreAbstractSimplicialComplex := by
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    SimpleGraph.mem_indepComplex_iff]
  exact ⟨Finset.singleton_nonempty _, fun _ hx _ hy hne _ ↦
    absurd ((Finset.mem_singleton.1 hx).trans (Finset.mem_singleton.1 hy).symm) hne⟩

/-- Recursive splitting `\eqref{recursive}` (`L841-852`) for independence complexes of path
graphs: for `n ≥ 1` and nonempty finite Hausdorff CW complex `X`,
`Z*(I(L_{n+3}); X) ≃ₕ Σ Z*(I(L_n); X) ∨ (Z*(I(L_n); X) * X) ∨ (Z*(I(L_{n+1}); X) * X)`. -/
theorem pathPolyhedralJoin_step {n : ℕ} (hn : 1 ≤ n) (X : Type u) [TopologicalSpace X]
    [T2Space X] [hCW : CWComplex (univ : Set X)] [hFin : RelCWComplex.Finite (univ : Set X)]
    [Nonempty X] :
    ∃ (a₀ : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin n ↦ X)))
      (b₀ : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph (n + 1)).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin (n + 1) ↦ X))),
      (a₀ : IndexedTopJoin fun _ : Fin n ↦ X) ∈ skeletonLT
        (IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin n ↦ X) : Set (IndexedTopJoin fun _ : Fin n ↦ X)) 1 ∧
      (b₀ : IndexedTopJoin fun _ : Fin (n + 1) ↦ X) ∈ skeletonLT
        (IndexedTopJoin.polyhedralJoinEmptySubcomplex
          (SimpleGraph.pathGraph (n + 1)).indepComplex.toPreAbstractSimplicialComplex
          (fun _ : Fin (n + 1) ↦ X) : Set (IndexedTopJoin fun _ : Fin (n + 1) ↦ X)) 1 ∧
      Nonempty (↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
        (SimpleGraph.pathGraph (n + 3)).indepComplex.toPreAbstractSimplicialComplex
        (fun _ : Fin (n + 3) ↦ X)) ≃ₕ
        TauCeti.WedgeSum (wedgeThreePt
          (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension
            ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex
              (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
              (fun _ : Fin n ↦ X)))
          (TopJoin.inl a₀ : TopJoin _ X) (TopJoin.inl b₀ : TopJoin _ X))) := by
  let K := (SimpleGraph.pathGraph (n + 3)).indepComplex.toPreAbstractSimplicialComplex
  let Kn := (SimpleGraph.pathGraph n).indepComplex.toPreAbstractSimplicialComplex
  let Kn1 := (SimpleGraph.pathGraph (n + 1)).indepComplex.toPreAbstractSimplicialComplex
  let v : Fin (n + 3) := ⟨n + 1, by omega⟩; let w : Fin (n + 3) := ⟨n + 2, by omega⟩
  have hv : v ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact (SimpleGraph.pathGraph (n + 3)).indepComplex.singleton_mem v
  have hw : w ∈ K.vertices := by
    rw [mem_vertices, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
    exact (SimpleGraph.pathGraph (n + 3)).indepComplex.singleton_mem w
  have hdel : K.deletion {v} = K.closedStar {w} := by
    rw [indepComplex_deletion_singleton, indepComplex_closedStar_singleton]
    have hset : ({v}ᶜ : Set (Fin (n + 3))) =
        ((SimpleGraph.pathGraph (n + 3)).neighborSet w)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, SimpleGraph.mem_neighborSet,
        SimpleGraph.pathGraph_adj, Fin.ext_iff]
      change ¬ (x.1 = n + 1) ↔ ¬ (n + 2 + 1 = x.1 ∨ x.1 + 1 = n + 2); omega
    rw [hset]
  have hcast : Function.Injective (Fin.castAdd 3 : Fin n → Fin (n + 3)) :=
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
  have hlk_eq : K.link {v} = Kn.map (Fin.castAdd 3) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_indepComplex_link_singleton, mem_map_iff]; constructor
    · rintro ⟨hσne, hind, hsub⟩
      have hlt : ∀ x ∈ σ, x.1 < n := fun x hx ↦ by
        have hx' := hsub hx; have hxlt := x.isLt
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, SimpleGraph.pathGraph_adj,
          Fin.ext_iff, not_or] at hx'; dsimp only [v] at hx'; omega
      refine ⟨σ.attach.map ⟨fun x ↦ (⟨x.1.1, hlt x.1 x.2⟩ : Fin n), fun _ _ h ↦
        Subtype.ext (Fin.ext (Fin.mk.inj h))⟩, ?_, by
        ext y
        simp only [Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
        exact ⟨fun ⟨a, ⟨x, hxa⟩, hay⟩ ↦ by
          have : x.1 = y := Fin.ext ((congrArg Fin.val hxa).trans (congrArg Fin.val hay))
          exact this ▸ x.2,
          fun hy ↦ ⟨⟨y.1, hlt y hy⟩, ⟨⟨y, hy⟩, rfl⟩, Fin.ext rfl⟩⟩⟩
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        SimpleGraph.mem_indepComplex_iff]
      refine ⟨Finset.Nonempty.map (Finset.Nonempty.attach hσne), fun a ha b hb hab hadj ↦ ?_⟩
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and,
        Subtype.exists] at ha hb
      obtain ⟨xa, hxa, rfl⟩ := ha; obtain ⟨xb, hxb, rfl⟩ := hb
      refine hind hxa hxb (fun h ↦ hab (Fin.ext (by simp [h]))) ?_
      rw [SimpleGraph.pathGraph_adj] at hadj ⊢; exact hadj
    · rintro ⟨τ, hτ, rfl⟩
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        SimpleGraph.mem_indepComplex_iff] at hτ
      refine ⟨hτ.1.image _, fun x hx y hy hne hadj ↦ ?_, fun x hx hmem ↦ ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
        apply hτ.2 ha hb (fun h ↦ hne (congrArg _ h))
        rw [SimpleGraph.pathGraph_adj] at hadj ⊢; simpa using hadj
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨a, _, rfl⟩ := hx; have halt := a.isLt
        simp only [mem_closedNeighborSet, SimpleGraph.pathGraph_adj, Fin.ext_iff,
          Fin.val_castAdd] at hmem
        dsimp only [v] at hmem; omega
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hKn_ne : Kn ≠ ⊥ := fun hbot ↦ by
    have hm := zero_mem_pathGraph_indepComplex (m := n₀)
    change ({(0 : Fin (n₀ + 1))} : Finset (Fin (n₀ + 1))) ∈ Kn at hm
    rw [hbot] at hm; exact hm
  have hKn1_ne : Kn1 ≠ ⊥ := fun hbot ↦ by
    have hm := zero_mem_pathGraph_indepComplex (m := n₀ + 1)
    change ({(0 : Fin (n₀ + 2))} : Finset (Fin (n₀ + 2))) ∈ Kn1 at hm
    rw [hbot] at hm; exact hm
  have hlk_ne : K.link {v} ≠ ⊥ := fun hbot ↦ by
    have hm : ({Fin.castAdd 3 (0 : Fin (n₀ + 1))} : Finset (Fin (n₀ + 4))) ∈ K.link {v} :=
      hlk_eq ▸ mem_map_iff.2 ⟨{0}, zero_mem_pathGraph_indepComplex, by simp⟩
    rw [hbot] at hm; exact hm
  let f_dl : Fin (n₀ + 2) ⊕ PUnit.{1} → Fin (n₀ + 4) := Sum.elim (Fin.castAdd 2) (fun _ ↦ w)
  have hf_dl : Function.Injective f_dl := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h <;>
      simp only [f_dl, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_castAdd, w] at h ⊢
    · exact congrArg Sum.inl (Fin.ext h)
    · have ha := a.isLt; omega
    · have hb := b.isLt; omega
  have hdl_eq : K.deletion {v} = (Kn1.join (simplex {PUnit.unit})).map f_dl := by
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_indepComplex_deletion_singleton, mem_map_iff]; constructor
    · rintro ⟨hσne, hind, hsub⟩
      let τ : Finset (Fin (n₀ + 2) ⊕ PUnit.{1}) := Finset.univ.filter fun x ↦ f_dl x ∈ σ
      have himg : τ.image f_dl = σ := by
        ext y; simp only [τ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
        have hyv : y ≠ v := hsub hy
        have hcases : y.1 < n₀ + 2 ∨ y.1 = n₀ + 3 := by
          have hy1 : y.1 ≠ n₀ + 2 := fun h ↦ hyv (Fin.ext h)
          have hylt := y.isLt; omega
        rcases hcases with hlt | heq
        · exact ⟨.inl ⟨y.1, hlt⟩, hy, Fin.ext rfl⟩
        · exact ⟨.inr PUnit.unit, by convert hy; exact Fin.ext heq.symm, Fin.ext heq.symm⟩
      refine ⟨τ, mem_join_iff.2 ⟨?_, ?_, ?_⟩, himg⟩
      · obtain ⟨y, hy⟩ := hσne; obtain ⟨x, hx, _⟩ := Finset.mem_image.1 (himg ▸ hy); exact ⟨x, hx⟩
      · by_cases hL : τ.toLeft = ∅
        · exact Or.inl hL
        · refine Or.inr ?_
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            SimpleGraph.mem_indepComplex_iff]
          refine ⟨Finset.nonempty_iff_ne_empty.2 hL, fun a ha b hb hab hadj ↦ ?_⟩
          have ha' : f_dl (.inl a) ∈ σ := (Finset.mem_filter.1 (Finset.mem_toLeft.1 ha)).2
          have hb' : f_dl (.inl b) ∈ σ := (Finset.mem_filter.1 (Finset.mem_toLeft.1 hb)).2
          apply hind ha' hb' (fun h ↦ hab (by rcases hf_dl h; rfl))
          rw [SimpleGraph.pathGraph_adj] at hadj ⊢; simpa [f_dl] using hadj
      · by_cases hR : τ.toRight = ∅
        · exact Or.inl hR
        · exact Or.inr (mem_simplex.2 ⟨Finset.nonempty_iff_ne_empty.2 hR, Finset.subset_univ _⟩)
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨hτne, hL, _⟩ := mem_join_iff.1 hτ
      refine ⟨hτne.image _, fun x hx y hy hne hadj ↦ ?_, fun x hx hxv ↦ ?_⟩
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
        rcases a with ia | ⟨⟩ <;> rcases b with ib | ⟨⟩
        · have hi := hL.resolve_left (Finset.Nonempty.ne_empty ⟨ia, Finset.mem_toLeft.2 ha⟩)
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            SimpleGraph.mem_indepComplex_iff] at hi
          exact hi.2 (Finset.mem_toLeft.2 ha) (Finset.mem_toLeft.2 hb)
            (fun h ↦ hne (congrArg (Fin.castAdd 2) h))
            (by rw [SimpleGraph.pathGraph_adj] at hadj ⊢; simpa [f_dl] using hadj)
        · rw [SimpleGraph.pathGraph_adj] at hadj
          simp only [f_dl, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, w] at hadj
          have hia := ia.isLt; omega
        · rw [SimpleGraph.pathGraph_adj] at hadj
          simp only [f_dl, Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, w] at hadj
          have hib := ib.isLt; omega
        · exact hne rfl
      · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨a, _, rfl⟩ := hx
        rw [Set.mem_singleton_iff] at hxv
        rcases a with i | ⟨⟩
        · have hi := i.isLt
          have hval : i.1 = n₀ + 2 := by simpa [f_dl, v] using congrArg Fin.val hxv
          omega
        · simp [f_dl, v, w] at hxv
  obtain ⟨x_v, y_dl, hx_v, hy_dl, ⟨e45⟩⟩ :=
    theorem_4_5_splitting K hv hw hlk_ne hdel (fun _ : Fin (n₀ + 4) ↦ X)
  obtain ⟨a₀p, ha₀'⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn (fun _ : Fin (n₀ + 1) ↦ X) :
      Set (IndexedTopJoin fun _ : Fin (n₀ + 1) ↦ X)))
    (let ⟨z⟩ := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot (X := fun _ : Fin (n₀ + 1) ↦ X)
      hKn_ne
     ⟨z.1, z.2⟩)
  obtain ⟨b₀p, hb₀'⟩ := Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 (fun _ : Fin (n₀ + 2) ↦ X) :
      Set (IndexedTopJoin fun _ : Fin (n₀ + 2) ↦ X)))
    (let ⟨z⟩ := nonempty_polyhedralJoinEmptySubcomplex_of_ne_bot (X := fun _ : Fin (n₀ + 2) ↦ X)
      hKn1_ne
     ⟨z.1, z.2⟩)
  let a₀ : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ : Fin (n₀ + 1) ↦ X) :=
    ⟨a₀p, (skeletonLT _ 1).subset_complex ha₀'⟩
  let b₀ : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 fun _ : Fin (n₀ + 2) ↦ X) :=
    ⟨b₀p, (skeletonLT _ 1).subset_complex hb₀'⟩
  have ha₀ : (a₀ : IndexedTopJoin fun _ : Fin (n₀ + 1) ↦ X) ∈ skeletonLT
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn (fun _ : Fin (n₀ + 1) ↦ X) :
        Set (IndexedTopJoin fun _ : Fin (n₀ + 1) ↦ X)) 1 :=
    SetLike.mem_coe.1 ha₀'
  have hb₀ : (b₀ : IndexedTopJoin fun _ : Fin (n₀ + 2) ↦ X) ∈ skeletonLT
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 (fun _ : Fin (n₀ + 2) ↦ X) :
        Set (IndexedTopJoin fun _ : Fin (n₀ + 2) ↦ X)) 1 :=
    SetLike.mem_coe.1 hb₀'
  let eLk : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) fun _ ↦ X) ≃ₜ
      ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ ↦ X) :=
    (Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · fun _ ↦ X) hlk_eq))).trans
      (polyhedralJoinEmptySubcomplex_map_homeomorph Kn hcast fun _ ↦ X)
  let eDl : ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) fun _ ↦ X) ≃ₜ
      TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 fun _ ↦ X) X :=
    ((Homeomorph.setCongr (congrArg SetLike.coe (congrArg
      (IndexedTopJoin.polyhedralJoinEmptySubcomplex · fun _ ↦ X) hdl_eq))).trans
      (polyhedralJoinEmptySubcomplex_map_homeomorph (Kn1.join (simplex {PUnit.unit})) hf_dl
        fun _ ↦ X)).trans
      ((IndexedTopJoin.polyhedralJoinEmptySubcomplexJoinHomeomorph Kn1
        (simplex {PUnit.unit}) (X := fun _ ↦ X)).symm.trans (TopJoin.congrHomeomorph
          (Homeomorph.refl _) ((polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph
            PUnit.unit (fun _ : PUnit ↦ X)).trans Homeomorph.ulift)))
  have _ : Nonempty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ ↦ X) := ⟨a₀⟩
  have _ : Nonempty ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 fun _ ↦ X) := ⟨b₀⟩
  let _ : ∀ j : Fin 3, PathConnectedSpace (wedgeThreeFamily
      (TauCeti.UnreducedSuspension ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ ↦ X))
      (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ ↦ X) X)
      (TopJoin ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 fun _ ↦ X) X) j)
    | ⟨0, _⟩ => TauCeti.UnreducedSuspension.instPathConnectedSpace
    | ⟨1, _⟩ | ⟨2, _⟩ => TopJoin.instPathConnectedSpace
  have ha₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
    (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn (fun _ : Fin (n₀ + 1) ↦ X) :
      Set (IndexedTopJoin fun _ : Fin (n₀ + 1) ↦ X))) (x := ⟨a₀.1, a₀.2⟩) ha₀
  have hb₀_hep := Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
    (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 (fun _ : Fin (n₀ + 2) ↦ X) :
      Set (IndexedTopJoin fun _ : Fin (n₀ + 2) ↦ X))) (x := ⟨b₀.1, b₀.2⟩) hb₀
  let L_lk := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.link {v}) fun _ ↦ X)
  let L_dl := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) fun _ ↦ X)
  let L_kn := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn fun _ ↦ X)
  let L_kn1 := ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex Kn1 fun _ ↦ X)
  obtain ⟨eW⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (X := wedgeThreeFamily (TauCeti.UnreducedSuspension L_lk) (TopJoin L_lk (ULift.{0} X)) L_dl)
    (Y := wedgeThreeFamily (TauCeti.UnreducedSuspension L_kn) (TopJoin L_kn X) (TopJoin L_kn1 X))
    (x := wedgeThreePt (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension L_lk)
      (TopJoin.inr (ULift.up x_v) : TopJoin L_lk (ULift.{0} X)) y_dl)
    (y := wedgeThreePt (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension L_kn)
      (TopJoin.inl a₀ : TopJoin L_kn X) (TopJoin.inl b₀ : TopJoin L_kn1 X))
    (fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => isClosed_singleton)
    (fun i : Fin 3 ↦ match i with
         | ⟨0, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north L_lk
         | ⟨1, _⟩ => TopJoin.hasHomotopyExtensionProperty_inr isClosed_singleton
             ((hasHomotopyExtensionProperty_of_mem_skeletonLT_one hx_v).of_homeomorph_singleton
               isClosed_singleton Homeomorph.ulift.symm)
         | ⟨2, _⟩ => Topology.CWComplex.hasHomotopyExtensionProperty_singleton_of_mem_skeletonLT
             (C := (IndexedTopJoin.polyhedralJoinEmptySubcomplex (K.deletion {v}) fun _ ↦ X :
               Set (IndexedTopJoin fun _ : Fin (n₀ + 4) ↦ X)))
             (x := ⟨y_dl.1, y_dl.2⟩) hy_dl)
    (fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => isClosed_singleton)
    (fun i : Fin 3 ↦ match i with
         | ⟨0, _⟩ => TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north L_kn
         | ⟨1, _⟩ => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton ha₀_hep
         | ⟨2, _⟩ => TopJoin.hasHomotopyExtensionProperty_inl isClosed_singleton hb₀_hep)
    (fun i : Fin 3 ↦ match i with
         | ⟨0, _⟩ => eLk.unreducedSuspensionCongr.toHomotopyEquiv
         | ⟨1, _⟩ => (TopJoin.congrHomeomorph eLk Homeomorph.ulift).toHomotopyEquiv
         | ⟨2, _⟩ => eDl.toHomotopyEquiv)
  exact ⟨a₀, b₀, ha₀, hb₀, ⟨e45.trans eW⟩⟩

end Papers.arxiv_2303_11984

end
