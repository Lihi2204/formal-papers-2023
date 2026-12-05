module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2308_04331.WeightBound
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity-Preserving Straggler-Resilient Coding Scheme

Formalization under standard Lean axioms of Section IV (`\label{sec:prop_approach}`),
Algorithm 1 (`\label{Alg:New_matvec}`), repaired Eq. `\eqref{eq:m1}`, Claim 1
(`\label{clm:m1gw1}` and Appendix A `\label{app:proofclaim1}`), Lemma 1 (`\label{lem:hall}`), and
Theorem 1 (`\label{thm:matvec}`) of Das, Ramamoorthy, Love, and Brinton (`arXiv:2308.04331v1`).

## Main declarations

* `Papers.«arxiv-2308.04331».alg1Support`, `Papers.«arxiv-2308.04331».card_alg1Support`:
  the block-column participation support assigned to each worker node by the cyclic-and-block
  sparse coding scheme and its exact cardinality $\hat{\omega}_A$.
* `Papers.«arxiv-2308.04331».card_biUnion_W0_ge_of_pos`: cyclic window union lower bound
  $|\mathcal{A}_0| \ge \min(m_0 + \omega_A - 1, k_A)$ for $m_0 \ge 1$.
* `Papers.«arxiv-2308.04331».card_biUnion_W1_eq_of_optWeight_le`: full coverage
  $|\mathcal{A}_1| = k_A$ whenever at least $\hat{\omega}_A$ worker nodes are chosen from the
  second partition.
* `Papers.«arxiv-2308.04331».alg1_hall_condition`: Hall's marriage condition
  $|U| \le |\mathcal{N}(U)|$ for every subset $U$ of at most $k_A$ worker nodes.
* `Papers.«arxiv-2308.04331».SupportEdge`, `Papers.«arxiv-2308.04331».matrixOfSupport`,
  `Papers.«arxiv-2308.04331».submatrixOfSupport`, `Papers.«arxiv-2308.04331».detPolyOfSupport`,
  `Papers.«arxiv-2308.04331».detPolyOfSupport_ne_zero_of_hall`,
  `Papers.«arxiv-2308.04331».isStragglerResilient_of_submatrix_det_ne_zero`,
  `Papers.«arxiv-2308.04331».measure_pi_submatrix_det_eq_zero`,
  `Papers.«arxiv-2308.04331».card_filter_submatrix_det_eq_zero_le`,
  `Papers.«arxiv-2308.04331».exists_matrixOfSupport_submatrix_det_ne_zero`: reusable support-matrix
  and determinant-polynomial nonsingularity engine over continuous product measures, finite grids,
  and infinite fields.
* `Papers.«arxiv-2308.04331».alg1_ae_isStragglerResilient_and_homogeneous`,
  `Papers.«arxiv-2308.04331».alg1_schwartzZippel_failure_bound`,
  `Papers.«arxiv-2308.04331».exists_alg1_isStragglerResilient`: almost-everywhere straggler
  resilience and homogeneous optimal weight over continuous product distributions on $\mathbb{R}$,
  Schwartz–Zippel grid failure bound, and deterministic existence over any infinite field.

## Source correspondence

* `arXiv:2308.04331v1` (`Submission.tex`):
  * Section IV, Algorithm 1 (`\label{Alg:New_matvec}`): `alg1Support`, `card_alg1Support`.
  * Section IV-A, Eq. `\eqref{eq:m1}`: `card_biUnion_W0_ge_of_pos`.
  * Section IV-A, Claim 1 (`\label{clm:m1gw1}`) & Appendix A (`\label{app:proofclaim1}`):
    `card_biUnion_W1_eq_of_optWeight_le`.
  * Section IV-A, Lemma 1 (`\label{lem:hall}`): `alg1_hall_condition`.
  * Section IV-A, Theorem 1 (`\label{thm:matvec}`): `alg1_ae_isStragglerResilient_and_homogeneous`,
    `alg1_schwartzZippel_failure_bound`, `exists_alg1_isStragglerResilient`.

## Formalization notes

* In `arXiv:2308.04331v1` (`Submission.tex`, Eq. `\eqref{eq:m1}`, line 331), the lower bound
  $|\mathcal{A}_0| \ge \min(m_0 + \omega_A - 1, k_A)$ is stated for any $m_0$ nodes chosen from
  $\mathcal{W}_0$, omitting the hypothesis $m_0 \ge 1$: when $m_0 = 0$ and $\omega_A \ge 2$,
  $|\mathcal{A}_0| = 0 < \omega_A - 1 = \min(\omega_A - 1, k_A)$. Here
  `card_biUnion_W0_ge_of_pos` includes the explicit hypothesis $1 \le \#U_0$, and
  `alg1_hall_condition` handles $\#U_0 = 0$ directly via a single worker's support of size
  $\hat{\omega}_A > m_1$.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2308_04331

/-! ### Algorithm 1 block-column support assignment -/

/-- Block-column support assigned to worker `w` under the sparsity-preserving scheme for `k_A`
block-columns and `s` stragglers. -/
def alg1Support (k_A s : ℕ) (w : Fin (k_A + s)) : Finset (Fin k_A) :=
  if hk : 0 < k_A then
    let ω := optWeight k_A s
    let base := if (w : ℕ) < k_A then (w : ℕ) else (w : ℕ) * ω
    (Finset.range ω).image (fun j ↦ ⟨(base + j) % k_A, Nat.mod_lt _ hk⟩)
  else
    ∅

/-- Defining equation for `alg1Support`. -/
theorem alg1Support_def (k_A s : ℕ) (w : Fin (k_A + s)) :
    alg1Support k_A s w =
      if hk : 0 < k_A then
        let ω := optWeight k_A s
        let base := if (w : ℕ) < k_A then (w : ℕ) else (w : ℕ) * ω
        (Finset.range ω).image (fun j ↦ ⟨(base + j) % k_A, Nat.mod_lt _ hk⟩)
      else
        ∅ := rfl

/-- Membership characterization for `alg1Support` when `1 ≤ k_A`. -/
@[simp, grind =]
theorem mem_alg1Support_iff {k_A s : ℕ} (hk : 1 ≤ k_A) (w : Fin (k_A + s)) (q : Fin k_A) :
    q ∈ alg1Support k_A s w ↔
      ∃ j < optWeight k_A s,
        ((if (w : ℕ) < k_A then (w : ℕ) else (w : ℕ) * optWeight k_A s) + j) % k_A =
          q.1 := by
  have hk0 : 0 < k_A := hk
  simp only [alg1Support, hk0, ↓reduceDIte, Finset.mem_image, Finset.mem_range, Fin.ext_iff]

/-- Membership characterization for `alg1Support` on workers in the first partition
`0 ≤ i < k_A`. -/
theorem mem_alg1Support_left_iff {k_A s : ℕ} (hk : 1 ≤ k_A) (i : Fin k_A) (q : Fin k_A) :
    q ∈ alg1Support k_A s ⟨i.1, by omega⟩ ↔
      ∃ j < optWeight k_A s, (i.1 + j) % k_A = q.1 := by
  rw [mem_alg1Support_iff hk]
  have hi : (⟨i.1, by omega⟩ : Fin (k_A + s)).1 < k_A := i.isLt
  simp [hi]

/-- Membership characterization for `alg1Support` on workers in the second partition
`k_A ≤ k_A + r < k_A + s`. -/
theorem mem_alg1Support_right_iff {k_A s : ℕ} (hk : 1 ≤ k_A) (r : Fin s) (q : Fin k_A) :
    q ∈ alg1Support k_A s ⟨k_A + r.1, by omega⟩ ↔
      ∃ j < optWeight k_A s, (r.1 * optWeight k_A s + j) % k_A = q.1 := by
  rw [mem_alg1Support_iff hk]
  have hite :
      (if (⟨k_A + r.1, by omega⟩ : Fin (k_A + s)).1 < k_A
        then (⟨k_A + r.1, by omega⟩ : Fin (k_A + s)).1
        else (⟨k_A + r.1, by omega⟩ : Fin (k_A + s)).1 * optWeight k_A s) =
      (k_A + r.1) * optWeight k_A s := by
    dsimp only
    split_ifs <;> omega
  rw [hite]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  have hmod : ((k_A + r.1) * optWeight k_A s + j) % k_A =
      (r.1 * optWeight k_A s + j) % k_A := by
    have hmul : (k_A + r.1) * optWeight k_A s + j =
        (r.1 * optWeight k_A s + j) + optWeight k_A s * k_A := by ring
    rw [hmul, Nat.add_mul_mod_self_right]
  rw [hmod]

/-- Every worker node in `alg1Support` is assigned exactly `optWeight k_A s` distinct
block-columns whenever `1 ≤ k_A`. -/
theorem card_alg1Support {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) (w : Fin (k_A + s)) :
    #(alg1Support k_A s w) = optWeight k_A s := by
  have hk0 : 0 < k_A := hk
  rw [alg1Support_def, dite_eq_left_of_eq_true (eq_true hk0)]
  dsimp only
  have hωk : optWeight k_A s ≤ k_A := optWeight_le_left hk s
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hj1k : j₁ < k_A := lt_of_lt_of_le hj₁ hωk
  have hj2k : j₂ < k_A := lt_of_lt_of_le hj₂ hωk
  set base := if (w : ℕ) < k_A then (w : ℕ) else (w : ℕ) * optWeight k_A s
  have h1 : (base + j₁) % k_A = (base + j₂) % k_A := congrArg Fin.val heq
  rw [← Nat.mod_add_mod base k_A j₁, ← Nat.mod_add_mod base k_A j₂] at h1
  set b := base % k_A
  have hb : b < k_A := Nat.mod_lt base hk0
  have hstep : ∀ x < k_A, (b + x) % k_A = if b + x < k_A then b + x else b + x - k_A := by
    intro x hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hle : k_A ≤ b + x := Nat.le_of_not_lt hlt
      rw [Nat.mod_eq_sub_mod hle]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hstep j₁ hj1k, hstep j₂ hj2k] at h1
  split_ifs at h1 <;> omega

/-! ### Cyclic window bound, Claim 1, and Lemma 1 -/

/-- Cyclic interval union lower bound: for `1 ≤ k_A`, `1 ≤ ω ≤ k_A`, and any nonempty subset
`U₀` of `Fin k_A`, the union of cyclic windows `{i, i + 1, ..., i + ω - 1} (mod k_A)` over
`i ∈ U₀` has cardinality at least `min (#U₀ + ω - 1) k_A`. -/
theorem card_biUnion_W0_ge_of_pos {k_A ω : ℕ} (hk : 1 ≤ k_A) (hω1 : 1 ≤ ω) (hωk : ω ≤ k_A)
    {U₀ : Finset (Fin k_A)} (hU₀ : 1 ≤ #U₀) :
    min (#U₀ + ω - 1) k_A ≤
      #(U₀.biUnion fun i ↦
        (Finset.range ω).image (fun j ↦ (⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A))) := by
  let S : Finset (Fin k_A) :=
    U₀.biUnion fun i ↦
      (Finset.range ω).image (fun j ↦ (⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A))
  change min (#U₀ + ω - 1) k_A ≤ #S
  rcases eq_or_lt_of_le hωk with rfl | _
  · have huniv : S = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro q
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hU₀
      refine Finset.mem_biUnion.mpr ⟨i₀, hi₀, Finset.mem_image.mpr
        ⟨(q.1 + ω - i₀.1) % ω, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩⟩
      ext
      dsimp only
      have hsum : i₀.1 + (q.1 + ω - i₀.1) = q.1 + ω := by omega
      rw [Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact Nat.min_le_right _ _
  by_cases hS : S = Finset.univ
  · rw [hS, Finset.card_univ, Fintype.card_fin]
    exact Nat.min_le_right _ _
  · obtain ⟨z, hz⟩ : ∃ z : Fin k_A, z ∉ S := by
      by_contra hall
      push Not at hall
      exact hS (Finset.eq_univ_iff_forall.mpr hall)
    let c : ℕ := k_A - 1 - z.1
    have hc_add : z.1 + c = k_A - 1 := by omega
    let shift : Fin k_A ≃ Fin k_A :=
      { toFun := fun x ↦ ⟨(x.1 + c) % k_A, Nat.mod_lt _ hk⟩
        invFun := fun y ↦ ⟨(y.1 + z.1 + 1) % k_A, Nat.mod_lt _ hk⟩
        left_inv := fun x ↦ by
          ext
          dsimp only
          have hsum : x.1 + c + z.1 + 1 = x.1 + k_A := by omega
          rw [Nat.add_assoc ((x.1 + c) % k_A) z.1 1, Nat.mod_add_mod, ← Nat.add_assoc, hsum,
            Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        right_inv := fun y ↦ by
          ext
          dsimp only
          have hsum : y.1 + z.1 + 1 + c = y.1 + k_A := by omega
          rw [Nat.mod_add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt] }
    let U₀' : Finset (Fin k_A) := U₀.map shift.toEmbedding
    let S' : Finset (Fin k_A) := S.map shift.toEmbedding
    let zTop : Fin k_A := ⟨k_A - 1, by omega⟩
    have hzTop_eq : shift z = zTop := by
      ext
      change (z.1 + c) % k_A = k_A - 1
      rw [hc_add, Nat.mod_eq_of_lt (by omega)]
    have hzTop_not_mem : zTop ∉ S' := by
      intro hmem
      obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp hmem
      apply hz
      have hzw : w = z := shift.injective (hw_eq.trans hzTop_eq.symm)
      rwa [← hzw]
    have hS'_mem : ∀ i' ∈ U₀', ∀ j < ω,
        (⟨(i'.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) ∈ S' := by
      intro i' hi' j hj
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_map.mp hi'
      have hmemS : (⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) ∈ S :=
        Finset.mem_biUnion.mpr ⟨i, hiU, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩
      have hshift_eq : shift ⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ =
          (⟨((shift.toEmbedding i).1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) := by
        ext
        change ((i.1 + j) % k_A + c) % k_A = ((i.1 + c) % k_A + j) % k_A
        rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
      rw [← hshift_eq]
      exact Finset.mem_map_of_mem shift.toEmbedding hmemS
    have hno_wrap : ∀ i' ∈ U₀', i'.1 + ω ≤ k_A := by
      intro i' hi'
      by_contra hwrap
      have hlt : k_A < i'.1 + ω := Nat.lt_of_not_le hwrap
      have hj0 : k_A - 1 - i'.1 < ω := by omega
      have hmem := hS'_mem i' hi' (k_A - 1 - i'.1) hj0
      have heq : (⟨(i'.1 + (k_A - 1 - i'.1)) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) = zTop := by
        ext
        dsimp only [zTop]
        have hsum : i'.1 + (k_A - 1 - i'.1) = k_A - 1 := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      rw [heq] at hmem
      exact hzTop_not_mem hmem
    have hU₀'_sub : U₀' ⊆ S' := by
      intro i' hi'
      have hmem := hS'_mem i' hi' 0 hω1
      have heq : (⟨(i'.1 + 0) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A) = i' := by
        ext
        dsimp only
        rw [add_zero, Nat.mod_eq_of_lt i'.isLt]
      rwa [heq] at hmem
    have hU₀'_ne : U₀'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard0 : #U₀' = 0 := by rw [hemp, Finset.card_empty]
      rw [Finset.card_map] at hcard0
      omega
    let m' : Fin k_A := U₀'.max' hU₀'_ne
    have hm'_mem : m' ∈ U₀' := Finset.max'_mem U₀' hU₀'_ne
    have hm'_wrap : m'.1 + ω ≤ k_A := hno_wrap m' hm'_mem
    let T : Finset (Fin k_A) :=
      (Finset.Ico 1 ω).image (fun j ↦ (⟨(m'.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A))
    have hT_sub : T ⊆ S' := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact hS'_mem m' hm'_mem j (Finset.mem_Ico.mp hj).2
    have hdisj : Disjoint U₀' T := by
      rw [Finset.disjoint_left]
      intro y hy hx
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hx
      have hj_bounds := Finset.mem_Ico.mp hj
      have hym : y ≤ m' := Finset.le_max' U₀' y hy
      have hym_val : y.1 ≤ m'.1 := hym
      have hmod : (m'.1 + j) % k_A = m'.1 + j := Nat.mod_eq_of_lt (by omega)
      have hlt : y.1 < (⟨(m'.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A).1 := by
        dsimp only
        rw [hmod]
        omega
      exact Nat.ne_of_lt hlt (congrArg Fin.val hj_eq.symm)
    have hT_card : #T = ω - 1 := by
      rw [Finset.card_image_of_injOn, Nat.card_Ico]
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
      have h1 := congrArg Fin.val heq
      dsimp only at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    have hunion_sub : U₀' ∪ T ⊆ S' := Finset.union_subset hU₀'_sub hT_sub
    have hcard_le : #U₀ + ω - 1 ≤ #S := by
      have hcardS : #S = #S' := (S.card_map shift.toEmbedding).symm
      have hcardU : #U₀ = #U₀' := (U₀.card_map shift.toEmbedding).symm
      rw [hcardS, hcardU]
      have h1 : #(U₀' ∪ T) ≤ #S' := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, hT_card] at h1
      omega
    exact le_trans (Nat.min_le_left _ _) hcard_le

/-- Choosing at least `optWeight k_A s` workers from the second partition
`W_{k_A}, ..., W_{k_A + s - 1}` covers all `k_A` block-columns. -/
theorem card_biUnion_W1_eq_of_optWeight_le {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ)
    {U₁ : Finset (Fin s)} (hU₁ : optWeight k_A s ≤ #U₁) :
    #(U₁.biUnion fun r ↦ alg1Support k_A s ⟨k_A + r.1, by omega⟩) = k_A := by
  set ω := optWeight k_A s
  have hω1 : 1 ≤ ω := one_le_optWeight hk s
  have hωk : ω ≤ k_A := optWeight_le_left hk s
  set B : Finset (Fin k_A) := U₁.biUnion fun r ↦ alg1Support k_A s ⟨k_A + r.1, by omega⟩
  refine le_antisymm ((Finset.card_le_univ B).trans_eq (Fintype.card_fin k_A)) ?_
  by_contra hlt
  have hne_univ : B ≠ Finset.univ := by
    intro huniv
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt
    exact hlt le_rfl
  obtain ⟨q, hq⟩ : ∃ q : Fin k_A, q ∉ B := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  let hit : Finset (Fin s) :=
    Finset.univ.filter (fun r : Fin s ↦ q ∈ alg1Support k_A s ⟨k_A + r.1, by omega⟩)
  have hdisj : Disjoint U₁ hit := by
    rw [Finset.disjoint_left]
    intro r hr hhit
    rw [Finset.mem_filter] at hhit
    exact hq (Finset.mem_biUnion.mpr ⟨r, hr, hhit.2⟩)
  have hsum_le : #U₁ + #hit ≤ s := by
    have h1 : #(U₁ ∪ hit) ≤ #(Finset.univ : Finset (Fin s)) :=
      Finset.card_le_card (Finset.subset_univ _)
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at h1
  let f : Fin ((s * ω) / k_A) → Fin s := fun b ↦
    ⟨(b.1 * k_A + q.1) / ω, by
      have hb1 : (b.1 + 1) * k_A ≤ s * ω := by
        calc (b.1 + 1) * k_A ≤ ((s * ω) / k_A) * k_A := Nat.mul_le_mul_right k_A b.isLt
          _ ≤ s * ω := Nat.div_mul_le_self (s * ω) k_A
      have hm_lt : b.1 * k_A + q.1 < ω * s := by
        rw [mul_comm ω s]
        have h1 : b.1 * k_A + q.1 < (b.1 + 1) * k_A := by
          rw [Nat.add_mul, one_mul]
          exact Nat.add_lt_add_left q.isLt (b.1 * k_A)
        exact lt_of_lt_of_le h1 hb1
      exact Nat.div_lt_of_lt_mul hm_lt⟩
  have hf_mem : ∀ b : Fin ((s * ω) / k_A), f b ∈ hit := by
    intro b
    rw [Finset.mem_filter, mem_alg1Support_right_iff hk]
    refine ⟨Finset.mem_univ _, (b.1 * k_A + q.1) % ω, Nat.mod_lt _ hω1, ?_⟩
    have hdiv : (f b).1 * ω + (b.1 * k_A + q.1) % ω = b.1 * k_A + q.1 := by
      dsimp only [f]
      rw [mul_comm ((b.1 * k_A + q.1) / ω) ω]
      exact Nat.div_add_mod (b.1 * k_A + q.1) ω
    rw [hdiv, show b.1 * k_A + q.1 = q.1 + b.1 * k_A by ring, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt q.isLt
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ heq
    have hdiv : (b₁.1 * k_A + q.1) / ω = (b₂.1 * k_A + q.1) / ω := congrArg Fin.val heq
    set m₁ := b₁.1 * k_A + q.1
    set m₂ := b₂.1 * k_A + q.1
    have hm1 : m₁ = ω * (m₁ / ω) + m₁ % ω := (Nat.div_add_mod m₁ ω).symm
    have hm2 : m₂ = ω * (m₂ / ω) + m₂ % ω := (Nat.div_add_mod m₂ ω).symm
    have hr1 : m₁ % ω < ω := Nat.mod_lt m₁ hω1
    have hr2 : m₂ % ω < ω := Nat.mod_lt m₂ hω1
    ext
    rcases le_total b₁.1 b₂.1 with hle | hle
    · have hdiff : (b₂.1 - b₁.1) * k_A = m₂ - m₁ := by
        rw [Nat.sub_mul]
        omega
      have hlt_k : m₂ - m₁ < k_A := by
        rw [hm1, hm2, hdiv]
        omega
      have hzero : b₂.1 - b₁.1 = 0 := by
        by_contra hnz
        have hpos : 1 ≤ b₂.1 - b₁.1 := Nat.pos_of_ne_zero hnz
        have hmul_ge : k_A ≤ (b₂.1 - b₁.1) * k_A := by simpa using Nat.mul_le_mul_right k_A hpos
        omega
      omega
    · have hdiff : (b₁.1 - b₂.1) * k_A = m₁ - m₂ := by
        rw [Nat.sub_mul]
        omega
      have hlt_k : m₁ - m₂ < k_A := by
        rw [hm1, hm2, hdiv]
        omega
      have hzero : b₁.1 - b₂.1 = 0 := by
        by_contra hnz
        have hpos : 1 ≤ b₁.1 - b₂.1 := Nat.pos_of_ne_zero hnz
        have hmul_ge : k_A ≤ (b₁.1 - b₂.1) * k_A := by simpa using Nat.mul_le_mul_right k_A hpos
        omega
      omega
  have hhit_ge : (s * ω) / k_A ≤ #hit := by
    have hcard : Fintype.card (Fin ((s * ω) / k_A)) ≤ #hit := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn f (fun b _ ↦ hf_mem b) (fun b₁ _ b₂ _ h ↦ hf_inj h)
    simpa using hcard
  have hceil_mul : k_A * (s + 1) ≤ ω * (k_A + s) := by
    have hq_le : ((k_A * (s + 1) : ℚ)) / (k_A + s) ≤ ω := Nat.le_ceil _
    have hk_pos : (0 : ℚ) < k_A := by exact_mod_cast hk
    have hden : (0 : ℚ) < k_A + s := by positivity
    rw [div_le_iff₀ hden] at hq_le
    exact_mod_cast hq_le
  have hs_lt : s + 1 ≤ ω + (s * ω) / k_A := by
    by_cases hsw : s + 1 ≤ ω
    · omega
    · have hlt_w : ω < s + 1 := Nat.lt_of_not_le hsw
      have hsub_mul : (s + 1 - ω) * k_A ≤ s * ω := by
        rw [Nat.sub_mul]
        have hmul_eq : (s + 1) * k_A = k_A * (s + 1) := mul_comm _ _
        have hmul_eq2 : ω * (k_A + s) = ω * k_A + s * ω := by ring
        omega
      have hsub_div : s + 1 - ω ≤ (s * ω) / k_A := (Nat.le_div_iff_mul_le hk).2 hsub_mul
      omega
  omega

/-- Hall's marriage condition for `alg1Support`: any subset `U` of at most `k_A` worker nodes in
the `k_A + s`-worker scheme covers at least `#U` distinct block-columns. -/
theorem alg1_hall_condition {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ)
    (U : Finset (Fin (k_A + s))) (hU : #U ≤ k_A) :
    #U ≤ #(U.biUnion (alg1Support k_A s)) := by
  let f₀ : Fin k_A → Fin (k_A + s) := fun i ↦ ⟨i.1, by omega⟩
  let f₁ : Fin s → Fin (k_A + s) := fun r ↦ ⟨k_A + r.1, by omega⟩
  let U₀ : Finset (Fin k_A) := Finset.univ.filter (fun i ↦ f₀ i ∈ U)
  let U₁ : Finset (Fin s) := Finset.univ.filter (fun r ↦ f₁ r ∈ U)
  have hf0_inj : Function.Injective f₀ := fun i₁ i₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h
    exact this)
  have hf1_inj : Function.Injective f₁ := fun r₁ r₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h
    dsimp only [f₁] at this
    omega)
  have hU_eq : U = U₀.image f₀ ∪ U₁.image f₁ := by
    ext w
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hw
      by_cases hlt : w.1 < k_A
      · exact Or.inl ⟨⟨w.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨w.1 - k_A, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext (by dsimp [f₁]; omega)⟩
        have heq : f₁ ⟨w.1 - k_A, by omega⟩ = w := Fin.ext (by dsimp [f₁]; omega)
        rwa [heq]
    · rintro (⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hr).2
  have hdisj : Disjoint (U₀.image f₀) (U₁.image f₁) := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    rw [Finset.mem_image] at h0 h1
    obtain ⟨i, _, rfl⟩ := h0
    obtain ⟨r, _, heq⟩ := h1
    have hval := congrArg Fin.val heq
    dsimp only [f₀, f₁] at hval
    omega
  have hcard_U : #U = #U₀ + #U₁ := by
    rw [hU_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf0_inj,
      Finset.card_image_of_injective _ hf1_inj]
  set B := U.biUnion (alg1Support k_A s)
  have hB1 : (U₁.biUnion fun r ↦ alg1Support k_A s ⟨k_A + r.1, by omega⟩) ⊆ B := by
    intro q hq
    rw [Finset.mem_biUnion] at hq ⊢
    obtain ⟨r, hr, hqr⟩ := hq
    rw [Finset.mem_filter] at hr
    exact ⟨f₁ r, hr.2, hqr⟩
  by_cases h1 : optWeight k_A s ≤ #U₁
  · have hcov : #(U₁.biUnion fun r ↦ alg1Support k_A s ⟨k_A + r.1, by omega⟩) = k_A :=
      card_biUnion_W1_eq_of_optWeight_le hk s h1
    exact hU.trans (hcov.symm.trans_le (Finset.card_le_card hB1))
  · have h1_lt : #U₁ + 1 ≤ optWeight k_A s := Nat.lt_of_not_le h1
    by_cases h0 : #U₀ = 0
    · by_cases h1_zero : #U₁ = 0
      · rw [hcard_U, h0, h1_zero]
        exact Nat.zero_le _
      · obtain ⟨r, hr⟩ : U₁.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h1_zero)
        have hmemU : f₁ r ∈ U := (Finset.mem_filter.mp hr).2
        have hsub : alg1Support k_A s (f₁ r) ⊆ B := Finset.subset_biUnion_of_mem _ hmemU
        have hcard_single : #(alg1Support k_A s (f₁ r)) = optWeight k_A s :=
          card_alg1Support hk s (f₁ r)
        have hle_B : optWeight k_A s ≤ #B := hcard_single.symm.trans_le (Finset.card_le_card hsub)
        omega
    · have h0_pos : 1 ≤ #U₀ := Nat.pos_of_ne_zero h0
      have hω1 : 1 ≤ optWeight k_A s := one_le_optWeight hk s
      have hωk : optWeight k_A s ≤ k_A := optWeight_le_left hk s
      have hW0 := card_biUnion_W0_ge_of_pos hk hω1 hωk h0_pos
      have hB0 : (U₀.biUnion fun i ↦
          (Finset.range (optWeight k_A s)).image
            (fun j ↦ (⟨(i.1 + j) % k_A, Nat.mod_lt _ hk⟩ : Fin k_A))) ⊆ B := by
        intro q hq
        rw [Finset.mem_biUnion] at hq ⊢
        obtain ⟨i, hi, hqi⟩ := hq
        rw [Finset.mem_filter] at hi
        refine ⟨f₀ i, hi.2, ?_⟩
        rw [mem_alg1Support_left_iff hk i q]
        rw [Finset.mem_image] at hqi
        obtain ⟨j, hj, rfl⟩ := hqi
        exact ⟨j, Finset.mem_range.mp hj, rfl⟩
      have hmin : #U ≤ min (#U₀ + optWeight k_A s - 1) k_A :=
        le_min (by omega) hU
      exact hmin.trans (hW0.trans (Finset.card_le_card hB0))

/-! ### Reusable support-matrix and determinant-polynomial nonsingularity engine -/

/-- Index type of active entries `(i, j)` with `j ∈ supp i` for a row-support family `supp`. -/
abbrev SupportEdge {n m : ℕ} (supp : Fin n → Finset (Fin m)) : Type :=
  Σ i : Fin n, supp i

/-- Matrix over `F` supported on `supp`, placing `x ⟨i, ⟨j, hj⟩⟩` at `(i, j)` for `j ∈ supp i`
and `0` elsewhere. -/
def matrixOfSupport {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j ↦ if h : j ∈ supp i then x ⟨i, ⟨j, h⟩⟩ else 0

/-- Defining equation for `matrixOfSupport`. -/
theorem matrixOfSupport_def {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F) :
    matrixOfSupport supp x =
      Matrix.of fun i j ↦ if h : j ∈ supp i then x ⟨i, ⟨j, h⟩⟩ else 0 := rfl

/-- Entrywise evaluation of `matrixOfSupport`. -/
@[simp, grind =]
theorem matrixOfSupport_apply {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F) (i : Fin n) (j : Fin m) :
    matrixOfSupport supp x i j = if h : j ∈ supp i then x ⟨i, ⟨j, h⟩⟩ else 0 := rfl

/-- The nonzero support of row `i` of `matrixOfSupport supp x` is contained in `supp i`. -/
theorem workerSupport_matrixOfSupport_subset {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F) (i : Fin n) :
    workerSupport (matrixOfSupport supp x) i ⊆ supp i := by
  intro j hj
  rw [mem_workerSupport_iff, matrixOfSupport_apply] at hj
  split_ifs at hj with h
  · exact h
  · exact absurd rfl hj

/-- When every active coordinate `x e` is nonzero, the nonzero support of row `i` of
`matrixOfSupport supp x` equals `supp i`. -/
theorem workerSupport_matrixOfSupport_eq {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) {x : SupportEdge supp → F}
    (hx : ∀ e : SupportEdge supp, x e ≠ 0) (i : Fin n) :
    workerSupport (matrixOfSupport supp x) i = supp i := by
  refine Finset.Subset.antisymm (workerSupport_matrixOfSupport_subset supp x i) fun j hj ↦ ?_
  rw [mem_workerSupport_iff, matrixOfSupport_apply]
  split_ifs
  exact hx _

/-- Square `m × m` submatrix of `matrixOfSupport supp x` obtained by selecting the `m` rows in `I`
ordered by `(Fintype.equivFin I).symm`. -/
noncomputable def submatrixOfSupport {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F)
    (I : Finset (Fin n)) (hI : #I = m) : Matrix (Fin m) (Fin m) F :=
  (matrixOfSupport supp x).submatrix
    (fun r : Fin m ↦ ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1) id

/-- Defining equation for `submatrixOfSupport`. -/
theorem submatrixOfSupport_def {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F)
    (I : Finset (Fin n)) (hI : #I = m) :
    submatrixOfSupport supp x I hI =
      (matrixOfSupport supp x).submatrix
        (fun r : Fin m ↦ ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1) id := rfl

/-- Entrywise evaluation of `submatrixOfSupport`. -/
@[simp, grind =]
theorem submatrixOfSupport_apply {F : Type*} [Zero F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (x : SupportEdge supp → F)
    (I : Finset (Fin n)) (hI : #I = m) (r c : Fin m) :
    submatrixOfSupport supp x I hI r c =
      matrixOfSupport supp x ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1 c := rfl

/-- Multivariate determinant polynomial in the active edge variables `SupportEdge supp` for the
`m × m` row submatrix indexed by `I`. -/
noncomputable def detPolyOfSupport (F : Type*) [CommRing F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (hI : #I = m) :
    MvPolynomial (SupportEdge supp) F :=
  (submatrixOfSupport supp MvPolynomial.X I hI).det

/-- Defining equation for `detPolyOfSupport`. -/
theorem detPolyOfSupport_def (F : Type*) [CommRing F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (hI : #I = m) :
    detPolyOfSupport F supp I hI = (submatrixOfSupport supp MvPolynomial.X I hI).det := rfl

/-- Evaluating `detPolyOfSupport` at `x : SupportEdge supp → F` yields the determinant of
`submatrixOfSupport supp x I hI`. -/
theorem eval_detPolyOfSupport {F : Type*} [CommRing F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (hI : #I = m)
    (x : SupportEdge supp → F) :
    MvPolynomial.eval x (detPolyOfSupport F supp I hI) =
      (submatrixOfSupport supp x I hI).det := by
  rw [detPolyOfSupport_def, RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, submatrixOfSupport_apply,
    matrixOfSupport_apply]
  split_ifs
  · exact MvPolynomial.eval_X _
  · exact map_zero (MvPolynomial.eval x)

/-- The total degree of `detPolyOfSupport` on an `m × m` submatrix is at most `m`. -/
theorem totalDegree_detPolyOfSupport_le (F : Type*) [CommRing F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (hI : #I = m) :
    (detPolyOfSupport F supp I hI).totalDegree ≤ m := by
  rw [detPolyOfSupport_def, Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hcast : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (SupportEdge supp) F)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by
    simp
  rw [hcast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ c : Fin m, (submatrixOfSupport supp MvPolynomial.X I hI (σ c) c).totalDegree
      ≤ ∑ _c : Fin m, 1 := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [submatrixOfSupport_apply, matrixOfSupport_apply]
        split_ifs
        · rw [MvPolynomial.X]
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          simp
        · rw [MvPolynomial.totalDegree_zero]
          exact zero_le_one
    _ = m := by simp

/-- If `supp` satisfies Hall's marriage condition on all subsets of `I`, then
`detPolyOfSupport F supp I hI` is a nonzero polynomial over any nontrivial commutative ring `F`. -/
theorem detPolyOfSupport_ne_zero_of_hall (F : Type*) [CommRing F] [Nontrivial F] {n m : ℕ}
    (supp : Fin n → Finset (Fin m)) (I : Finset (Fin n)) (hI : #I = m)
    (hhall : ∀ U ⊆ I, #U ≤ #(U.biUnion supp)) :
    detPolyOfSupport F supp I hI ≠ 0 := by
  classical
  have hhall_sub : ∀ U' : Finset I, #U' ≤ #(U'.biUnion fun i : I ↦ supp i.1) := by
    intro U'
    have hcard : #U' = #(U'.image Subtype.val) :=
      (Finset.card_image_of_injective U' Subtype.val_injective).symm
    have hsub : U'.image Subtype.val ⊆ I := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact i.2
    have hbi : (U'.image Subtype.val).biUnion supp = U'.biUnion fun i : I ↦ supp i.1 := by
      ext q
      simp
    rw [hcard, ← hbi]
    exact hhall _ hsub
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective fun i : I ↦ supp i.1).mp hhall_sub
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hI]⟩
  let e : Fin m ≃ I := (finCongr (by simp [hI])).trans (Fintype.equivFin I).symm
  let τ : Equiv.Perm (Fin m) := e.trans (Equiv.ofBijective g hg_bij)
  let x₀ : SupportEdge supp → F := fun edge ↦
    if h : edge.1 ∈ I then if edge.2.1 = g ⟨edge.1, h⟩ then 1 else 0 else 0
  have hx0_at : ∀ (i : I) (c : Fin m) (hc : c ∈ supp i.1),
      x₀ ⟨i.1, ⟨c, hc⟩⟩ = if c = g i then (1 : F) else 0 := by
    intro i c hc
    dsimp only [x₀]
    rw [dite_eq_left_of_eq_true (eq_true i.2)]
  have hM : ∀ r c : Fin m,
      submatrixOfSupport supp x₀ I hI r c = if c = τ r then (1 : F) else 0 := by
    intro r c
    let i : I := e r
    have hτ_eq : τ r = g i := rfl
    rw [submatrixOfSupport_apply, matrixOfSupport_apply, hτ_eq]
    change (if hc : c ∈ supp i.1 then x₀ ⟨i.1, ⟨c, hc⟩⟩ else 0) =
      if c = g i then (1 : F) else 0
    by_cases hc : c ∈ supp i.1
    · simp [hc, hx0_at i c hc]
    · have hne : c ≠ g i := fun h ↦ hc (h ▸ hg_mem i)
      simp [hc, hne]
  have hdet_ne : (submatrixOfSupport supp x₀ I hI).det ≠ 0 := by
    rw [Matrix.det_apply]
    have hprod1 : (∏ c : Fin m, submatrixOfSupport supp x₀ I hI (τ⁻¹ c) c) = 1 :=
      Finset.prod_eq_one fun c _ ↦ by
        rw [hM (τ⁻¹ c) c]
        simp
    have hsum : (∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • ∏ c : Fin m, submatrixOfSupport supp x₀ I hI (σ c) c) =
        Equiv.Perm.sign τ⁻¹ • (1 : F) := by
      rw [← hprod1]
      refine Finset.sum_eq_single τ⁻¹ (fun σ _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      have hdiff : ∃ c : Fin m, σ c ≠ τ⁻¹ c := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext hall)
      obtain ⟨c, hc⟩ := hdiff
      have hne_τ : c ≠ τ (σ c) := fun h ↦ hc ((Equiv.eq_symm_apply τ).2 h.symm)
      have hprod : (∏ c' : Fin m, submatrixOfSupport supp x₀ I hI (σ c') c') = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hM (σ c) c]; simp [hne_τ])
      rw [hprod, smul_zero]
    rw [hsum, Units.smul_def, zsmul_eq_mul, mul_one]
    have hunit : IsUnit (((Equiv.Perm.sign τ⁻¹ : ℤ) : F)) :=
      (Equiv.Perm.sign τ⁻¹).isUnit.map (Int.castRingHom F)
    exact hunit.ne_zero
  intro hzero
  have heval : MvPolynomial.eval x₀ (detPolyOfSupport F supp I hI) = 0 := by
    rw [hzero, map_zero]
  rw [eval_detPolyOfSupport] at heval
  exact hdet_ne heval

/-- If every `k_A`-row submatrix of `matrixOfSupport supp x` has nonzero determinant over a field
`F` (with `k_A ≤ n`), then `matrixOfSupport supp x` is resilient to `n - k_A` stragglers. -/
theorem isStragglerResilient_of_submatrix_det_ne_zero
    {F : Type*} [Field F] {t c k_A n : ℕ} (hk : k_A ≤ n)
    (supp : Fin n → Finset (Fin k_A)) (x : SupportEdge supp → F)
    (hdet : ∀ (I : Finset (Fin n)) (hI : #I = k_A), (submatrixOfSupport supp x I hI).det ≠ 0) :
    IsStragglerResilient F t c k_A n (matrixOfSupport supp x) (n - k_A) := by
  refine isStragglerResilient_of_submatrix_inv hk (matrixOfSupport supp x) fun I hI ↦ ?_
  let M : Matrix (Fin k_A) (Fin k_A) F := submatrixOfSupport supp x I hI
  have hunit : IsUnit M.det := Ne.isUnit (hdet I hI)
  let e : Fin k_A ≃ I := (finCongr (by simp [hI])).trans (Fintype.equivFin I).symm
  let D : Matrix (Fin k_A) I F := Matrix.of fun q w ↦ M⁻¹ q (e.symm w)
  refine ⟨D, ?_⟩
  ext q q'
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hsum : (∑ w : I, D q w * matrixOfSupport supp x w.1 q') = (M⁻¹ * M) q q' := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv e (fun r ↦ M⁻¹ q r * M r q')
      (fun w ↦ D q w * matrixOfSupport supp x w.1 q') fun r ↦ ?_).symm
    dsimp only [D, M]
    rw [Matrix.of_apply, e.symm_apply_apply, submatrixOfSupport_apply]
    rfl
  rw [hsum, Matrix.nonsing_inv_mul M hunit]

/-- For any fixed `m`-row subset `I` satisfying Hall's condition, the locus where
`(submatrixOfSupport supp x I hI).det = 0` has measure zero under any finite product of
`SigmaFinite` atomless measures. -/
theorem measure_pi_submatrix_det_eq_zero
    {F : Type*} [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {n m : ℕ} (supp : Fin n → Finset (Fin m))
    (I : Finset (Fin n)) (hI : #I = m)
    (hhall : ∀ U ⊆ I, #U ≤ #(U.biUnion supp))
    (μ : SupportEdge supp → Measure F)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    Measure.pi μ {x : SupportEdge supp → F | (submatrixOfSupport supp x I hI).det = 0} = 0 := by
  have hset : {x : SupportEdge supp → F | (submatrixOfSupport supp x I hI).det = 0} =
      {x : SupportEdge supp → F | MvPolynomial.eval x (detPolyOfSupport F supp I hI) = 0} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, eval_detPolyOfSupport]
  rw [hset]
  exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ (detPolyOfSupport F supp I hI)
    (detPolyOfSupport_ne_zero_of_hall F supp I hI hhall)

/-- If every `m`-row subset `I` satisfies Hall's condition, the union over all `m`-row subsets `I`
where `(submatrixOfSupport supp x I hI).det = 0` has measure zero under `Measure.pi μ`. -/
theorem measure_pi_exists_submatrix_det_eq_zero
    {F : Type*} [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {n m : ℕ} (supp : Fin n → Finset (Fin m))
    (hhall : ∀ I : Finset (Fin n), #I = m → ∀ U ⊆ I, #U ≤ #(U.biUnion supp))
    (μ : SupportEdge supp → Measure F)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    Measure.pi μ {x : SupportEdge supp → F |
      ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0} = 0 := by
  let ℱ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  have hsub : {x : SupportEdge supp → F |
      ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0} ⊆
      ⋃ I ∈ (ℱ : Set (Finset (Fin n))), {x : SupportEdge supp → F |
        ∃ hI : #I = m, (submatrixOfSupport supp x I hI).det = 0} := by
    intro x hx
    obtain ⟨I, hI, hdet⟩ := hx
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩) ⟨hI, hdet⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff ℱ.countable_toSet]
  intro I hI_mem
  have hI : #I = m := (Finset.mem_powersetCard.mp hI_mem).2
  have hset : {x : SupportEdge supp → F |
      ∃ hI' : #I = m, (submatrixOfSupport supp x I hI').det = 0} =
      {x : SupportEdge supp → F | (submatrixOfSupport supp x I hI).det = 0} := by
    ext x
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hI, h⟩⟩
  rw [hset]
  exact measure_pi_submatrix_det_eq_zero supp I hI (hhall I hI) μ

/-- Almost-everywhere support preservation and straggler resilience for `matrixOfSupport supp x`
under any finite product of `SigmaFinite` atomless measures whenever every `k_A`-row subset
satisfies Hall's condition. -/
theorem ae_workerSupport_and_isStragglerResilient_of_hall
    {F : Type*} [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableAdd₂ F] [MeasurableMul₂ F]
    {t c k_A n : ℕ} (hk : k_A ≤ n) (supp : Fin n → Finset (Fin k_A))
    (hhall : ∀ I : Finset (Fin n), #I = k_A → ∀ U ⊆ I, #U ≤ #(U.biUnion supp))
    (μ : SupportEdge supp → Measure F)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    ∀ᵐ x ∂(Measure.pi μ),
      (∀ w, workerSupport (matrixOfSupport supp x) w = supp w) ∧
      IsStragglerResilient F t c k_A n (matrixOfSupport supp x) (n - k_A) := by
  have hae_nonzero : ∀ e : SupportEdge supp, ∀ᵐ x ∂(Measure.pi μ), x e ≠ 0 := by
    intro e
    rw [ae_iff]
    have hset : {x : SupportEdge supp → F | ¬ x e ≠ 0} =
        {x : SupportEdge supp → F | MvPolynomial.eval x (MvPolynomial.X e) = 0} := by
      ext x
      simp
    rw [hset]
    exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ (MvPolynomial.X e)
      (MvPolynomial.X_ne_zero e)
  have hae_all_nonzero : ∀ᵐ x ∂(Measure.pi μ), ∀ e : SupportEdge supp, x e ≠ 0 :=
    ae_all_iff.mpr hae_nonzero
  have hae_det : ∀ᵐ x ∂(Measure.pi μ),
      ∀ (I : Finset (Fin n)) (hI : #I = k_A), (submatrixOfSupport supp x I hI).det ≠ 0 := by
    rw [ae_iff]
    have hset : {x : SupportEdge supp → F |
        ¬ ∀ (I : Finset (Fin n)) (hI : #I = k_A), (submatrixOfSupport supp x I hI).det ≠ 0} =
        {x : SupportEdge supp → F |
          ∃ (I : Finset (Fin n)) (hI : #I = k_A), (submatrixOfSupport supp x I hI).det = 0} := by
      ext x
      simp
    rw [hset]
    exact measure_pi_exists_submatrix_det_eq_zero supp hhall μ
  filter_upwards [hae_all_nonzero, hae_det] with x hx hdet
  exact ⟨fun w ↦ workerSupport_matrixOfSupport_eq supp hx w,
    isStragglerResilient_of_submatrix_det_ne_zero hk supp x hdet⟩

/-- Schwartz–Zippel counting bound for a single `m`-row submatrix `I`: the number of grid
assignments `x ∈ S ^ |SupportEdge supp|` where `(submatrixOfSupport supp x I hI).det = 0` is at
most `m * (#S) ^ (Fintype.card (SupportEdge supp) - 1)`. -/
theorem card_filter_submatrix_det_eq_zero_of_subset_le
    {F : Type*} [Field F] {n m : ℕ} (supp : Fin n → Finset (Fin m))
    (I : Finset (Fin n)) (hI : #I = m)
    (hhall : ∀ U ⊆ I, #U ≤ #(U.biUnion supp))
    (S : Finset F) (hS : S.Nonempty) :
    (have := Classical.decPred
      (fun x : SupportEdge supp → F ↦ (submatrixOfSupport supp x I hI).det = 0)
    #{x ∈ Fintype.piFinset (fun _ : SupportEdge supp ↦ S) |
        (submatrixOfSupport supp x I hI).det = 0}) ≤
      m * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
  classical
  set N := Fintype.card (SupportEdge supp)
  let e : SupportEdge supp ≃ Fin N := Fintype.equivFin (SupportEdge supp)
  let P : MvPolynomial (SupportEdge supp) F := detPolyOfSupport F supp I hI
  let Q : MvPolynomial (Fin N) F := MvPolynomial.rename e P
  have hP_ne : P ≠ 0 := detPolyOfSupport_ne_zero_of_hall F supp I hI hhall
  have hQ_ne : Q ≠ 0 := by
    intro h
    apply hP_ne
    apply MvPolynomial.rename_injective e e.injective
    rw [show MvPolynomial.rename e P = Q from rfl, h, map_zero]
  have hdeg : Q.totalDegree ≤ m :=
    (MvPolynomial.totalDegree_rename_le e P).trans (totalDegree_detPolyOfSupport_le F supp I hI)
  have hcard_eq :
      #{x ∈ Fintype.piFinset (fun _ : SupportEdge supp ↦ S) |
          (submatrixOfSupport supp x I hI).det = 0} =
        #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} := by
    refine Finset.card_bij (fun x _ k ↦ x (e.symm k)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ heq ↦ ?_) (fun y hy ↦ ?_)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun k ↦ hx.1 (e.symm k), ?_⟩
      rw [MvPolynomial.eval_rename]
      change MvPolynomial.eval (fun a ↦ x (e.symm (e a))) P = 0
      have hfun : (fun a ↦ x (e.symm (e a))) = x := funext fun a ↦ by simp
      rw [hfun, eval_detPolyOfSupport, hx.2]
    · ext a
      simpa using congrFun heq (e a)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      refine ⟨fun a ↦ y (e a), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ hy.1 (e a),
        ?_⟩, funext fun k ↦ by simp⟩
      have hy_eq : MvPolynomial.eval (fun a ↦ y (e a)) P = MvPolynomial.eval y Q := by
        rw [MvPolynomial.eval_rename]
        rfl
      rw [← eval_detPolyOfSupport, hy_eq, hy.2]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hQ_ne S
  have hS_pos : 0 < #S := hS.card_pos
  have hbound :
      #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} ≤
        m * (#S) ^ (N - 1) := by
    by_cases hm : m = 0
    · subst hm
      have hdeg0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      rw [hdeg0, Nat.cast_zero, zero_div, nonpos_iff_eq_zero, div_eq_zero_iff] at hsz
      rcases hsz with hnum | hden
      · have hzero :
            #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} = 0 :=
          Nat.cast_eq_zero.mp hnum
        rw [hzero]
        exact Nat.zero_le _
      · have hpow_pos : (0 : ℚ≥0) < (#S ^ N : ℚ≥0) := by positivity
        exact absurd hden (ne_of_gt hpow_pos)
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hbi_pos : 0 < #(I.biUnion supp) :=
        lt_of_lt_of_le (hI ▸ hm_pos) (hhall I Subset.rfl)
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hbi_pos
      rw [Finset.mem_biUnion] at hj₀
      obtain ⟨i₀, _, hi₀j₀⟩ := hj₀
      have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨⟨i₀, ⟨j₀, hi₀j₀⟩⟩⟩
      have hpow_eq : (#S : ℚ≥0) ^ N = (#S : ℚ≥0) ^ (N - 1) * (#S : ℚ≥0) := by
        have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
        nth_rw 1 [hN1]
        rw [pow_succ]
      have hS_ne : (#S : ℚ≥0) ≠ 0 := by positivity
      have hmul_le :
          (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0) ≤
            (Q.totalDegree : ℚ≥0) * (#S : ℚ≥0) ^ (N - 1) := by
        calc (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0)
            = (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0) /
                (#S : ℚ≥0) ^ N * (#S : ℚ≥0) ^ N := by
              rw [div_mul_cancel₀ _ (by positivity)]
          _ ≤ ((Q.totalDegree : ℚ≥0) / (#S : ℚ≥0)) * (#S : ℚ≥0) ^ N :=
              mul_le_mul_of_nonneg_right hsz (by positivity)
          _ = (Q.totalDegree : ℚ≥0) * (#S : ℚ≥0) ^ (N - 1) := by
              rw [hpow_eq, mul_comm ((#S : ℚ≥0) ^ (N - 1)) (#S : ℚ≥0), ← mul_assoc,
                div_mul_cancel₀ _ hS_ne]
      have hnat_le : #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} ≤
          Q.totalDegree * (#S) ^ (N - 1) := by
        exact_mod_cast hmul_le
      exact hnat_le.trans (Nat.mul_le_mul_right _ hdeg)
  convert hcard_eq ▸ hbound

/-- Schwartz–Zippel union bound across all `m`-row submatrices: if every `m`-row subset `I`
satisfies Hall's condition, the number of grid assignments `x ∈ S ^ |SupportEdge supp|` where some
`m`-row submatrix is singular is at most
`Nat.choose n m * m * (#S) ^ (Fintype.card (SupportEdge supp) - 1)`. -/
theorem card_filter_submatrix_det_eq_zero_le
    {F : Type*} [Field F] {n m : ℕ} (supp : Fin n → Finset (Fin m))
    (hhall : ∀ I : Finset (Fin n), #I = m → ∀ U ⊆ I, #U ≤ #(U.biUnion supp))
    (S : Finset F) (hS : S.Nonempty) :
    (have := Classical.decPred
      (fun x : SupportEdge supp → F ↦
        ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0)
    #{x ∈ Fintype.piFinset (fun _ : SupportEdge supp ↦ S) |
        ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0}) ≤
      Nat.choose n m * m * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
  classical
  let G := Fintype.piFinset (fun _ : SupportEdge supp ↦ S)
  let ℱ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard m
  let badOn : Finset (Fin n) → Finset (SupportEdge supp → F) := fun I ↦
    if hI : #I = m then G.filter (fun x ↦ (submatrixOfSupport supp x I hI).det = 0) else ∅
  have hsub : G.filter (fun x ↦
      ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0) ⊆
      ℱ.biUnion badOn := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxG, I, hI, hdet⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩, ?_⟩
    dsimp only [badOn]
    split_ifs
    exact Finset.mem_filter.mpr ⟨hxG, hdet⟩
  have hterm : ∀ I ∈ ℱ, #(badOn I) ≤ m * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
    intro I hI_mem
    have hI : #I = m := (Finset.mem_powersetCard.mp hI_mem).2
    dsimp only [badOn]
    split_ifs
    convert card_filter_submatrix_det_eq_zero_of_subset_le supp I hI (hhall I hI) S hS
  have hcalc : #{x ∈ G |
      ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0} ≤
      Nat.choose n m * m * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
    calc #{x ∈ G |
          ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0}
        ≤ #(ℱ.biUnion badOn) := Finset.card_le_card hsub
      _ ≤ ∑ I ∈ ℱ, #(badOn I) := Finset.card_biUnion_le
      _ ≤ #ℱ • (m * (#S) ^ (Fintype.card (SupportEdge supp) - 1)) :=
          Finset.sum_le_card_nsmul ℱ (fun I ↦ #(badOn I)) _ hterm
      _ = Nat.choose n m * m * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
          rw [smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  convert hcalc

/-- Deterministic existence over any infinite field `F`: whenever every `m`-row subset `I`
satisfies Hall's condition, there exists a nowhere-zero edge assignment `x : SupportEdge supp → F`
such that every `m`-row submatrix `submatrixOfSupport supp x I hI` has nonzero determinant. -/
theorem exists_matrixOfSupport_submatrix_det_ne_zero
    (F : Type*) [Field F] [Infinite F] {n m : ℕ} (supp : Fin n → Finset (Fin m))
    (hhall : ∀ I : Finset (Fin n), #I = m → ∀ U ⊆ I, #U ≤ #(U.biUnion supp)) :
    ∃ x : SupportEdge supp → F,
      (∀ e, x e ≠ 0) ∧
      ∀ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det ≠ 0 := by
  classical
  set M := Nat.choose n m * m
  obtain ⟨S', hS'⟩ := Infinite.exists_subset_card_eq F (M + 2)
  let S : Finset F := S'.erase 0
  have hS_card : M + 1 ≤ #S := by
    have h1 := Finset.pred_card_le_card_erase (s := S') (a := (0 : F))
    change M + 1 ≤ #(S'.erase 0)
    rw [hS'] at h1
    exact h1
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let G := Fintype.piFinset (fun _ : SupportEdge supp ↦ S)
  let bad := G.filter (fun x ↦
    ∃ (I : Finset (Fin n)) (hI : #I = m), (submatrixOfSupport supp x I hI).det = 0)
  have hbad_le : #bad ≤ M * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
    convert card_filter_submatrix_det_eq_zero_le supp hhall S hS_ne
  have hG_card : #G = (#S) ^ Fintype.card (SupportEdge supp) := by
    simp [G]
  have hbad_lt_G : #bad < #G := by
    rw [hG_card]
    by_cases hE : Fintype.card (SupportEdge supp) = 0
    · rw [hE, pow_zero]
      have hM0 : M = 0 := by
        by_cases hm : m = 0
        · simp [M, hm]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
          by_cases hnm : n < m
          · simp [M, Nat.choose_eq_zero_of_lt hnm]
          · have hmn : m ≤ n := Nat.le_of_not_lt hnm
            obtain ⟨I, _, hI⟩ :=
              Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa)
            have hbi : 0 < #(I.biUnion supp) :=
              lt_of_lt_of_le (hI ▸ hm_pos) (hhall I hI I Subset.rfl)
            obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hbi
            obtain ⟨i₀, _, hi₀j₀⟩ := Finset.mem_biUnion.mp hj₀
            have hpos : 0 < Fintype.card (SupportEdge supp) :=
              Fintype.card_pos_iff.mpr ⟨⟨i₀, ⟨j₀, hi₀j₀⟩⟩⟩
            omega
      rw [hM0, zero_mul] at hbad_le
      exact lt_of_le_of_lt hbad_le zero_lt_one
    · have hpow_pos : 0 < (#S) ^ (Fintype.card (SupportEdge supp) - 1) :=
        pow_pos hS_ne.card_pos _
      have hpow_eq : (#S) ^ Fintype.card (SupportEdge supp) =
          #S * (#S) ^ (Fintype.card (SupportEdge supp) - 1) := by
        have h1 : Fintype.card (SupportEdge supp) = 1 + (Fintype.card (SupportEdge supp) - 1) := by
          omega
        nth_rw 1 [h1]
        rw [pow_add, pow_one]
      rw [hpow_eq]
      exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos)
  have hdiff_ne : (G \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : G ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (Nat.not_le.mpr hbad_lt_G)
  obtain ⟨x, hx_diff⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hx_diff
  obtain ⟨hxG, hx_not_bad⟩ := hx_diff
  refine ⟨x, fun e ↦ ?_, fun I hI hdet ↦ hx_not_bad hxG ⟨I, hI, hdet⟩⟩
  have hmemS : x e ∈ S := Fintype.mem_piFinset.mp hxG e
  exact Finset.ne_of_mem_erase hmemS

/-- Deterministic existence of a straggler-resilient matrix with prescribed row supports `supp`
over any infinite field `F` whenever every `k_A`-row subset satisfies Hall's condition. -/
theorem exists_matrixOfSupport_isStragglerResilient
    (F : Type*) [Field F] [Infinite F] (t c : ℕ) {k_A n : ℕ} (hk : k_A ≤ n)
    (supp : Fin n → Finset (Fin k_A))
    (hhall : ∀ I : Finset (Fin n), #I = k_A → ∀ U ⊆ I, #U ≤ #(U.biUnion supp)) :
    ∃ C : Matrix (Fin n) (Fin k_A) F,
      (∀ w, workerSupport C w = supp w) ∧
      IsStragglerResilient F t c k_A n C (n - k_A) := by
  obtain ⟨x, hx, hdet⟩ := exists_matrixOfSupport_submatrix_det_ne_zero F supp hhall
  exact ⟨matrixOfSupport supp x, fun w ↦ workerSupport_matrixOfSupport_eq supp hx w,
    isStragglerResilient_of_submatrix_det_ne_zero hk supp x hdet⟩

/-! ### Theorem 1: Straggler resilience and optimal sparsity of Algorithm 1 -/

private lemma alg1Support_hall_of_card_eq {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ)
    (I : Finset (Fin (k_A + s))) (hI : #I = k_A) :
    ∀ U ⊆ I, #U ≤ #(U.biUnion (alg1Support k_A s)) :=
  fun U hUI ↦ alg1_hall_condition hk s U ((Finset.card_le_card hUI).trans_eq hI)

/-- Null-set straggler resilience and optimal sparsity: under any product of `SigmaFinite`
atomless measures on the active entries of `alg1Support k_A s`, the failure set where either
homogeneous weight `optWeight k_A s` or `s`-straggler resilience fails has measure zero. -/
theorem alg1_measure_pi_failure_eq_zero
    {t c k_A s : ℕ} (hk : 1 ≤ k_A)
    (μ : SupportEdge (alg1Support k_A s) → Measure ℝ)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    Measure.pi μ {x : SupportEdge (alg1Support k_A s) → ℝ |
      ¬ (HasHomogeneousWeight (matrixOfSupport (alg1Support k_A s) x) (optWeight k_A s) ∧
        IsStragglerResilient ℝ t c k_A (k_A + s)
          (matrixOfSupport (alg1Support k_A s) x) s)} = 0 := by
  rw [← ae_iff]
  have hae := ae_workerSupport_and_isStragglerResilient_of_hall (t := t) (c := c)
    (Nat.le_add_right k_A s) (alg1Support k_A s) (alg1Support_hall_of_card_eq hk s) μ
  rw [Nat.add_sub_cancel_left] at hae
  filter_upwards [hae] with x ⟨hsupp, hres⟩
  refine ⟨?_, hres⟩
  rw [hasHomogeneousWeight_iff]
  intro w
  rw [hsupp w, card_alg1Support hk s w]

/-- Almost-everywhere straggler resilience and optimal sparsity: under any product of
`SigmaFinite` atomless measures on the active entries of `alg1Support k_A s`, the resulting
encoding matrix almost surely has homogeneous weight `optWeight k_A s` and resilience to `s`
stragglers. -/
theorem alg1_ae_isStragglerResilient_and_homogeneous
    {t c k_A s : ℕ} (hk : 1 ≤ k_A)
    (μ : SupportEdge (alg1Support k_A s) → Measure ℝ)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    ∀ᵐ x ∂(Measure.pi μ),
      HasHomogeneousWeight (matrixOfSupport (alg1Support k_A s) x) (optWeight k_A s) ∧
      IsStragglerResilient ℝ t c k_A (k_A + s)
        (matrixOfSupport (alg1Support k_A s) x) s :=
  ae_iff.mpr (alg1_measure_pi_failure_eq_zero hk μ)

/-- Schwartz–Zippel finite-grid failure bound for `alg1Support`: over any field `F` and nonempty
finite grid `S : Finset F`, at most
`Nat.choose (k_A + s) k_A * k_A * (#S) ^ (Fintype.card (SupportEdge (alg1Support k_A s)) - 1)`
assignments fail to be resilient to `s` stragglers. -/
theorem alg1_schwartzZippel_failure_bound
    {F : Type*} [Field F] {t c k_A s : ℕ} (hk : 1 ≤ k_A)
    (S : Finset F) (hS : S.Nonempty) :
    (have := Classical.decPred
      (fun x : SupportEdge (alg1Support k_A s) → F ↦
        ¬ IsStragglerResilient F t c k_A (k_A + s)
          (matrixOfSupport (alg1Support k_A s) x) s)
    #{x ∈ Fintype.piFinset (fun _ : SupportEdge (alg1Support k_A s) ↦ S) |
        ¬ IsStragglerResilient F t c k_A (k_A + s)
          (matrixOfSupport (alg1Support k_A s) x) s}) ≤
      Nat.choose (k_A + s) k_A * k_A *
        (#S) ^ (Fintype.card (SupportEdge (alg1Support k_A s)) - 1) := by
  classical
  have hsub :
      (Fintype.piFinset (fun _ : SupportEdge (alg1Support k_A s) ↦ S)).filter
        (fun x ↦ ¬ IsStragglerResilient F t c k_A (k_A + s)
          (matrixOfSupport (alg1Support k_A s) x) s) ⊆
      (Fintype.piFinset (fun _ : SupportEdge (alg1Support k_A s) ↦ S)).filter
        (fun x ↦ ∃ (I : Finset (Fin (k_A + s))) (hI : #I = k_A),
          (submatrixOfSupport (alg1Support k_A s) x I hI).det = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hno
    push Not at hno
    have hres := isStragglerResilient_of_submatrix_det_ne_zero (t := t) (c := c)
      (Nat.le_add_right k_A s) (alg1Support k_A s) x hno
    rw [Nat.add_sub_cancel_left] at hres
    exact hx.2 hres
  have hsz := card_filter_submatrix_det_eq_zero_le (alg1Support k_A s)
    (alg1Support_hall_of_card_eq hk s) S hS
  refine le_trans ?_ hsz
  convert Finset.card_le_card hsub

/-- Deterministic existence over any infinite field `F`: there exists a `(k_A + s) × k_A`
encoding matrix realizing the exact support `alg1Support k_A s`, achieving homogeneous weight
`optWeight k_A s`, and providing resilience to `s` stragglers. -/
theorem exists_alg1_isStragglerResilient
    {F : Type*} [Field F] [Infinite F] (t c : ℕ) {k_A : ℕ} (hk : 1 ≤ k_A) (s : ℕ) :
    ∃ C : Matrix (Fin (k_A + s)) (Fin k_A) F,
      (∀ w, workerSupport C w = alg1Support k_A s w) ∧
      HasHomogeneousWeight C (optWeight k_A s) ∧
      IsStragglerResilient F t c k_A (k_A + s) C s := by
  obtain ⟨C, hsupp, hres⟩ := exists_matrixOfSupport_isStragglerResilient F t c
    (Nat.le_add_right k_A s) (alg1Support k_A s) (alg1Support_hall_of_card_eq hk s)
  rw [Nat.add_sub_cancel_left] at hres
  refine ⟨C, hsupp, ?_, hres⟩
  rw [hasHomogeneousWeight_iff]
  intro w
  rw [hsupp w, card_alg1Support hk s w]

end Papers.arxiv_2308_04331

end
