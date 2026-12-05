module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.Determinants
public import Papers.arxiv_2301_12110.Degenerations
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.BoxShuffle
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Giambelli, Lascoux–Pragacz Ribbon, Vandermonde, Weyl, and Box Formulas

This module completes Section 5.1 (Theorem 5.6(3)–(4): Giambelli and Lascoux–Pragacz Ribbon
formulas) and formalizes Section 5.2 (Proposition L1822 Vandermonde determinant, Theorem L1832
Weyl determinant formula, and Proposition L1871 box formula) of Slava Naprienko,
*Free fermionic Schur functions* (`arXiv:2301.12110`, lines 1792–1879).

## Main declarations

- `hookDiagram`, `boxDiagram`, `peelDiagram`, `ribbonInner`: hook $(a \mid b)$, rectangular box
  $[c^r]$, peeled diagram $\lambda^{(k)}$, and Lascoux–Pragacz rim-hook inner shape $\mu_{ij}$
  such that $\lambda / \mu_{ij}$ is the ribbon $[\alpha_i \mid \beta_j]$.
- `giambelli`: Theorem 5.6(3) (Giambelli formula) for unnormalized $s_{\lambda; a, b}$.
- `lascoux_pragacz_ribbon`: Theorem 5.6(4) (Lascoux–Pragacz Ribbon formula, Macdonald (9.9))
  for unnormalized $s_{\lambda; a, b}$, together with `ribbonInner_zero_zero_eq_peelDiagram`
  identifying its leading $(0, 0)$ rim hook with the outer rim $\lambda / \lambda^{(1)}$.
- `altDet`, `altDet_rho`: alternating determinant $A_{\alpha; a, b}(x)$ and Proposition L1822
  (Vandermonde determinant evaluation for $\rho_n = (n - 1, \dots, 0)$).
- `weyl_det_formula`: Theorem L1832 (Weyl determinant formula for $s_{\lambda; a, b}(x / a')$).
- `ffSchur_boxDiagram`, `normFFSchur_boxDiagram`: Proposition L1871 (box specialization $[n^n]$).

## Formalization Notes

1. In line 1819, the numerator of $A_{\alpha; a, b}(x_1, \dots, x_n)$ has the typo
   $(x_j \mid a, b)^{\alpha_j}$ in place of $(x_i \mid a, b)^{\alpha_j}$.
2. In line 1841, the proof of the Weyl determinant formula writes the strict product
   $\prod_{1 \le i < j \le n} (x_i - a_{-j+1})$ instead of the weak product
   $\prod_{1 \le i \le j \le n} (x_i - a_{-j+1})$ matching `type2PartitionFn_det_poly`.
3. In line 1874 (Proposition L1871), the paper omits the finite-grid normalization denominator on
   the right-hand side; the unnormalized $s_{[n^n]; a, b}(x/y)$ equals the box product divided by
   $\prod_i \prod_{j=0}^{n-1} (1 + b_{-j} y_i)(1 - b_{j+1} x_i)$, while
   $\widetilde{s}^{(n)}_{[n^n]}$ divides by
   $\prod_i \prod_{j=0}^{n-1} (1 - b_{-j} x_i)(1 - b_{j+1} x_i)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

open Finset YoungDiagram

/-! ### 1. Hooks, boxes, peeled diagrams, and Lascoux–Pragacz rim-hook shapes -/

theorem mem_hookDiagram {a b r c : ℕ} :
    (r, c) ∈ hookDiagram a b ↔ (r = 0 ∧ c ≤ a) ∨ (r ≤ b ∧ c = 0) :=
  mem_hookDiagram_iff a b

theorem rowLen_hookDiagram (a b i : ℕ) :
    (hookDiagram a b).rowLen i = if i = 0 then a + 1 else if i ≤ b then 1 else 0 :=
  hookDiagram_rowLen a b i

theorem colLen_hookDiagram (a b j : ℕ) :
    (hookDiagram a b).colLen j = if j = 0 then b + 1 else if j ≤ a then 1 else 0 :=
  hookDiagram_colLen a b j

theorem durfee_hookDiagram (a b : ℕ) : (hookDiagram a b).durfee = 1 := by
  refine le_antisymm ?_ (le_durfee_iff_subset.mpr fun r hr c hc ↦ by
    have : r = 0 ∧ c = 0 := by omega
    simp [this.1, this.2])
  rw [Nat.le_iff_lt_add_one]; by_contra h
  have := le_durfee_iff_subset.mp (le_of_not_gt h) 1 (by omega) 1 (by omega); simp at this

theorem frobeniusArm_hookDiagram (a b : ℕ) : (hookDiagram a b).frobeniusArm 0 = a := by
  rw [frobeniusArm_eq_rowLen_sub, rowLen_hookDiagram]; simp

theorem frobeniusLeg_hookDiagram (a b : ℕ) : (hookDiagram a b).frobeniusLeg 0 = b := by
  rw [frobeniusLeg_eq_colLen_sub, colLen_hookDiagram]; simp

/-- Rectangular $r \times c$ box Young diagram $[c^r]$. -/
def boxDiagram (r c : ℕ) : YoungDiagram where
  cells := range r ×ˢ range c
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hmem
    simp only [mem_coe, mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨lt_of_le_of_lt hi hmem.1, lt_of_le_of_lt hj hmem.2⟩

@[simp] theorem mem_boxDiagram {r c i j : ℕ} : (i, j) ∈ boxDiagram r c ↔ i < r ∧ j < c := by
  change (i, j) ∈ range r ×ˢ range c ↔ _; simp

theorem rowLen_boxDiagram (r c i : ℕ) : (boxDiagram r c).rowLen i = if i < r then c else 0 :=
  eq_of_forall_lt_iff fun _ ↦ by
    rw [← mem_iff_lt_rowLen, mem_boxDiagram]; split_ifs with h <;> simp [h]

theorem colLen_boxDiagram (r c j : ℕ) : (boxDiagram r c).colLen j = if j < c then r else 0 :=
  eq_of_forall_lt_iff fun _ ↦ by
    rw [← mem_iff_lt_colLen, mem_boxDiagram]; split_ifs with h <;> simp [h]

/-- The $k$-th peeled Young diagram $\lambda^{(k)} = \{(r, c) \mid (r + k, c + k) \in \lambda\}$. -/
def peelDiagram (lam : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := (range (lam.colLen 0) ×ˢ range (lam.rowLen 0)).filter (fun p ↦ (p.1 + k, p.2 + k) ∈ lam)
  isLowerSet := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hmem
    simp only [mem_coe, mem_filter, mem_product, Finset.mem_range] at hmem ⊢
    exact ⟨⟨lt_of_le_of_lt hr hmem.1.1, lt_of_le_of_lt hc hmem.1.2⟩,
      lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_right hr k, Nat.add_le_add_right hc k⟩)
        hmem.2⟩

@[simp] theorem mem_peelDiagram {lam : YoungDiagram} {k r c : ℕ} :
    (r, c) ∈ peelDiagram lam k ↔ (r + k, c + k) ∈ lam := by
  change (r, c) ∈ (range (lam.colLen 0) ×ˢ range (lam.rowLen 0)).filter _ ↔ _
  simp only [mem_filter, mem_product, Finset.mem_range, and_iff_right_iff_imp]; intro h
  have := mem_iff_lt_colLen.mp (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) h)
  have := mem_iff_lt_rowLen.mp (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩) h)
  exact ⟨by omega, by omega⟩

theorem rowLen_peelDiagram (lam : YoungDiagram) (k i : ℕ) :
    (peelDiagram lam k).rowLen i = lam.rowLen (i + k) - k :=
  eq_of_forall_lt_iff fun _ ↦ by rw [← mem_iff_lt_rowLen, mem_peelDiagram, mem_iff_lt_rowLen]; omega

theorem colLen_peelDiagram (lam : YoungDiagram) (k j : ℕ) :
    (peelDiagram lam k).colLen j = lam.colLen (j + k) - k :=
  eq_of_forall_lt_iff fun _ ↦ by rw [← mem_iff_lt_colLen, mem_peelDiagram, mem_iff_lt_colLen]; omega

private def ribbonInnerRowLen (lam : YoungDiagram) (i j r : ℕ) : ℕ :=
  if r < i then lam.rowLen r else if r + 1 < lam.colLen j then lam.rowLen (r + 1) - 1
  else if r + 1 = lam.colLen j then j else lam.rowLen r

private theorem ribbonInnerRowLen_le (lam : YoungDiagram) (i j r : ℕ) :
    ribbonInnerRowLen lam i j r ≤ lam.rowLen r := by
  unfold ribbonInnerRowLen; split_ifs with h1 h2 h3
  · exact le_rfl
  · exact (Nat.sub_le _ _).trans (lam.rowLen_anti r (r + 1) (Nat.le_succ r))
  · exact (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))).le
  · exact le_rfl

private theorem ribbonInnerRowLen_anti (lam : YoungDiagram) {i j : ℕ}
    (hi : i < lam.durfee) (hj : j < lam.durfee) : Antitone (ribbonInnerRowLen lam i j) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  have hdj := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl (lam.durfee - 1) (by omega) j hj)
  have hrowi :=
    mem_iff_lt_rowLen.mp (le_durfee_iff_subset.mp le_rfl i hi (lam.durfee - 1) (by omega))
  unfold ribbonInnerRowLen; split_ifs
  all_goals try exact lam.rowLen_anti r (r + 1) (Nat.le_succ r)
  all_goals try exact (Nat.sub_le _ _).trans (lam.rowLen_anti r (r + 2) (by omega))
  all_goals try exact Nat.sub_le_sub_right (lam.rowLen_anti (r + 1) (r + 2) (Nat.le_succ _)) 1
  all_goals try omega
  · have := lam.rowLen_anti r i (by omega); omega
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega)); omega
  · have hnot : (r + 1, j) ∉ lam := by rw [mem_iff_lt_colLen]; omega
    rw [mem_iff_lt_rowLen] at hnot; omega

/-- The inner Young diagram $\mu_{i, j} \subseteq \lambda$ obtained by removing the
Lascoux–Pragacz rim hook $[\alpha_i \mid \beta_j]$ (contents $[-\beta_j, \alpha_i]$) from
$\lambda$, for $i, j < d(\lambda)$ (and $\bot$ otherwise). -/
def ribbonInner (lam : YoungDiagram) (i j : ℕ) : YoungDiagram :=
  if h : i < lam.durfee ∧ j < lam.durfee then
    { cells := (range (lam.colLen 0) ×ˢ range (lam.rowLen 0)).filter
        (fun p ↦ p.2 < ribbonInnerRowLen lam i j p.1)
      isLowerSet := by
        rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ ⟨hr, hc⟩ hmem
        simp only [mem_coe, mem_filter, mem_product, Finset.mem_range] at hmem ⊢
        exact ⟨⟨lt_of_le_of_lt hr hmem.1.1, lt_of_le_of_lt hc hmem.1.2⟩,
          lt_of_le_of_lt hc (lt_of_lt_of_le hmem.2 (ribbonInnerRowLen_anti lam h.1 h.2 hr))⟩ }
  else ⊥

theorem mem_ribbonInner {lam : YoungDiagram} {i j r c : ℕ}
    (hi : i < lam.durfee) (hj : j < lam.durfee) : (r, c) ∈ ribbonInner lam i j ↔
      c < (if r < i then lam.rowLen r else if r + 1 < lam.colLen j then lam.rowLen (r + 1) - 1
        else if r + 1 = lam.colLen j then j else lam.rowLen r) := by
  change (r, c) ∈ (if h' : i < lam.durfee ∧ j < lam.durfee then _ else ⊥) ↔ _
  rw [dite_eq_left ⟨hi, hj⟩]
  change (r, c) ∈ (range (lam.colLen 0) ×ˢ range (lam.rowLen 0)).filter _ ↔ _
  simp only [mem_filter, mem_product, Finset.mem_range]
  change (_ ∧ _) ∧ c < ribbonInnerRowLen lam i j r ↔ c < ribbonInnerRowLen lam i j r
  refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
  have hmem := mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hc (ribbonInnerRowLen_le lam i j r))
  exact ⟨mem_iff_lt_colLen.mp (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hmem),
    mem_iff_lt_rowLen.mp (lam.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩) hmem)⟩

theorem rowLen_ribbonInner {lam : YoungDiagram} {i j : ℕ}
    (hi : i < lam.durfee) (hj : j < lam.durfee) (r : ℕ) :
    (ribbonInner lam i j).rowLen r =
      if r < i then lam.rowLen r else if r + 1 < lam.colLen j then lam.rowLen (r + 1) - 1
      else if r + 1 = lam.colLen j then j else lam.rowLen r :=
  eq_of_forall_lt_iff fun _ ↦ by rw [← mem_iff_lt_rowLen, mem_ribbonInner hi hj]

theorem ribbonInner_le (lam : YoungDiagram) (i j : ℕ) : ribbonInner lam i j ≤ lam := by
  by_cases h : i < lam.durfee ∧ j < lam.durfee
  · intro ⟨r, c⟩ hc; rw [mem_ribbonInner h.1 h.2] at hc
    exact mem_iff_lt_rowLen.mpr (lt_of_lt_of_le hc (ribbonInnerRowLen_le lam i j r))
  · intro c hc; simp only [ribbonInner, dite_eq_right h] at hc; exact absurd hc (by simp)

/-- The skew diagram $\lambda / \mathrm{ribbonInner}(\lambda, i, j)$ is a ribbon (contains no
$2 \times 2$ square): whenever $(r, c), (r + 1, c + 1) \in \lambda$, we already have
$(r, c) \in \mathrm{ribbonInner}(\lambda, i, j)$. -/
theorem ribbonInner_isRibbon {lam : YoungDiagram} {i j r c : ℕ}
    (hi : i < lam.durfee) (hj : j < lam.durfee)
    (h1 : (r, c) ∈ lam) (h2 : (r + 1, c + 1) ∈ lam) : (r, c) ∈ ribbonInner lam i j := by
  rw [mem_ribbonInner hi hj]
  have hr1 := mem_iff_lt_rowLen.mp h1; have hr2 := mem_iff_lt_rowLen.mp h2
  split_ifs with hlt1 hlt2 heq <;> try omega
  have hnot : (r + 1, j) ∉ lam := by rw [mem_iff_lt_colLen]; omega
  rw [mem_iff_lt_rowLen] at hnot; omega

/-! ### 2. Frobenius permutations and Theorem 5.6(3): Giambelli Formula -/

variable {K : Type*} [Field K]

private theorem lt_durfee_of_diag_mem {lam : YoungDiagram} {r : ℕ} (h : (r, r) ∈ lam) :
    r < lam.durfee :=
  le_durfee_iff_subset.mpr fun _ ha _ hb ↦
    lam.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) h

private theorem durfee_le_colLen (lam : YoungDiagram) : lam.durfee ≤ lam.colLen 0 :=
  match h : lam.durfee with
  | 0 => Nat.zero_le _
  | d + 1 => mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp (by rw [h]) d (by omega) 0 (by omega))

private theorem durfee_le_rowLen (lam : YoungDiagram) : lam.durfee ≤ lam.rowLen 0 :=
  match h : lam.durfee with
  | 0 => Nat.zero_le _
  | d + 1 => mem_iff_lt_rowLen.mp (le_durfee_iff_subset.mp (by rw [h]) 0 (by omega) d (by omega))

private theorem frobeniusLeg_ge_sub (lam : YoungDiagram) {j : ℕ} (hj : j < lam.durfee) :
    lam.durfee - 1 - j ≤ lam.frobeniusLeg j := by
  have := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl (lam.durfee - 1) (by omega) j hj)
  rw [frobeniusLeg_eq_colLen_sub]; omega

private theorem frobeniusLeg_lt (lam : YoungDiagram) {m j : ℕ}
    (hm : lam.colLen 0 ≤ m) (hj : j < lam.durfee) : lam.frobeniusLeg j < m := by
  have := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j hj j hj)
  have := (lam.colLen_anti 0 j (Nat.zero_le _)).trans hm; rw [frobeniusLeg_eq_colLen_sub]; omega

private theorem frobeniusArm_lt (lam : YoungDiagram) {M i : ℕ}
    (hM : lam.rowLen 0 ≤ M) (hi : i < lam.durfee) : lam.frobeniusArm i < M := by
  have := mem_iff_lt_rowLen.mp (le_durfee_iff_subset.mp le_rfl i hi i hi)
  have := (lam.rowLen_anti 0 i (Nat.zero_le _)).trans hM; rw [frobeniusArm_eq_rowLen_sub]; omega

private theorem det_submatrix_perms {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (π₁ π₂ : Equiv.Perm (Fin m)) :
    (M.submatrix π₁ π₂).det =
      ((Equiv.Perm.sign π₁ : ℤ) : R) * ((Equiv.Perm.sign π₂ : ℤ) : R) * M.det := by
  rw [show M.submatrix π₁ π₂ = (M.submatrix id π₂).submatrix π₁ id from rfl,
    Matrix.det_permute π₁ _, ← Matrix.det_transpose (M.submatrix id π₂),
    show (M.submatrix id π₂).transpose = M.transpose.submatrix π₂ id from rfl,
    Matrix.det_permute π₂ M.transpose, Matrix.det_transpose, mul_assoc]

private theorem hMat_submatrix_det_one (a b : ℤ → K) {n m M : ℕ} (x y : Fin n → K)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0)
    {f : Fin m → Fin (m + M)} (hf : StrictMono f) :
    ((hMat a b x y m M).submatrix f f).det = 1 := by
  have htri : ((hMat a b x y m M).submatrix f f).transpose.BlockTriangular id := fun _ _ hij ↦
    hMat_eq_zero_of_lt a b x y m M (hf hij)
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
  simp [hMat_diag a b x y m M hy hx]

private noncomputable def frobPermA (m d : ℕ) (_hd : d ≤ m) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun k ↦ if h : k.1 < m - d then k else ⟨m - 1 - (k.1 - (m - d)), by omega⟩) <|
    Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext (by
      have := a.isLt; have := b.isLt
      split_ifs at hab <;> (have hval := congrArg Fin.val hab; (try dsimp at hval); omega))

private theorem frobPermA_val (m d : ℕ) (hd : d ≤ m) (k : Fin m) :
    (frobPermA m d hd k : ℕ) = if k.1 < m - d then k.1 else m - 1 - (k.1 - (m - d)) := by
  simp only [frobPermA, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem card_inversions_frobPermA (m d : ℕ) (hd : d ≤ m) :
    (univ.inversions (frobPermA m d hd)).card = ∑ j : Fin d, (d - 1 - j.1) := by
  have hset : univ.inversions (frobPermA m d hd) =
      univ.biUnion (fun j : Fin d ↦ (univ.filter fun k : Fin d ↦ j.1 < k.1).image
        (fun k ↦ (⟨m - d + j.1, by omega⟩, ⟨m - d + k.1, by omega⟩))) := by
    ext ⟨a, b⟩; simp only [mem_inversions, mem_univ, true_and, Fin.lt_def, frobPermA_val,
      mem_biUnion, mem_image, mem_filter, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hab, hinv⟩
      by_cases ha : a.1 < m - d
      · by_cases hb : b.1 < m - d <;> simp [ha, hb] at hinv <;> omega
      · simp [ha, show ¬ b.1 < m - d by omega] at hinv
        exact ⟨⟨a.1 - (m - d), by omega⟩, ⟨b.1 - (m - d), by omega⟩,
          by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    · rintro ⟨j, k, hjk, ha, hb⟩; refine ⟨by omega, ?_⟩
      simp only [show ¬ a.1 < m - d by omega, show ¬ b.1 < m - d by omega, ↓reduceIte]; omega
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by
      have := congrArg (fun p : Fin m × Fin m ↦ p.2.1) h; dsimp at this; omega))]
    have hfilt : (univ.filter fun k : Fin d ↦ j.1 < k.1) = (range (d - 1 - j.1)).attach.image
        (fun t ↦ ⟨j.1 + 1 + t.1, by have := Finset.mem_range.mp t.2; omega⟩) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        Finset.mem_range, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨k.1 - (j.1 + 1), by omega, by omega⟩, fun ⟨t, ht, hk⟩ ↦ by omega⟩
    rw [hfilt, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), card_attach, card_range]
  · intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨_, _, rfl⟩; rcases mem_image.mp hp2 with ⟨_, _, h2⟩
    have := congrArg (fun q : Fin m × Fin m ↦ q.1.1) h2; dsimp at this
    exact hne (Fin.ext (by omega))

private noncomputable def frobPermB (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) : Equiv.Perm (Fin m) :=
  let d := lam.durfee; have hdm : d ≤ m := (durfee_le_colLen lam).trans hm
  have hdM : d ≤ M := (durfee_le_rowLen lam).trans hM; let σ := lam.boxShufflePerm hm hM
  have hf_lt : ∀ k : Fin m, k.1 < m - d → (σ (Fin.castAdd M k) : ℕ) < m := fun k hk ↦ by
    simp only [σ, boxShufflePerm_apply_val, boxShuffle_def, Fin.val_castAdd, k.isLt, ↓reduceIte]
    have hnot : (m - (k.1 + 1), m - (k.1 + 1)) ∉ lam := fun h ↦ by
      have := lt_durfee_of_diag_mem h; omega
    rw [mem_iff_lt_rowLen] at hnot; omega
  have hg_lt : ∀ j : Fin d, (σ (Fin.natAdd m ⟨j.1, by omega⟩) : ℕ) < m := fun j ↦ by
    simp only [σ, boxShufflePerm_apply_val, boxShuffle_def, Fin.val_natAdd,
      show ¬ m + j.1 < m by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j.1 j.isLt j.1 j.isLt); omega
  Equiv.ofBijective (fun k : Fin m ↦
      if h : k.1 < m - d then ⟨(σ (Fin.castAdd M k) : ℕ), hf_lt k h⟩
      else ⟨(σ (Fin.natAdd m ⟨k.1 - (m - d), by omega⟩) : ℕ), hg_lt ⟨k.1 - (m - d), by omega⟩⟩) <|
    Finite.injective_iff_bijective.mp fun a b hab ↦ by
      have hval := congrArg Fin.val hab
      split_ifs at hval with ha hb hb <;>
        (have := congrArg Fin.val (σ.injective (Fin.ext hval)); simp at this
         exact Fin.ext (by omega))

private theorem frobPermB_val_lt (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) (k : Fin m) (hk : k.1 < m - lam.durfee) :
    (frobPermB lam hm hM k : ℕ) = (lam.boxShufflePerm hm hM (Fin.castAdd M k) : ℕ) := by
  simp [frobPermB, hk]

private theorem frobPermB_val_ge (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) (j : Fin lam.durfee) :
    (frobPermB lam hm hM ⟨m - lam.durfee + j.1, by
        have := (durfee_le_colLen lam).trans hm; omega⟩ : ℕ) = m - 1 - lam.frobeniusLeg j.1 := by
  have hdm : lam.durfee ≤ m := (durfee_le_colLen lam).trans hm
  simp only [frobPermB, Equiv.ofBijective_apply,
    show ¬ m - lam.durfee + j.1 < m - lam.durfee by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
    boxShufflePerm_apply_val, boxShuffle_def, Fin.val_natAdd, show ¬ m + j.1 < m by omega,
    ↓reduceIte, frobeniusLeg_eq_colLen_sub]
  have := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j.1 j.isLt j.1 j.isLt)
  have := (lam.colLen_anti 0 j.1 (Nat.zero_le _)).trans hm; omega

private theorem card_inversions_frobPermB (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) :
    (univ.inversions (frobPermB lam hm hM)).card =
      ∑ j : Fin lam.durfee, (lam.frobeniusLeg j.1 - (lam.durfee - 1 - j.1)) := by
  set d := lam.durfee; have hdm : d ≤ m := (durfee_le_colLen lam).trans hm
  have hbox_eq : ∀ j : Fin d,
      m - 1 - lam.frobeniusLeg j.1 = lam.boxShuffle m (m + j.1) := fun j ↦ by
    have := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j.1 j.isLt j.1 j.isLt)
    have := (lam.colLen_anti 0 j.1 (Nat.zero_le _)).trans hm
    rw [boxShuffle_def, ite_eq_right (by omega), Nat.add_sub_cancel_left,
      frobeniusLeg_eq_colLen_sub]; omega
  have hset : univ.inversions (frobPermB lam hm hM) =
      univ.biUnion (fun j : Fin d ↦
        (univ.filter fun k : Fin m ↦ k.1 < m - d ∧ (m - (k.1 + 1), j.1) ∈ lam).image
          (fun k ↦ (k, ⟨m - d + j.1, by omega⟩))) := by
    ext ⟨a, b⟩; simp only [mem_inversions, mem_univ, true_and, Fin.lt_def,
      mem_biUnion, mem_image, mem_filter, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hab, hinv⟩
      by_cases ha : a.1 < m - d
      · by_cases hb : b.1 < m - d
        · rw [frobPermB_val_lt lam hm hM a ha, frobPermB_val_lt lam hm hM b hb,
            boxShufflePerm_apply_val, boxShufflePerm_apply_val] at hinv
          have hsh := (boxShuffle_lt_boxShuffle_iff lam m hm (by simp; omega)).mp hinv
          simp at hsh; omega
        · let j : Fin d := ⟨b.1 - (m - d), by omega⟩
          rw [show b = ⟨m - d + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
            frobPermB_val_lt lam hm hM a ha, frobPermB_val_ge lam hm hM j,
            hbox_eq j, boxShufflePerm_apply_val] at hinv
          have hsh := (boxShuffle_lt_boxShuffle_iff lam m hm (by simp; omega)).mp hinv
          simp only [Fin.val_castAdd, Nat.add_sub_cancel_left] at hsh
          exact ⟨j, a, ⟨ha, hsh.2.2⟩, rfl, by simp [j]; omega⟩
      · let j₁ : Fin d := ⟨a.1 - (m - d), by omega⟩; let j₂ : Fin d := ⟨b.1 - (m - d), by omega⟩
        rw [show a = ⟨m - d + j₁.1, by omega⟩ from Fin.ext (by dsimp [j₁]; omega),
          show b = ⟨m - d + j₂.1, by omega⟩ from Fin.ext (by dsimp [j₂]; omega),
          frobPermB_val_ge lam hm hM j₁, frobPermB_val_ge lam hm hM j₂] at hinv
        have := frobeniusLeg_lt_frobeniusLeg (μ := lam) (i := j₁.1) (j := j₂.1)
          (by dsimp [j₁, j₂]; omega) j₂.isLt
        have := frobeniusLeg_lt lam hm j₁.isLt; omega
    · rintro ⟨j, k, ⟨hk, hmem⟩, ha, hb⟩
      have ha_eq : a = k := Fin.ext ha.symm
      have hb_eq : b = ⟨m - d + j.1, by omega⟩ := Fin.ext hb.symm
      rw [ha_eq, hb_eq, frobPermB_val_lt lam hm hM k hk, frobPermB_val_ge lam hm hM j,
        hbox_eq j, boxShufflePerm_apply_val]
      exact ⟨by dsimp; omega, (boxShuffle_lt_boxShuffle_iff lam m hm (by simp; omega)).mpr
        ⟨by simp, by omega, by simpa using hmem⟩⟩
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have hcol_gt := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j.1 j.isLt j.1 j.isLt)
    have hcol_ge : d ≤ lam.colLen j.1 := by
      have := frobeniusLeg_ge_sub lam j.isLt; rw [frobeniusLeg_eq_colLen_sub] at this; omega
    have hcol_le := (lam.colLen_anti 0 j.1 (Nat.zero_le _)).trans hm
    have hfilt : (univ.filter fun k : Fin m ↦ k.1 < m - d ∧ (m - (k.1 + 1), j.1) ∈ lam) =
        (range (lam.colLen j.1 - d)).attach.image
          (fun t ↦ ⟨m - (d + t.1 + 1), by have := Finset.mem_range.mp t.2; omega⟩) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_iff_lt_colLen,
        mem_image, mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - (k.1 + 1) - d, by omega, by omega⟩,
        fun ⟨t, ht, hk⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hfilt, card_image_of_injective _ (fun t₁ t₂ h ↦ Subtype.ext (by
        have := Finset.mem_range.mp t₁.2; have := Finset.mem_range.mp t₂.2
        have hv := congrArg Fin.val h; dsimp at hv; omega)),
      card_attach, card_range, frobeniusLeg_eq_colLen_sub]; omega
  · intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [disjoint_left]; intro p hp1 hp2
    rcases mem_image.mp hp1 with ⟨_, _, rfl⟩; rcases mem_image.mp hp2 with ⟨_, _, h2⟩
    have := congrArg (fun q : Fin m × Fin m ↦ q.2.1) h2; dsimp at this
    exact hne (Fin.ext (by omega))

private theorem sign_frobPermA_mul_sign_frobPermB (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) :
    ((Equiv.Perm.sign (frobPermA m lam.durfee ((durfee_le_colLen lam).trans hm)) : ℤ) : K) *
      ((Equiv.Perm.sign (frobPermB lam hm hM) : ℤ) : K) =
      (-1 : K) ^ ∑ j : Fin lam.durfee, lam.frobeniusLeg j.1 := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, TauCeti.sign_eq_neg_one_pow_card_inversion,
    card_inversions_frobPermA, card_inversions_frobPermB]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← pow_add, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun j _ ↦ ?_; have := frobeniusLeg_ge_sub lam j.isLt; omega

private theorem det_eq_frobMinor (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) (Q : Matrix (Fin m) (Fin m) K)
    (h11 : ∀ (u v : Fin m), u.1 < m - lam.durfee → v.1 < m - lam.durfee →
      Q u (frobPermB lam hm hM v) = if u = v then 1 else 0)
    (hzero : (∀ (u v : Fin m), u.1 < m - lam.durfee → m - lam.durfee ≤ v.1 →
        Q u (frobPermB lam hm hM v) = 0) ∨
      (∀ (u v : Fin m), m - lam.durfee ≤ u.1 → v.1 < m - lam.durfee →
        Q u (frobPermB lam hm hM v) = 0)) :
    Q.det = (-1 : K) ^ (∑ j : Fin lam.durfee, lam.frobeniusLeg j.1) *
      (Matrix.of fun i j : Fin lam.durfee ↦
        Q ⟨m - 1 - i.1, by have := (durfee_le_colLen lam).trans hm; omega⟩
          ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam hm j.isLt; omega⟩).det := by
  set d := lam.durfee; have hdm : d ≤ m := (durfee_le_colLen lam).trans hm
  let π₁ := frobPermA m d hdm; let π₂ := frobPermB lam hm hM
  let e : Fin (m - d) ⊕ Fin d ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  have hsub := det_submatrix_perms Q π₁ π₂
  rw [← Matrix.det_submatrix_equiv_self e (Q.submatrix π₁ π₂)] at hsub
  have he_inl : ∀ u : Fin (m - d), (e (Sum.inl u) : ℕ) = u.1 := fun u ↦ by simp [e]
  have hπ1_inl : ∀ u : Fin (m - d), π₁ (e (Sum.inl u)) = e (Sum.inl u) := fun u ↦
    Fin.ext (by rw [frobPermA_val]; simp [he_inl u, u.isLt])
  have hπ1_inr : ∀ u : Fin d, π₁ (e (Sum.inr u)) = ⟨m - 1 - u.1, by omega⟩ := fun u ↦
    Fin.ext (by rw [frobPermA_val]; simp [e])
  have hπ2_inr : ∀ v : Fin d, π₂ (e (Sum.inr v)) =
      ⟨m - 1 - lam.frobeniusLeg v.1, by have := frobeniusLeg_lt lam hm v.isLt; omega⟩ := fun v ↦
    Fin.ext (by rw [show e (Sum.inr v) = ⟨m - d + v.1, by omega⟩ from Fin.ext (by simp [e])]
                exact frobPermB_val_ge lam hm hM v)
  let B : Matrix (Fin d) (Fin d) K := Matrix.of fun i j ↦ Q ⟨m - 1 - i.1, by omega⟩
    ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam hm j.isLt; omega⟩
  have h11' : ∀ u v : Fin (m - d), ((Q.submatrix π₁ π₂).submatrix e e) (Sum.inl u) (Sum.inl v) =
      (1 : Matrix (Fin (m - d)) _ K) u v := fun u v ↦ by
    simp only [Matrix.submatrix_apply, Matrix.one_apply, hπ1_inl]
    rw [h11 _ _ (by rw [he_inl]; exact u.isLt) (by rw [he_inl]; exact v.isLt)]
    simp [e.injective.eq_iff]
  have h22' : ∀ u v : Fin d, ((Q.submatrix π₁ π₂).submatrix e e) (Sum.inr u) (Sum.inr v) = B u v :=
    fun u v ↦ by simp [Matrix.submatrix_apply, B, hπ1_inr, hπ2_inr]
  have hdet_blk : ((Q.submatrix π₁ π₂).submatrix e e).det = B.det := by
    rcases hzero with h12 | h21
    · rw [show (Q.submatrix π₁ π₂).submatrix e e = Matrix.fromBlocks 1 0
            (Matrix.of fun i c ↦ Q (π₁ (e (Sum.inr i))) (π₂ (e (Sum.inl c)))) B by
          ext (u | u) (v | v)
          · exact h11' u v
          · simpa [hπ1_inl] using h12 _ _ (by rw [he_inl]; exact u.isLt) (by simp [e])
          · rfl
          · exact h22' u v, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    · rw [show (Q.submatrix π₁ π₂).submatrix e e = Matrix.fromBlocks 1
            (Matrix.of fun r j ↦ Q (π₁ (e (Sum.inl r))) (π₂ (e (Sum.inr j)))) 0 B by
          ext (u | u) (v | v)
          · exact h11' u v
          · rfl
          · simpa [hπ1_inr] using h21 _ _ (by dsimp; omega) (by rw [he_inl]; exact v.isLt)
          · exact h22' u v, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hdet_blk, sign_frobPermA_mul_sign_frobPermB lam hm hM] at hsub
  have hsq : (-1 : K) ^ (∑ j : Fin d, lam.frobeniusLeg j.1) *
      (-1 : K) ^ (∑ j : Fin d, lam.frobeniusLeg j.1) = 1 := by
    rw [← pow_add, show _ + _ = 2 * ∑ j : Fin d, lam.frobeniusLeg j.1 by omega,
      pow_mul, neg_one_sq, one_pow]
  change Q.det = _ * B.det; rw [hsub, ← mul_assoc, hsq, one_mul]

private theorem inv_det_eq_one {m : ℕ} {A : Matrix (Fin m) (Fin m) K} (hA : A.det = 1) :
    A⁻¹.det = 1 := by
  have h := congrArg Matrix.det (Matrix.mul_nonsing_inv A (by rw [hA]; exact isUnit_one))
  rwa [Matrix.det_mul, hA, one_mul, Matrix.det_one] at h

private theorem bot_boxShuffle_castAdd (m M : ℕ) :
    (⊥ : YoungDiagram).boxShufflePerm (m := m) (n := M) (by simp) (by simp) ∘ Fin.castAdd M =
      Fin.castAdd M :=
  funext fun _ ↦ Fin.ext (by simp [boxShuffle_def])

private theorem ffSchur_eq_frobMinor_G (a b : ℤ → K) {n m M : ℕ} (x y : Fin n → K)
    (lam : YoungDiagram) (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    let H := hMat a b x y m M
    let H0 := H.submatrix (Fin.castAdd M) (Fin.castAdd M)
    let G : Matrix (Fin (m + M)) (Fin m) K := H.submatrix id (Fin.castAdd M) * H0⁻¹
    ffSchur a b x y ⊥ lam = (-1 : K) ^ (∑ j : Fin lam.durfee, lam.frobeniusLeg j.1) *
      (Matrix.of fun i j : Fin lam.durfee ↦
        G ⟨m + lam.frobeniusArm i.1, by have := frobeniusArm_lt lam hM i.isLt; omega⟩
          ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam hm j.isLt; omega⟩).det := by
  intro H H0 G
  have hH0_det : H0.det = 1 := hMat_submatrix_det_one a b x y hy hx (Fin.strictMono_castAdd M)
  have hH0_inv : H0 * H0⁻¹ = 1 := Matrix.mul_nonsing_inv H0 (by rw [hH0_det]; exact isUnit_one)
  let f : Fin m → Fin (m + M) := lam.boxShufflePerm hm hM ∘ Fin.castAdd M
  let Q : Matrix (Fin m) (Fin m) K := H.submatrix f (Fin.castAdd M) * H0⁻¹
  have hQ_det : ffSchur a b x y ⊥ lam = Q.det := by
    rw [← unitNormFFSchur_bot a b x y lam (fun i ↦ hy i 0) (fun i ↦ hx i 1),
      unitNormFFSchur_eq_det_hMat_submatrix a b x y (m := m) (M := M) (by simp) hm (by simp)
        hM hy hx, bot_boxShuffle_castAdd,
      show Q.det = (H.submatrix f (Fin.castAdd M)).det * H0⁻¹.det from Matrix.det_mul _ _,
      inv_det_eq_one hH0_det, mul_one]
  have hrow : ∀ (u : Fin m), u.1 < m - lam.durfee → ∀ (v : Fin m),
      Q u (frobPermB lam hm hM v) = if u = v then 1 else 0 := fun u hu v ↦ by
    have hfu : f u = Fin.castAdd M (frobPermB lam hm hM u) :=
      Fin.ext (by simp [f, frobPermB_val_lt lam hm hM u hu])
    calc Q u (frobPermB lam hm hM v)
        = (H0 * H0⁻¹) (frobPermB lam hm hM u) (frobPermB lam hm hM v) := by
            simp only [Q, H0, Matrix.mul_apply, Matrix.submatrix_apply, hfu]
      _ = if u = v then 1 else 0 := by
            simp [hH0_inv, Matrix.one_apply, (frobPermB lam hm hM).injective.eq_iff]
  rw [hQ_det, det_eq_frobMinor lam hm hM Q (fun u v hu _ ↦ hrow u hu v)
    (Or.inl fun u v hu _ ↦ by rw [hrow u hu v, ite_eq_right (fun h ↦ by subst h; omega)])]
  congr 2; ext i j
  simp only [Matrix.of_apply, Q, G, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  refine sum_congr rfl fun t _ ↦ ?_
  have hfi : f ⟨m - 1 - i.1, by have := (durfee_le_colLen lam).trans hm; omega⟩ =
      ⟨m + lam.frobeniusArm i.1, by have := frobeniusArm_lt lam hM i.isLt; omega⟩ := Fin.ext (by
    have hdm : lam.durfee ≤ m := (durfee_le_colLen lam).trans hm
    have := mem_iff_lt_rowLen.mp (le_durfee_iff_subset.mp le_rfl i.1 i.isLt i.1 i.isLt)
    simp only [f, Function.comp_apply, boxShufflePerm_apply_val, boxShuffle_def, Fin.val_castAdd,
      show m - 1 - i.1 < m by omega, ↓reduceIte, frobeniusArm_eq_rowLen_sub]
    rw [show m - (m - 1 - i.1 + 1) = i.1 by omega]; omega)
  rw [hfi]

/-- **Theorem 5.6(3) (Giambelli formula)** (Section 5.1, eq. 1794):
for any partition $\lambda$ with Frobenius coordinates $(\alpha_0, \dots, \alpha_{d-1} \mid
\beta_0, \dots, \beta_{d-1})$, the normalization factors cancel completely and
$$s_{\lambda; a, b}(x/y) =
  \det\left(s_{(\alpha_i \mid \beta_j); a, b}(x/y)\right)_{0 \le i, j < d(\lambda)}.$$ -/
theorem giambelli (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y ⊥ lam =
      (Matrix.of fun i j : Fin lam.durfee ↦
        ffSchur a b x y ⊥ (hookDiagram (lam.frobeniusArm i.1) (lam.frobeniusLeg j.1))).det := by
  set m := lam.colLen 0; set M := lam.rowLen 0
  rw [ffSchur_eq_frobMinor_G a b x y lam le_rfl le_rfl hy hx]
  let H := hMat a b x y m M; let H0 := H.submatrix (Fin.castAdd M) (Fin.castAdd M)
  let G : Matrix (Fin (m + M)) (Fin m) K := H.submatrix id (Fin.castAdd M) * H0⁻¹
  have hhook : ∀ i j : Fin lam.durfee,
      ffSchur a b x y ⊥ (hookDiagram (lam.frobeniusArm i.1) (lam.frobeniusLeg j.1)) =
        (-1 : K) ^ (lam.frobeniusLeg j.1) *
          G ⟨m + lam.frobeniusArm i.1, by have := frobeniusArm_lt lam le_rfl i.isLt; omega⟩
            ⟨m - 1 - lam.frobeniusLeg j.1, by
              have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩ := by
    intro i j
    have hhm : (hookDiagram (lam.frobeniusArm i.1) (lam.frobeniusLeg j.1)).colLen 0 ≤ m := by
      rw [colLen_hookDiagram, ite_eq_left rfl]; have := frobeniusLeg_lt lam le_rfl j.isLt; omega
    have hhM : (hookDiagram (lam.frobeniusArm i.1) (lam.frobeniusLeg j.1)).rowLen 0 ≤ M := by
      rw [rowLen_hookDiagram, ite_eq_left rfl]; have := frobeniusArm_lt lam le_rfl i.isLt; omega
    let e1 : Fin (hookDiagram (lam.frobeniusArm i.1) (lam.frobeniusLeg j.1)).durfee ≃ Fin 1 :=
      finCongr (durfee_hookDiagram _ _)
    rw [ffSchur_eq_frobMinor_G a b x y _ hhm hhM hy hx, ← Matrix.det_submatrix_equiv_self e1.symm,
      Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, e1, finCongr_symm, finCongr_apply,
      Fin.val_cast, Fin.val_zero, frobeniusArm_hookDiagram, frobeniusLeg_hookDiagram]
    congr 2; rw [Fintype.sum_equiv e1 _ (fun _ : Fin 1 ↦ lam.frobeniusLeg j.1) (fun u ↦ by
      have : u.1 < 1 := by simpa [durfee_hookDiagram] using u.isLt
      simp [show u.1 = 0 by omega, frobeniusLeg_hookDiagram])]; simp
  simp_rw [hhook]
  let A : Matrix (Fin lam.durfee) (Fin lam.durfee) K := Matrix.of fun i j ↦
    G ⟨m + lam.frobeniusArm i.1, by have := frobeniusArm_lt lam le_rfl i.isLt; omega⟩
      ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩
  change (-1 : K) ^ (∑ j : Fin lam.durfee, lam.frobeniusLeg j.1) * A.det =
    (Matrix.of fun i j ↦ (-1 : K) ^ lam.frobeniusLeg j.1 * A i j).det
  rw [Matrix.det_mul_row, prod_pow_eq_pow_sum]

/-! ### 3. Theorem 5.6(4): Lascoux–Pragacz Ribbon Formula -/

private theorem ribbonInner_boxShuffle_eq (lam : YoungDiagram) {m M : ℕ}
    (hm : lam.colLen 0 ≤ m) (hM : lam.rowLen 0 ≤ M) {i j : ℕ}
    (hi : i < lam.durfee) (hj : j < lam.durfee) :
    let μ := ribbonInner lam i j
    have hμm : μ.colLen 0 ≤ m := (colLen_le_of_le (ribbonInner_le lam i j) 0).trans hm
    have hμM : μ.rowLen 0 ≤ M := (rowLen_le_of_le (ribbonInner_le lam i j) 0).trans hM
    let f : Fin m → Fin (m + M) := lam.boxShufflePerm hm hM ∘ Fin.castAdd M
    let fμ : Fin m → Fin (m + M) := μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M
    let p : ℕ := m - lam.colLen j; let q : ℕ := m - 1 - i
    ∀ k : Fin m, fμ k = if k.1 < p then f k else if k.1 = p then Fin.castAdd M
        ⟨m - 1 - lam.frobeniusLeg j, by have := frobeniusLeg_lt lam hm hj; omega⟩
      else if k.1 ≤ q then f ⟨k.1 - 1, by omega⟩ else f k := by
  intro μ hμm hμM f fμ p q k
  have hcol_le := (lam.colLen_anti 0 j (Nat.zero_le _)).trans hm
  have hcol_gt := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j hj j hj)
  have hcol_d : lam.durfee ≤ lam.colLen j := by
    have := frobeniusLeg_ge_sub lam hj; rw [frobeniusLeg_eq_colLen_sub] at this; omega
  apply Fin.ext
  rw [show (fμ k : ℕ) = μ.rowLen (m - (k.1 + 1)) + k.1 by simp [fμ, boxShuffle_def, k.isLt],
    rowLen_ribbonInner hi hj]
  set r := m - (k.1 + 1)
  by_cases h1 : k.1 < p
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [f, boxShuffle_def, k.isLt, r]
  · rw [ite_eq_right h1]; by_cases h2 : k.1 = p
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Fin.val_castAdd, frobeniusLeg_eq_colLen_sub]; omega
    · rw [ite_eq_right h2]; by_cases h3 : k.1 ≤ q
      · rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_left (by omega)]
        have hrow_pos : 0 < lam.rowLen (r + 1) := mem_iff_lt_rowLen.mp
          (mem_iff_lt_colLen.mpr (lt_of_lt_of_le (by omega) (lam.colLen_anti 0 j (Nat.zero_le _))))
        simp only [f, Function.comp_apply, boxShufflePerm_apply_val, boxShuffle_def,
          Fin.val_castAdd, show k.1 - 1 < m by omega, ↓reduceIte,
          show m - (k.1 - 1 + 1) = r + 1 by omega]; omega
      · rw [ite_eq_right h3, ite_eq_left (by omega)]; simp [f, boxShuffle_def, k.isLt, r]

private noncomputable def cycleDownPerm (m p q : ℕ) (hpq : p ≤ q) (hq : q < m) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun k : Fin m ↦ if k.1 < p then k else if h : k.1 < q then ⟨k.1 + 1, by omega⟩
      else if k.1 = q then ⟨p, by omega⟩ else k) <|
    Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext (by
      have := a.isLt; have := b.isLt
      split_ifs at hab <;> (have hval := congrArg Fin.val hab; (try dsimp at hval); omega))

private theorem cycleDownPerm_val (m p q : ℕ) (hpq : p ≤ q) (hq : q < m) (k : Fin m) :
    (cycleDownPerm m p q hpq hq k : ℕ) =
      if k.1 < p then k.1 else if k.1 < q then k.1 + 1 else if k.1 = q then p else k.1 := by
  simp only [cycleDownPerm, Equiv.ofBijective_apply]; split_ifs <;> rfl

private theorem sign_cycleDownPerm (m p q : ℕ) (hpq : p ≤ q) (hq : q < m) :
    Equiv.Perm.sign (cycleDownPerm m p q hpq hq) = (-1) ^ (q - p) := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion]; congr 1
  let g : {t // t ∈ range (q - p)} → Fin m × Fin m :=
    fun t ↦ (⟨p + t.1, by have := Finset.mem_range.mp t.2; omega⟩, ⟨q, hq⟩)
  have hset : univ.inversions (cycleDownPerm m p q hpq hq) = (range (q - p)).attach.image g := by
    ext ⟨a, b⟩; simp only [mem_inversions, mem_univ, true_and, Fin.lt_def, cycleDownPerm_val,
      mem_image, mem_attach, Subtype.exists, Finset.mem_range, g, Prod.mk.injEq, Fin.ext_iff]
    constructor
    · rintro ⟨hab, hinv⟩; split_ifs at hinv <;> try omega
      exact ⟨a.1 - p, by omega, by omega, by omega⟩
    · rintro ⟨t, ht, ha, hb⟩; refine ⟨by omega, ?_⟩
      simp only [show ¬ a.1 < p by omega, show a.1 < q by omega, show b.1 = q by omega,
        show ¬ q < p by omega, lt_irrefl, ↓reduceIte]; omega
  rw [hset, card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
      have := congrArg (fun r : Fin m × Fin m ↦ r.1.1) h; dsimp [g] at this; omega)),
    card_attach, card_range]

private theorem det_eq_diag_of_off_col {R : Type*} [CommRing R] {m : ℕ}
    (S : Matrix (Fin m) (Fin m) R) (q : Fin m)
    (hcol : ∀ r c : Fin m, c ≠ q → S r c = if r = c then 1 else 0) : S.det = S q q := by
  rw [Matrix.det_apply', sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
    exact prod_eq_single q (fun c _ hc ↦ by rw [hcol c c hc, ite_eq_left rfl]) (by simp)
  · intro π _ hπ
    have ⟨c, hc⟩ : ∃ c : Fin m, π c ≠ c := by by_contra h; push Not at h; exact hπ (Equiv.ext h)
    by_cases hcq : c = q
    · have ⟨c', hc'q, hπc'⟩ : ∃ c' : Fin m, c' ≠ q ∧ π c' ≠ c' := by
        by_contra hall; push Not at hall
        exact hc (hcq ▸ by_contra fun hne ↦ hne (π.injective (hall (π q) hne)))
      rw [prod_eq_zero (mem_univ c') (by rw [hcol (π c') c' hc'q, ite_eq_right hπc']), mul_zero]
    · rw [prod_eq_zero (mem_univ c) (by rw [hcol (π c) c hcq, ite_eq_right hc]), mul_zero]
  · simp

/-- **Theorem 5.6(4) (Lascoux–Pragacz Ribbon formula, Macdonald (9.9))** (Section 5.1, eq. 1798):
for any partition $\lambda$, the normalization factors cancel completely and
$$s_{\lambda; a, b}(x/y) =
  \det\left(\frac{s_{\lambda / \mu_{i, j}; a, b}(x/y)}{s_{\mu_{i, j} / \mu_{i, j}; a, b}(x/y)}
  \right)_{0 \le i, j < d(\lambda)},$$
where $\lambda / \mu_{i, j}$ is the rim hook $[\alpha_i \mid \beta_j]$ (`ribbonInner lam i j`). -/
theorem lascoux_pragacz_ribbon (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (lam : YoungDiagram)
    (hy : ∀ (i : Fin n) (q : ℤ), 1 + b q * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    ffSchur a b x y ⊥ lam =
      (Matrix.of fun i j : Fin lam.durfee ↦
        unitNormFFSchur a b x y (ribbonInner lam i.1 j.1) lam).det := by
  set m := lam.colLen 0; set M := lam.rowLen 0; set d := lam.durfee
  have hdm : d ≤ m := durfee_le_colLen lam; let H := hMat a b x y m M
  let f : Fin m → Fin (m + M) := lam.boxShufflePerm le_rfl le_rfl ∘ Fin.castAdd M
  have hf_mono : StrictMono f := fun u v huv ↦ by
    have := Fin.lt_def.mp huv
    simp only [f, Function.comp_apply, Fin.lt_def, boxShufflePerm_apply_val, boxShuffle_def,
      Fin.val_castAdd, show u.1 < lam.colLen 0 from u.isLt, show v.1 < lam.colLen 0 from v.isLt,
      ↓reduceIte]
    have := lam.rowLen_anti (lam.colLen 0 - (v.1 + 1)) (lam.colLen 0 - (u.1 + 1)) (by omega); omega
  let HAA : Matrix (Fin m) (Fin m) K := H.submatrix f f
  have hHAA_det : HAA.det = 1 := hMat_submatrix_det_one a b x y hy hx hf_mono
  have hHAA_inv : HAA⁻¹ * HAA = 1 := Matrix.nonsing_inv_mul HAA (by rw [hHAA_det]; exact isUnit_one)
  let Q : Matrix (Fin m) (Fin m) K := HAA⁻¹ * H.submatrix f (Fin.castAdd M)
  have hQ_det : ffSchur a b x y ⊥ lam = Q.det := by
    rw [← unitNormFFSchur_bot a b x y lam (fun i ↦ hy i 0) (fun i ↦ hx i 1),
      unitNormFFSchur_eq_det_hMat_submatrix a b x y (m := m) (M := M) (by simp) le_rfl (by simp)
        le_rfl hy hx, bot_boxShuffle_castAdd,
      show Q.det = HAA⁻¹.det * (H.submatrix f (Fin.castAdd M)).det from Matrix.det_mul _ _,
      inv_det_eq_one hHAA_det, one_mul]
  have hcol : ∀ (u v : Fin m), v.1 < m - d → Q u (frobPermB lam le_rfl le_rfl v) =
      if u = v then 1 else 0 := fun u v hv ↦ by
    have hfv : Fin.castAdd M (frobPermB lam le_rfl le_rfl v) = f v :=
      Fin.ext (by simp [f, frobPermB_val_lt lam le_rfl le_rfl v hv])
    calc Q u (frobPermB lam le_rfl le_rfl v)
        = (HAA⁻¹ * HAA) u v := by simp only [Q, HAA, Matrix.mul_apply, Matrix.submatrix_apply, hfv]
      _ = if u = v then 1 else 0 := by rw [hHAA_inv, Matrix.one_apply]
  rw [hQ_det, det_eq_frobMinor lam le_rfl le_rfl Q (fun u v _ hv ↦ hcol u v hv)
    (Or.inr fun u v _ hv ↦ by rw [hcol u v hv, ite_eq_right (fun h ↦ by subst h; omega)])]
  have hentry : ∀ i j : Fin d, unitNormFFSchur a b x y (ribbonInner lam i.1 j.1) lam =
      (-1 : K) ^ (lam.frobeniusLeg j.1 + j.1) * ((-1 : K) ^ i.1 * Q ⟨m - 1 - i.1, by omega⟩
        ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩) := by
    intro i j; set μ := ribbonInner lam i.1 j.1
    have hμm : μ.colLen 0 ≤ m := colLen_le_of_le (ribbonInner_le lam i.1 j.1) 0
    have hμM : μ.rowLen 0 ≤ M := rowLen_le_of_le (ribbonInner_le lam i.1 j.1) 0
    rw [unitNormFFSchur_eq_det_hMat_submatrix a b x y hμm le_rfl hμM le_rfl hy hx]
    have hcol_le := lam.colLen_anti 0 j.1 (Nat.zero_le _)
    have hcol_gt := mem_iff_lt_colLen.mp (le_durfee_iff_subset.mp le_rfl j.1 j.isLt j.1 j.isLt)
    have hcol_d : d ≤ lam.colLen j.1 := by
      have := frobeniusLeg_ge_sub lam j.isLt; rw [frobeniusLeg_eq_colLen_sub] at this; omega
    set p := m - lam.colLen j.1; set q := m - 1 - i.1
    have hpq : p ≤ q := by omega
    have hqm : q < m := by omega
    let τ := cycleDownPerm m p q hpq hqm
    let S : Matrix (Fin m) (Fin m) K :=
      HAA⁻¹ * (H.submatrix f (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M)).submatrix id τ
    have hS_det : (H.submatrix f (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M)).det =
        (-1 : K) ^ (q - p) * S.det := by
      have h1 := det_submatrix_perms (H.submatrix f (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M)) 1 τ
      rw [Equiv.Perm.sign_one, sign_cycleDownPerm] at h1
      simp only [Units.val_one, Int.cast_one, one_mul, Units.val_pow_eq_pow_val, Units.val_neg,
        Int.cast_pow, Int.cast_neg] at h1
      rw [show S.det = (-1 : K) ^ (q - p) * _ by
          rw [show S.det = HAA⁻¹.det * _ from Matrix.det_mul _ _, inv_det_eq_one hHAA_det, one_mul]
          exact h1, ← mul_assoc, ← pow_add, show (q - p) + (q - p) = 2 * (q - p) by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hS_col : ∀ r c : Fin m, c ≠ ⟨q, hqm⟩ → S r c = if r = c then 1 else 0 := fun r c hc ↦ by
      have hfc : (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M) (τ c) = f c := by
        rw [ribbonInner_boxShuffle_eq lam le_rfl le_rfl i.isLt j.isLt (τ c)]
        have hτ := cycleDownPerm_val m p q hpq hqm c; have hcq : c.1 ≠ q := fun h ↦ hc (Fin.ext h)
        by_cases hcp : c.1 < p
        · have h1 : (τ c).1 = c.1 := by rw [hτ, ite_eq_left hcp]
          rw [ite_eq_left (by omega : (τ c).1 < p)]; exact congrArg f (Fin.ext h1)
        · by_cases hcq' : c.1 < q
          · have h1 : (τ c).1 = c.1 + 1 := by rw [hτ, ite_eq_right hcp, ite_eq_left hcq']
            rw [ite_eq_right (by omega : ¬ (τ c).1 < p), ite_eq_right (by omega : (τ c).1 ≠ p),
              ite_eq_left (by omega : (τ c).1 ≤ q)]; exact congrArg f (Fin.ext (by simp [h1]))
          · have h1 : (τ c).1 = c.1 := by
              rw [hτ, ite_eq_right hcp, ite_eq_right hcq', ite_eq_right hcq]
            rw [ite_eq_right (by omega : ¬ (τ c).1 < p), ite_eq_right (by omega : (τ c).1 ≠ p),
              ite_eq_right (by omega : ¬ (τ c).1 ≤ q)]; exact congrArg f (Fin.ext h1)
      rw [show S r c = (HAA⁻¹ * HAA) r c by
        simp only [S, HAA, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hfc],
        hHAA_inv, Matrix.one_apply]
    have hS_diag : S ⟨q, hqm⟩ ⟨q, hqm⟩ = Q ⟨q, hqm⟩
        ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩ := by
      have hfq : (μ.boxShufflePerm hμm hμM ∘ Fin.castAdd M) (τ ⟨q, hqm⟩) = Fin.castAdd M
          ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩ := by
        rw [ribbonInner_boxShuffle_eq lam le_rfl le_rfl i.isLt j.isLt (τ ⟨q, hqm⟩)]
        have hτ : (τ ⟨q, hqm⟩).1 = p := by
          rw [cycleDownPerm_val]; simp only [show ¬ q < p by omega, lt_irrefl, ↓reduceIte]
        rw [ite_eq_right (by omega : ¬ (τ ⟨q, hqm⟩).1 < p), ite_eq_left hτ]
      simp only [S, Q, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hfq]
    rw [hS_det, det_eq_diag_of_off_col S ⟨q, hqm⟩ hS_col, hS_diag, ← mul_assoc, ← pow_add,
      show (lam.frobeniusLeg j.1 + j.1) + i.1 = (q - p) + 2 * i.1 by
        rw [frobeniusLeg_eq_colLen_sub]; omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  simp_rw [hentry]
  let A : Matrix (Fin d) (Fin d) K := Matrix.of fun i j ↦ Q ⟨m - 1 - i.1, by omega⟩
    ⟨m - 1 - lam.frobeniusLeg j.1, by have := frobeniusLeg_lt lam le_rfl j.isLt; omega⟩
  change (-1 : K) ^ (∑ j : Fin d, lam.frobeniusLeg j.1) * A.det =
    (Matrix.of fun i j ↦ (-1 : K) ^ (lam.frobeniusLeg j.1 + j.1) *
      (Matrix.of fun i j ↦ (-1 : K) ^ i.1 * A i j) i j).det
  rw [Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc]; congr 1
  simp only [prod_pow_eq_pow_sum, ← pow_add, sum_add_distrib]
  rw [show (∑ j : Fin d, lam.frobeniusLeg j.1) + (∑ j : Fin d, j.1) + ∑ i : Fin d, i.1 =
      (∑ j : Fin d, lam.frobeniusLeg j.1) + 2 * ∑ i : Fin d, i.1 by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The $(0, 0)$ rim hook $\lambda / \mu_{0, 0}$ of the Lascoux–Pragacz Ribbon determinant is the
outer rim $\lambda / \lambda^{(1)}$ (for $\lambda \ne \bot$). -/
theorem ribbonInner_zero_zero_eq_peelDiagram {lam : YoungDiagram} (h0 : 0 < lam.durfee) :
    ribbonInner lam 0 0 = peelDiagram lam 1 := by
  ext ⟨r, c⟩; change (r, c) ∈ ribbonInner lam 0 0 ↔ (r, c) ∈ peelDiagram lam 1
  rw [mem_ribbonInner h0 h0, mem_peelDiagram, mem_iff_lt_rowLen]
  simp only [Nat.not_lt_zero, ↓reduceIte]; split_ifs with h1 h2
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h1); omega
  · have hnot : (r + 1, 0) ∉ lam := by rw [mem_iff_lt_colLen]; omega
    rw [mem_iff_lt_rowLen] at hnot; omega
  · have h1 : (r, 0) ∉ lam := by rw [mem_iff_lt_colLen]; omega
    have h2 : (r + 1, 0) ∉ lam := by rw [mem_iff_lt_colLen]; omega
    rw [mem_iff_lt_rowLen] at h1 h2; omega

/-! ### 4. Section 5.2: Vandermonde Determinant (Prop L1822) and Weyl Formula (Thm L1832) -/

/-- The alternating determinant $A_{\alpha; a, b}(x_1, \dots, x_n) =
\det\left(\frac{(x_i \mid a, b)^{\alpha_j}}{1 - b_{\alpha_j + 1} x_i}\right)_{1 \le i, j \le n}$
(Section 5.2, eq. 1819, correcting the numerator typo $x_j \to x_i$). -/
def altDet (a b : ℤ → K) {n : ℕ} (α : Fin n → ℕ) (x : Fin n → K) : K :=
  (Matrix.of fun i j : Fin n ↦
    doubleShiftedPow (x i) a b (α j) / (1 - b ((α j : ℤ) + 1) * x i)).det

theorem altDet_def (a b : ℤ → K) {n : ℕ} (α : Fin n → ℕ) (x : Fin n → K) :
    altDet a b α x = (Matrix.of fun i j : Fin n ↦
      doubleShiftedPow (x i) a b (α j) / (1 - b ((α j : ℤ) + 1) * x i)).det := by rfl

/-- **Proposition (Vandermonde determinant)** (Section 5.2, lines 1822–1826):
for $\rho_n = (n - 1, n - 2, \dots, 0)$,
$$A_{\rho_n; a, b}(x_1, \dots, x_n) =
  \frac{\prod_{1 \le i < j \le n} (1 - a_i b_j)(x_i - x_j)}
       {\prod_{i, j = 1}^n (1 - b_j x_i)}.$$ -/
theorem altDet_rho (a b : ℤ → K) {n : ℕ} (x : Fin n → K)
    (hbx : ∀ i k : Fin n, 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    altDet a b (fun j ↦ n - 1 - j.1) x =
      (∏ i : Fin n, ∏ j : Fin n with i < j,
        ((1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) * (x i - x j))) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - b ((j : ℤ) + 1) * x i)) := by
  rw [altDet_def, ← vandermondeType_det_seq x a b hbx]; congr 1; ext i j
  simp only [Matrix.of_apply, doubleShiftedPow_def, shiftedPow_ofNat, dualShiftedPow_ofNat, div_div]
  congr 1; rw [show n - j.1 = (n - 1 - j.1) + 1 by omega, dualShiftedPowNat_succ]

private theorem gridPartitionFn_cons_row {R : Type*} [CommRing R] {n m : ℕ}
    (wt : Fin (n + 1) → Fin m → Bool → Bool → Bool → Bool → R)
    (lB rB : Fin (n + 1) → Bool) (topB botB : ColState m) :
    gridPartitionFn wt lB rB topB botB =
      ∑ mid : ColState m, rowTransferOp (wt 0) (lB 0) (rB 0) topB mid *
        gridPartitionFn (fun i k ↦ wt i.succ k) (lB ∘ Fin.succ) (rB ∘ Fin.succ) mid botB := by
  rw [gridPartitionFn_eq_prod_rowTransferOp, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
  exact sum_congr rfl fun _ _ ↦ by rw [gridPartitionFn_eq_prod_rowTransferOp]; rfl

private theorem map_gridPartitionFn_vw {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n m : ℕ} (a b : Fin m → R) (x y : Fin n → R) (lB rB : Fin n → Bool) (tB bB : ColState m) :
    f (gridPartitionFn (fun i k ↦ vertexWeight (x i) (y i) (a k) (b k)) lB rB tB bB) =
      gridPartitionFn (fun i k ↦ vertexWeight (f (x i)) (f (y i)) (f (a k)) (f (b k)))
        lB rB tB bB := by
  simp only [gridPartitionFn_def, rowTransferOp_apply, map_sum, map_prod]
  refine sum_congr rfl fun v _ ↦ prod_congr rfl fun i _ ↦
    sum_congr rfl fun h _ ↦ prod_congr rfl fun k _ ↦ ?_
  cases h.1 k.castSucc <;> cases v.1 i.castSucc k <;> cases v.1 i.succ k <;> cases h.1 k.succ <;>
    simp [vertexWeight_ffff, vertexWeight_tttt, vertexWeight_fttf, vertexWeight_tfft,
      vertexWeight_ftft, vertexWeight_tftf, vertexWeight_eq_zero_of_ne_sum]

private theorem forall_ne_zero_of_prod_ne_zero {ι R : Type*} [CommMonoidWithZero R]
    {s : Finset ι} {f : ι → R} (h : ∏ i ∈ s, f i ≠ 0) : ∀ i ∈ s, f i ≠ 0 :=
  fun _ hi h0 ↦ h (prod_eq_zero hi h0)

private theorem vw_weyl_left_false {R : Type*} [CommRing R] (x₀ a₀ b₀ : R) {l bt r : Bool}
    (h : vertexWeight x₀ (-a₀) a₀ b₀ l true bt r ≠ 0) : l = false := by
  cases l <;> cases bt <;> cases r <;>
    simp [vertexWeight_tttt, vertexWeight_eq_zero_of_ne_sum] at h <;> rfl

private theorem weyl_forward_true {R : Type*} [CommRing R] {M m : ℕ} (hm : m < M)
    (a' b' : Fin M → R) (x₀ : R) (topB mid : ColState M) (h : Fin (M + 1) → Bool)
    (h0 : h 0 = true) (hmid : ∀ k : Fin M, k.1 < m → mid k = false)
    (hnz : ∀ k : Fin M, vertexWeight x₀ (-a' ⟨m, hm⟩) (a' k) (b' k)
      (h k.castSucc) (topB k) (mid k) (h k.succ) ≠ 0) :
    (∀ r : ℕ, (hr : r ≤ m) → h ⟨r, by omega⟩ = true) ∧
      (∀ k : Fin M, k.1 ≤ m → topB k = false) := by
  have hrec : ∀ r : ℕ, (hr : r ≤ m) → h ⟨r, by omega⟩ = true := fun r ↦ by
    induction r with
    | zero => exact fun _ ↦ h0
    | succ r ih =>
      intro hr; have hk := hnz ⟨r, by omega⟩
      rw [show (⟨r, by omega⟩ : Fin M).castSucc = ⟨r, by omega⟩ from rfl,
        ih (by omega), hmid ⟨r, by omega⟩ (by dsimp; omega)] at hk
      cases ht : topB ⟨r, by omega⟩ <;> cases hr' : h ⟨r + 1, by omega⟩ <;>
        simp [ht, hr', vertexWeight_eq_zero_of_ne_sum] at hk; rfl
  refine ⟨hrec, fun k hk ↦ ?_⟩
  have hkz := hnz k; rw [show k.castSucc = ⟨k.1, by omega⟩ from rfl, hrec k.1 hk] at hkz
  by_cases hlt : k.1 < m
  · rw [hmid k hlt] at hkz
    cases ht : topB k <;> cases hr' : h k.succ <;>
      simp [ht, hr', vertexWeight_eq_zero_of_ne_sum] at hkz; rfl
  · obtain rfl : k = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
    cases ht : topB ⟨m, hm⟩
    · rfl
    · rw [ht] at hkz; exact absurd (vw_weyl_left_false _ _ _ hkz) (by decide)

private theorem weyl_backward_false {R : Type*} [CommRing R] {M m : ℕ} (hm : m < M)
    (a' b' : Fin M → R) (x₀ : R) (topB mid : ColState M) (h : Fin (M + 1) → Bool)
    (htop : ∀ k : Fin M, k.1 ≤ m → topB k = true)
    (hnz : ∀ k : Fin M, vertexWeight x₀ (-a' ⟨m, hm⟩) (a' k) (b' k)
      (h k.castSucc) (topB k) (mid k) (h k.succ) ≠ 0) :
    (∀ r : ℕ, (hr : r ≤ m) → h ⟨r, by omega⟩ = false) ∧
      (∀ k : Fin M, k.1 < m → mid k = true) := by
  have hrec : ∀ d : ℕ, (hd : d ≤ m) → h ⟨m - d, by omega⟩ = false := fun d ↦ by
    induction d with
    | zero => intro _; have hk := hnz ⟨m, hm⟩; rw [htop ⟨m, hm⟩ le_rfl] at hk
              exact vw_weyl_left_false _ _ _ hk
    | succ d ih =>
      intro hd; have hk := hnz ⟨m - (d + 1), by omega⟩
      rw [htop ⟨m - (d + 1), by omega⟩ (by dsimp; omega),
        show (⟨m - (d + 1), by omega⟩ : Fin M).succ = ⟨m - d, by omega⟩ from
          Fin.ext (by simp; omega), ih (by omega)] at hk
      cases hl : h ⟨m - (d + 1), by omega⟩ <;> cases hmd : mid ⟨m - (d + 1), by omega⟩ <;>
        simp [hl, hmd, vertexWeight_eq_zero_of_ne_sum] at hk; rfl
  have hall : ∀ r : ℕ, (hr : r ≤ m) → h ⟨r, by omega⟩ = false := fun r hr ↦ by
    have := hrec (m - r) (by omega)
    rwa [show (⟨m - (m - r), by omega⟩ : Fin (M + 1)) = ⟨r, by omega⟩ from
      Fin.ext (by simp; omega)] at this
  refine ⟨hall, fun k hk ↦ ?_⟩; have hkz := hnz k
  rw [show k.castSucc = ⟨k.1, by omega⟩ from rfl, hall k.1 (by omega), htop k (by omega),
    show k.succ = ⟨k.1 + 1, by omega⟩ from rfl, hall (k.1 + 1) (by omega)] at hkz
  cases hmd : mid k <;> simp [hmd, vertexWeight_eq_zero_of_ne_sum] at hkz; rfl

private theorem rowTransferOp_weyl_zero {R : Type*} [CommRing R] {M m : ℕ} (hm : m < M)
    (a' b' : Fin M → R) (x₀ : R) (topB mid : ColState M)
    (htop : ∃ k : Fin M, k.1 ≤ m ∧ topB k = true) (hmid : ∀ k : Fin M, k.1 < m → mid k = false) :
    rowTransferOp (fun k ↦ vertexWeight x₀ (-a' ⟨m, hm⟩) (a' k) (b' k))
      true false topB mid = 0 := by
  rw [rowTransferOp_apply]; refine sum_eq_zero fun h _ ↦ by_contra fun hne ↦ ?_
  rcases htop with ⟨k, hkm, htk⟩; have := (weyl_forward_true hm a' b' x₀ topB mid h.1 h.2.1 hmid
    (fun k ↦ forall_ne_zero_of_prod_ne_zero hne k (mem_univ k))).2 k hkm
  rw [htk] at this; exact Bool.noConfusion this

private theorem rowTransferOp_weyl_pair {R : Type*} [CommRing R] {M m : ℕ} (hm : m < M)
    (a' b' : Fin M → R) (x₀ : R) (topR mid : ColState M) :
    let W := fun k ↦ vertexWeight x₀ (-a' ⟨m, hm⟩) (a' k) (b' k)
    let T := {h : Fin (M + 1) → Bool // h ⟨m + 1, by omega⟩ = !(mid ⟨m, hm⟩) ∧
      h (Fin.last M) = false ∧ ∀ r : Fin (M + 1), r.1 ≤ m → h r = false}
    let tail := ∑ h : T,
      ∏ k : Fin M with m < k.1, W k (h.1 k.castSucc) (topR k) (mid k) (h.1 k.succ)
    (rowTransferOp W false false (fun k ↦ if k.1 ≤ m then true else topR k) mid =
      if (∀ k : Fin M, k.1 < m → mid k = true) then
        (∏ k : Fin M with k.1 ≤ m, (1 + b' k * (-a' ⟨m, hm⟩))) * tail else 0) ∧
    ((∀ k : Fin M, k.1 < m → mid k = false) →
      rowTransferOp W true false (fun k ↦ if k.1 ≤ m then false else topR k) mid =
        (∏ k : Fin M with k.1 ≤ m, (x₀ - a' k)) * tail) := by
  intro W T tail; have hsplit : ∀ (f : Fin M → R), (∏ k : Fin M, f k) =
      (∏ k : Fin M with k.1 ≤ m, f k) * (∏ k : Fin M with m < k.1, f k) := fun f ↦ by
    rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]; congr 1; ext k; simp; omega
  have hsucc_of : ∀ (b : Bool) (h : Fin (M + 1) → Bool),
      W ⟨m, hm⟩ (!b) b (mid ⟨m, hm⟩) (h ⟨m + 1, by omega⟩) ≠ 0 →
      h ⟨m + 1, by omega⟩ = !(mid ⟨m, hm⟩) := fun b h hk ↦ by
    cases b <;> cases hmd : mid ⟨m, hm⟩ <;> cases hr : h ⟨m + 1, by omega⟩ <;>
      simp [W, hmd, hr, vertexWeight_eq_zero_of_ne_sum] at hk <;> rfl
  constructor
  · rw [rowTransferOp_apply]
    by_cases hmid : ∀ k : Fin M, k.1 < m → mid k = true
    · rw [ite_eq_left hmid, mul_sum]
      let emb : T → {h : Fin (M + 1) → Bool // h 0 = false ∧ h (Fin.last M) = false} :=
        fun h ↦ ⟨h.1, h.2.2.2 0 (Nat.zero_le _), h.2.2.1⟩
      rw [← sum_subset (subset_univ (univ.image emb)),
        sum_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))]
      · refine sum_congr rfl fun h _ ↦ ?_; rw [hsplit]; congr 1
        · refine prod_congr rfl fun k hk ↦ ?_; have hkm := (mem_filter.mp hk).2
          rw [ite_eq_left hkm, show (emb h).1 k.castSucc = false from h.2.2.2 k.castSucc hkm]
          by_cases hlt : k.1 < m
          · rw [hmid k hlt, show (emb h).1 k.succ = false from h.2.2.2 k.succ (by simp; omega)]
            exact vertexWeight_fttf _ _ _ _
          · obtain rfl : k = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
            rw [show (emb h).1 (⟨m, hm⟩ : Fin M).succ = !(mid ⟨m, hm⟩) from h.2.1]
            cases mid ⟨m, hm⟩ <;> simp [W, vertexWeight_fttf, vertexWeight_ftft]; ring
        · exact prod_congr rfl fun k hk ↦ by
            rw [ite_eq_right (by have := (mem_filter.mp hk).2; omega)]
      · intro h _ hnot; by_contra hne
        have hnz := fun k ↦ forall_ne_zero_of_prod_ne_zero hne k (mem_univ k)
        have hbw := (weyl_backward_false hm a' b' x₀ _ mid h.1 (fun k hk ↦ ite_eq_left hk) hnz).1
        have hsucc : h.1 ⟨m + 1, by omega⟩ = !(mid ⟨m, hm⟩) :=
          hsucc_of true h.1 (by simpa [ite_eq_left le_rfl, hbw m le_rfl] using hnz ⟨m, hm⟩)
        exact hnot (mem_image.mpr ⟨⟨h.1, ⟨hsucc, h.2.2, fun r hr ↦ hbw r.1 hr⟩⟩,
          mem_univ _, Subtype.ext rfl⟩)
    · rw [ite_eq_right hmid]; refine sum_eq_zero fun h _ ↦ by_contra fun hne ↦ ?_
      exact hmid (weyl_backward_false hm a' b' x₀ _ mid h.1 (fun k hk ↦ ite_eq_left hk)
        (fun k ↦ forall_ne_zero_of_prod_ne_zero hne k (mem_univ k))).2
  · intro hmid; rw [rowTransferOp_apply, mul_sum]
    let emb : T → {h : Fin (M + 1) → Bool // h 0 = true ∧ h (Fin.last M) = false} :=
      fun h ↦ ⟨fun r ↦ if r.1 ≤ m then true else h.1 r,
        by simp, by dsimp only; rw [ite_eq_right (by simp; omega)]; exact h.2.2.1⟩
    have hemb_inj : Function.Injective emb := fun h₁ h₂ heq ↦ Subtype.ext (funext fun r ↦ by
      by_cases hr : r.1 ≤ m
      · rw [h₁.2.2.2 r hr, h₂.2.2.2 r hr]
      · simpa [emb, hr] using congrFun (Subtype.mk.inj heq) r)
    rw [← sum_subset (subset_univ (univ.image emb)), sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    · refine sum_congr rfl fun h _ ↦ ?_; rw [hsplit]; congr 1
      · refine prod_congr rfl fun k hk ↦ ?_; have hkm := (mem_filter.mp hk).2
        rw [ite_eq_left hkm, show (emb h).1 k.castSucc = true by simp [emb, hkm]]
        by_cases hlt : k.1 < m
        · rw [hmid k hlt, show (emb h).1 k.succ = true by simp [emb]; omega]
          exact vertexWeight_tfft _ _ _ _
        · obtain rfl : k = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [show (emb h).1 (⟨m, hm⟩ : Fin M).succ = !(mid ⟨m, hm⟩) by
            simp only [emb, Fin.val_succ, show ¬ m + 1 ≤ m by omega, ↓reduceIte]; exact h.2.1]
          cases mid ⟨m, hm⟩ <;> simp [W, vertexWeight_tfft, vertexWeight_tftf, sub_eq_add_neg]
      · exact prod_congr rfl fun k hk ↦ by
          have hgt := (mem_filter.mp hk).2
          rw [ite_eq_right (by omega),
            show (emb h).1 k.castSucc = h.1 k.castSucc by simp [emb]; omega,
            show (emb h).1 k.succ = h.1 k.succ by simp [emb]; omega]
    · intro h _ hnot; by_contra hne
      have hnz := fun k ↦ forall_ne_zero_of_prod_ne_zero hne k (mem_univ k)
      have hfw := (weyl_forward_true hm a' b' x₀ _ mid h.1 h.2.1 hmid hnz).1
      have hsucc : h.1 ⟨m + 1, by omega⟩ = !(mid ⟨m, hm⟩) :=
        hsucc_of false h.1 (by simpa [ite_eq_left le_rfl, hfw m le_rfl] using hnz ⟨m, hm⟩)
      refine hnot (mem_image.mpr ⟨⟨fun r ↦ if r.1 ≤ m then false else h.1 r,
        ⟨by simp [show ¬ m + 1 ≤ m by omega, hsucc],
         by dsimp only; rw [ite_eq_right (by simp; omega)]; exact h.2.2,
         fun r hr ↦ by simp [hr]⟩⟩, mem_univ _, Subtype.ext (funext fun r ↦ ?_)⟩)
      by_cases hr : r.1 ≤ m <;> simp [emb, hr, hfw]

private theorem gridPartitionFn_left_true_eq_zero_of_top_lt {R : Type*} [CommRing R] :
    ∀ {n M : ℕ} (hn : n ≤ M) (a' b' : Fin M → R) (x : Fin n → R) (topB botB : ColState M),
      (∃ k : Fin M, k.1 < n ∧ topB k = true) →
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k))
        (fun _ ↦ true) (fun _ ↦ false) topB botB = 0
  | 0, _, _, _, _, _, _, _, ⟨k, hk, _⟩ => by omega
  | n + 1, M, hn, a', b', x, topB, botB, ⟨k₀, hk₀, htk₀⟩ => by
    rw [gridPartitionFn_cons_row]; refine sum_eq_zero fun mid _ ↦ ?_
    by_cases hmid : ∃ k : Fin M, k.1 < n ∧ mid k = true
    · have ih := gridPartitionFn_left_true_eq_zero_of_top_lt (n := n) (by omega) a' b'
        (fun i ↦ x i.succ) mid botB hmid
      have hW : (fun (i : Fin n) k ↦ vertexWeight (x i.succ)
            (-a' ⟨n + 1 - 1 - i.succ.1, by omega⟩) (a' k) (b' k)) =
          fun (i : Fin n) k ↦ vertexWeight (x i.succ) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k) :=
        by ext i k; congr 3; exact Fin.ext (by simp; omega)
      rw [hW, show ((fun _ : Fin (n + 1) ↦ true) ∘ Fin.succ) = fun _ ↦ true from rfl,
        show ((fun _ : Fin (n + 1) ↦ false) ∘ Fin.succ) = fun _ ↦ false from rfl, ih, mul_zero]
    · push Not at hmid
      have h0 := rowTransferOp_weyl_zero (by omega : n < M) a' b' (x 0) topB mid
        ⟨k₀, by omega, htk₀⟩ (fun k hk ↦ Bool.eq_false_iff.mpr (hmid k hk))
      rw [show (fun k ↦ vertexWeight (x 0) (-a' ⟨n + 1 - 1 - (0 : Fin (n + 1)).1, by omega⟩)
          (a' k) (b' k)) = fun k ↦ vertexWeight (x 0) (-a' ⟨n, by omega⟩) (a' k) (b' k) from rfl,
        h0, zero_mul]

private theorem prod_triangle_succ {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin (n + 1) → Fin (n + 1) → R) :
    (∏ i : Fin (n + 1), ∏ k : Fin (n + 1) with i.1 + k.1 ≤ n, f i k) =
      (∏ k : Fin (n + 1), f 0 k) *
        ∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, f i.succ k.castSucc := by
  rw [Fin.prod_univ_succ]; congr 1
  · exact prod_congr (by ext k; simp; omega) fun _ _ ↦ rfl
  · refine prod_congr rfl fun i _ ↦ ?_
    have hfilt : (univ.filter fun k : Fin (n + 1) ↦ i.succ.1 + k.1 ≤ n) =
        (univ.filter fun k : Fin n ↦ i.1 + k.1 ≤ n - 1).image Fin.castSucc := by
      ext k; exact Fin.lastCases (by simp) (fun r ↦ by simp; omega) k
    rw [hfilt, prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)]

private theorem gridPartitionFn_weyl_bridge {R : Type*} [CommRing R] :
    ∀ {n M : ℕ} (hn : n ≤ M) (a' b' : Fin M → R) (x : Fin n → R) (topR botB : ColState M),
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k))
        (fun _ ↦ false) (fun _ ↦ false) (fun k ↦ if k.1 < n then true else topR k) botB *
          (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (x i - a' ⟨k.1, by omega⟩)) =
      gridPartitionFn
        (fun i k ↦ vertexWeight (x i) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k))
        (fun _ ↦ true) (fun _ ↦ false) (fun k ↦ if k.1 < n then false else topR k) botB *
          (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1,
            (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - 1 - i.1, by omega⟩)))
  | 0, _, _, _, _, _, _, _ => by simp
  | n + 1, M, hn, a', b', x, topR, botB => by
    rw [gridPartitionFn_cons_row, gridPartitionFn_cons_row]
    have hp1 := prod_triangle_succ (fun (i k : Fin (n + 1)) ↦ x i - a' ⟨k.1, by omega⟩)
    have hp2 := prod_triangle_succ (fun (i k : Fin (n + 1)) ↦
      1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - i.1, by omega⟩))
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_zero, Nat.sub_zero] at hp1 hp2 ⊢
    rw [hp1, hp2]
    let eCol : ColState M ≃
        (Fin n → Bool) × {v : ColState M // ∀ k : Fin M, k.1 < n → v k = false} :=
      { toFun := fun u ↦ (fun k ↦ u ⟨k.1, by omega⟩,
          ⟨fun k ↦ if k.1 < n then false else u k, fun k hk ↦ by simp [hk]⟩)
        invFun := fun p k ↦ if h : k.1 < n then p.1 ⟨k.1, h⟩ else p.2.1 k
        left_inv := fun u ↦ funext fun k ↦ by by_cases h : k.1 < n <;> simp [h]
        right_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun k ↦ by simp)
          (Subtype.ext (funext fun k ↦ by by_cases h : k.1 < n <;> simp [h, v.2])) }
    let W0 := fun k ↦ vertexWeight (x 0) (-a' ⟨n, by omega⟩) (a' k) (b' k)
    let Ws := fun (i : Fin n) k ↦
      vertexWeight (x i.succ) (-a' ⟨n - i.succ.1, by omega⟩) (a' k) (b' k)
    have hWs : Ws = fun (i : Fin n) k ↦
        vertexWeight (x i.succ) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k) := by
      unfold Ws; ext i k; congr 3; exact Fin.ext (by simp; omega)
    have htop : ∀ b : Bool, (fun k : Fin M ↦ if k.1 < n + 1 then b else topR k) =
        fun k ↦ if k.1 ≤ n then b else topR k := fun b ↦
      funext fun k ↦ ite_congr (propext Nat.lt_succ_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [htop true, htop false,
      Fintype.sum_equiv eCol _ (fun p ↦ rowTransferOp W0 false false
        (fun k ↦ if k.1 ≤ n then true else topR k) (eCol.symm p) *
        gridPartitionFn Ws (fun _ ↦ false) (fun _ ↦ false) (eCol.symm p) botB)
        (fun _ ↦ by simp [W0, Ws]),
      Fintype.sum_equiv eCol _ (fun p ↦ rowTransferOp W0 true false
        (fun k ↦ if k.1 ≤ n then false else topR k) (eCol.symm p) *
        gridPartitionFn Ws (fun _ ↦ true) (fun _ ↦ false) (eCol.symm p) botB)
        (fun _ ↦ by simp [W0, Ws]), Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [sum_eq_single (fun _ : Fin n ↦ true) (fun u _ hu ↦ sum_eq_zero fun v _ ↦ by
        have hnot : ¬ ∀ k : Fin M, k.1 < n → eCol.symm (u, v) k = true := fun hall ↦
          hu (funext fun k ↦ by simpa [eCol, k.isLt] using hall ⟨k.1, by omega⟩ k.isLt)
        rw [(rowTransferOp_weyl_pair (by omega : n < M) a' b' (x 0) topR (eCol.symm (u, v))).1,
          ite_eq_right hnot, zero_mul]) (by simp),
      sum_eq_single (fun _ : Fin n ↦ false) (fun u _ hu ↦ sum_eq_zero fun v _ ↦ by
        have ⟨k, hk⟩ : ∃ k : Fin n, u k = true := by
          by_contra hall; push Not at hall; exact hu (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
        have h0 := gridPartitionFn_left_true_eq_zero_of_top_lt (n := n) (by omega) a' b'
          (fun i ↦ x i.succ) (eCol.symm (u, v)) botB ⟨⟨k.1, by omega⟩, k.isLt, by simp [eCol, hk]⟩
        rw [hWs, h0, mul_zero]) (by simp)]
    rw [sum_mul, sum_mul]; refine sum_congr rfl fun v _ ↦ ?_
    let uT : ColState M := eCol.symm (fun _ ↦ true, v)
    let uF : ColState M := eCol.symm (fun _ ↦ false, v)
    have hmid : ∀ b : Bool, eCol.symm (fun _ ↦ b, v) = fun k ↦ if k.1 < n then b else v.1 k :=
      fun b ↦ funext fun k ↦ by by_cases h : k.1 < n <;> simp [eCol, h]
    let tail (u : ColState M) :=
      ∑ h : {h : Fin (M + 1) → Bool // h ⟨n + 1, by omega⟩ = !(u ⟨n, by omega⟩) ∧
        h (Fin.last M) = false ∧ ∀ r : Fin (M + 1), r.1 ≤ n → h r = false},
        ∏ k : Fin M with n < k.1, W0 k (h.1 k.castSucc) (topR k) (u k) (h.1 k.succ)
    have hstep1 := (rowTransferOp_weyl_pair (by omega : n < M) a' b' (x 0) topR uT).1
    have hstep2 := (rowTransferOp_weyl_pair (by omega : n < M) a' b' (x 0) topR uF).2
      (fun k hk ↦ by rw [show uF = _ from hmid false]; simp [hk])
    rw [ite_eq_left (fun k hk ↦ by rw [show uT = _ from hmid true]; simp [hk])] at hstep1
    have hmid_eq : ∀ k : Fin M, n ≤ k.1 → uT k = uF k := fun k hk ↦ by
      rw [show uT = _ from hmid true, show uF = _ from hmid false]; simp [show ¬ k.1 < n by omega]
    have htail_eq : tail uT = tail uF := by
      dsimp only [tail]; rw [hmid_eq ⟨n, by omega⟩ le_rfl]
      exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun k hk ↦ by
        rw [hmid_eq k (by have := (mem_filter.mp hk).2; omega)]
    have hprod_le : ∀ (f : Fin M → R),
        (∏ k : Fin M with k.1 ≤ n, f k) = ∏ k : Fin (n + 1), f ⟨k.1, by omega⟩ := fun f ↦ by
      let g : Fin (n + 1) → Fin M := fun k ↦ ⟨k.1, by omega⟩
      have hfilt : (univ.filter fun k : Fin M ↦ k.1 ≤ n) = univ.image g := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff, g]
        exact ⟨fun h ↦ ⟨⟨k.1, by omega⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by omega⟩
      rw [hfilt, prod_image (g := g) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))]
    have hrem := gridPartitionFn_weyl_bridge (n := n) (by omega) a' b' (fun i ↦ x i.succ) v.1 botB
    rw [← hmid true, ← hmid false] at hrem
    have hp_b : (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1,
          (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - i.succ.1, by omega⟩))) =
        ∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1,
          (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - 1 - i.1, by omega⟩)) :=
      prod_congr rfl fun i _ ↦ prod_congr rfl fun k _ ↦ by
        rw [show (⟨n - i.succ.1, by omega⟩ : Fin M) = ⟨n - 1 - i.1, by omega⟩ from
          Fin.ext (by simp; omega)]
    change rowTransferOp W0 false false _ uT * _ * _ = rowTransferOp W0 true false _ uF * _ * _
    rw [hstep1, hstep2]; dsimp only [tail] at htail_eq
    rw [htail_eq, hprod_le, hprod_le, hWs, hp_b]
    linear_combination
      (∏ k : Fin (n + 1), (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n, by omega⟩))) *
      (∏ k : Fin (n + 1), (x 0 - a' ⟨k.1, by omega⟩)) * tail uF * hrem

private theorem prod_triangle_eq_mul_lt {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, f i (rhoAnti n k)) =
      (∏ i : Fin n, f i i) * (∏ i : Fin n, ∏ j : Fin n with i < j, f i j) := by
  rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
  let e : Fin n ≃ Fin n := ⟨rhoAnti n, rhoAnti n, rhoAnti_rhoAnti n, rhoAnti_rhoAnti n⟩
  have hfilt : (univ.filter fun k : Fin n ↦ i.1 + k.1 ≤ n - 1) =
      (univ.filter fun j : Fin n ↦ i ≤ j).map e.toEmbedding := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply, e,
      Equiv.coe_fn_mk]
    exact ⟨fun hk ↦ ⟨rhoAnti n k, by rw [Fin.le_def, coe_rhoAnti]; omega, rhoAnti_rhoAnti n k⟩,
      fun ⟨j, hj, h⟩ ↦ by subst h; rw [coe_rhoAnti]; have := Fin.le_def.mp hj; omega⟩
  rw [hfilt, prod_map]; simp only [Equiv.toEmbedding_apply, e, Equiv.coe_fn_mk, rhoAnti_rhoAnti]
  rw [show (univ.filter fun j : Fin n ↦ i ≤ j) = insert i (univ.filter fun j : Fin n ↦ i < j) by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact le_iff_eq_or_lt.trans (by tauto), prod_insert (by simp)]

private theorem gridPartitionFn_weyl_det_poly {R : Type*} [CommRing R] {n M : ℕ} (hn : n ≤ M)
    (a' b' : Fin M → R) (x : Fin n → R) {α : Fin n → Fin M} (hα : StrictAnti α) :
    gridPartitionFn
      (fun i k ↦ vertexWeight (x i) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k))
      (fun _ ↦ false) (fun _ ↦ false) (fun k ↦ decide (k.1 < n)) (botStateOfCols α) *
        (∏ i : Fin n, ∏ j : Fin n with i < j, (x i - x j)) =
      (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1,
        (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - 1 - i.1, by omega⟩))) *
        (Matrix.of fun i j : Fin n ↦ (∏ k : Fin M with k < α j, (x i - a' k)) *
          (∏ k : Fin M with α j < k, (1 - b' k * x i))).det := by
  let uA (k : Fin M) : MvPolynomial ((Fin 2 × Fin M) ⊕ Fin n) ℤ := MvPolynomial.X (Sum.inl (0, k))
  let uB (k : Fin M) : MvPolynomial ((Fin 2 × Fin M) ⊕ Fin n) ℤ := MvPolynomial.X (Sum.inl (1, k))
  let uX (i : Fin n) : MvPolynomial ((Fin 2 × Fin M) ⊕ Fin n) ℤ := MvPolynomial.X (Sum.inr i)
  let uY (i : Fin n) := -uA ⟨n - 1 - i.1, by omega⟩
  have hbr := gridPartitionFn_weyl_bridge hn uA uB uX (fun _ ↦ false) (botStateOfCols α)
  rw [show (fun k : Fin M ↦ if k.1 < n then true else false) = fun k ↦ decide (k.1 < n) from
      funext fun k ↦ by by_cases h : k.1 < n <;> simp [h],
    show (fun k : Fin M ↦ if k.1 < n then false else false) = fun _ ↦ false from
      funext fun _ ↦ by simp] at hbr
  have ht2 := type2PartitionFn_det_poly uA uB uX uY hα; rw [type2PartitionFn_def] at ht2
  have htri : (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (uX i - uA ⟨k.1, by omega⟩)) =
      (∏ i : Fin n, (uX i + uY i)) * (∏ i : Fin n, ∏ j : Fin n with i < j, (uX i + uY j)) := by
    rw [← prod_triangle_eq_mul_lt (fun i j ↦ uX i + uY j)]
    exact prod_congr rfl fun i _ ↦ prod_congr rfl fun k _ ↦ by
      simp only [uY, ← sub_eq_add_neg]; congr 2; exact Fin.ext (by simp [coe_rhoAnti]; omega)
  have hne : (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (uX i - uA ⟨k.1, by omega⟩)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun k _ h0 ↦ by
      have := congrArg (MvPolynomial.eval fun | Sum.inl _ => (0 : ℤ) | Sum.inr _ => (1 : ℤ)) h0
      simp [uX, uA] at this
  have hpoly : gridPartitionFn (fun i k ↦ vertexWeight (uX i) (uY i) (uA k) (uB k))
        (fun _ ↦ false) (fun _ ↦ false) (fun k ↦ decide (k.1 < n)) (botStateOfCols α) *
      (∏ i : Fin n, ∏ j : Fin n with i < j, (uX i - uX j)) =
      (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (1 + uB ⟨k.1, by omega⟩ * uY i)) *
      (Matrix.of fun i j : Fin n ↦ (∏ k : Fin M with k < α j, (uX i - uA k)) *
        (∏ k : Fin M with α j < k, (1 - uB k * uX i))).det :=
    mul_right_cancel₀ hne (by
      linear_combination (∏ i : Fin n, ∏ j : Fin n with i < j, (uX i - uX j)) * hbr +
        (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (1 + uB ⟨k.1, by omega⟩ * uY i)) * ht2 -
        (∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1, (1 + uB ⟨k.1, by omega⟩ * uY i)) *
        (Matrix.of fun i j : Fin n ↦ (∏ k : Fin M with k < α j, (uX i - uA k)) *
          (∏ k : Fin M with α j < k, (1 - uB k * uX i))).det * htri)
  let φ : MvPolynomial ((Fin 2 × Fin M) ⊕ Fin n) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun
      | Sum.inl (0, k) => a' k | Sum.inl (1, k) => b' k | Sum.inr i => x i
  have hφ := congrArg φ hpoly
  simp only [map_mul, map_gridPartitionFn_vw, RingHom.map_det, map_prod, map_sub, map_add,
    map_neg, map_one, φ, uA, uB, uX, uY, MvPolynomial.eval₂Hom_X'] at hφ
  convert hφ using 3; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_prod,
    map_sub, map_one, MvPolynomial.eval₂Hom_X']

private theorem range_eq_image_filter_fin {M m : ℕ} (hm : m ≤ M) :
    range m = (univ.filter fun k : Fin M ↦ k.1 < m).image Fin.val := by
  ext r; simp only [mem_range, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun hr ↦ ⟨⟨r, by omega⟩, hr, rfl⟩, fun ⟨k, hk, hkr⟩ ↦ by omega⟩

private theorem prod_dualShiftedPowNat_dualSeq_ne_zero (b : ℤ → K) {n : ℕ} (y : Fin n → K)
    (hy : ∀ (i : Fin n) (k : ℕ), 1 + b (-(k : ℤ)) * y i ≠ 0) :
    (∏ i : Fin n, dualShiftedPowNat (y i) (dualSeq b) n) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [dualShiftedPowNat_def]; refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [show 1 - dualSeq b ((k : ℤ) + 1) * y i = 1 + b (-(k : ℤ)) * y i by
      simp only [dualSeq_apply]; ring_nf]; exact hy i k

/-- **Theorem (Weyl determinant formula)** (Section 5.2, lines 1832–1844):
for any partition $\lambda$ with $\ell(\lambda) \le n$ and $y_i = a'_i = -a_{-i+1}$,
$$s_{\lambda; a, b}(x / a') =
  \frac{A_{\lambda + \rho_n; \tau^{-n} a, \tau^{-n} b}(x_1, \dots, x_n)}
       {A_{\rho_n; \tau^{-n} a, \tau^{-n} b}(x_1, \dots, x_n)}.$$ -/
theorem weyl_det_formula (a b : ℤ → K) {n : ℕ} (x : Fin n → K) (lam : YoungDiagram)
    (hlen : lam.colLen 0 ≤ n) (hab : ∀ (i : Fin n) (k : ℕ), 1 - a (-(i : ℤ)) * b (-(k : ℤ)) ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) (hxx : ∀ i j : Fin n, i < j → x i ≠ x j) :
    ffSchur a b x (fun i ↦ dualSeq a ((i : ℤ) + 1)) ⊥ lam =
      altDet (shiftSeq (-(n : ℤ)) a) (shiftSeq (-(n : ℤ)) b)
          (fun j ↦ lam.rowLen j.1 + (n - 1 - j.1)) x /
        altDet (shiftSeq (-(n : ℤ)) a) (shiftSeq (-(n : ℤ)) b)
          (fun j ↦ n - 1 - j.1) x := by
  let y : Fin n → K := fun i ↦ dualSeq a ((i : ℤ) + 1)
  have hy_ne : ∀ (i : Fin n) (k : ℕ), 1 + b (-(k : ℤ)) * y i ≠ 0 := fun i k ↦ by
    rw [show 1 + b (-(k : ℤ)) * y i = 1 - a (-(i : ℤ)) * b (-(k : ℤ)) by
      simp only [y, dualSeq_apply]; ring_nf]; exact hab i k
  set M := lam.rowLen 0; let a' := windowSeq n M a; let b' := windowSeq n M b
  rw [ffSchur_eq_finNormGrid_tight a b x y (N := n) (M := M) (by simp [hlen]) (by simp [M])
      (fun i k _ ↦ hy_ne i k) (fun i k _ ↦ hx i ((k : ℤ) + 1)), finNormGridA_def]
  let α : Fin n → Fin (n + M) := fun j ↦
    ⟨lam.rowLen j.1 + (n - 1 - j.1), by have := lam.rowLen_anti 0 j.1 (Nat.zero_le _); omega⟩
  have hα : StrictAnti α := fun i j hij ↦ Fin.mk_lt_mk.mpr (by
    have := Fin.lt_def.mp hij; have := lam.rowLen_anti i.1 j.1 (by omega); omega)
  have htop : windowState n M 0 ⊥ = fun k ↦ decide (k.1 < n) := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, decide_eq_true_eq, alphaSet_bot]
    simp only [Set.mem_ofPred_eq]; omega
  have hbot : windowState n M 0 lam = botStateOfCols α := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, mem_alphaSet_iff, botStateOfCols_apply,
      decide_eq_true_eq, Set.mem_range]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hjk⟩ ↦ ⟨j.1, by subst hjk; dsimp [α]; omega⟩⟩
    by_cases hjn : j < n
    · exact ⟨⟨j, hjn⟩, Fin.ext (by dsimp [α]; omega)⟩
    · have hnot : (j, 0) ∉ lam := by rw [mem_iff_lt_colLen]; omega
      rw [mem_iff_lt_rowLen] at hnot; omega
  have hy_eq : ∀ i : Fin n, y i = -a' ⟨n - 1 - i.1, by omega⟩ := fun i ↦ by
    simp only [y, dualSeq_apply, a', windowSeq_apply]; congr 2; omega
  have hpoly := gridPartitionFn_weyl_det_poly (by omega : n ≤ n + M) a' b' x hα
  rw [htop, hbot]; simp_rw [hy_eq]
  let P_x : K := ∏ i : Fin n, ∏ j : Fin n with i < j, (x i - x j)
  let P_ab : K := ∏ i : Fin n, ∏ j : Fin n with i < j,
    (1 - shiftSeq (-(n : ℤ)) a ((i : ℤ) + 1) * shiftSeq (-(n : ℤ)) b ((j : ℤ) + 1))
  let D_bL : K := ∏ i : Fin n, ∏ k : Fin n, (1 - shiftSeq (-(n : ℤ)) b ((k : ℤ) + 1) * x i)
  let D_bR : K := ∏ i : Fin n, dualShiftedPowNat (x i) b M
  let D_y_ge : K := ∏ i : Fin n, ∏ k : Fin n with i.1 + k.1 ≤ n - 1,
    (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - 1 - i.1, by omega⟩))
  let D_y_lt : K := ∏ i : Fin n, ∏ k : Fin n with n - 1 < i.1 + k.1,
    (1 + b' ⟨k.1, by omega⟩ * (-a' ⟨n - 1 - i.1, by omega⟩))
  let eR : Fin n ≃ Fin n := ⟨rhoAnti n, rhoAnti n, rhoAnti_rhoAnti n, rhoAnti_rhoAnti n⟩
  have hDy_split : (∏ i : Fin n, dualShiftedPowNat (-a' ⟨n - 1 - i.1, by omega⟩) (dualSeq b) n) =
      D_y_ge * D_y_lt := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
    rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega),
      show (univ.filter fun k : Fin n ↦ i.1 + k.1 ≤ n - 1) ∪
          (univ.filter fun k : Fin n ↦ n - 1 < i.1 + k.1) = univ by ext k; simp; omega,
      dualShiftedPowNat_def, ← Fin.prod_univ_eq_prod_range]
    exact Fintype.prod_equiv eR _ _ fun k ↦ by
      simp only [eR, Equiv.coe_fn_mk, dualSeq_apply, b', windowSeq_apply, coe_rhoAnti]
      rw [show -((k.1 : ℤ) + 1) + 1 = -(k.1 : ℤ) by ring,
        show ((n - 1 - k.1 : ℕ) : ℤ) - (n : ℤ) + 1 = -(k.1 : ℤ) by omega]; ring
  have hDylt_eq : D_y_lt = P_ab :=
    Fintype.prod_equiv eR _ _ fun i ↦ prod_congr (by
      ext k; simp only [mem_filter, mem_univ, true_and, eR, Equiv.coe_fn_mk, Fin.lt_def,
        coe_rhoAnti]; omega) fun k _ ↦ by
      simp only [eR, Equiv.coe_fn_mk, shiftSeq_apply, a', b', windowSeq_apply, coe_rhoAnti]
      rw [show ((n - 1 - i.1 : ℕ) : ℤ) + 1 + -(n : ℤ) = ((n - 1 - i.1 : ℕ) : ℤ) - (n : ℤ) + 1
        by ring, show (k.1 : ℤ) + 1 + -(n : ℤ) = (k.1 : ℤ) - (n : ℤ) + 1 by ring]; ring
  have hdet_num : (D_bL * D_bR) * altDet (shiftSeq (-(n : ℤ)) a) (shiftSeq (-(n : ℤ)) b)
        (fun j ↦ lam.rowLen j.1 + (n - 1 - j.1)) x =
      (Matrix.of fun i j : Fin n ↦ (∏ k : Fin (n + M) with k < α j, (x i - a' k)) *
        (∏ k : Fin (n + M) with α j < k, (1 - b' k * x i))).det := by
    have hDtot : D_bL * D_bR = ∏ i : Fin n, ∏ k : Fin (n + M), (1 - b' k * x i) := by
      rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
      rw [Fin.prod_univ_add, dualShiftedPowNat_def, ← Fin.prod_univ_eq_prod_range]; congr 1
      · exact prod_congr rfl fun k _ ↦ by
          simp only [shiftSeq_apply, b', windowSeq_apply, Fin.val_castAdd]; congr 3; ring
      · exact prod_congr rfl fun k _ ↦ by
          simp only [b', windowSeq_apply, Fin.val_natAdd, Nat.cast_add]; congr 3; ring
    rw [hDtot, altDet_def, ← Matrix.det_mul_column]; congr 1; ext i j
    simp only [Matrix.of_apply, doubleShiftedPow_def, shiftedPow_ofNat, dualShiftedPow_ofNat,
      div_div]
    have hsplit : (∏ k : Fin (n + M), (1 - b' k * x i)) =
        (∏ k : Fin (n + M) with k ≤ α j, (1 - b' k * x i)) *
          (∏ k : Fin (n + M) with α j < k, (1 - b' k * x i)) := by
      rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2)]
      congr 1; ext k; simp [le_or_gt]
    have hle_eq : dualShiftedPowNat (x i) (shiftSeq (-(n : ℤ)) b) ((α j).1 + 1) =
        ∏ k : Fin (n + M) with k ≤ α j, (1 - b' k * x i) := by
      rw [dualShiftedPowNat_def, range_eq_image_filter_fin (by omega : (α j).1 + 1 ≤ n + M),
        prod_image (fun _ _ _ _ h ↦ Fin.ext h)]
      exact prod_congr (by ext k; simp only [mem_filter, mem_univ, true_and, Fin.le_def,
          Nat.lt_succ_iff]) fun k _ ↦ by
        simp only [shiftSeq_apply, b', windowSeq_apply]; congr 3; ring
    have hlt_eq : shiftedPowNat (x i) (shiftSeq (-(n : ℤ)) a) (α j).1 =
        ∏ k : Fin (n + M) with k < α j, (x i - a' k) := by
      rw [shiftedPowNat_def, range_eq_image_filter_fin (by omega : (α j).1 ≤ n + M),
        prod_image (fun _ _ _ _ h ↦ Fin.ext h)]
      exact prod_congr (by ext k; simp only [mem_filter, mem_univ, true_and, Fin.lt_def])
        fun k _ ↦ by simp only [shiftSeq_apply, a', windowSeq_apply]; congr 2; ring
    have hden_ne : (∏ k : Fin (n + M) with k ≤ α j, (1 - b' k * x i)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun k _ ↦ by rw [show b' k = _ from windowSeq_apply ..]; exact hx i _
    rw [show dualShiftedPowNat (x i) (shiftSeq (-(n : ℤ)) b) (lam.rowLen j.1 + (n - 1 - j.1)) *
          (1 - shiftSeq (-(n : ℤ)) b (((lam.rowLen j.1 + (n - 1 - j.1) : ℕ) : ℤ) + 1) * x i) =
          dualShiftedPowNat (x i) (shiftSeq (-(n : ℤ)) b) ((α j).1 + 1) from
        (dualShiftedPowNat_succ _ _ _).symm,
      hle_eq, show shiftedPowNat (x i) (shiftSeq (-(n : ℤ)) a) (lam.rowLen j.1 + (n - 1 - j.1)) =
        shiftedPowNat (x i) (shiftSeq (-(n : ℤ)) a) (α j).1 from rfl, hlt_eq, hsplit,
      mul_comm (_ * _), ← mul_assoc, div_mul_cancel₀ _ hden_ne]
  have hrho : altDet (shiftSeq (-(n : ℤ)) a) (shiftSeq (-(n : ℤ)) b) (fun j ↦ n - 1 - j.1) x =
      (P_ab * P_x) / D_bL := by
    rw [altDet_rho _ _ x (fun i k ↦ by rw [shiftSeq_apply]; exact hx i _)]
    congr 1; simp only [P_ab, P_x, ← prod_mul_distrib]
  have hPx_ne : P_x ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦
    prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hxx i j (mem_filter.mp hj).2)
  have hDbL_ne : D_bL ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦
    prod_ne_zero_iff.mpr fun k _ ↦ by rw [shiftSeq_apply]; exact hx i _
  have hDbR_ne : D_bR ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [dualShiftedPowNat_def]; exact prod_ne_zero_iff.mpr fun k _ ↦ hx i _
  have hDy_ne : D_y_ge * P_ab ≠ 0 := by
    rw [← hDylt_eq, ← hDy_split]; simp_rw [← hy_eq]
    exact prod_dualShiftedPowNat_dualSeq_ne_zero b y hy_ne
  rw [prod_mul_distrib, hDy_split, hDylt_eq, hrho, div_eq_div_iff (mul_ne_zero hDy_ne hDbR_ne)
    (div_ne_zero (mul_ne_zero (right_ne_zero_of_mul hDy_ne) hPx_ne) hDbL_ne)]
  apply mul_right_cancel₀ hDbL_ne
  linear_combination P_ab * hpoly + D_y_ge * P_ab * hdet_num.symm +
    (gridPartitionFn (fun i k ↦ vertexWeight (x i) (-a' ⟨n - 1 - i.1, by omega⟩) (a' k) (b' k))
      (fun _ ↦ false) (fun _ ↦ false) (fun k ↦ decide (k.1 < n)) (botStateOfCols α)) *
      div_mul_cancel₀ (P_ab * P_x) hDbL_ne

/-! ### 5. Section 5.2: Box Specialization Formula (Proposition L1871) -/

/-- **Proposition (Box formula, unnormalized)** (Section 5.2, lines 1871–1879):
exact evaluation of $s_{[n^n]; a, b}(x/y)$ via the two-sided $n \times 2n$ box partition function
`boxValue_partitionFn` (making explicit the grid denominator omitted in line 1874). -/
theorem ffSchur_boxDiagram (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hy : ∀ (i : Fin n) (k : ℕ), 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (k : ℕ), 1 - b ((k : ℤ) + 1) * x i ≠ 0) :
    ffSchur a b x y ⊥ (boxDiagram n n) =
      ((∏ i : Fin n, ∏ j : Fin n, (x i + y j)) *
        (∏ i : Fin n, (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((i : ℤ) + 1))) *
        ∏ i : Fin n, ∏ j : Fin n with i < j,
          ((1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) *
            (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((j : ℤ) + 1)))) /
        (∏ i : Fin n, (dualShiftedPowNat (y i) (dualSeq b) n * dualShiftedPowNat (x i) b n)) := by
  have hcol : (boxDiagram n n).colLen 0 ≤ n := by rw [colLen_boxDiagram]; split_ifs <;> omega
  have hrow : (boxDiagram n n).rowLen 0 ≤ n := by rw [rowLen_boxDiagram]; split_ifs <;> omega
  rw [ffSchur_eq_finNormGrid_tight a b x y (N := n) (M := n) (by simp [hcol]) (by simp [hrow])
      (fun i k _ ↦ hy i k) (fun i k _ ↦ hx i k),
    finNormGridA_def, ← boxValue_partitionFn a b x y, bereleRegevPartitionFn_def]; congr 1
  have hseq : ∀ c : ℤ → K, windowSeq n n c = Fin.append (fun k : Fin n ↦ c ((k : ℤ) - n + 1))
      (fun k : Fin n ↦ c ((k : ℤ) + 1)) := fun c ↦ funext fun k ↦
    Fin.addCases (m := n) (n := n) (fun r ↦ by simp [windowSeq_apply])
      (fun r ↦ by simp only [windowSeq_apply, Fin.append_right, Fin.val_natAdd, Nat.cast_add]
                  congr 1; ring) k
  have htop : windowState n n 0 ⊥ = Fin.append (botStateOfCols (rhoAnti n)) (fun _ ↦ false) :=
    funext fun k ↦ by
      rw [Bool.eq_iff_iff, windowState_eq_true_iff]
      refine Fin.addCases (m := n) (n := n) (fun r ↦ ?_) (fun r ↦ ?_) k
      · simp only [Fin.append_left, Fin.val_castAdd, botStateOfCols_apply, decide_eq_true_eq]
        exact ⟨fun _ ↦ ⟨rhoAnti n r, rhoAnti_rhoAnti n r⟩, fun _ ↦ mem_alphaSet_of_le (by simp)⟩
      · simp only [Fin.append_right, Bool.false_eq_true, iff_false, Fin.val_natAdd]
        exact notMem_alphaSet_of_gt (by simp)
  have hbot : windowState n n 0 (boxDiagram n n) =
      Fin.append (fun _ ↦ false) (botStateOfCols (rhoAnti n)) := funext fun k ↦ by
    rw [Bool.eq_iff_iff, windowState_eq_true_iff, mem_alphaSet_iff]
    refine Fin.addCases (m := n) (n := n) (fun r ↦ ?_) (fun r ↦ ?_) k
    · simp only [Fin.append_left, Bool.false_eq_true, iff_false, Fin.val_castAdd]
      rintro ⟨j, hj⟩; rw [rowLen_boxDiagram] at hj; split_ifs at hj <;> omega
    · simp only [Fin.append_right, Fin.val_natAdd, botStateOfCols_apply, decide_eq_true_eq]
      exact ⟨fun _ ↦ ⟨rhoAnti n r, rhoAnti_rhoAnti n r⟩, fun _ ↦ ⟨n - 1 - r.1, by
        rw [rowLen_boxDiagram, ite_eq_left (by omega)]; omega⟩⟩
  rw [hseq a, hseq b, htop, hbot]

/-- **Proposition (Box formula, normalized)** (Section 5.2, lines 1871–1879):
for the $n$-row LGV normalization $\widetilde{s}^{(n)}_{[n^n]; a, b}(x/y)$, the $y$-dependent
denominator factors cancel completely, leaving the $x$-only denominator
$\prod_{i=1}^n \prod_{j=0}^{n-1} (1 - b_{-j} x_i)(1 - b_{j+1} x_i)$. -/
theorem normFFSchur_boxDiagram (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hy : ∀ (i : Fin n) (k : ℕ), 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ (i : Fin n) (q : ℤ), 1 - b q * x i ≠ 0) :
    normFFSchur a b x y n ⊥ (boxDiagram n n) =
      ((∏ i : Fin n, ∏ j : Fin n, (x i + y j)) *
        (∏ i : Fin n, (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((i : ℤ) + 1))) *
        ∏ i : Fin n, ∏ j : Fin n with i < j,
          ((1 - a ((i : ℤ) + 1) * b ((j : ℤ) + 1)) *
            (1 - dualSeq a ((i : ℤ) + 1) * dualSeq b ((j : ℤ) + 1)))) /
        (∏ i : Fin n, ((∏ j : Fin n, (1 - b (-(j : ℤ)) * x i)) *
          dualShiftedPowNat (x i) b n)) := by
  rw [normFFSchur_def, normFactor_eq_double_prod,
    ffSchur_boxDiagram a b x y hy (fun i k ↦ hx i ((k : ℤ) + 1))]
  have hnorm : (∏ i : Fin n, ∏ j : Fin n, (1 + b (-(j : ℤ)) * y i) / (1 - b (-(j : ℤ)) * x i)) =
      (∏ i : Fin n, dualShiftedPowNat (y i) (dualSeq b) n) /
        (∏ i : Fin n, ∏ j : Fin n, (1 - b (-(j : ℤ)) * x i)) := by
    simp_rw [prod_div_distrib]; congr 1; refine prod_congr rfl fun i _ ↦ ?_
    rw [dualShiftedPowNat_def, ← Fin.prod_univ_eq_prod_range]
    exact prod_congr rfl fun j _ ↦ by simp only [dualSeq_apply]; ring_nf
  have hDy_ne := prod_dualShiftedPowNat_dualSeq_ne_zero b y hy
  rw [hnorm, prod_mul_distrib, prod_mul_distrib, div_mul_div_comm,
    mul_left_comm (∏ i : Fin n, ∏ j : Fin n, (1 - b (-(j : ℤ)) * x i)),
    mul_div_mul_left _ _ hDy_ne]

end Papers.arxiv_2301_12110
