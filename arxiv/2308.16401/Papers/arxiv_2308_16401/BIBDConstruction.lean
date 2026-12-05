module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoko Chisaki, Ryoh Fuji-Hara, Nobuko
   Miyamoto, "Optimality and Constructions of Spanning Bipartite Block Designs",
   arXiv:2308.16401 (v1), https://arxiv.org/abs/2308.16401v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.IndexedDesign
public import Papers.arxiv_2308_16401.AOptimality
public import Papers.arxiv_2308_16401.Constructions

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Regular and Semi-Regular Spanning Bipartite Block Designs from BIBDs

This module formalizes under standard Lean axioms the balanced incomplete block design (BIBD)
parameter theory, Fisher's inequality, the construction of semi-regular and regular A-optimal
spanning bipartite block designs from BIBDs and ordered designs, prime-power existence corollaries,
and concrete finite-geometry and Paley quadratic-residue families from `arXiv:2308.16401v1`
(`SBBD.tex`).

## Main declarations

- **Balanced incomplete block designs, replication number, and Fisher's inequality**:
  `Papers.arxiv_2308_16401.IsIncompleteBIBD`,
  `Papers.arxiv_2308_16401.IsSymmetricIncompleteBIBD`,
  `Papers.arxiv_2308_16401.bibdReplication`,
  `Papers.arxiv_2308_16401.IsIncompleteBIBD.points_mul_replication_eq`,
  `Papers.arxiv_2308_16401.IsIncompleteBIBD.replication_eq_mul_card_blocks_div`,
  `Papers.arxiv_2308_16401.IsIncompleteBIBD.isRLambdaDesign`,
  `Papers.arxiv_2308_16401.IsIncompleteBIBD.le_card_blocks`,
  `Papers.arxiv_2308_16401.IsSymmetricIncompleteBIBD.bibdReplication_eq`.
- **Semi-regular and regular SBBD construction and A-optimality**:
  `Papers.arxiv_2308_16401.isSemiRegularBipartite_constructedBlocks_of_bibd`,
  `Papers.arxiv_2308_16401.isRegularBipartite_constructedBlocks_of_symmetricBIBD`,
  `Papers.arxiv_2308_16401.sbbdAlpha_constructedParams_bibd`,
  `Papers.arxiv_2308_16401.sbbdAlpha_constructedParams_bibd_pos`,
  `Papers.arxiv_2308_16401.isSemiRegularSBBD_constructedBlocks_of_bibd`,
  `Papers.arxiv_2308_16401.exists_semiRegularSBBD_of_bibd_and_orderedDesign`,
  `Papers.arxiv_2308_16401.exists_regularSBBD_of_symmetricBIBD_and_orderedDesign`.
- **Unscaled block-count obstruction and Fano counterexample**:
  `Papers.arxiv_2308_16401.not_exists_semiRegularSBBD_unscaled_of_two_le_eta`,
  `Papers.arxiv_2308_16401.fanoBlocks`,
  `Papers.arxiv_2308_16401.isSymmetricIncompleteBIBD_fanoBlocks`,
  `Papers.arxiv_2308_16401.not_isSBBDStarWithParams_fano_unscaled`,
  `Papers.arxiv_2308_16401.fano_unscaled_sbbd_counterexample`.
- **Prime-power BIBD corollaries and finite-geometry / Paley constructions**:
  `Papers.arxiv_2308_16401.exists_semiRegularSBBD_of_bibd_isPrimePow`,
  `Papers.arxiv_2308_16401.exists_regularSBBD_of_symmetricBIBD_isPrimePow`,
  `Papers.arxiv_2308_16401.exists_fano_regular_aOptimal_sbbd`,
  `Papers.arxiv_2308_16401.exists_paley_symmetricIncompleteBIBD`,
  `Papers.arxiv_2308_16401.exists_paley_regular_aOptimal_sbbd`,
  `Papers.arxiv_2308_16401.exists_sevenFoldFano_semiRegular_aOptimal_sbbd`.

## Source correspondence

Corresponds to `arXiv:2308.16401v1` (`SBBD.tex`):
- Section 4.1 (lines 584--598): $(v, k, \lambda)$-BIBD parameter conventions.
- Section 4.2 (lines 848--921): Theorem 4.10 (lines 852--855, semi-regular SBBD construction from a
  $(v, k, \lambda)$-BIBD with $b$ blocks and $\mathrm{OD}_\eta(b, b)$), symmetric BIBD definition
  ($b = v$), Corollary 4.11 (lines 868--871, prime-power $b$ semi-regular and symmetric regular
  SBBDs), and Table 1 (, prime-power-block BIBD parameters including
  $\mathrm{PG}(2, 2)$, Paley quadratic-residue designs, and the non-symmetric $(7, 49, 21, 3, 7)$
  design).

## Formalization Notes

In `arXiv:2308.16401v1` (`SBBD.tex`, Section 4.2, lines 852--855), the statement of Theorem 4.10
writes the block count as $b^2 - b$ in $\mathrm{SBBD}(b, v, b^2 - b \,;\, \Lambda)$ while defining
$\Lambda = (\eta r(b - 1), \eta \lambda(b - 1), \eta r(r - 1), \eta(r^2 - \lambda))$ from an ordered
design $\mathrm{OD}_\eta(b, b)$ of row count $\eta(b^2 - b)$. When $\eta = 1$ (as in Corollary
4.11), $\eta(b^2 - b) = b^2 - b$; for $\eta \ge 2$, the constructed design has $N = \eta(b^2 - b)$
blocks (`isSemiRegularSBBD_constructedBlocks_of_bibd` and
`exists_semiRegularSBBD_of_bibd_and_orderedDesign`). Moreover,
`not_exists_semiRegularSBBD_unscaled_of_two_le_eta` proves by edge double-counting that no
$(k, r)$-semi-regular SBBD with unscaled block count $b^2 - b$ and parameters $\Lambda$ can exist
for any incomplete BIBD when $\eta \ge 2$, and `fano_unscaled_sbbd_counterexample` shows on the
Fano plane $\mathrm{PG}(2, 2)$ at $\eta = 3$ ($N = 42$, $\mu = 54$) that no $\mathrm{SBBD}^*$ with
those parameters exists at all.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2308_16401

/-! ### 1. Balanced Incomplete Block Designs, Replication Number, and Fisher's Inequality -/

section IncompleteBIBD

/-- An indexed block family `blocks : B → Finset V` on finite types `V` and `B` is a *balanced
incomplete block design* with parameters `(v, k, lam)` if it is an indexed `(v, k, lam)`-BIBD on
`2 ≤ v` points with incomplete block size `k < v`. -/
def IsIncompleteBIBD {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Finset V) (v k lam : ℕ) : Prop :=
  BlockIncidence.IsBIBD blocks v k lam ∧ 2 ≤ v ∧ k < v

theorem isIncompleteBIBD_def {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Finset V) (v k lam : ℕ) :
    IsIncompleteBIBD blocks v k lam =
      (BlockIncidence.IsBIBD blocks v k lam ∧ 2 ≤ v ∧ k < v) := rfl

@[simp, grind =] theorem isIncompleteBIBD_iff {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} :
    IsIncompleteBIBD blocks v k lam ↔
      BlockIncidence.IsBIBD blocks v k lam ∧ 2 ≤ v ∧ k < v := Iff.rfl

/-- Bridge between `IsIncompleteBIBD` on the subtype indexing of `S : Finset (Finset V)` and
`Finset.IsBIBD S v k lam`. -/
theorem isIncompleteBIBD_finset_iff {V : Type*} [Fintype V]
    {S : Finset (Finset V)} {v k lam : ℕ} :
    IsIncompleteBIBD (fun b : S ↦ b.1) v k lam ↔
      S.IsBIBD v k lam ∧ 2 ≤ v ∧ k < v := by
  rw [isIncompleteBIBD_iff, Finset.isBIBD_iff_blockIncidence]

/-- Every `IsIncompleteBIBD` is an indexed `BlockIncidence.IsBIBD`. -/
theorem IsIncompleteBIBD.isBIBD {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    BlockIncidence.IsBIBD blocks v k lam := h.1

/-- An incomplete BIBD has at least two points (`2 ≤ v`). -/
theorem IsIncompleteBIBD.two_le_v {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    2 ≤ v := h.2.1

/-- Every block in an incomplete BIBD is strictly smaller than the point set (`k < v`). -/
theorem IsIncompleteBIBD.lt_v {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    k < v := h.2.2

/-- Point count of an incomplete `(v, k, lam)`-BIBD equals `v`. -/
theorem IsIncompleteBIBD.card_points {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    Fintype.card V = v := h.isBIBD.card_points

/-- Pairwise index `lam` of an incomplete `(v, k, lam)`-BIBD is strictly positive. -/
theorem IsIncompleteBIBD.lam_pos {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    0 < lam := h.isBIBD.pos

/-- Every block `blocks i` of an incomplete `(v, k, lam)`-BIBD has cardinality `k`. -/
theorem IsIncompleteBIBD.card_block {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) (i : B) :
    (blocks i).card = k := h.isBIBD.card_blocks i

/-- Every incomplete `(v, k, lam)`-BIBD has block size `2 ≤ k`. -/
theorem IsIncompleteBIBD.two_le_k {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    2 ≤ k :=
  (((BlockIncidence.isBIBD_def blocks v k lam).mp h.isBIBD).le_of_isTDesign h.two_le_v).1

/-- Invariance of `IsIncompleteBIBD` under incidence isomorphisms `BlockIncidence.Iso`. -/
theorem isIncompleteBIBD_iso_iff {V₁ B₁ V₂ B₂ : Type*}
    [Fintype V₁] [Fintype B₁] [Fintype V₂] [Fintype B₂]
    {blocks₁ : B₁ → Finset V₁} {blocks₂ : B₂ → Finset V₂}
    (e : BlockIncidence.Iso blocks₁ blocks₂) {v k lam : ℕ} :
    IsIncompleteBIBD blocks₁ v k lam ↔ IsIncompleteBIBD blocks₂ v k lam := by
  rw [isIncompleteBIBD_iff, isIncompleteBIBD_iff, e.isBIBD_iff]

/-- Transporting points along `eV : V ≃ V'` and blocks along `eB : B' ≃ B` preserves
`IsIncompleteBIBD`. -/
theorem IsIncompleteBIBD.reindex {V B V' B' : Type*}
    [Fintype V] [Fintype B] [Fintype V'] [Fintype B']
    {blocks : B → Finset V} {v k lam : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (eV : V ≃ V') (eB : B' ≃ B) :
    IsIncompleteBIBD (fun i' : B' ↦ (blocks (eB i')).map eV.toEmbedding) v k lam := by
  let iso : BlockIncidence.Iso blocks (fun i' : B' ↦ (blocks (eB i')).map eV.toEmbedding) :=
    BlockIncidence.Iso.mkOfEquivs eV eB.symm fun x i ↦ by simp
  exact (isIncompleteBIBD_iso_iff iso).mp h

/-- A block family `blocks : B → Finset V` is a *symmetric balanced incomplete block design* with
parameters `(v, k, lam)` if `IsIncompleteBIBD blocks v k lam` and `Fintype.card B = v`. -/
def IsSymmetricIncompleteBIBD {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Finset V) (v k lam : ℕ) : Prop :=
  IsIncompleteBIBD blocks v k lam ∧ Fintype.card B = v

theorem isSymmetricIncompleteBIBD_def {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Finset V) (v k lam : ℕ) :
    IsSymmetricIncompleteBIBD blocks v k lam =
      (IsIncompleteBIBD blocks v k lam ∧ Fintype.card B = v) := rfl

@[simp, grind =] theorem isSymmetricIncompleteBIBD_iff {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} :
    IsSymmetricIncompleteBIBD blocks v k lam ↔
      IsIncompleteBIBD blocks v k lam ∧ Fintype.card B = v := Iff.rfl

/-- Bridge between `IsSymmetricIncompleteBIBD` on `↥S` and `Finset.IsSymmetricBIBD S v k lam`. -/
theorem isSymmetricIncompleteBIBD_finset_iff {V : Type*} [Fintype V]
    {S : Finset (Finset V)} {v k lam : ℕ} :
    IsSymmetricIncompleteBIBD (fun b : S ↦ b.1) v k lam ↔
      S.IsSymmetricBIBD v k lam ∧ 2 ≤ v ∧ k < v := by
  rw [isSymmetricIncompleteBIBD_iff, isIncompleteBIBD_finset_iff, Finset.isSymmetricBIBD_iff,
    Fintype.card_coe]
  tauto

/-- Every `IsSymmetricIncompleteBIBD` is an `IsIncompleteBIBD`. -/
theorem IsSymmetricIncompleteBIBD.isIncompleteBIBD {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsSymmetricIncompleteBIBD blocks v k lam) :
    IsIncompleteBIBD blocks v k lam := h.1

/-- Block count of a symmetric `(v, k, lam)`-BIBD equals `v`. -/
theorem IsSymmetricIncompleteBIBD.card_blocks_eq {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsSymmetricIncompleteBIBD blocks v k lam) :
    Fintype.card B = v := h.2

/-- Transporting points and blocks along equivalences preserves `IsSymmetricIncompleteBIBD`. -/
theorem IsSymmetricIncompleteBIBD.reindex {V B V' B' : Type*}
    [Fintype V] [Fintype B] [Fintype V'] [Fintype B']
    {blocks : B → Finset V} {v k lam : ℕ}
    (h : IsSymmetricIncompleteBIBD blocks v k lam) (eV : V ≃ V') (eB : B' ≃ B) :
    IsSymmetricIncompleteBIBD (fun i' : B' ↦ (blocks (eB i')).map eV.toEmbedding) v k lam :=
  ⟨h.isIncompleteBIBD.reindex eV eB, by rw [Fintype.card_congr eB, h.card_blocks_eq]⟩

/-- Replication number $r = \frac{\lambda (v - 1)}{k - 1}$ of a $(v, k, \lambda)$-BIBD. -/
def bibdReplication (v k lam : ℕ) : ℕ :=
  lam * (v - 1) / (k - 1)

theorem bibdReplication_def (v k lam : ℕ) :
    bibdReplication v k lam = lam * (v - 1) / (k - 1) := rfl

@[simp, grind =] theorem bibdReplication_zero_lam (v k : ℕ) :
    bibdReplication v k 0 = 0 := by simp [bibdReplication_def]

@[simp, grind =] theorem bibdReplication_one_v (k lam : ℕ) :
    bibdReplication 1 k lam = 0 := by simp [bibdReplication_def]

/-- Every point `x : V` in an incomplete `(v, k, lam)`-BIBD has point-pencil cardinality equal to
`bibdReplication v k lam`. -/
theorem IsIncompleteBIBD.card_pointPencil_eq {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) (x : V) :
    (BlockIncidence.pointPencil blocks x).card = bibdReplication v k lam := by
  rw [h.isBIBD.card_pointPencil_eq h.two_le_k x, bibdReplication_def, Nat.mul_comm]

/-- First divisibility condition `(k - 1) ∣ lam * (v - 1)` for an incomplete `(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.sub_one_dvd_lam_mul_sub_one {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    (k - 1) ∣ lam * (v - 1) := by
  rw [Nat.mul_comm]
  exact h.isBIBD.sub_one_dvd_mul (by have := h.two_le_v; omega)

/-- Exact flag identity `bibdReplication v k lam * (k - 1) = lam * (v - 1)` for any incomplete
`(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.replication_mul_sub_one {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    bibdReplication v k lam * (k - 1) = lam * (v - 1) := by
  rw [bibdReplication_def]
  exact Nat.div_mul_cancel h.sub_one_dvd_lam_mul_sub_one

/-- Strict inequality `lam < bibdReplication v k lam` for every incomplete `(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.lam_lt_replication {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    lam < bibdReplication v k lam := by
  have hk : 2 ≤ k := h.two_le_k
  have hkv : k < v := h.lt_v
  have hlt : lam * (k - 1) < bibdReplication v k lam * (k - 1) := by
    rw [h.replication_mul_sub_one]
    exact (Nat.mul_lt_mul_left h.lam_pos).mpr (by omega)
  exact (Nat.mul_lt_mul_right (by omega : 0 < k - 1)).mp hlt

/-- Every incomplete `(v, k, lam)`-BIBD has replication number `2 ≤ bibdReplication v k lam`. -/
theorem IsIncompleteBIBD.two_le_replication {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    2 ≤ bibdReplication v k lam := by
  have hpos := h.lam_pos
  have hlt := h.lam_lt_replication
  omega

/-- Every incomplete `(v, k, lam)`-BIBD is a `1`-`(v, k, bibdReplication v k lam)` design. -/
theorem IsIncompleteBIBD.isOneDesign {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    BlockIncidence.IsOneDesign blocks v k (bibdReplication v k lam) := by
  have h1 := h.isBIBD.isOneDesign h.two_le_k
  rwa [Nat.mul_comm, ← bibdReplication_def] at h1

/-- Total incidence identity `v * bibdReplication v k lam = Fintype.card B * k` for any incomplete
`(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.points_mul_replication_eq {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    v * bibdReplication v k lam = Fintype.card B * k := by
  have := h.isOneDesign
  exact (BlockIncidence.IsOneDesign.card_blocks_mul_eq
    (blocks := blocks) (v := v) (k := k) (r := bibdReplication v k lam)).symm

/-- Exact divisibility `v ∣ k * Fintype.card B` in any incomplete `(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.dvd_mul_card_blocks {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    v ∣ k * Fintype.card B := by
  refine ⟨bibdReplication v k lam, ?_⟩
  rw [Nat.mul_comm k, ← h.points_mul_replication_eq]

/-- Column-sum replication formula `bibdReplication v k lam = k * Fintype.card B / v` in any
incomplete `(v, k, lam)`-BIBD. -/
theorem IsIncompleteBIBD.replication_eq_mul_card_blocks_div {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    bibdReplication v k lam = k * Fintype.card B / v := by
  have hv : 0 < v := by have := h.two_le_v; omega
  rw [Nat.mul_comm k, ← h.points_mul_replication_eq, Nat.mul_div_cancel_left _ hv]

/-- Every incomplete `(v, k, lam)`-BIBD is an `(r, lam)`-design with
`r = bibdReplication v k lam`. -/
theorem IsIncompleteBIBD.isRLambdaDesign {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    IsRLambdaDesign blocks (bibdReplication v k lam) lam := by
  classical
  rw [isRLambdaDesign_iff]
  refine ⟨fun i ↦ Finset.card_pos.mp (by rw [h.card_block i]; have := h.two_le_k; omega),
    fun x ↦ ?_, fun x y hxy ↦ h.isBIBD.card_filter_pair_eq hxy⟩
  have hpen : (Finset.univ.filter fun i : B ↦ x ∈ blocks i) =
      BlockIncidence.pointPencil blocks x := by ext i; simp
  rw [hpen, h.card_pointPencil_eq x]

/-- **Fisher's inequality**: in every incomplete `(v, k, lam)`-BIBD, the number of blocks is at
least the number of points (`v ≤ Fintype.card B`). -/
theorem IsIncompleteBIBD.le_card_blocks {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    v ≤ Fintype.card B := by
  classical
  set r := bibdReplication v k lam
  let H : Matrix B V ℝ := incidenceMatrix ℝ blocks
  have hgram : Hᵀ * H = completelySymmetricMatrix V (r : ℝ) (lam : ℝ) :=
    h.isRLambdaDesign.transpose_mul_incidenceMatrix ℝ
  have hr_gt : (lam : ℝ) < (r : ℝ) := Nat.cast_lt.mpr h.lam_lt_replication
  have hlam_pos : 0 < (lam : ℝ) := Nat.cast_pos.mpr h.lam_pos
  have hinj : Function.Injective (Matrix.mulVecLin H) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    change H *ᵥ w = 0 at hw
    have hzero : w ⬝ᵥ ((Hᵀ * H) *ᵥ w) = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, dotProduct_zero]
    have hquad : w ⬝ᵥ ((Hᵀ * H) *ᵥ w) =
        ((r : ℝ) - lam) * (w ⬝ᵥ w) + (lam : ℝ) * (∑ x : V, w x) ^ 2 := by
      rw [hgram, completelySymmetricMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, allOnesMatrix_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_allOnesVec, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hquad] at hzero
    have hww_nonneg : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (w x)
    have hsum_nonneg : 0 ≤ (lam : ℝ) * (∑ x : V, w x) ^ 2 :=
      mul_nonneg hlam_pos.le (sq_nonneg _)
    have hww_zero : w ⬝ᵥ w = 0 := by nlinarith
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (w x)] at hww_zero
    ext x
    exact mul_self_eq_zero.mp (hww_zero x (Finset.mem_univ x))
  have hfin : Module.finrank ℝ (V → ℝ) ≤ Module.finrank ℝ (B → ℝ) := by
    calc Module.finrank ℝ (V → ℝ)
        = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin H)) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ Module.finrank ℝ (B → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, h.card_points] at hfin
  exact hfin

/-- Every incomplete `(v, k, lam)`-BIBD has at least two blocks (`2 ≤ Fintype.card B`). -/
theorem IsIncompleteBIBD.two_le_card_blocks {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) :
    2 ≤ Fintype.card B :=
  le_trans h.two_le_v h.le_card_blocks

/-- In a symmetric incomplete `(v, k, lam)`-BIBD, the replication number equals `k` (`r = k`). -/
theorem IsSymmetricIncompleteBIBD.bibdReplication_eq {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsSymmetricIncompleteBIBD blocks v k lam) :
    bibdReplication v k lam = k := by
  have hm := h.isIncompleteBIBD.points_mul_replication_eq
  rw [h.card_blocks_eq] at hm
  exact Nat.eq_of_mul_eq_mul_left (by have := h.isIncompleteBIBD.two_le_v; omega) hm

/-- Parameter relation `lam * (v - 1) = k * (k - 1)` for a symmetric incomplete
`(v, k, lam)`-BIBD. -/
theorem IsSymmetricIncompleteBIBD.lam_mul_sub_one_eq {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsSymmetricIncompleteBIBD blocks v k lam) :
    lam * (v - 1) = k * (k - 1) := by
  rw [← h.isIncompleteBIBD.replication_mul_sub_one, h.bibdReplication_eq]

end IncompleteBIBD

/-! ### 2. Semi-Regular and Regular SBBD Construction from BIBDs and A-Optimality -/

section BIBDToSemiRegularSBBD

/-- Arranging an incomplete `(v, k, lam)`-BIBD with `b` blocks via an ordered design
$\mathrm{OD}_\eta(b, b)$ produces `(k, bibdReplication v k lam)`-semi-regular bipartite blocks on
`C_idx ⊕ V`. -/
theorem isSemiRegularBipartite_constructedBlocks_of_bibd {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η b : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η b b) (p : R_idx) :
    IsSemiRegularBipartite (constructedBlocks blocks M p) k (bibdReplication v k lam) := by
  classical
  rw [isSemiRegularBipartite_iff]
  refine ⟨isBipartiteBlock_constructedBlocks blocks M p, fun q ↦ ?_, fun x ↦ ?_⟩
  · simp_rw [constructedBlocks_adj_inl_inr]
    rw [Finset.filter_univ_mem]
    exact h.card_block (M p q)
  · simp_rw [constructedBlocks_adj_inl_inr]
    rw [← degree_constructedBlocks_inr]
    exact h.isRLambdaDesign.degree_constructedBlocks_inr_of_eq hM p x

/-- Arranging a symmetric incomplete `(v, k, lam)`-BIBD via an ordered design
$\mathrm{OD}_\eta(v, v)$ produces `k`-regular bipartite blocks on `C_idx ⊕ V`. -/
theorem isRegularBipartite_constructedBlocks_of_symmetricBIBD {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η : ℕ}
    (h : IsSymmetricIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η v v) (p : R_idx) :
    IsRegularBipartite (constructedBlocks blocks M p) k := by
  have hsr := isSemiRegularBipartite_constructedBlocks_of_bibd h.isIncompleteBIBD hM p
  rwa [h.bibdReplication_eq, ← isRegularBipartite_def] at hsr

/-- Contrast eigenvalue identity for `constructedParams` on an incomplete `(v, k, lam)`-BIBD:
$\alpha = \eta (r - \lambda) b$ where $b = |B|$ and
$r = \mathrm{bibdReplication}\ v\ k\ \lambda$. -/
theorem sbbdAlpha_constructedParams_bibd {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ} (h : IsIncompleteBIBD blocks v k lam) (η : ℕ) :
    sbbdAlpha (constructedParams η (Fintype.card B) (bibdReplication v k lam) lam) =
      (η : ℝ) * ((bibdReplication v k lam : ℝ) - lam) * Fintype.card B := by
  set b := Fintype.card B
  set r := bibdReplication v k lam
  have hb1 : 1 ≤ b := by have := h.two_le_card_blocks; omega
  have hr1 : 1 ≤ r := by have := h.two_le_replication; omega
  have hlam_sq : lam ≤ r ^ 2 :=
    le_trans h.lam_lt_replication.le (Nat.le_self_pow (by decide) r)
  rw [sbbdAlpha_def, constructedParams_mu, constructedParams_lam12, constructedParams_lam21,
    constructedParams_lam22]
  push_cast [Nat.cast_sub hb1, Nat.cast_sub hr1, Nat.cast_sub hlam_sq]
  ring

/-- Strict positivity `0 < sbbdAlpha (constructedParams η (Fintype.card B) r lam)` for any
incomplete `(v, k, lam)`-BIBD whenever `0 < η`. -/
theorem sbbdAlpha_constructedParams_bibd_pos {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam η : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hη : 0 < η) :
    0 < sbbdAlpha (constructedParams η (Fintype.card B) (bibdReplication v k lam) lam) := by
  rw [sbbdAlpha_constructedParams_bibd h η]
  have hη' : 0 < (η : ℝ) := Nat.cast_pos.mpr hη
  have hr_sub : 0 < (bibdReplication v k lam : ℝ) - lam :=
    sub_pos.mpr (Nat.cast_lt.mpr h.lam_lt_replication)
  have hb' : 0 < (Fintype.card B : ℝ) :=
    Nat.cast_pos.mpr (by have := h.two_le_card_blocks; omega)
  exact mul_pos (mul_pos hη' hr_sub) hb'

/-- Every basic contrast is estimable under `designMatrix ℝ (constructedBlocks blocks M)` when
`blocks` is an incomplete `(v, k, lam)`-BIBD and `M` is an $\mathrm{OD}_\eta(b, b)$. -/
theorem isEstimable_constructedBlocks_of_bibd {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η b : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η b b) :
    ∀ c : C_idx × V → ℝ, IsBasicContrastVec c →
      IsEstimable (designMatrix ℝ (constructedBlocks blocks M)) c := by
  classical
  have hstar := isMatrixSBBDStar_constructedBlocks h.isRLambdaDesign hM
  have hc1 : 2 ≤ Fintype.card C_idx := by rw [hM.card_col_eq]; exact hM.two_le_n
  have hc2 : 2 ≤ Fintype.card V := by rw [h.card_points]; exact h.two_le_v
  have hα : 0 < sbbdAlpha (constructedParams η b (bibdReplication v k lam) lam) := by
    rw [← hM.card_sym_eq]
    exact sbbdAlpha_constructedParams_bibd_pos h hM.eta_pos
  exact ((hstar.sbbdAlpha_nonneg_and_estimable_iff hc1 hc2).2.1).mpr hα

/-- Variance balance of `designMatrix ℝ (constructedBlocks blocks M)` for any incomplete
`(v, k, lam)`-BIBD and ordered design $\mathrm{OD}_\eta(b, b)$. -/
theorem isVarianceBalanced_constructedBlocks_of_bibd {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η b : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η b b) :
    IsVarianceBalanced (designMatrix ℝ (constructedBlocks blocks M)) :=
  (isMatrixSBBDStar_constructedBlocks h.isRLambdaDesign hM).isVarianceBalanced
    (isEstimable_constructedBlocks_of_bibd h hM)

/-- **Semi-regular SBBD construction and A-optimality from a BIBD and ordered design**:
given an incomplete `(v, k, lam)`-BIBD `blocks : B → Finset V` and an ordered design
`M : R_idx → C_idx → B` with parameters $\mathrm{OD}_\eta(b, b)$ (where $b = |B|$ and
$r = \mathrm{bibdReplication}\ v\ k\ \lambda$), `constructedBlocks blocks M` is a
`(k, r)`-semi-regular $\mathrm{SBBD}(b, v, \eta(b^2 - b) \,;\, \Lambda)$ with
$\Lambda = \mathrm{constructedParams}\ \eta\ b\ r\ \lambda$, variance balanced and A-optimum
relative to class $\Omega(\mu, k, r)$. -/
theorem isSemiRegularSBBD_constructedBlocks_of_bibd {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    [DecidableEq C_idx] [DecidableEq V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η b : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η b b) :
    let r := bibdReplication v k lam
    let Λ := constructedParams η b r lam
    IsSemiRegularSBBD (constructedBlocks blocks M) Λ k r ∧
      IsSBBDWithParams (constructedBlocks blocks M) b v (η * (b ^ 2 - b)) Λ ∧
      IsVarianceBalanced (designMatrix ℝ (constructedBlocks blocks M)) ∧
      ∃ hinv : ∀ τ ∈ interactionSubspace C_idx V,
          ((designMatrix ℝ (constructedBlocks blocks M))ᵀ *
            designMatrix ℝ (constructedBlocks blocks M)) *ᵥ τ ∈ interactionSubspace C_idx V,
        IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k r}
          (designMatrix ℝ (constructedBlocks blocks M)) hinv := by
  intro r Λ
  have hb_lt : b - r < b := by
    have hb2 : 2 ≤ b := hM.two_le_n
    have hr2 : 2 ≤ r := h.two_le_replication
    omega
  have hsbbd : IsSBBD (constructedBlocks blocks M) Λ :=
    isSBBD_constructedBlocks h.isRLambdaDesign hM hb_lt
  have hsemi : IsSemiRegularSBBD (constructedBlocks blocks M) Λ k r :=
    isSemiRegularSBBD_def (constructedBlocks blocks M) Λ k r ▸
      ⟨hsbbd, isSemiRegularBipartite_constructedBlocks_of_bibd h hM,
        isEstimable_constructedBlocks_of_bibd h hM⟩
  have hparams : IsSBBDWithParams (constructedBlocks blocks M) b v (η * (b ^ 2 - b)) Λ :=
    isSBBDWithParams_constructedBlocks h.isRLambdaDesign h.card_points hM hb_lt
  exact ⟨hsemi, hparams, isVarianceBalanced_constructedBlocks_of_bibd h hM,
    hsemi.isAOptimumIn_classOmega⟩

/-- **Regular SBBD construction and A-optimality from a symmetric BIBD and ordered design**:
when `blocks` is a symmetric incomplete `(v, k, lam)`-BIBD and `M` is an $\mathrm{OD}_\eta(v, v)$,
`constructedBlocks blocks M` is a `k`-regular $\mathrm{SBBD}(v, v, \eta(v^2 - v) \,;\, \Lambda)$,
variance balanced and A-optimum relative to class $\Omega(\mu, k, k)$. -/
theorem isRegularSBBD_constructedBlocks_of_symmetricBIBD {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    [DecidableEq C_idx] [DecidableEq V]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η : ℕ}
    (h : IsSymmetricIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η v v) :
    let Λ := constructedParams η v k lam
    IsRegularSBBD (constructedBlocks blocks M) Λ k ∧
      IsSBBDWithParams (constructedBlocks blocks M) v v (η * (v ^ 2 - v)) Λ ∧
      IsVarianceBalanced (designMatrix ℝ (constructedBlocks blocks M)) ∧
      ∃ hinv : ∀ τ ∈ interactionSubspace C_idx V,
          ((designMatrix ℝ (constructedBlocks blocks M))ᵀ *
            designMatrix ℝ (constructedBlocks blocks M)) *ᵥ τ ∈ interactionSubspace C_idx V,
        IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k k}
          (designMatrix ℝ (constructedBlocks blocks M)) hinv := by
  have hmain := isSemiRegularSBBD_constructedBlocks_of_bibd h.isIncompleteBIBD hM
  dsimp only at hmain
  rw [h.bibdReplication_eq, ← isRegularSBBD_def] at hmain
  exact hmain

/-- Cardinal existence theorem for semi-regular SBBDs from an incomplete `(v, k, lam)`-BIBD with
`b` blocks and an ordered design $\mathrm{OD}_\eta(b, b)$, yielding a `(k, r)`-semi-regular,
variance-balanced, A-optimal $\mathrm{SBBD}(b, v, \eta(b^2 - b) \,;\, \Lambda)$ on
`Fin (η * (b ^ 2 - b)) → SimpleGraph (Fin b ⊕ Fin v)`. -/
theorem exists_semiRegularSBBD_of_bibd_and_orderedDesign {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η b : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η b b) :
    let r := bibdReplication v k lam
    let Λ := constructedParams η b r lam
    ∃ G : Fin (η * (b ^ 2 - b)) → SimpleGraph (Fin b ⊕ Fin v),
      IsSemiRegularSBBD G Λ k r ∧
        IsSBBDWithParams G b v (η * (b ^ 2 - b)) Λ ∧
        IsVarianceBalanced (designMatrix ℝ G) ∧
        ∃ hinv : ∀ τ ∈ interactionSubspace (Fin b) (Fin v),
            ((designMatrix ℝ G)ᵀ * designMatrix ℝ G) *ᵥ τ ∈
              interactionSubspace (Fin b) (Fin v),
          IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k r} (designMatrix ℝ G) hinv := by
  classical
  let eV : V ≃ Fin v := Fintype.equivFinOfCardEq h.card_points
  let blocksFin : B → Finset (Fin v) := fun i ↦ (blocks i).map eV.toEmbedding
  have hFin : IsIncompleteBIBD blocksFin v k lam := h.reindex eV (Equiv.refl B)
  let eR : Fin (η * (b ^ 2 - b)) ≃ R_idx := (Fintype.equivFinOfCardEq hM.card_row_eq).symm
  let eC : Fin b ≃ C_idx := (Fintype.equivFinOfCardEq hM.card_col_eq).symm
  have hMFin : IsOrderedDesign (fun r c ↦ M (eR r) (eC c)) η b b :=
    hM.reindex eR eC (Equiv.refl B)
  exact ⟨constructedBlocks blocksFin (fun r c ↦ M (eR r) (eC c)),
    isSemiRegularSBBD_constructedBlocks_of_bibd hFin hMFin⟩

/-- Cardinal existence theorem for regular SBBDs from a symmetric incomplete `(v, k, lam)`-BIBD and
an ordered design $\mathrm{OD}_\eta(v, v)$ on
`Fin (η * (v ^ 2 - v)) → SimpleGraph (Fin v ⊕ Fin v)`. -/
theorem exists_regularSBBD_of_symmetricBIBD_and_orderedDesign {V B R_idx C_idx : Type*}
    [Fintype V] [Fintype B] [Fintype R_idx] [Fintype C_idx]
    {blocks : B → Finset V} {M : R_idx → C_idx → B} {v k lam η : ℕ}
    (h : IsSymmetricIncompleteBIBD blocks v k lam) (hM : IsOrderedDesign M η v v) :
    let Λ := constructedParams η v k lam
    ∃ G : Fin (η * (v ^ 2 - v)) → SimpleGraph (Fin v ⊕ Fin v),
      IsRegularSBBD G Λ k ∧
        IsSBBDWithParams G v v (η * (v ^ 2 - v)) Λ ∧
        IsVarianceBalanced (designMatrix ℝ G) ∧
        ∃ hinv : ∀ τ ∈ interactionSubspace (Fin v) (Fin v),
            ((designMatrix ℝ G)ᵀ * designMatrix ℝ G) *ᵥ τ ∈
              interactionSubspace (Fin v) (Fin v),
          IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k k} (designMatrix ℝ G) hinv := by
  have hex := exists_semiRegularSBBD_of_bibd_and_orderedDesign h.isIncompleteBIBD hM
  dsimp only at hex
  rw [h.bibdReplication_eq] at hex
  obtain ⟨G, hsr, hp, hvb, hopt⟩ := hex
  exact ⟨G, (isRegularSBBD_def G _ k).mpr hsr, hp, hvb, hopt⟩

end BIBDToSemiRegularSBBD

/-! ### 3. Unscaled $b^2 - b$ Block-Count Obstruction and Fano Counterexample -/

section UnscaledBlockCountErrata

/-- General edge double-counting obstruction: for any incomplete `(v, k, lam)`-BIBD with `b` blocks
(`r = bibdReplication v k lam`) and any index `2 ≤ η`, no `(k, r)`-semi-regular SBBD can exist with
unscaled block count `b ^ 2 - b` and parameter quadruple `constructedParams η b r lam`. -/
theorem not_exists_semiRegularSBBD_unscaled_of_two_le_eta
    {V B V₁ V₂ ι : Type*} [Fintype V] [Fintype B] [Fintype V₁] [Fintype V₂] [Fintype ι]
    {blocks : B → Finset V} {v k lam b η : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hb : Fintype.card B = b) (hη : 2 ≤ η) :
    let r := bibdReplication v k lam
    ¬ ∃ G : ι → SimpleGraph (V₁ ⊕ V₂),
      IsSemiRegularSBBD G (constructedParams η b r lam) k r ∧
        IsSBBDWithParams G b v (b ^ 2 - b) (constructedParams η b r lam) := by
  classical
  intro r ⟨G, hsemi, hparams⟩
  obtain ⟨hv₁, hv₂, hN, hsbbd⟩ := isSBBDWithParams_iff.mp hparams
  have hstar : IsSBBDStar G (constructedParams η b r lam) := hsbbd.isSBBDStar
  have hsr : ∀ p : ι, IsSemiRegularBipartite (G p) k r :=
    (isSemiRegularSBBD_def G _ k r ▸ hsemi).2.1
  have hway1 : (∑ p : ι, ∑ i : V₁, ∑ j : V₂,
      if (G p).Adj (Sum.inl i) (Sum.inr j) then 1 else 0) = (b ^ 2 - b) * (b * k) := by
    have hinner : ∀ (p : ι) (i : V₁),
        (∑ j : V₂, if (G p).Adj (Sum.inl i) (Sum.inr j) then 1 else 0) = k := fun p i ↦ by
      rw [← Finset.card_filter]
      exact (isSemiRegularBipartite_iff.mp (hsr p)).2.1 i
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, hv₁, hN]
  have hway2 : (∑ p : ι, ∑ i : V₁, ∑ j : V₂,
      if (G p).Adj (Sum.inl i) (Sum.inr j) then 1 else 0) =
      η * ((b ^ 2 - b) * (b * k)) := by
    rw [Finset.sum_comm]
    have hmid : ∀ i : V₁,
        (∑ p : ι, ∑ j : V₂, if (G p).Adj (Sum.inl i) (Sum.inr j) then 1 else 0) =
          v * (η * r * (b - 1)) := fun i ↦ by
      rw [Finset.sum_comm]
      have hcol : ∀ j : V₂,
          (∑ p : ι, if (G p).Adj (Sum.inl i) (Sum.inr j) then 1 else 0) =
            η * r * (b - 1) := fun j ↦ by
        rw [← Finset.card_filter, hstar.card_adj_eq_mu i j, constructedParams_mu]
      simp_rw [hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul, hv₂]
    simp_rw [hmid, Finset.sum_const, Finset.card_univ, smul_eq_mul, hv₁]
    have hvr : v * r = b * k := by rw [← hb, h.points_mul_replication_eq]
    have hb_sq : b * (b - 1) = b ^ 2 - b := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
    calc b * (v * (η * r * (b - 1)))
        = η * (b * (b - 1) * (v * r)) := by ring
      _ = η * ((b ^ 2 - b) * (b * k)) := by rw [hb_sq, hvr]
  have hb2 : 2 ≤ b := hb ▸ h.two_le_card_blocks
  have hk2 : 2 ≤ k := h.two_le_k
  have hb_pos : 0 < b ^ 2 - b := by
    have hmul : 2 * b ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right b hb2
    omega
  have hpos : 0 < (b ^ 2 - b) * (b * k) := Nat.mul_pos hb_pos (Nat.mul_pos (by omega) (by omega))
  have heq : 1 * ((b ^ 2 - b) * (b * k)) = η * ((b ^ 2 - b) * (b * k)) := by
    rw [one_mul]; exact hway1.symm.trans hway2
  have h1 : 1 = η := Nat.eq_of_mul_eq_mul_right hpos heq
  omega

/-- Specialization of `not_exists_semiRegularSBBD_unscaled_of_two_le_eta` to canonical `Fin`
vertex and block index types. -/
theorem not_exists_fin_semiRegularSBBD_unscaled_of_two_le_eta
    {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam b η : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hb : Fintype.card B = b) (hη : 2 ≤ η) :
    let r := bibdReplication v k lam
    ¬ ∃ G : Fin (b ^ 2 - b) → SimpleGraph (Fin b ⊕ Fin v),
      IsSemiRegularSBBD G (constructedParams η b r lam) k r ∧
        IsSBBDWithParams G b v (b ^ 2 - b) (constructedParams η b r lam) :=
  not_exists_semiRegularSBBD_unscaled_of_two_le_eta h hb hη

/-- Block family of the Fano plane $\mathrm{PG}(2, 2)$, given by the subtype indexing of the
difference-set development of `{1, 2, 4}` in `ZMod 7`. -/
def fanoBlocks : ↥Finset.paleySevenDiffSet.differenceSetDevelopment → Finset (ZMod 7) :=
  Subtype.val

theorem fanoBlocks_def :
    fanoBlocks =
      (Subtype.val : ↥Finset.paleySevenDiffSet.differenceSetDevelopment → Finset (ZMod 7)) := rfl

@[simp, grind =] theorem fanoBlocks_apply
    (b : ↥Finset.paleySevenDiffSet.differenceSetDevelopment) :
    fanoBlocks b = b.1 := rfl

/-- `fanoBlocks` is a symmetric incomplete `(7, 3, 1)`-BIBD with `7` blocks on `ZMod 7`. -/
theorem isSymmetricIncompleteBIBD_fanoBlocks :
    IsSymmetricIncompleteBIBD fanoBlocks 7 3 1 :=
  isSymmetricIncompleteBIBD_finset_iff.mpr
    ⟨Finset.isSymmetricBIBD_differenceSetDevelopment_paleySevenDiffSet, by decide, by decide⟩

/-- `fanoBlocks` is an incomplete `(7, 3, 1)`-BIBD. -/
theorem isIncompleteBIBD_fanoBlocks : IsIncompleteBIBD fanoBlocks 7 3 1 :=
  isSymmetricIncompleteBIBD_fanoBlocks.isIncompleteBIBD

/-- Unconditional $\mathrm{SBBD}^*$ impossibility at `(v = 7, b = 7, r = 3, k = 3, lam = 1, η = 3)`:
no `IsSBBDStarWithParams` family (even without spanning or semi-regularity) exists with unscaled
block count `7 ^ 2 - 7 = 42` and parameter quadruple `constructedParams 3 7 3 1` (`μ = 54 > 42`). -/
theorem not_isSBBDStarWithParams_fano_unscaled {V₁ V₂ ι : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype ι] (G : ι → SimpleGraph (V₁ ⊕ V₂)) :
    ¬ IsSBBDStarWithParams G 7 7 (7 ^ 2 - 7)
        (constructedParams 3 7 (bibdReplication 7 3 1) 1) := by
  intro h
  obtain ⟨hv₁, hv₂, hN, hstar⟩ := isSBBDStarWithParams_iff.mp h
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  have hle := hstar.mu_le_card
  rw [constructedParams_mu, bibdReplication_def, hN] at hle
  omega

/-- Concrete Fano-plane counterexample at `η = 3`:
(1) `fanoBlocks` is a symmetric incomplete `(7, 3, 1)`-BIBD with `7` blocks,
(2) there exists a valid ordered design $\mathrm{OD}_3(7, 7)$ over its `7` blocks, and
(3) neither an $\mathrm{SBBD}^*$ nor an $\mathrm{SBBD}$ exists with unscaled block count
`7 ^ 2 - 7 = 42` and parameter quadruple `constructedParams 3 7 (bibdReplication 7 3 1) 1`. -/
theorem fano_unscaled_sbbd_counterexample :
    IsSymmetricIncompleteBIBD fanoBlocks 7 3 1 ∧
      (∃ M : Fin (3 * (7 ^ 2 - 7)) → Fin 7 →
          ↥Finset.paleySevenDiffSet.differenceSetDevelopment,
        IsOrderedDesign M 3 7 7) ∧
      (¬ ∃ G : Fin (7 ^ 2 - 7) → SimpleGraph (Fin 7 ⊕ Fin 7),
        IsSBBDStarWithParams G 7 7 (7 ^ 2 - 7)
          (constructedParams 3 7 (bibdReplication 7 3 1) 1)) ∧
      (¬ ∃ G : Fin (7 ^ 2 - 7) → SimpleGraph (Fin 7 ⊕ Fin 7),
        IsSBBDWithParams G 7 7 (7 ^ 2 - 7)
          (constructedParams 3 7 (bibdReplication 7 3 1) 1)) := by
  have hfano := isSymmetricIncompleteBIBD_fanoBlocks
  have h7 : IsPrimePow 7 := Nat.Prime.isPrimePow (by decide : Nat.Prime 7)
  obtain ⟨M₁, hM₁⟩ := exists_isOrderedDesign_one_of_isPrimePow h7
  have hM₃ : IsOrderedDesign (stackOrderedDesign 3 M₁) 3 7 7 := by
    simpa using hM₁.stack (m := 3) (by decide : 0 < 3)
  let eR : Fin (3 * (7 ^ 2 - 7)) ≃ Fin 3 × Fin (7 ^ 2 - 7) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let eS : Fin 7 ≃ ↥Finset.paleySevenDiffSet.differenceSetDevelopment :=
    (Fintype.equivFinOfCardEq hfano.card_blocks_eq).symm
  refine ⟨hfano, ⟨_, hM₃.reindex eR (Equiv.refl (Fin 7)) eS⟩, ?_, ?_⟩
  · rintro ⟨G, hG⟩
    exact not_isSBBDStarWithParams_fano_unscaled G hG
  · rintro ⟨G, hG⟩
    obtain ⟨hv₁, hv₂, hN, hsbbd⟩ := isSBBDWithParams_iff.mp hG
    exact not_isSBBDStarWithParams_fano_unscaled G
      (isSBBDStarWithParams_iff.mpr ⟨hv₁, hv₂, hN, hsbbd.isSBBDStar⟩)

end UnscaledBlockCountErrata

/-! ### 4. Prime-Power BIBD Corollaries and Finite-Geometry / Paley Benchmarks -/

section PrimePowerCorollaryAndBenchmarks

/-- **Prime-power BIBD corollary (semi-regular case)**: if `blocks : B → Finset V` is an incomplete
`(v, k, lam)`-BIBD whose block count `b = Fintype.card B` is a prime power, then there exists a
`(k, r)`-semi-regular, variance-balanced, A-optimal
$\mathrm{SBBD}(b, v, b^2 - b \,;\, \mathrm{constructedParams}\ 1\ b\ r\ \lambda)$ with
`r = bibdReplication v k lam`. -/
theorem exists_semiRegularSBBD_of_bibd_isPrimePow {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ}
    (h : IsIncompleteBIBD blocks v k lam) (hb : IsPrimePow (Fintype.card B)) :
    let b := Fintype.card B
    let r := bibdReplication v k lam
    let Λ := constructedParams 1 b r lam
    ∃ G : Fin (b ^ 2 - b) → SimpleGraph (Fin b ⊕ Fin v),
      IsSemiRegularSBBD G Λ k r ∧
        IsSBBDWithParams G b v (b ^ 2 - b) Λ ∧
        IsVarianceBalanced (designMatrix ℝ G) ∧
        ∃ hinv : ∀ τ ∈ interactionSubspace (Fin b) (Fin v),
            ((designMatrix ℝ G)ᵀ * designMatrix ℝ G) *ᵥ τ ∈
              interactionSubspace (Fin b) (Fin v),
          IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k r} (designMatrix ℝ G) hinv := by
  obtain ⟨M, hM⟩ := exists_isOrderedDesign_one_card_of_isPrimePow hb
  have hex := exists_semiRegularSBBD_of_bibd_and_orderedDesign h hM
  dsimp only at hex
  rwa [one_mul] at hex

/-- **Prime-power BIBD corollary (symmetric regular case)**: if `blocks : B → Finset V` is a
symmetric incomplete `(v, k, lam)`-BIBD and `v` is a prime power, then there exists a `k`-regular,
variance-balanced, A-optimal
$\mathrm{SBBD}(v, v, v^2 - v \,;\, \mathrm{constructedParams}\ 1\ v\ k\ \lambda)$. -/
theorem exists_regularSBBD_of_symmetricBIBD_isPrimePow {V B : Type*} [Fintype V] [Fintype B]
    {blocks : B → Finset V} {v k lam : ℕ}
    (h : IsSymmetricIncompleteBIBD blocks v k lam) (hv : IsPrimePow v) :
    let Λ := constructedParams 1 v k lam
    ∃ G : Fin (v ^ 2 - v) → SimpleGraph (Fin v ⊕ Fin v),
      IsRegularSBBD G Λ k ∧
        IsSBBDWithParams G v v (v ^ 2 - v) Λ ∧
        IsVarianceBalanced (designMatrix ℝ G) ∧
        ∃ hinv : ∀ τ ∈ interactionSubspace (Fin v) (Fin v),
            ((designMatrix ℝ G)ᵀ * designMatrix ℝ G) *ᵥ τ ∈
              interactionSubspace (Fin v) (Fin v),
          IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k k} (designMatrix ℝ G) hinv := by
  have hb : IsPrimePow (Fintype.card B) := h.card_blocks_eq ▸ hv
  have hex := exists_semiRegularSBBD_of_bibd_isPrimePow h.isIncompleteBIBD hb
  dsimp only at hex
  rw [h.card_blocks_eq, h.bibdReplication_eq] at hex
  obtain ⟨G, hsr, hp, hvb, hopt⟩ := hex
  exact ⟨G, (isRegularSBBD_def G _ k).mpr hsr, hp, hvb, hopt⟩

/-- **Fano-plane regular A-optimal SBBD** ($\mathrm{PG}(2, 2)$: $v = 7, b = 7, r = 3, k = 3,
\lambda = 1$): there exists a `3`-regular $\mathrm{SBBD}(7, 7, 42 \,;\, (18, 6, 6, 8))$ on
$K_{7, 7}$ that is variance balanced with interaction eigenvalue $\alpha = 14$ and A-optimum
relative to $\Omega(18, 3, 3)$ with optimal A-criterion $\Phi_A = \frac{18}{7}$. -/
theorem exists_fano_regular_aOptimal_sbbd :
    sbbdAlpha ⟨18, 6, 6, 8⟩ = 14 ∧
      ∃ blocks : Fin 42 → SimpleGraph (Fin 7 ⊕ Fin 7),
        IsRegularSBBD blocks ⟨18, 6, 6, 8⟩ 3 ∧
          IsSBBDWithParams blocks 7 7 42 ⟨18, 6, 6, 8⟩ ∧
          IsVarianceBalanced (designMatrix ℝ blocks) ∧
          ∃ hinv : ∀ τ ∈ interactionSubspace (Fin 7) (Fin 7),
              ((designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks) *ᵥ τ ∈
                interactionSubspace (Fin 7) (Fin 7),
            (∀ m, interactionEigenvalues (designMatrix ℝ blocks) hinv m = 14) ∧
              aOptCriterion (designMatrix ℝ blocks) hinv = 18 / 7 ∧
              IsAOptimumIn {Y | IsInClassOmega Y 18 3 3} (designMatrix ℝ blocks) hinv := by
  have hα : sbbdAlpha ⟨18, 6, 6, 8⟩ = 14 := by rw [sbbdAlpha_mk]; norm_num
  have h7 : IsPrimePow 7 := Nat.Prime.isPrimePow (by decide : Nat.Prime 7)
  have hex := exists_regularSBBD_of_symmetricBIBD_isPrimePow isSymmetricIncompleteBIBD_fanoBlocks h7
  have hpar : constructedParams 1 7 3 1 = ⟨18, 6, 6, 8⟩ := by decide
  dsimp only at hex
  rw [hpar] at hex
  obtain ⟨blocks, hreg, hparams, hvb, hinv, hopt⟩ := hex
  have hstar_blk : IsSBBDStar blocks ⟨18, 6, 6, 8⟩ :=
    (isSBBDWithParams_iff.mp hparams).2.2.2.isSBBDStar
  have hmat_star : IsMatrixSBBDStar (designMatrix ℝ blocks) ⟨18, 6, 6, 8⟩ :=
    isMatrixSBBDStar_iff_gram_eq.mpr
      ⟨isZeroOneMatrix_designMatrix ℝ blocks, hstar_blk.gram_designMatrix_eq⟩
  have heig : ∀ m, interactionEigenvalues (designMatrix ℝ blocks) hinv m = 14 := fun m ↦ by
    rw [hmat_star.interactionEigenvalues_eq.2 hinv m, hα]
  have hcrit : aOptCriterion (designMatrix ℝ blocks) hinv = 18 / 7 := by
    rw [aOptCriterion_eq_of_const _ hinv heig]
    norm_num
  exact ⟨hα, blocks, hreg, hparams, hvb, hinv, heig, hcrit, hopt⟩

/-- **Paley symmetric incomplete BIBD existence**: for every prime power `q` with
`q % 4 = 3` and `7 ≤ q`, quadratic residues in $\mathbb{F}_q$ develop into a symmetric incomplete
`(q, (q - 1) / 2, (q - 3) / 4)`-BIBD on `Fin q`. -/
theorem exists_paley_symmetricIncompleteBIBD {q : ℕ}
    (hq : IsPrimePow q) (hmod : q % 4 = 3) (hq7 : 7 ≤ q) :
    ∃ blocks : Fin q → Finset (Fin q),
      IsSymmetricIncompleteBIBD blocks q ((q - 1) / 2) ((q - 3) / 4) := by
  classical
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  have : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  have hmodF : Fintype.card F % 4 = 3 := by rw [hcard]; exact hmod
  have h3F : 3 < Fintype.card F := by rw [hcard]; omega
  have hpaley := FiniteField.isSymmetricBIBD_differenceSetDevelopment_quadraticResidues
    (F := F) hmodF h3F
  rw [hcard] at hpaley
  let S := (FiniteField.quadraticResidues F).differenceSetDevelopment
  have hsym : IsSymmetricIncompleteBIBD (fun b : S ↦ b.1) q ((q - 1) / 2) ((q - 3) / 4) :=
    isSymmetricIncompleteBIBD_finset_iff.mpr ⟨hpaley, by omega, by omega⟩
  let eV : F ≃ Fin q := Fintype.equivFinOfCardEq hcard
  let eB : Fin q ≃ S := (Fintype.equivFinOfCardEq hsym.card_blocks_eq).symm
  exact ⟨_, hsym.reindex eV eB⟩

/-- **Paley infinite family of regular A-optimal SBBDs**: for every prime power `q` with
`q % 4 = 3` and `7 ≤ q`, setting `k := (q - 1) / 2` and `lam := (q - 3) / 4`, there exists a
`k`-regular, variance-balanced, A-optimal
$\mathrm{SBBD}(q, q, q^2 - q \,;\, \mathrm{constructedParams}\ 1\ q\ k\ \lambda)$ on
`Fin (q ^ 2 - q) → SimpleGraph (Fin q ⊕ Fin q)`. -/
theorem exists_paley_regular_aOptimal_sbbd {q : ℕ}
    (hq : IsPrimePow q) (hmod : q % 4 = 3) (hq7 : 7 ≤ q) :
    let k := (q - 1) / 2
    let lam := (q - 3) / 4
    let Λ := constructedParams 1 q k lam
    ∃ blocks : Fin (q ^ 2 - q) → SimpleGraph (Fin q ⊕ Fin q),
      IsRegularSBBD blocks Λ k ∧
        IsSBBDWithParams blocks q q (q ^ 2 - q) Λ ∧
        IsVarianceBalanced (designMatrix ℝ blocks) ∧
        ∃ hinv : ∀ τ ∈ interactionSubspace (Fin q) (Fin q),
            ((designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks) *ᵥ τ ∈
              interactionSubspace (Fin q) (Fin q),
          IsAOptimumIn {Y | IsInClassOmega Y Λ.mu k k} (designMatrix ℝ blocks) hinv := by
  obtain ⟨B_paley, hsym⟩ := exists_paley_symmetricIncompleteBIBD hq hmod hq7
  exact exists_regularSBBD_of_symmetricBIBD_isPrimePow hsym hq

/-- Closed-form contrast eigenvalue $\alpha = \frac{q(q + 1)}{4}$ for every Paley regular SBBD
($q \equiv 3 \pmod 4$, $7 \le q$). -/
theorem sbbdAlpha_paley_eq {q : ℕ}
    (hq : IsPrimePow q) (hmod : q % 4 = 3) (hq7 : 7 ≤ q) :
    sbbdAlpha (constructedParams 1 q ((q - 1) / 2) ((q - 3) / 4)) =
      (q : ℝ) * ((q : ℝ) + 1) / 4 := by
  obtain ⟨B_paley, hsym⟩ := exists_paley_symmetricIncompleteBIBD hq hmod hq7
  have hα := sbbdAlpha_constructedParams_bibd hsym.isIncompleteBIBD 1
  rw [hsym.card_blocks_eq, hsym.bibdReplication_eq] at hα
  rw [hα]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, q = 4 * t + 3 := ⟨q / 4, by omega⟩
  have hk : (4 * t + 3 - 1) / 2 = 2 * t + 1 := by omega
  have hl : (4 * t + 3 - 3) / 4 = t := by omega
  rw [hk, hl]
  push_cast
  ring

/-- Strictly non-symmetric prime-power benchmark ($v = 7, b = 49, r = 21, k = 3, \lambda = 7$):
stacking seven copies of `fanoBlocks` yields an incomplete `(7, 3, 7)`-BIBD with $49 = 7^2$ blocks,
producing a strictly semi-regular ($k_1 = 3 \ne 21 = k_2$), variance-balanced, A-optimal
$\mathrm{SBBD}(49, 7, 2352 \,;\, (1008, 336, 420, 434))$ on `K_{49, 7}`. -/
theorem exists_sevenFoldFano_semiRegular_aOptimal_sbbd :
    (∃ B₇ : Fin 49 → Finset (Fin 7),
      IsIncompleteBIBD B₇ 7 3 7 ∧ ¬ IsSymmetricIncompleteBIBD B₇ 7 3 7) ∧
      ∃ blocks : Fin 2352 → SimpleGraph (Fin 49 ⊕ Fin 7),
        IsSemiRegularSBBD blocks ⟨1008, 336, 420, 434⟩ 3 21 ∧
          IsSBBDWithParams blocks 49 7 2352 ⟨1008, 336, 420, 434⟩ ∧
          IsVarianceBalanced (designMatrix ℝ blocks) ∧
          ∃ hinv : ∀ τ ∈ interactionSubspace (Fin 49) (Fin 7),
              ((designMatrix ℝ blocks)ᵀ * designMatrix ℝ blocks) *ᵥ τ ∈
                interactionSubspace (Fin 49) (Fin 7),
            IsAOptimumIn {Y | IsInClassOmega Y 1008 3 21} (designMatrix ℝ blocks) hinv := by
  have hfano := isSymmetricIncompleteBIBD_fanoBlocks
  have hsigma : BlockIncidence.IsBIBD
      (fun p : Σ _ : Fin 7, ↥Finset.paleySevenDiffSet.differenceSetDevelopment ↦
        fanoBlocks p.2) 7 3 7 := by
    rw [BlockIncidence.isBIBD_def]
    refine BlockIncidence.isTDesign_sigma
      (B_i := fun _ : Fin 7 ↦ ↥Finset.paleySevenDiffSet.differenceSetDevelopment)
      (f := fun _ b ↦ fanoBlocks b) (l := 7)
      hfano.isIncompleteBIBD.card_points (by decide)
      (fun _ b ↦ hfano.isIncompleteBIBD.card_block b) fun T hT ↦ ?_
    have hcount := hfano.isIncompleteBIBD.isBIBD.card_filter_subset_eq hT
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    convert (congrArg (7 * ·) hcount).trans (by decide : 7 * 1 = 7)
  have hinc_sig : IsIncompleteBIBD
      (fun p : Σ _ : Fin 7, ↥Finset.paleySevenDiffSet.differenceSetDevelopment ↦
        fanoBlocks p.2) 7 3 7 :=
    ⟨hsigma, by decide, by decide⟩
  have hcard49 : Fintype.card
      (Σ _ : Fin 7, ↥Finset.paleySevenDiffSet.differenceSetDevelopment) = 49 := by
    rw [Fintype.card_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      hfano.card_blocks_eq]
  let eV : ZMod 7 ≃ Fin 7 := Fintype.equivFinOfCardEq (ZMod.card 7)
  let eB : Fin 49 ≃ (Σ _ : Fin 7, ↥Finset.paleySevenDiffSet.differenceSetDevelopment) :=
    (Fintype.equivFinOfCardEq hcard49).symm
  have hinc49 : IsIncompleteBIBD
      (fun i : Fin 49 ↦ (fanoBlocks (eB i).2).map eV.toEmbedding) 7 3 7 :=
    hinc_sig.reindex eV eB
  have hnotsym : ¬ IsSymmetricIncompleteBIBD
      (fun i : Fin 49 ↦ (fanoBlocks (eB i).2).map eV.toEmbedding) 7 3 7 := by
    intro hsym
    have hc := hsym.card_blocks_eq
    simp at hc
  have h49 : IsPrimePow (Fintype.card (Fin 49)) := by
    rw [Fintype.card_fin]
    exact ⟨7, 2, Nat.prime_seven.prime, by decide, by decide⟩
  have hex := exists_semiRegularSBBD_of_bibd_isPrimePow hinc49 h49
  dsimp only at hex
  have hr21 : bibdReplication 7 3 7 = 21 := by decide
  have hpar : constructedParams 1 49 21 7 = ⟨1008, 336, 420, 434⟩ := by decide
  simp only [Fintype.card_fin, hr21, hpar] at hex
  exact ⟨⟨_, hinc49, hnotsym⟩, hex⟩

end PrimePowerCorollaryAndBenchmarks

end Papers.arxiv_2308_16401
