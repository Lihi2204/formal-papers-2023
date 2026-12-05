module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholami, Zahra Gholami, "An
   Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes", arXiv:2310.12556 (v1),
   https://arxiv.org/abs/2310.12556v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_12556/README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.ZMod.Units

/-!
# Definitions for QC- and APM-LDPC Codes, Tanner Graphs, and Cycle Chains

Core combinatorial and algebraic structures for affine permutation matrix (APM) and quasi-cyclic
(QC) low-density parity-check (LDPC) codes on canonical `PaperLib.InformationTheory.tannerGraph`,
`TauCeti.LinearCode`, and `Matrix.circulant` carriers, together with tailless backtrackless closed
(TBC) walks and cycle chains.

## Main declarations

* `Papers.arxiv_2310_12556.apmMatrix`, `Papers.arxiv_2310_12556.cpmMatrix`, and
  `Papers.arxiv_2310_12556.cpmMatrix_eq_circulant`: `m × m` binary affine and circulant
  permutation matrices over `ZMod 2`, identified with `Matrix.circulant`.
* `Papers.arxiv_2310_12556.BlockDesign`, `Papers.arxiv_2310_12556.baseMatrix`,
  `Papers.arxiv_2310_12556.apmParityCheckMatrix`, `Papers.arxiv_2310_12556.qcParityCheckMatrix`,
  `Papers.arxiv_2310_12556.apmCode`, and `Papers.arxiv_2310_12556.qcCode`: `(v, k)` block
  designs, lifted parity-check matrices, and `TauCeti.LinearCode` presentations.
* `Papers.arxiv_2310_12556.tannerGirth` and `Papers.arxiv_2310_12556.IsTBCWalk`: extended
  girth of `PaperLib.InformationTheory.tannerGraph H` and tailless backtrackless closed walks.
* `Papers.arxiv_2310_12556.CycleChain`, `Papers.arxiv_2310_12556.apmChainProd`,
  `Papers.arxiv_2310_12556.apmChainSum`, `Papers.arxiv_2310_12556.IsAPMCycleChain`,
  `Papers.arxiv_2310_12556.qcChainSum`, and `Papers.arxiv_2310_12556.IsQCCycleChain`:
  base-graph cycle chains and the modular closure conditions for APM- and QC-LDPC codes.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`):
  * Section 2: TBC walks, `(v, k)` block designs, Tanner graph `\mathrm{TG}(H)`,
    girth `g(H)`, APM `I_m^{s,a}`, and CPM `I_m^s`.
  * Section 3: parity-check matrices `\mathcal{H}_{m,\mathcal{B},S,A}` and
    `\mathcal{H}_{m,\mathcal{B},S}`, and `2l`-cycle chains.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12556

/-! ### Affine and Circulant Permutation Matrices -/

section Matrices

/-- The `m × m` binary affine permutation matrix `I_m^{s,a}` with slope `s : ZMod m` and
invertible shift `a : (ZMod m)ˣ`, having entry `1` at `(i, j)` iff `i = a * j + s`. -/
def apmMatrix (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ) :
    Matrix (ZMod m) (ZMod m) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = (a : ZMod m) * j + s then 1 else 0

/-- Entry evaluation of `apmMatrix`. -/
theorem apmMatrix_apply (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ) (i j : ZMod m) :
    apmMatrix m s a i j = if i = (a : ZMod m) * j + s then 1 else 0 := by
  rfl

/-- Characterization of nonzero entries of `apmMatrix`. -/
@[simp]
theorem apmMatrix_ne_zero_iff (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ) (i j : ZMod m) :
    apmMatrix m s a i j ≠ 0 ↔ i = (a : ZMod m) * j + s := by
  rw [apmMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Characterization of `1` entries of `apmMatrix`. -/
@[simp]
theorem apmMatrix_eq_one_iff (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ) (i j : ZMod m) :
    apmMatrix m s a i j = 1 ↔ i = (a : ZMod m) * j + s := by
  rw [apmMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Each row of `apmMatrix m s a` has a unique nonzero column `a⁻¹ * (i - s)`. -/
theorem apmMatrix_ne_zero_iff_col (m : ℕ) (s : ZMod m) (a : (ZMod m)ˣ)
    (i j : ZMod m) :
    apmMatrix m s a i j ≠ 0 ↔ j = (a⁻¹ : (ZMod m)ˣ) * (i - s) := by
  rw [apmMatrix_ne_zero_iff]
  constructor
  · rintro rfl
    simp [Units.inv_mul_cancel_left]
  · rintro rfl
    simp [Units.mul_inv_cancel_left]

/-- The `m × m` binary circulant permutation matrix `I_m^s` with slope `s : ZMod m`, defined as
`apmMatrix m s 1`. -/
def cpmMatrix (m : ℕ) (s : ZMod m) : Matrix (ZMod m) (ZMod m) (ZMod 2) :=
  apmMatrix m s 1

/-- Definitional expansion of `cpmMatrix`. -/
theorem cpmMatrix_def (m : ℕ) (s : ZMod m) :
    cpmMatrix m s = apmMatrix m s 1 := by
  rfl

/-- `cpmMatrix m s` agrees with Mathlib's `Matrix.circulant (Pi.single s (1 : ZMod 2))`. -/
theorem cpmMatrix_eq_circulant (m : ℕ) (s : ZMod m) :
    cpmMatrix m s = Matrix.circulant (Pi.single s (1 : ZMod 2)) := by
  ext i j
  rw [cpmMatrix_def, apmMatrix_apply, Matrix.circulant_apply]
  simp only [Units.val_one, one_mul, Pi.single_apply]
  have hiff : i = j + s ↔ i - j = s := by
    rw [sub_eq_iff_eq_add', add_comm]
  simp [hiff]

/-- Characterization of nonzero entries of `cpmMatrix`. -/
@[simp]
theorem cpmMatrix_ne_zero_iff (m : ℕ) (s : ZMod m) (i j : ZMod m) :
    cpmMatrix m s i j ≠ 0 ↔ i = j + s := by
  simp [cpmMatrix_def]

end Matrices

/-! ### Block Designs and Lifted Parity-Check Matrices -/

section BlockDesigns

/-- A `(v, k)` block design `ℬ = [B_0, ..., B_{k-1}]` represented as an ordered `k`-tuple of
subsets of `Fin v` (allowing repeated blocks). -/
abbrev BlockDesign (v k : ℕ) := Fin k → Finset (Fin v)

/-- The `v × k` binary incidence (base) matrix of a `(v, k)` block design `B`, having entry `1` at
`(i, j)` iff `i ∈ B j`. -/
def baseMatrix {v k : ℕ} (B : BlockDesign v k) : Matrix (Fin v) (Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦ if i ∈ B j then 1 else 0

/-- The `(v, k)` block design extracted from the support of each column of a `v × k` binary
matrix `M`. -/
def blockDesignOfMatrix {v k : ℕ} (M : Matrix (Fin v) (Fin k) (ZMod 2)) : BlockDesign v k :=
  fun j ↦ Finset.univ.filter fun i ↦ M i j ≠ 0

/-- Extracting the block design of `baseMatrix B` recovers `B`. -/
@[simp]
theorem blockDesignOfMatrix_baseMatrix {v k : ℕ} (B : BlockDesign v k) :
    blockDesignOfMatrix (baseMatrix B) = B := by
  ext j i
  simp [blockDesignOfMatrix, baseMatrix]

/-- Forming the base matrix of `blockDesignOfMatrix M` recovers `M` over `ZMod 2`. -/
@[simp]
theorem baseMatrix_blockDesignOfMatrix {v k : ℕ} (M : Matrix (Fin v) (Fin k) (ZMod 2)) :
    baseMatrix (blockDesignOfMatrix M) = M := by
  ext i j
  simp only [baseMatrix, blockDesignOfMatrix, Matrix.of_apply, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have h2 : ∀ x : ZMod 2, (if x ≠ 0 then (1 : ZMod 2) else 0) = x := by decide
  exact h2 (M i j)

/-- Entry evaluation of `baseMatrix`. -/
theorem baseMatrix_apply {v k : ℕ} (B : BlockDesign v k) (i : Fin v) (j : Fin k) :
    baseMatrix B i j = if i ∈ B j then 1 else 0 := by
  rfl

/-- Membership in `blockDesignOfMatrix M j`. -/
@[simp]
theorem mem_blockDesignOfMatrix_iff {v k : ℕ} (M : Matrix (Fin v) (Fin k) (ZMod 2))
    (i : Fin v) (j : Fin k) :
    i ∈ blockDesignOfMatrix M j ↔ M i j ≠ 0 := by
  simp [blockDesignOfMatrix]

/-- The `(v * m) × (k * m)` parity-check matrix `ℋ_{m, ℬ, S, A}` of an APM-LDPC code lifted from
`(v, k)` block design `B` with lifting degree `m`, slopes `S`, and invertible shifts `A`. -/
def apmParityCheckMatrix (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) :
    Matrix (Fin v × ZMod m) (Fin k × ZMod m) (ZMod 2) :=
  Matrix.of fun p q ↦ if p.1 ∈ B q.1 then apmMatrix m (S p.1 q.1) (A p.1 q.1) p.2 q.2 else 0

/-- Entry evaluation of `apmParityCheckMatrix`. -/
theorem apmParityCheckMatrix_apply (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (p : Fin v × ZMod m) (q : Fin k × ZMod m) :
    apmParityCheckMatrix m B S A p q =
      if p.1 ∈ B q.1 then apmMatrix m (S p.1 q.1) (A p.1 q.1) p.2 q.2 else 0 := by
  rfl

/-- Entry characterization of `apmParityCheckMatrix`. -/
@[simp]
theorem apmParityCheckMatrix_ne_zero_iff (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (p : Fin v × ZMod m) (q : Fin k × ZMod m) :
    apmParityCheckMatrix m B S A p q ≠ 0 ↔
      p.1 ∈ B q.1 ∧ p.2 = (A p.1 q.1 : ZMod m) * q.2 + S p.1 q.1 := by
  simp only [apmParityCheckMatrix, Matrix.of_apply]
  split_ifs with h <;> simp [h]

/-- The `(v * m) × (k * m)` parity-check matrix `ℋ_{m, ℬ, S}` of a Type-I QC-LDPC code lifted
from `(v, k)` block design `B` with CPM size `m` and slopes `S`. -/
def qcParityCheckMatrix (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) :
    Matrix (Fin v × ZMod m) (Fin k × ZMod m) (ZMod 2) :=
  apmParityCheckMatrix m B S (fun _ _ ↦ 1)

/-- Definitional expansion of `qcParityCheckMatrix`. -/
theorem qcParityCheckMatrix_def (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) :
    qcParityCheckMatrix m B S = apmParityCheckMatrix m B S (fun _ _ ↦ 1) := by
  rfl

/-- Entry characterization of `qcParityCheckMatrix`. -/
@[simp]
theorem qcParityCheckMatrix_ne_zero_iff (m : ℕ) {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (p : Fin v × ZMod m) (q : Fin k × ZMod m) :
    qcParityCheckMatrix m B S p q ≠ 0 ↔ p.1 ∈ B q.1 ∧ p.2 = q.2 + S p.1 q.1 := by
  simp [qcParityCheckMatrix_def]

/-- The binary linear code checked by `apmParityCheckMatrix m B S A`, presented as a
`TauCeti.LinearCode`. -/
noncomputable def apmCode (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) :
    TauCeti.LinearCode (ZMod 2) (Fin k × ZMod m) :=
  (apmParityCheckMatrix m B S A).checkedBy

/-- Definitional expansion of `apmCode`. -/
theorem apmCode_def (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) :
    apmCode m B S A = (apmParityCheckMatrix m B S A).checkedBy := by
  rfl

/-- The binary linear code checked by `qcParityCheckMatrix m B S`, presented as a
`TauCeti.LinearCode`. -/
noncomputable def qcCode (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) :
    TauCeti.LinearCode (ZMod 2) (Fin k × ZMod m) :=
  (qcParityCheckMatrix m B S).checkedBy

/-- Definitional expansion of `qcCode`. -/
theorem qcCode_def (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) :
    qcCode m B S = (qcParityCheckMatrix m B S).checkedBy := by
  rfl

/-- `apmParityCheckMatrix m B S A` is a parity-check matrix for `apmCode m B S A`. -/
theorem isParityCheckMatrix_apmCode (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) :
    (apmCode m B S A).IsParityCheckMatrix (apmParityCheckMatrix m B S A) := by
  rw [apmCode_def, TauCeti.LinearCode.isParityCheckMatrix_def]

/-- `qcParityCheckMatrix m B S` is a parity-check matrix for `qcCode m B S`. -/
theorem isParityCheckMatrix_qcCode (m : ℕ) [NeZero m] {v k : ℕ} (B : BlockDesign v k)
    (S : Fin v → Fin k → ZMod m) :
    (qcCode m B S).IsParityCheckMatrix (qcParityCheckMatrix m B S) := by
  rw [qcCode_def, TauCeti.LinearCode.isParityCheckMatrix_def]

end BlockDesigns

/-! ### Tanner Graphs, Girth, and Tailless Backtrackless Closed Walks -/

section TannerGraph

open PaperLib.InformationTheory

/-- Every walk in `PaperLib.InformationTheory.tannerGraph H` alternates between variable nodes
(`.inl`) and check nodes (`.inr`), so walks between vertices of the same part have even length
while walks between opposite parts have odd length. -/
theorem tannerGraph_walk_length_parity {ρ ι R : Type*} [Zero R] {H : Matrix ρ ι R}
    {u v : ι ⊕ ρ} (w : (PaperLib.InformationTheory.tannerGraph H).Walk u v) :
    (u.isLeft = v.isLeft ↔ Even w.length) := by
  induction w with
  | nil => simp
  | @cons a b c hadj p ih =>
    cases a <;> cases b <;> simp at hadj
    · simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one] at ih ⊢
      cases c <;> simp_all [-Nat.not_even_iff_odd]
    · simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one] at ih ⊢
      cases c <;> simp_all [-Nat.not_even_iff_odd]

/-- Every closed walk in `PaperLib.InformationTheory.tannerGraph H` has even length. -/
theorem even_length_of_closed_walk_tannerGraph {ρ ι R : Type*} [Zero R] {H : Matrix ρ ι R}
    {u : ι ⊕ ρ} (w : (PaperLib.InformationTheory.tannerGraph H).Walk u u) :
    Even w.length :=
  (tannerGraph_walk_length_parity w).mp rfl

/-- Every simple cycle in `PaperLib.InformationTheory.tannerGraph H` has even length at least
`4`. -/
theorem four_le_length_of_isCycle_tannerGraph {ρ ι R : Type*} [Zero R] {H : Matrix ρ ι R}
    {u : ι ⊕ ρ} {p : (PaperLib.InformationTheory.tannerGraph H).Walk u u} (hp : p.IsCycle) :
    4 ≤ p.length ∧ Even p.length := by
  have heven := even_length_of_closed_walk_tannerGraph p
  have hthree := hp.three_le_length
  refine ⟨?_, heven⟩
  rcases heven with ⟨k, hk⟩
  omega

/-- The extended girth `g(H) : ℕ∞` of the Tanner graph `\mathrm{TG}(H)`. -/
noncomputable def tannerGirth {ρ ι R : Type*} [Zero R] (H : Matrix ρ ι R) : ℕ∞ :=
  (PaperLib.InformationTheory.tannerGraph H).egirth

/-- Definitional expansion of `tannerGirth`. -/
theorem tannerGirth_def {ρ ι R : Type*} [Zero R] (H : Matrix ρ ι R) :
    tannerGirth H = (PaperLib.InformationTheory.tannerGraph H).egirth := by
  rfl

/-- The Tanner graph of any matrix has extended girth at least `4` (and `⊤` when acyclic). -/
theorem four_le_tannerGirth {ρ ι R : Type*} [Zero R] (H : Matrix ρ ι R) :
    4 ≤ tannerGirth H := by
  rw [tannerGirth_def, SimpleGraph.le_egirth]
  intro u p hp
  exact_mod_cast (four_le_length_of_isCycle_tannerGraph hp).1

/-- A closed walk `w : G.Walk u u` is a tailless backtrackless closed (TBC) walk if it is
nonempty and no two cyclically consecutive darts are reversals of each other (so consecutive edges
`e_s` and `e_{s+1}` are distinct for `1 ≤ s ≤ k - 1`, and `e_1 ≠ e_k`). -/
def IsTBCWalk {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) : Prop :=
  w ≠ .nil ∧ ∀ (t : ℕ) (ht1 : t < w.darts.length) (ht2 : (t + 1) % w.length < w.darts.length),
    (w.darts[t]'ht1).symm ≠ w.darts[(t + 1) % w.length]'ht2

/-- Unfolding equivalence for `IsTBCWalk`. -/
@[simp]
theorem isTBCWalk_iff {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u) :
    IsTBCWalk w ↔
      w ≠ .nil ∧
        ∀ (t : ℕ) (ht1 : t < w.darts.length) (ht2 : (t + 1) % w.length < w.darts.length),
          (w.darts[t]'ht1).symm ≠ w.darts[(t + 1) % w.length]'ht2 := by
  rfl

/-- Every simple cycle `p.IsCycle` in a simple graph is a tailless backtrackless closed walk. -/
theorem SimpleGraph.Walk.IsCycle.isTBCWalk {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) :
    IsTBCWalk p := by
  refine ⟨hp.ne_nil, fun t ht1 ht2 hsymm ↦ ?_⟩
  have hlen : 3 ≤ p.length := hp.three_le_length
  have ht1' : t < p.length := by simpa using ht1
  have ht2' : (t + 1) % p.length < p.length := by simpa using ht2
  have he_nodup : (p.darts.map SimpleGraph.Dart.edge).Nodup := hp.isTrail.edges_nodup
  have hne_idx : t ≠ (t + 1) % p.length := by
    by_cases hlast : t + 1 = p.length
    · rw [hlast, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hedge_eq : (p.darts.map SimpleGraph.Dart.edge)[t]'(by simp [ht1']) =
      (p.darts.map SimpleGraph.Dart.edge)[(t + 1) % p.length]'(by simp [ht2']) := by
    simp only [List.getElem_map]
    rw [← hsymm, SimpleGraph.Dart.edge_symm]
  have hidx_eq : t = (t + 1) % p.length :=
    (List.Nodup.getElem_inj_iff he_nodup).mp hedge_eq
  exact hne_idx hidx_eq

end TannerGraph

/-! ### Cycle Chains and Modular Closure Conditions -/

section CycleChains

/-- A `2l`-cycle chain `(i_0, j_0, i_1, j_1, ..., i_{l-1}, j_{l-1})` in a `(v, k)` block design `B`
(indexed cyclically by `t : ZMod l`), requiring `{i_t, i_{t+1}} ⊆ B_{j_t}`, `i_t ≠ i_{t+1}`, and
`j_t ≠ j_{t+1}` for all `t : ZMod l`. -/
@[ext]
structure CycleChain {v k : ℕ} (B : BlockDesign v k) (l : ℕ) [NeZero l] where
  /-- Check-block index `i_t` at step `t : ZMod l`. -/
  rowIdx : ZMod l → Fin v
  /-- Variable-block index `j_t` at step `t : ZMod l`. -/
  colIdx : ZMod l → Fin k
  /-- The entry `(i_t, j_t)` is nonzero in the base design `B`. -/
  row_mem_left : ∀ t : ZMod l, rowIdx t ∈ B (colIdx t)
  /-- The entry `(i_{t+1}, j_t)` is nonzero in the base design `B`. -/
  row_mem_right : ∀ t : ZMod l, rowIdx (t + 1) ∈ B (colIdx t)
  /-- Consecutive check-block indices differ (`i_t ≠ i_{t+1}`). -/
  row_ne_next : ∀ t : ZMod l, rowIdx t ≠ rowIdx (t + 1)
  /-- Consecutive variable-block indices differ (`j_t ≠ j_{t+1}`). -/
  col_ne_next : ∀ t : ZMod l, colIdx t ≠ colIdx (t + 1)

/-- Backward-product multiplier `p_h = ∏_{t=h}^{l-1} a_{i_{t+1}, j_t} * a_{i_t, j_t}⁻¹` in
`(ZMod m)ˣ` for `0 ≤ h ≤ l` (with `p_l = 1`). -/
def apmChainProd {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) (h : ℕ) : (ZMod m)ˣ :=
  ∏ t ∈ Finset.Ico h l,
    A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) *
      (A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹

/-- Definitional expansion of `apmChainProd`. -/
theorem apmChainProd_def {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) (h : ℕ) :
    apmChainProd A L h =
      ∏ t ∈ Finset.Ico h l,
        A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) *
          (A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ := by
  rfl

/-- At `h = l`, the backward-product multiplier `apmChainProd A L l` equals `1`. -/
@[simp]
theorem apmChainProd_self {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    apmChainProd A L l = 1 := by
  simp [apmChainProd_def]

/-- Step recurrence `p_h = (a_{i_{h+1}, j_h} * a_{i_h, j_h}⁻¹) * p_{h+1}` for `h < l`. -/
theorem apmChainProd_eq_mul_succ {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) {h : ℕ} (hh : h < l) :
    apmChainProd A L h =
      (A (L.rowIdx ((h : ZMod l) + 1)) (L.colIdx (h : ZMod l)) *
        (A (L.rowIdx (h : ZMod l)) (L.colIdx (h : ZMod l)))⁻¹) *
        apmChainProd A L (h + 1) := by
  rw [apmChainProd_def, apmChainProd_def,
    ← Finset.insert_Ico_add_one_left_eq_Ico hh, Finset.prod_insert (by simp)]

/-- The affine slope-shift sum `Δ = ∑_{t=0}^{l-1} (p_t * s_{i_t, j_t} - p_{t+1} * s_{i_{t+1}, j_t})`
in `ZMod m` for an APM-LDPC cycle chain. -/
def apmChainSum {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    ZMod m :=
  ∑ t ∈ Finset.range l,
    ((apmChainProd A L t : ZMod m) * S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) -
      (apmChainProd A L (t + 1) : ZMod m) *
        S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)))

/-- Definitional expansion of `apmChainSum`. -/
theorem apmChainSum_def {m v k l : ℕ} {B : BlockDesign v k} [NeZero l]
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    apmChainSum S A L =
      ∑ t ∈ Finset.range l,
        ((apmChainProd A L t : ZMod m) * S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) -
          (apmChainProd A L (t + 1) : ZMod m) *
            S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l))) := by
  rfl

/-- The modular closure condition for `L` to form a `2l`-cycle chain in the APM-LDPC code with
lifting size `m`, slopes `S`, and shifts `A`:
`(p_0 = 1 ∧ Δ = 0)` or `gcd((p_0 - 1).val, m) ∣ Δ.val`. -/
def IsAPMCycleChain {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) : Prop :=
  (apmChainProd A L 0 = 1 ∧ apmChainSum S A L = 0) ∨
    Nat.gcd ((apmChainProd A L 0 : ZMod m) - 1).val m ∣ (apmChainSum S A L).val

/-- Unfolding equivalence for `IsAPMCycleChain`. -/
theorem isAPMCycleChain_iff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    IsAPMCycleChain S A L ↔
      (apmChainProd A L 0 = 1 ∧ apmChainSum S A L = 0) ∨
        Nat.gcd ((apmChainProd A L 0 : ZMod m) - 1).val m ∣ (apmChainSum S A L).val := by
  rfl

/-- Equivalence between the two-branch APM closure condition and the single divisibility condition
`gcd((p_0 - 1).val, m) ∣ Δ.val`. -/
theorem isAPMCycleChain_iff_gcd_dvd {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    IsAPMCycleChain S A L ↔
      Nat.gcd ((apmChainProd A L 0 : ZMod m) - 1).val m ∣ (apmChainSum S A L).val := by
  rw [isAPMCycleChain_iff]
  constructor
  · rintro (⟨hp, hsum⟩ | hdvd)
    · simp [hp, hsum]
    · exact hdvd
  · exact Or.inr

/-- The QC slope sum `∑_{t : ZMod l} (s_{i_t, j_t} - s_{i_{t+1}, j_t})` in `ZMod m`. -/
def qcChainSum {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) : ZMod m :=
  ∑ t : ZMod l, (S (L.rowIdx t) (L.colIdx t) - S (L.rowIdx (t + 1)) (L.colIdx t))

/-- Definitional expansion of `qcChainSum`. -/
theorem qcChainSum_def {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    qcChainSum S L =
      ∑ t : ZMod l, (S (L.rowIdx t) (L.colIdx t) - S (L.rowIdx (t + 1)) (L.colIdx t)) := by
  rfl

/-- When all shifts equal `1`, `apmChainProd` is identically `1`. -/
@[simp]
theorem apmChainProd_one {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (h : ℕ) :
    apmChainProd (fun _ _ ↦ (1 : (ZMod m)ˣ)) L h = 1 := by
  simp [apmChainProd_def]

/-- When all shifts equal `1`, `apmChainSum` reduces to `qcChainSum`. -/
theorem apmChainSum_one {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    apmChainSum S (fun _ _ ↦ 1) L = qcChainSum S L := by
  cases l with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ l' =>
    simp only [apmChainSum_def, apmChainProd_one, Units.val_one, one_mul, qcChainSum_def]
    rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (ZMod.finEquiv (l' + 1)).toEquiv]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcast : ((t.1 : ℕ) : ZMod (l' + 1)) = ZMod.finEquiv (l' + 1) t := by
      simp only [ZMod.finEquiv]
      exact Fin.cast_val_eq_self t
    simp [hcast]

/-- The modular closure condition for `L` to form a `2l`-cycle chain in the Type-I QC-LDPC code
with CPM size `m` and slopes `S`: `qcChainSum S L = 0` in `ZMod m`. -/
def IsQCCycleChain {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) : Prop :=
  qcChainSum S L = 0

/-- Unfolding equivalence for `IsQCCycleChain`. -/
@[simp]
theorem isQCCycleChain_iff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    IsQCCycleChain S L ↔ qcChainSum S L = 0 := by
  rfl

/-- For unit shifts `A = 1`, `IsAPMCycleChain` is equivalent to `IsQCCycleChain`. -/
theorem isAPMCycleChain_one_iff {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    IsAPMCycleChain S (fun _ _ ↦ 1) L ↔ IsQCCycleChain S L := by
  rw [isAPMCycleChain_iff_gcd_dvd, apmChainSum_one, isQCCycleChain_iff]
  simp only [apmChainProd_one, Units.val_one, sub_self, ZMod.val_zero, Nat.gcd_zero_left]
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]

end CycleChains

end Papers.arxiv_2310_12556
