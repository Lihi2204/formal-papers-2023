module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v2), https://arxiv.org/abs/2305.19777v2. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.ShakenLattice

/-!
# Full-Rank Lifting of the Stage II Shaken Lattice in $\mathbb{R}^{n+1+k}$

This module lifts the rank-$n$ Stage II lattice `shakenLattice p n σ ε ≤ ℝ^{n+1}` to a full-rank
`ℤ`-lattice `fullRankShakenLattice p n k σ ε C ≤ ℝ^{n+1+k}` (`IsZLattice ℝ`, `DiscreteTopology`)
for every `k : ℕ` and every `1 ≤ q`, by adjoining `k + 1` extension generators
`C • e_{n+r}` (`0 ≤ r ≤ k`) with `‖v₁‖_q < C < R'`. This preserves the unique shortest nonzero
vector `± v₁` while preventing any shortest $\ell^q$-basis or $\ell^{q'}$-minimal basis (`1 ≤ q'`)
from containing `± v₁`, yielding genuine full-rank counterexamples in every sufficiently large
dimension (`Theorem 4.1`, `main.tex:478–485`) and for every pair `(p, q)` (`Theorem 1.2`,
`intro.tex:91–101`).

## Main declarations

- **Full-rank embedding and extension generators**: `padLin`, `truncLin`, `extIdx`, `extVec`,
  `fullRankShakenLattice`, `fullRankLiftAltBasis`.
- **Lattice basis and full-rank properties**: `isLatticeBasis_fullRankLiftAltBasis`,
  `discreteTopology_fullRankShakenLattice`, `isZLattice_fullRankShakenLattice`,
  `finrank_fullRankShakenLattice`, `mem_fullRankShakenLattice_iff`.
- **Short vectors and shortest-basis exclusion**: `fullRankShakenLattice_ball_and_shortest`,
  `lqSuccessiveMin_zero_fullRankShakenLattice`, `fullRankShakenLattice_no_shortest_basis`,
  `not_isLqStandard_fullRankShakenLattice`, `fullRankShakenLattice_no_min_lq_basis`.

## Source correspondence

Supports the full-rank lattice statements of:
- `intro.tex:91–101`: full-rank lattices in
  $\mathbb{R}^N$ for arbitrary $1 \le q$ and $1 \le q' \le \infty$.
- `main.tex:478–485`:
  non-standard full-rank lattices in every sufficiently large dimension $N \ge N_0$.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

/-! ## Padding, Truncation, and Extension Generators -/

/-- Linear isometric embedding `ℝ^{m+1} →ₗ[ℝ] ℝ^{m+1+k}` padding by `k` trailing zeros. -/
def padLin (m k : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1 + k) → ℝ) where
  toFun x i := if h : i.val < m + 1 then x ⟨i.val, h⟩ else 0
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

theorem padLin_apply {m k : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1 + k)) :
    padLin m k x i = if h : i.val < m + 1 then x ⟨i.val, h⟩ else 0 := by rfl

@[simp]
theorem padLin_castAdd {m k : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    padLin m k x (Fin.castAdd k i) = x i := by
  simp [padLin_apply, i.isLt]

@[simp]
theorem padLin_natAdd {m k : ℕ} (x : Fin (m + 1) → ℝ) (j : Fin k) :
    padLin m k x (Fin.natAdd (m + 1) j) = 0 := by
  rw [padLin_apply]
  split_ifs with h
  · exfalso; simp only [Fin.val_natAdd] at h; omega
  · rfl

/-- Linear projection `ℝ^{m+1+k} →ₗ[ℝ] ℝ^{m+1}` keeping the first `m + 1` coordinates. -/
def truncLin (m k : ℕ) : (Fin (m + 1 + k) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x i := x (Fin.castAdd k i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem truncLin_apply {m k : ℕ} (x : Fin (m + 1 + k) → ℝ) (i : Fin (m + 1)) :
    truncLin m k x i = x (Fin.castAdd k i) := by rfl

@[simp]
theorem truncLin_padLin {m k : ℕ} (x : Fin (m + 1) → ℝ) :
    truncLin m k (padLin m k x) = x := by
  ext i; simp [truncLin_apply]

theorem padLin_injective (m k : ℕ) : Function.Injective (padLin m k) := by
  intro x y h
  simpa using congrArg (truncLin m k) h

/-- `padLin m k` preserves every $\ell^q$ norm (`1 ≤ q`). -/
theorem lqNorm_padLin {q m k : ℕ} (hq : 1 ≤ q) (x : Fin (m + 1) → ℝ) :
    lqNorm q (padLin m k x) = lqNorm q x := by
  refine (pow_left_inj₀ (lqNorm_nonneg _ _) (lqNorm_nonneg _ _) (by omega : q ≠ 0)).mp ?_
  rw [lqNorm_pow_eq_sum hq, lqNorm_pow_eq_sum hq, Fin.sum_univ_add]
  have htail : ∑ j : Fin k, |padLin m k x (Fin.natAdd (m + 1) j)| ^ q = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [padLin_natAdd, zero_pow (by omega : q ≠ 0)]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [padLin_castAdd]

/-- Splitting the `q`-th power of `lqNorm q x` into its `truncLin` prefix and trailing `k`
coordinates (`1 ≤ q`). -/
theorem lqNorm_truncLin_pow_add {q m k : ℕ} (hq : 1 ≤ q) (x : Fin (m + 1 + k) → ℝ) :
    lqNorm q x ^ q =
      lqNorm q (truncLin m k x) ^ q + ∑ j : Fin k, |x (Fin.natAdd (m + 1) j)| ^ q := by
  rw [lqNorm_pow_eq_sum hq, lqNorm_pow_eq_sum hq, Fin.sum_univ_add]
  rfl

/-- `lqNorm q (truncLin m k x) ≤ lqNorm q x` for `1 ≤ q`. -/
theorem lqNorm_truncLin_le {q m k : ℕ} (hq : 1 ≤ q) (x : Fin (m + 1 + k) → ℝ) :
    lqNorm q (truncLin m k x) ≤ lqNorm q x := by
  refine le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (lqNorm_nonneg _ _) ?_
  rw [lqNorm_truncLin_pow_add hq x]
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ pow_nonneg
    (abs_nonneg (x (Fin.natAdd (m + 1) j))) q]

/-- Index `m + r` inside `Fin (m + 1 + k)` for `r : Fin (k + 1)`. -/
def extIdx (m k : ℕ) (r : Fin (k + 1)) : Fin (m + 1 + k) :=
  ⟨m + r.val, by omega⟩

theorem extIdx_def (m k : ℕ) (r : Fin (k + 1)) :
    extIdx m k r = ⟨m + r.val, by omega⟩ := by rfl

@[simp]
theorem val_extIdx (m k : ℕ) (r : Fin (k + 1)) : (extIdx m k r).val = m + r.val := by rfl

theorem extIdx_injective (m k : ℕ) : Function.Injective (extIdx m k) := fun r s h ↦
  Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

@[simp]
theorem extIdx_zero (m k : ℕ) : extIdx m k 0 = Fin.castAdd k (Fin.last m) := by
  ext; simp [extIdx]

theorem extIdx_succ (m k : ℕ) (j : Fin k) :
    extIdx m k j.succ = Fin.natAdd (m + 1) j := by
  ext; simp [extIdx]; omega

/-- Extension generator `C • e_{m + r}` in `ℝ^{m+1+k}` for `r : Fin (k + 1)`. -/
noncomputable def extVec (m k : ℕ) (C : ℝ) (r : Fin (k + 1)) : Fin (m + 1 + k) → ℝ :=
  Pi.single (extIdx m k r) C

theorem extVec_def (m k : ℕ) (C : ℝ) (r : Fin (k + 1)) :
    extVec m k C r = Pi.single (extIdx m k r) C := by rfl

@[simp]
theorem lqNorm_extVec {q m k : ℕ} (hq : 1 ≤ q) (C : ℝ) (r : Fin (k + 1)) :
    lqNorm q (extVec m k C r) = |C| := by
  rw [extVec_def, lqNorm_single hq]

@[simp]
theorem extVec_castAdd_castSucc {m k : ℕ} (C : ℝ) (r : Fin (k + 1)) (i : Fin m) :
    extVec m k C r (Fin.castAdd k (Fin.castSucc i)) = 0 := by
  rw [extVec_def, Pi.single_eq_of_ne]
  intro h
  have hv := congrArg Fin.val h
  dsimp [extIdx] at hv
  omega

/-- Full-rank lifted shaken lattice in `ℝ^{m+1+k}` obtained by adjoining `extVec m k C r`
(`0 ≤ r ≤ k`) to the padded Stage II lattice `shakenLattice p m σ ε`. -/
noncomputable def fullRankShakenLattice (p m k : ℕ) (σ : Fin (m - 1) → ℤ) (ε C : ℝ) :
    Submodule ℤ (Fin (m + 1 + k) → ℝ) :=
  (shakenLattice p m σ ε).map ((padLin m k).restrictScalars ℤ) ⊔
    Submodule.span ℤ (Set.range (extVec m k C))

theorem fullRankShakenLattice_def (p m k : ℕ) (σ : Fin (m - 1) → ℤ) (ε C : ℝ) :
    fullRankShakenLattice p m k σ ε C =
      (shakenLattice p m σ ε).map ((padLin m k).restrictScalars ℤ) ⊔
        Submodule.span ℤ (Set.range (extVec m k C)) := by rfl

/-- Alternative `(m + 1 + k) × (m + 1 + k)` matrix basis `[ũ, v₂, ..., vₘ, C eₘ, ..., C e_{m+k}]`
for `fullRankShakenLattice p m k σ ε C`. -/
noncomputable def fullRankLiftAltBasis (p m k : ℕ) (σ : Fin (m - 1) → ℤ) (ε C : ℝ) :
    Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ :=
  Matrix.of fun i j ↦
    if hj : j.val < m then padLin m k ((shakenAltBasis p m σ ε).col ⟨j.val, hj⟩) i
    else extVec m k C ⟨j.val - m, by omega⟩ i

theorem fullRankLiftAltBasis_def (p m k : ℕ) (σ : Fin (m - 1) → ℤ) (ε C : ℝ) :
    fullRankLiftAltBasis p m k σ ε C = Matrix.of fun i j ↦
      if hj : j.val < m then padLin m k ((shakenAltBasis p m σ ε).col ⟨j.val, hj⟩) i
      else extVec m k C ⟨j.val - m, by omega⟩ i := by rfl

theorem fullRankLiftAltBasis_col_lt {p m k : ℕ} (σ : Fin (m - 1) → ℤ) (ε C : ℝ)
    {j : Fin (m + 1 + k)} (hj : j.val < m) :
    (fullRankLiftAltBasis p m k σ ε C).col j =
      padLin m k ((shakenAltBasis p m σ ε).col ⟨j.val, hj⟩) := by
  ext i; simp [fullRankLiftAltBasis, hj]

theorem fullRankLiftAltBasis_col_ge {p m k : ℕ} (σ : Fin (m - 1) → ℤ) (ε C : ℝ)
    {j : Fin (m + 1 + k)} (hj : ¬ j.val < m) :
    (fullRankLiftAltBasis p m k σ ε C).col j = extVec m k C ⟨j.val - m, by omega⟩ := by
  ext i; simp [fullRankLiftAltBasis, hj]

/-! ## Linear Independence and Full-Rank Lattice Structure -/

private lemma linearIndependent_liftCols {m k : ℕ} {B : Matrix (Fin (m + 1)) (Fin m) ℝ}
    (hB_init : LinearIndependent ℝ (fun j : Fin m ↦ Fin.init (B.col j)))
    {C : ℝ} (hC : C ≠ 0) :
    LinearIndependent ℝ (fun j : Fin (m + 1 + k) ↦
      if hj : j.val < m then padLin m k (B.col ⟨j.val, hj⟩)
      else extVec m k C ⟨j.val - m, by omega⟩) := by
  let col : Fin (m + 1 + k) → Fin (m + 1 + k) → ℝ := fun s ↦
    if hs : s.val < m then padLin m k (B.col ⟨s.val, hs⟩)
    else extVec m k C ⟨s.val - m, by omega⟩
  change LinearIndependent ℝ col
  have hcol_lt : ∀ s : Fin m, col (Fin.castAdd k (Fin.castSucc s)) = padLin m k (B.col s) := by
    intro s; dsimp [col]
    rw [dite_eq_left s.isLt]
  have hcol_ext : ∀ r : Fin (k + 1), col (extIdx m k r) = extVec m k C r := by
    intro r; dsimp [col]
    rw [dite_eq_right (by simp [val_extIdx] : ¬ (extIdx m k r).val < m)]
    exact congrArg (extVec m k C) (Fin.ext (by simp [val_extIdx]))
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have hg_init : ∑ s : Fin m, g (Fin.castAdd k (Fin.castSucc s)) • Fin.init (B.col s) = 0 := by
    ext i
    have hi := congrFun hg (Fin.castAdd k (Fin.castSucc i))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [Fin.sum_univ_add (a := m + 1) (b := k), Fin.sum_univ_castSucc] at hi
    have hlast : col (Fin.castAdd k (Fin.last m)) (Fin.castAdd k (Fin.castSucc i)) = 0 := by
      rw [← extIdx_zero, hcol_ext, extVec_castAdd_castSucc]
    have htail : ∑ r : Fin k, g (Fin.natAdd (m + 1) r) *
        col (Fin.natAdd (m + 1) r) (Fin.castAdd k (Fin.castSucc i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [← extIdx_succ, hcol_ext, extVec_castAdd_castSucc, mul_zero]
    rw [hlast, mul_zero, add_zero, htail, add_zero] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hcol_lt s, padLin_castAdd]; rfl
  have hg_lt : ∀ s : Fin m, g (Fin.castAdd k (Fin.castSucc s)) = 0 :=
    Fintype.linearIndependent_iff.mp hB_init _ hg_init
  have hg_tail : ∑ r : Fin (k + 1), g (extIdx m k r) • extVec m k C r = 0 := by
    rw [Fin.sum_univ_succ, extIdx_zero]
    have hhg := hg
    rw [Fin.sum_univ_add (a := m + 1) (b := k), Fin.sum_univ_castSucc] at hhg
    have hfront : ∑ s : Fin m, g (Fin.castAdd k (Fin.castSucc s)) •
        col (Fin.castAdd k (Fin.castSucc s)) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hg_lt s, zero_smul]
    rw [hfront, zero_add] at hhg
    have hlast : col (Fin.castAdd k (Fin.last m)) = extVec m k C 0 := by
      rw [← extIdx_zero, hcol_ext]
    have hsucc : ∀ r : Fin k, g (extIdx m k r.succ) • extVec m k C r.succ =
        g (Fin.natAdd (m + 1) r) • col (Fin.natAdd (m + 1) r) := fun r ↦ by
      rw [extIdx_succ, ← extIdx_succ, hcol_ext]
    simp_rw [hsucc, ← hlast]
    exact hhg
  by_cases hj : j.val < m
  · have hj_eq : Fin.castAdd k (Fin.castSucc (⟨j.val, hj⟩ : Fin m)) = j := Fin.ext rfl
    exact hj_eq ▸ hg_lt ⟨j.val, hj⟩
  · let r₀ : Fin (k + 1) := ⟨j.val - m, by omega⟩
    have hr₀_eq : extIdx m k r₀ = j := Fin.ext (by simp [r₀]; omega)
    have heval := congrFun hg_tail (extIdx m k r₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single r₀] at heval
    · rw [extVec_def, Pi.single_eq_same] at heval
      exact hr₀_eq ▸ (mul_eq_zero.mp heval).resolve_right hC
    · intro r _ hrr₀
      rw [extVec_def, Pi.single_eq_of_ne (Ne.symm ((extIdx_injective m k).ne hrr₀)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot

private lemma span_liftCols_eq {m k : ℕ} {L : Submodule ℤ (Fin (m + 1) → ℝ)}
    {B : Matrix (Fin (m + 1)) (Fin m) ℝ} (hBL : colSubmodule B = L) (C : ℝ) :
    colSubmodule (Matrix.of fun i (j : Fin (m + 1 + k)) ↦
      if hj : j.val < m then padLin m k (B.col ⟨j.val, hj⟩) i
      else extVec m k C ⟨j.val - m, by omega⟩ i) =
      L.map ((padLin m k).restrictScalars ℤ) ⊔ Submodule.span ℤ (Set.range (extVec m k C)) := by
  let M : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ := Matrix.of fun i j ↦
    if hj : j.val < m then padLin m k (B.col ⟨j.val, hj⟩) i
    else extVec m k C ⟨j.val - m, by omega⟩ i
  change colSubmodule M = _
  have hM_lt : ∀ {j : Fin (m + 1 + k)} (hj : j.val < m),
      M.col j = padLin m k (B.col ⟨j.val, hj⟩) := fun hj ↦ by ext i; simp [M, hj]
  have hM_ge : ∀ {j : Fin (m + 1 + k)} (hj : ¬ j.val < m),
      M.col j = extVec m k C ⟨j.val - m, by omega⟩ := fun hj ↦ by ext i; simp [M, hj]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]; intro j
    by_cases hj : j.val < m
    · rw [hM_lt hj]
      exact Submodule.mem_sup_left ⟨B.col ⟨j.val, hj⟩,
        hBL ▸ colSubmodule_def B ▸ Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩, rfl⟩
    · rw [hM_ge hj]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.map_le_iff_le_comap, ← hBL, colSubmodule_def, Submodule.span_le,
      Set.range_subset_iff]
    intro s
    change padLin m k (B.col s) ∈ colSubmodule M
    have hcol : M.col ⟨s.val, by omega⟩ = padLin m k (B.col s) :=
      hM_lt (show (⟨s.val, by omega⟩ : Fin (m + 1 + k)).val < m from s.isLt)
    rw [← hcol, colSubmodule_def]
    exact Submodule.subset_span ⟨⟨s.val, by omega⟩, rfl⟩
  · rw [Submodule.span_le, Set.range_subset_iff]; intro r
    have hnot : ¬ (m + r.val < m) := by omega
    have hcol : M.col ⟨m + r.val, by omega⟩ = extVec m k C r := by
      rw [hM_ge hnot]; congr 1; ext; simp
    rw [← hcol, colSubmodule_def]; exact Submodule.subset_span ⟨⟨m + r.val, by omega⟩, rfl⟩

/-- `fullRankLiftAltBasis` is a matrix basis of `fullRankShakenLattice` (`0 < p`, `1 ≤ m`,
`C ≠ 0`). -/
theorem isLatticeBasis_fullRankLiftAltBasis {p m k : ℕ} (hp : 0 < p) (hm : 1 ≤ m)
    (σ : Fin (m - 1) → ℤ) (ε : ℝ) {C : ℝ} (hC : C ≠ 0) :
    IsLatticeBasis (fullRankLiftAltBasis p m k σ ε C) (fullRankShakenLattice p m k σ ε C) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  let zeroIdx : Fin m := ⟨0, hm⟩
  have hB_init :
      LinearIndependent ℝ (fun j : Fin m ↦ Fin.init ((shakenAltBasis p m σ ε).col j)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hg0 : g zeroIdx = 0 := by
      have h0 := congrFun hg zeroIdx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx)] at h0
      have hfirst : Fin.init ((shakenAltBasis p m σ ε).col zeroIdx) zeroIdx = 1 := by
        simp [shakenAltBasis_col, zeroIdx, init_shakenUVec, stageOneVec_zero]
      have hrest : ∑ r ∈ Finset.univ.erase zeroIdx,
          g r * Fin.init ((shakenAltBasis p m σ ε).col r) zeroIdx = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hne_idx : zeroIdx ≠ r := fun h ↦ hne0 (by rw [← h])
        simp [shakenAltBasis_col, hne0, init_shakenBasis_col, Pi.single_eq_of_ne hne_idx]
      rw [hfirst, hrest] at h0; linarith
    by_cases hj0 : j = zeroIdx
    · exact hj0 ▸ hg0
    · have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hj := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroIdx), hg0, zero_mul, zero_add] at hj
      have hsum_j : ∑ r ∈ Finset.univ.erase zeroIdx,
          g r * Fin.init ((shakenAltBasis p m σ ε).col r) j = g j * (p : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp [shakenAltBasis_col, hjval, init_shakenBasis_col]
        · intro r hr hrj
          have hne0 : r.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          simp [shakenAltBasis_col, hne0, init_shakenBasis_col, Pi.single_eq_of_ne hrj.symm]
        · intro hnot
          exact absurd (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hnot
      rw [hsum_j] at hj
      exact (mul_eq_zero.mp hj).resolve_right hp0
  have hlin := linearIndependent_liftCols (k := k) hB_init hC
  have hcol : (fullRankLiftAltBasis p m k σ ε C).col = fun j : Fin (m + 1 + k) ↦
      if hj : j.val < m then padLin m k ((shakenAltBasis p m σ ε).col ⟨j.val, hj⟩)
      else extVec m k C ⟨j.val - m, by omega⟩ := by
    ext j i
    rw [Matrix.col_apply, fullRankLiftAltBasis_def, Matrix.of_apply]
    split_ifs <;> rfl
  have hspan_alt := ((isLatticeBasis_iff _ _).mp (isLatticeBasis_shakenAltBasis hp hm σ ε)).2
  have hspan := span_liftCols_eq (k := k) hspan_alt C
  rw [← fullRankLiftAltBasis_def, ← fullRankShakenLattice_def] at hspan
  exact (isLatticeBasis_iff _ _).mpr ⟨hcol ▸ hlin, hspan⟩

/-- `fullRankShakenLattice p m k σ ε C` is discrete (`0 < p`, `1 ≤ m`, `C ≠ 0`). -/
theorem discreteTopology_fullRankShakenLattice {p m k : ℕ} (hp : 0 < p) (hm : 1 ≤ m)
    (σ : Fin (m - 1) → ℤ) (ε : ℝ) {C : ℝ} (hC : C ≠ 0) :
    DiscreteTopology (fullRankShakenLattice p m k σ ε C) := by
  obtain ⟨hlin, hspan⟩ := (isLatticeBasis_iff _ _).mp
    (isLatticeBasis_fullRankLiftAltBasis (k := k) hp hm σ ε hC)
  exact hspan ▸ discreteTopology_colSubmodule hlin

/-- `fullRankShakenLattice p m k σ ε C` is a full-rank `ℤ`-lattice in `ℝ^{m+1+k}` (`0 < p`,
`1 ≤ m`, `C ≠ 0`). -/
theorem isZLattice_fullRankShakenLattice {p m k : ℕ} (hp : 0 < p) (hm : 1 ≤ m)
    (σ : Fin (m - 1) → ℤ) (ε : ℝ) {C : ℝ} (hC : C ≠ 0) :
    @IsZLattice ℝ _ _ _ _ (fullRankShakenLattice p m k σ ε C)
      (discreteTopology_fullRankShakenLattice hp hm σ ε hC) := by
  let _ := discreteTopology_fullRankShakenLattice (p := p) (m := m) (k := k) hp hm σ ε hC
  obtain ⟨hlin, hspan⟩ := (isLatticeBasis_iff _ _).mp
    (isLatticeBasis_fullRankLiftAltBasis (k := k) hp hm σ ε hC)
  refine ⟨Submodule.eq_top_of_finrank_eq ?_⟩
  rw [← hspan, finrank_real_span_colSubmodule hlin, Module.finrank_fin_fun]

/-- The `ℤ`-rank of `fullRankShakenLattice p m k σ ε C` equals `m + 1 + k`. -/
theorem finrank_fullRankShakenLattice {p m k : ℕ} (hp : 0 < p) (hm : 1 ≤ m)
    (σ : Fin (m - 1) → ℤ) (ε : ℝ) {C : ℝ} (hC : C ≠ 0) :
    Module.finrank ℤ (fullRankShakenLattice p m k σ ε C) = m + 1 + k := by
  have hB := isLatticeBasis_fullRankLiftAltBasis (k := k) hp hm σ ε hC
  exact hB.card_eq_finrank.symm

/-- Decomposition of vectors in `fullRankShakenLattice p m k σ ε C` as
`padLin m k y + ∑ r, c r • extVec m k C r`. -/
theorem mem_fullRankShakenLattice_iff {p m k : ℕ} (σ : Fin (m - 1) → ℤ) (ε C : ℝ)
    (x : Fin (m + 1 + k) → ℝ) :
    x ∈ fullRankShakenLattice p m k σ ε C ↔
      ∃ y ∈ shakenLattice p m σ ε, ∃ c : Fin (k + 1) → ℤ,
        x = padLin m k y + ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r := by
  rw [fullRankShakenLattice_def, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    refine ⟨y, hy, c, ?_⟩
    congr 1; simp_rw [Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨y, hy, c, rfl⟩
    refine ⟨padLin m k y, ⟨y, hy, rfl⟩, ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r, ?_, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, by simp_rw [Int.cast_smul_eq_zsmul ℝ]⟩

/-! ## Short Vectors and Exclusion of the Shortest Vector in `fullRankShakenLattice` -/

private lemma padLin_eq_zero_iff {m k : ℕ} {x : Fin (m + 1) → ℝ} :
    padLin m k x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ padLin_injective m k (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

private lemma eq_of_mem_span_shakenBasis_of_init_eq' {p m : ℕ} (hp : 0 < p) (ε : ℝ)
    {x y : Fin (m + 1) → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range (shakenBasis p m ε).col))
    (hy : y ∈ Submodule.span ℝ (Set.range (shakenBasis p m ε).col))
    (hinit : Fin.init x = Fin.init y) : x = y := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsub := Submodule.sub_mem _ hx hy
  rw [Submodule.mem_span_range_iff_exists_fun] at hsub
  obtain ⟨c, hc⟩ := hsub
  have hc0 : ∀ j : Fin m, c j = 0 := fun j ↦ by
    have hj := congrFun hc (Fin.castSucc j)
    have hinit_j : (x - y) (Fin.castSucc j) = 0 := by
      have := congrFun hinit j
      simpa [Fin.init] using sub_eq_zero.mpr this
    rw [hinit_j] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show ∀ r : Fin m, (shakenBasis p m ε).col r (Fin.castSucc j) =
        Fin.init ((shakenBasis p m ε).col r) j from fun _ ↦ rfl,
      init_shakenBasis_col, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    exact (mul_eq_zero.mp hj).resolve_right hp0
  have hxy0 : x - y = 0 := by simp [← hc, hc0]
  exact sub_eq_zero.mp hxy0

/-- Classification of short vectors and unique shortest vector `± padLin m k v₁` in
`fullRankShakenLattice p m k σ ε C`. -/
theorem fullRankShakenLattice_ball_and_shortest {q p m k : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    {R R' ε C : ℝ}
    (hR_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ)
    (hR'_gt : (p : ℝ) < R') (hR'_le : R' ≤ R)
    (hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q)
    (hε_pos : 0 < ε) (hε_half : ε < (R' - (p : ℝ)) / 2)
    (hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q)
    (hε_tail1 : 2 * ε < (p : ℝ) / 2)
    (hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1)
    (hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C) (hC_lt : C < R') :
    (∀ j : Fin (m + 1 + k), lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) < R') ∧
      (∀ x ∈ fullRankShakenLattice p m k σ ε C, lqNorm q x < R' →
        x = 0 ∨
          (∃ y ∈ shakenLattice p m σ ε, lqNorm q y < R' ∧ y ≠ 0 ∧ x = padLin m k y) ∨
          (∃ r : Fin (k + 1), x = extVec m k C r ∨ x = -extVec m k C r)) ∧
      (∀ x ∈ fullRankShakenLattice p m k σ ε C, x ≠ 0 →
        lqNorm q (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) ≤ lqNorm q x) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hR'_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R' →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ :=
    fun x hx hlt ↦ hR_ball x hx (lt_of_lt_of_le hlt hR'_le)
  obtain ⟨hu_lt_R', hv_lt_R', hv0_lt_vj, hv0_lt_u, hball, hmin_v0⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR'_gt hR'_ball hε_pos hε_half
      hε_bound hsum_gt_p
  have hv0_gt_p : (p : ℝ) < lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) := by
    rw [lqNorm_shakenBasis_zero hq hm hε_pos.le]
    refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
    calc (p : ℝ) ^ q < (p : ℝ) ^ q + ε ^ q := by linarith [pow_pos hε_pos q]
      _ = (((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ))) ^ q := by
        rw [← Real.rpow_natCast (((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ))) q,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one]
  have hp_lt_C : (p : ℝ) < C := hv0_gt_p.trans hC_gt
  have hC_pos : 0 < C := hp_pos.trans hp_lt_C
  have hcols : ∀ j : Fin (m + 1 + k),
      lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) < R' := fun j ↦ by
    by_cases hj : j.val < m
    · rw [fullRankLiftAltBasis_col_lt σ ε C hj, lqNorm_padLin hq, shakenAltBasis_col]
      split_ifs
      · exact hu_lt_R'
      · exact hv_lt_R' _
    · rw [fullRankLiftAltBasis_col_ge σ ε C hj, lqNorm_extVec hq, abs_of_pos hC_pos]
      exact hC_lt
  have hball_lift : ∀ x ∈ fullRankShakenLattice p m k σ ε C, lqNorm q x < R' →
      x = 0 ∨
        (∃ y ∈ shakenLattice p m σ ε, lqNorm q y < R' ∧ y ≠ 0 ∧ x = padLin m k y) ∨
        (∃ r : Fin (k + 1), x = extVec m k C r ∨ x = -extVec m k C r) := by
    intro x hx hxR'
    obtain ⟨y, hyL, c, rfl⟩ := (mem_fullRankShakenLattice_iff σ ε C x).mp hx
    have hsum_apply : ∀ i : Fin (m + 1 + k),
        (∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) i =
          if hi : m ≤ i.val then (c ⟨i.val - m, by omega⟩ : ℝ) * C else 0 := fun i ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extVec_def]
      by_cases hi : m ≤ i.val
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.val - m, by omega⟩]
        · have heq : extIdx m k ⟨i.val - m, by omega⟩ = i := Fin.ext (by simp; omega)
          rw [heq, Pi.single_eq_same]
        · intro r _ hr
          rw [Pi.single_eq_of_ne, mul_zero]
          intro heq
          exact hr (Fin.ext (show r.val = i.val - m by
            have hv := congrArg Fin.val heq
            rw [val_extIdx] at hv
            omega))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [dite_eq_right hi]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Pi.single_eq_of_ne, mul_zero]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv; omega
    by_cases hy0 : y = 0
    · subst hy0; rw [map_zero, zero_add] at hxR' ⊢
      have hxpow : lqNorm q (∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) ^ q =
          (∑ r : Fin (k + 1), |(c r : ℝ)| ^ q) * C ^ q := by
        rw [lqNorm_pow_eq_sum hq]
        have hfront_zero : ∑ i : Fin (m + 1 + k),
            |(∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) i| ^ q =
            ∑ r : Fin (k + 1), |(c r : ℝ) * C| ^ q := by
          rw [Fin.sum_univ_add (a := m + 1) (b := k), Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin m,
              |(∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)
                (Fin.castAdd k (Fin.castSucc i))| ^ q = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [hsum_apply]; split_ifs with h
            · exfalso; simp at h; omega
            · rw [abs_zero, zero_pow (by omega)]
          have hlast_eq : (∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)
              (Fin.castAdd k (Fin.last m)) = (c 0 : ℝ) * C := by
            rw [hsum_apply]; split_ifs with h
            · exact congrArg (fun idx ↦ (c idx : ℝ) * C) (Fin.ext (by simp))
            · exfalso; simp at h
          have htail_eq : ∑ j : Fin k,
              |(∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)
                (Fin.natAdd (m + 1) j)| ^ q =
              ∑ j : Fin k, |(c j.succ : ℝ) * C| ^ q := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsum_apply]; split_ifs with h
            · exact congrArg (fun idx ↦ |(c idx : ℝ) * C| ^ q) (Fin.ext (by simp; omega))
            · exfalso; simp at h; omega
          rw [h1, zero_add, hlast_eq, htail_eq, Fin.sum_univ_succ]
        rw [hfront_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_of_pos hC_pos, mul_pow]
      have hpow_lt : lqNorm q (∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) ^ q < 2 * C ^ q := by
        have hlt_R : lqNorm q (∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) ^ q < R' ^ q :=
          pow_lt_pow_left₀ hxR' (lqNorm_nonneg _ _) (by omega)
        have hp2_lt : ((p : ℝ) / 2) ^ q < C ^ q :=
          pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
        have hp_lt : (p : ℝ) ^ q < C ^ q :=
          pow_lt_pow_left₀ hp_lt_C hp_pos.le (by omega)
        linarith
      rw [hxpow] at hpow_lt
      have hsum_lt2 : ∑ r : Fin (k + 1), c r ^ 2 < 2 := by
        have hlt2_R : ∑ r : Fin (k + 1), |(c r : ℝ)| ^ q < 2 := by
          have : (∑ r : Fin (k + 1), |(c r : ℝ)| ^ q) * C ^ q < 2 * C ^ q := hpow_lt
          nlinarith [pow_pos hC_pos q]
        have hnat_lt : (∑ r : Fin (k + 1), (c r).natAbs ^ q : ℕ) < 2 := by
          have hcast : ((∑ r : Fin (k + 1), (c r).natAbs ^ q : ℕ) : ℝ) < (2 : ℕ) := by
            push_cast
            have heq : ∑ r : Fin (k + 1), ((c r).natAbs : ℝ) ^ q =
                ∑ r : Fin (k + 1), |(c r : ℝ)| ^ q :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
            linarith
          exact_mod_cast hcast
        have hc_le1 : ∀ r : Fin (k + 1), (c r).natAbs ≤ 1 := fun r ↦ by
          by_contra hgt; push Not at hgt
          have hpow2 : 2 ≤ (c r).natAbs ^ q := by
            calc 2 ≤ (c r).natAbs := hgt
              _ = (c r).natAbs ^ 1 := (pow_one _).symm
              _ ≤ (c r).natAbs ^ q := Nat.pow_le_pow_right (by omega) hq
          have hle := Finset.single_le_sum (f := fun r ↦ (c r).natAbs ^ q)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
          omega
        have hle_sum : ∑ r : Fin (k + 1), (c r).natAbs ^ 2 ≤ ∑ r : Fin (k + 1), (c r).natAbs ^ q :=
          Finset.sum_le_sum fun r _ ↦ by
            rcases (show (c r).natAbs = 0 ∨ (c r).natAbs = 1 by have := hc_le1 r; omega) with
              h0 | h1
            · simp [h0, zero_pow (by omega : q ≠ 0)]
            · simp [h1]
        have hnat_sq : ∑ r : Fin (k + 1), (c r).natAbs ^ 2 < 2 := lt_of_le_of_lt hle_sum hnat_lt
        have hZ :
            (∑ r : Fin (k + 1), c r ^ 2) = ((∑ r : Fin (k + 1), (c r).natAbs ^ 2 : ℕ) : ℤ) := by
          calc (∑ r : Fin (k + 1), c r ^ 2)
              = ∑ r : Fin (k + 1), ((c r).natAbs : ℤ) ^ 2 :=
                Finset.sum_congr rfl fun r _ ↦ (Int.natAbs_sq (c r)).symm
            _ = ((∑ r : Fin (k + 1), (c r).natAbs ^ 2 : ℕ) : ℤ) := by
                simp only [Nat.cast_sum, Nat.cast_pow]
        omega
      by_cases hc0 : ∀ r : Fin (k + 1), c r = 0
      · left; simp [hc0]
      · push Not at hc0; obtain ⟨r₀, hr₀⟩ := hc0
        have hr₀_sq : 1 ≤ c r₀ ^ 2 := by
          have h1 : 1 ≤ |c r₀| := Int.one_le_abs hr₀
          nlinarith [sq_abs (c r₀)]
        have hrest_zero : ∀ r : Fin (k + 1), r ≠ r₀ → c r = 0 := fun r hrr₀ ↦ by
          have hpair : c r ^ 2 + c r₀ ^ 2 ≤ ∑ s : Fin (k + 1), c s ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
            linarith [Finset.single_le_sum (f := fun s ↦ c s ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hrr₀, Finset.mem_univ r⟩)]
          nlinarith
        have hr₀_sq1 : c r₀ ^ 2 = 1 := by
          have hle : c r₀ ^ 2 ≤ ∑ s : Fin (k + 1), c s ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
          omega
        have hr₀_pm1 : c r₀ = 1 ∨ c r₀ = -1 := by
          have hmul : (c r₀ - 1) * (c r₀ + 1) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h1 | h1 <;> omega
        right; right; refine ⟨r₀, ?_⟩
        rw [Finset.sum_eq_single r₀ (fun r _ hrr₀ ↦ by simp [hrest_zero r hrr₀])
          (fun h ↦ absurd (Finset.mem_univ r₀) h)]
        rcases hr₀_pm1 with h1 | h1 <;> simp [h1]
    · have htrunc_lt : lqNorm q (truncLin m k (padLin m k y +
          ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)) < R' :=
        (lqNorm_truncLin_le hq _).trans_lt hxR'
      have hinit_eq : Fin.init (truncLin m k (padLin m k y +
          ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)) = Fin.init y := by
        ext i
        change (padLin m k y + ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)
            (Fin.castAdd k (Fin.castSucc i)) = Fin.init y i
        rw [Pi.add_apply, padLin_castAdd, Finset.sum_apply]
        have hzero : ∑ r : Fin (k + 1), ((c r : ℝ) • extVec m k C r)
            (Fin.castAdd k (Fin.castSucc i)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp
        rw [hzero, add_zero]; rfl
      have hinit_y_lt : lqNorm q (Fin.init y) < R' := by
        rw [← hinit_eq]
        exact (lqNorm_init_le hq _).trans_lt htrunc_lt
      obtain ⟨hy_span, hinit_mem⟩ := shakenLattice_mem_props hp.pos hm σ ε hyL
      have hinit_ne0 : Fin.init y ≠ 0 := fun h0 ↦ hy0 <|
        eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span (Submodule.zero_mem _)
          (h0.trans (by ext r; rfl))
      have hy_short : (∃ j : Fin m, y = (shakenBasis p m ε).col j ∨
          y = -(shakenBasis p m ε).col j) ∨ y = shakenUVec p m σ ε ∨ y = -shakenUVec p m σ ε := by
        rcases hR'_ball (Fin.init y) hinit_mem hinit_y_lt with h0 | ⟨j, hj | hj⟩ | hu | hu
        · exact absurd h0 hinit_ne0
        · left; refine ⟨j, .inl ?_⟩
          refine eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span
            (Submodule.subset_span ⟨j, rfl⟩) ?_
          rw [init_shakenBasis_col]; exact hj
        · left; refine ⟨j, .inr ?_⟩
          refine eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span
            (Submodule.neg_mem _ (Submodule.subset_span ⟨j, rfl⟩)) ?_
          rw [show Fin.init (-(shakenBasis p m ε).col j) = -Fin.init ((shakenBasis p m ε).col j)
            from rfl, init_shakenBasis_col]
          exact hj
        · right; left
          refine eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span ?_ ?_
          · rw [shakenUVec_eq_linearComb hp.pos hm σ ε]
            exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
          · rw [init_shakenUVec]; exact hu
        · right; right
          refine eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span ?_ ?_
          · rw [shakenUVec_eq_linearComb hp.pos hm σ ε]
            exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
          · rw [show Fin.init (-shakenUVec p m σ ε) = -Fin.init (shakenUVec p m σ ε) from rfl,
              init_shakenUVec]
            exact hu
      have hy_init_norm : lqNorm q (Fin.init y) = p := by
        rcases hy_short with ⟨j, rfl | rfl⟩ | rfl | rfl
        · rw [init_shakenBasis_col, lqNorm_single hq, abs_of_pos hp_pos]
        · rw [show Fin.init (-(shakenBasis p m ε).col j) = -Fin.init ((shakenBasis p m ε).col j)
            from rfl, init_shakenBasis_col, lqNorm_neg, lqNorm_single hq, abs_of_pos hp_pos]
        · rw [init_shakenUVec]; exact lqNorm_stageOneVec hq hp3 hm hσ_box hσ_norm
        · rw [show Fin.init (-shakenUVec p m σ ε) = -Fin.init (shakenUVec p m σ ε) from rfl,
            init_shakenUVec, lqNorm_neg]
          exact lqNorm_stageOneVec hq hp3 hm hσ_box hσ_norm
      have hsum_pos' : 0 ≤ (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε :=
        mul_nonneg (div_nonneg (by linarith) hp_pos.le) hε_pos.le
      have hy_last_lt : |y (Fin.last m)| < (p : ℝ) / 2 := by
        rcases hy_short with ⟨j, rfl | rfl⟩ | rfl | rfl
        · rw [last_shakenBasis_col]
          split_ifs
          · rw [abs_of_pos hε_pos]; linarith
          · rw [abs_of_pos (by positivity)]; exact hε_tail1
        · rw [Pi.neg_apply, abs_neg, last_shakenBasis_col]
          split_ifs
          · rw [abs_of_pos hε_pos]; linarith
          · rw [abs_of_pos (by positivity)]; exact hε_tail1
        · rw [last_shakenUVec, abs_of_nonneg hsum_pos']
          exact hε_tail2
        · rw [Pi.neg_apply, abs_neg, last_shakenUVec, abs_of_nonneg hsum_pos']
          exact hε_tail2
      have hc0 : ∀ r : Fin (k + 1), c r = 0 := by
        by_contra hne; push Not at hne
        obtain ⟨r₀, hr₀⟩ := hne
        have hlt_pow : lqNorm q (padLin m k y +
            ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) ^ q < R' ^ q :=
          pow_lt_pow_left₀ hxR' (lqNorm_nonneg _ _) (by omega)
        have hge_pow : R' ^ q < lqNorm q (padLin m k y +
            ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) ^ q := by
          rw [lqNorm_truncLin_pow_add hq, lqNorm_snoc_pow hq, hinit_eq, hy_init_norm]
          cases r₀ using Fin.cases with
          | zero =>
            have hcoord : (truncLin m k (padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)) (Fin.last m) =
                y (Fin.last m) + (c 0 : ℝ) * C := by
              have hcast_eq : Fin.castAdd k (Fin.last m) = extIdx m k 0 := (extIdx_zero m k).symm
              rw [truncLin_apply, Pi.add_apply, hcast_eq, extIdx_zero, padLin_castAdd,
                ← extIdx_zero, hsum_apply]
              split_ifs with h
              · exact congrArg (fun idx ↦ y (Fin.last m) + (c idx : ℝ) * C) (Fin.ext (by simp))
              · exfalso; simp at h
            have h1C : C ≤ |(c 0 : ℝ) * C| := by
              have hc1 : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hr₀
              rw [abs_mul, abs_of_pos hC_pos]; nlinarith
            have hlast_gt : (p : ℝ) / 2 < |y (Fin.last m) + (c 0 : ℝ) * C| := by
              have htri :
                  |(c 0 : ℝ) * C| ≤ |y (Fin.last m) + (c 0 : ℝ) * C| + |y (Fin.last m)| := by
                calc |(c 0 : ℝ) * C| = |(y (Fin.last m) + (c 0 : ℝ) * C) - y (Fin.last m)| := by
                      ring_nf
                  _ ≤ |y (Fin.last m) + (c 0 : ℝ) * C| + |y (Fin.last m)| := abs_sub _ _
              linarith
            have hpow_tail : ((p : ℝ) / 2) ^ q < |y (Fin.last m) + (c 0 : ℝ) * C| ^ q :=
              pow_lt_pow_left₀ hlast_gt (by positivity) (by omega)
            have hsum_nn : 0 ≤ ∑ j : Fin k, |(padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) (Fin.natAdd (m + 1) j)| ^ q :=
              Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _
            rw [hcoord]
            linarith
          | succ j₀ =>
            have hcoord : (padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) (Fin.natAdd (m + 1) j₀) =
                (c j₀.succ : ℝ) * C := by
              rw [Pi.add_apply, padLin_natAdd, zero_add, hsum_apply]
              split_ifs with h
              · congr 3; ext; simp; omega
              · exfalso; simp at h; omega
            have hC_ge : (p : ℝ) / 2 < |(c j₀.succ : ℝ) * C| := by
              have hc1 : (1 : ℝ) ≤ |(c j₀.succ : ℝ)| := by exact_mod_cast Int.one_le_abs hr₀
              rw [abs_mul, abs_of_pos hC_pos]; nlinarith
            have hpow_j₀ : ((p : ℝ) / 2) ^ q < |(c j₀.succ : ℝ) * C| ^ q :=
              pow_lt_pow_left₀ hC_ge (by positivity) (by omega)
            have hj₀_le : |(c j₀.succ : ℝ) * C| ^ q ≤ ∑ j : Fin k, |(padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) (Fin.natAdd (m + 1) j)| ^ q := by
              rw [← hcoord]
              exact Finset.single_le_sum (f := fun j : Fin k ↦ |(padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r) (Fin.natAdd (m + 1) j)| ^ q)
                (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) (Finset.mem_univ j₀)
            have hlast_nn : 0 ≤ |(truncLin m k (padLin m k y +
                ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r)) (Fin.last m)| ^ q :=
              pow_nonneg (abs_nonneg _) _
            linarith
        linarith
      have hxeq : padLin m k y + ∑ r : Fin (k + 1), (c r : ℝ) • extVec m k C r = padLin m k y := by
        simp [hc0]
      right; left
      exact ⟨y, hyL, (lqNorm_padLin hq (m := m) (k := k) y).symm.trans_lt (hxeq ▸ hxR'), hy0,
        hxeq⟩
  refine ⟨hcols, hball_lift, fun x hx hx0 ↦ ?_⟩
  by_cases hxR' : lqNorm q x < R'
  · rcases hball_lift x hx hxR' with rfl | ⟨y, hyL, _, hy0, rfl⟩ | ⟨r, rfl | rfl⟩
    · exact absurd rfl hx0
    · rw [lqNorm_padLin hq, lqNorm_padLin hq]; exact hmin_v0 y hyL hy0
    · rw [lqNorm_padLin hq, lqNorm_extVec hq, abs_of_pos hC_pos]; exact hC_gt.le
    · rw [lqNorm_padLin hq, lqNorm_neg, lqNorm_extVec hq, abs_of_pos hC_pos]; exact hC_gt.le
  · push Not at hxR'
    have hv0_lt_R' : lqNorm q (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) < R' := by
      rw [lqNorm_padLin hq]; exact hv_lt_R' ⟨0, hm⟩
    exact hv0_lt_R'.le.trans hxR'

/-- The first $\ell^q$ successive minimum of `fullRankShakenLattice p m k σ ε C` equals
`lqNorm q (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩))`. -/
theorem lqSuccessiveMin_zero_fullRankShakenLattice {q p m k : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    {R R' ε C : ℝ}
    (hR_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ)
    (hR'_gt : (p : ℝ) < R') (hR'_le : R' ≤ R)
    (hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q)
    (hε_pos : 0 < ε) (hε_half : ε < (R' - (p : ℝ)) / 2)
    (hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q)
    (hε_tail1 : 2 * ε < (p : ℝ) / 2)
    (hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1)
    (hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C) (hC_lt : C < R') :
    lqSuccessiveMin q (fullRankShakenLattice p m k σ ε C) 0 =
      lqNorm q (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) := by
  have hmin := (fullRankShakenLattice_ball_and_shortest (k := k) hq hp hp3 hm hσ_box hσ_norm
    hR_ball hR'_gt hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt
    hC_lt).2.2
  have hv0_mem : padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩) ∈
      fullRankShakenLattice p m k σ ε C := by
    rw [mem_fullRankShakenLattice_iff]
    refine ⟨(shakenBasis p m ε).col ⟨0, hm⟩, ?_, 0, by simp⟩
    rw [shakenLattice_def]
    exact Submodule.subset_span (Or.inl ⟨⟨0, hm⟩, rfl⟩)
  have hv0_ne : padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩) ≠ 0 := by
    rw [ne_eq, padLin_eq_zero_iff]
    exact (linearIndependent_shakenBasis hp.pos ε).ne_zero ⟨0, hm⟩
  exact lqSuccessiveMin_zero_eq_of_min hq hv0_mem hv0_ne hmin

/-- Exclusion of `± padLin m k v₁` from any basis of `fullRankShakenLattice p m k σ ε C` with
`maxColLqNorm q M < R'`, and consequently from every shortest $\ell^q$-basis. -/
theorem fullRankShakenLattice_no_shortest_basis {q p m k : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    {R R' ε C : ℝ}
    (hR_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ)
    (hR'_gt : (p : ℝ) < R') (hR'_le : R' ≤ R)
    (hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q)
    (hε_pos : 0 < ε) (hε_half : ε < (R' - (p : ℝ)) / 2)
    (hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q)
    (hε_tail1 : 2 * ε < (p : ℝ) / 2)
    (hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1)
    (hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C) (hC_lt : C < R') :
    (∀ {d : ℕ} (M : Matrix (Fin (m + 1 + k)) (Fin d) ℝ),
      IsLatticeBasis M (fullRankShakenLattice p m k σ ε C) → maxColLqNorm q M < R' →
        ∀ s : Fin d, M.col s ≠ padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩) ∧
          M.col s ≠ -padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) ∧
      (∀ {d : ℕ} (M : Matrix (Fin (m + 1 + k)) (Fin d) ℝ),
        IsShortestBasis q M (fullRankShakenLattice p m k σ ε C) →
          ∀ s : Fin d,
            lqSuccessiveMin q (fullRankShakenLattice p m k σ ε C) 0 < lqNorm q (M.col s)) := by
  classical
  have hC_pos : 0 < C := (lqNorm_nonneg _ _).trans_lt hC_gt
  have hR'_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R' →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ :=
    fun x hx hlt ↦ hR_ball x hx (lt_of_lt_of_le hlt hR'_le)
  obtain ⟨hcols_lt, hball_lift, hmin_lift⟩ :=
    fullRankShakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR_ball hR'_gt hR'_le
      hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt
  obtain ⟨-, -, hv0_lt_vj, hv0_lt_u, hball, -⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR'_gt hR'_ball hε_pos hε_half
      hε_bound hsum_gt_p
  obtain ⟨hexcl_sub, -⟩ :=
    shakenLattice_no_shortest_basis hq hp hp3 hm hσ_box hσ_norm hσ_ne_pm1 hR'_gt hR'_ball hε_pos
      hε_half hε_bound hsum_gt_p
  have hexcl : ∀ {d : ℕ} (M : Matrix (Fin (m + 1 + k)) (Fin d) ℝ),
      IsLatticeBasis M (fullRankShakenLattice p m k σ ε C) → maxColLqNorm q M < R' →
        ∀ s : Fin d, M.col s ≠ padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩) ∧
          M.col s ≠ -padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩) := by
    intro d M hM hMR' s₀
    have hd_eq : d = m + 1 + k :=
      hM.card_eq_finrank.trans (finrank_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne')
    subst d
    obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM
    let V : Submodule ℝ (Fin (m + 1 + k) → ℝ) :=
      Submodule.span ℝ (Set.range fun j : Fin m ↦ padLin m k ((shakenBasis p m ε).col j))
    have hV_finrank : Module.finrank ℝ V ≤ m := by
      calc Module.finrank ℝ V
          ≤ (Set.range fun j : Fin m ↦ padLin m k ((shakenBasis p m ε).col j)).toFinset.card :=
            finrank_span_le_card _
        _ = (Finset.univ.image fun j : Fin m ↦ padLin m k ((shakenBasis p m ε).col j)).card := by
            simp [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
    let S_sub : Finset (Fin (m + 1 + k)) := Finset.univ.filter fun s ↦
      ∃ y ∈ shakenLattice p m σ ε, lqNorm q y < R' ∧ y ≠ 0 ∧ M.col s = padLin m k y
    let T_ext : Finset (Fin (m + 1 + k)) := Finset.univ \ S_sub
    have hS_V : ∀ s ∈ S_sub, M.col s ∈ V := by
      intro s hs
      obtain ⟨y, hyL, _, _, hyeq⟩ := (Finset.mem_filter.mp hs).2
      rw [hyeq]
      obtain ⟨hy_span, -⟩ := shakenLattice_mem_props hp.pos hm σ ε hyL
      have hmap_le :
          (Submodule.span ℝ (Set.range (shakenBasis p m ε).col)).map (padLin m k) ≤ V := by
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.range_subset_iff]
        intro j; exact Submodule.subset_span ⟨j, rfl⟩
      exact hmap_le ⟨y, hy_span, rfl⟩
    have hS_card : S_sub.card ≤ m := by
      have hlin_S : LinearIndependent ℝ (fun s : S_sub ↦ (⟨M.col s.1, hS_V s.1 s.2⟩ : V)) :=
        (hM_lin.comp _ Subtype.val_injective).of_comp V.subtype
      simpa using hlin_S.fintype_card_le_finrank.trans hV_finrank
    have hT_ext : ∀ s ∈ T_ext, ∃ r : Fin (k + 1),
        M.col s = extVec m k C r ∨ M.col s = -extVec m k C r := by
      intro s hs
      have hmem : M.col s ∈ fullRankShakenLattice p m k σ ε C :=
        hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨s, rfl⟩
      have hlt : lqNorm q (M.col s) < R' := (lqNorm_col_le_maxColLqNorm q M s).trans_lt hMR'
      rcases hball_lift (M.col s) hmem hlt with h0 | hy | hr
      · exact absurd h0 (hM_lin.ne_zero s)
      · exfalso; exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hy⟩)
      · exact hr
    let tag : T_ext → Fin (k + 1) := fun s ↦ (hT_ext s.1 s.2).choose
    have htag_inj : Function.Injective tag := by
      intro s₁ s₂ heq
      have h1 : M.col s₁.1 = extVec m k C (tag s₁) ∨ M.col s₁.1 = -extVec m k C (tag s₁) :=
        (hT_ext s₁.1 s₁.2).choose_spec
      have h2 : M.col s₂.1 = extVec m k C (tag s₂) ∨ M.col s₂.1 = -extVec m k C (tag s₂) :=
        (hT_ext s₂.1 s₂.2).choose_spec
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have hcol : M.col s₁.1 = M.col s₂.1 := by rw [h1, h2, heq]
        exact Subtype.ext (hM_lin.injective hcol)
      · have hzero : (1 : ℝ) • M.col s₁.1 + (1 : ℝ) • M.col s₂.1 = 0 := by
          rw [one_smul, one_smul, h1, h2, heq, add_neg_cancel]
        exfalso
        by_cases hs12 : s₁.1 = s₂.1
        · have hce : extVec m k C (tag s₁) = -extVec m k C (tag s₁) := by
            calc extVec m k C (tag s₁) = M.col s₁.1 := h1.symm
              _ = M.col s₂.1 := by rw [hs12]
              _ = -extVec m k C (tag s₂) := h2
              _ = -extVec m k C (tag s₁) := by rw [heq]
          have heval := congrFun hce (extIdx m k (tag s₁))
          rw [Pi.neg_apply, extVec_def, Pi.single_eq_same] at heval; linarith
        · have hlin2 := Fintype.linearIndependent_iff.mp hM_lin
            (fun s ↦ if s = s₁.1 ∨ s = s₂.1 then 1 else 0)
          have hsum2 : ∑ s : Fin (m + 1 + k),
              (if s = s₁.1 ∨ s = s₂.1 then (1 : ℝ) else 0) • M.col s = 0 := by
            rw [Finset.sum_eq_add s₁.1 s₂.1 hs12]
            · simp only [or_true, true_or, ↓reduceIte, one_smul]; simpa using hzero
            · intro s _ ⟨hs1, hs2⟩; simp [hs1, hs2]
            · intro hnot; exact absurd (Finset.mem_univ s₁.1) hnot
            · intro hnot; exact absurd (Finset.mem_univ s₂.1) hnot
          have := hlin2 hsum2 s₁.1
          simp at this
      · have hzero : (1 : ℝ) • M.col s₁.1 + (1 : ℝ) • M.col s₂.1 = 0 := by
          rw [one_smul, one_smul, h1, h2, heq, neg_add_cancel]
        exfalso
        by_cases hs12 : s₁.1 = s₂.1
        · have hce : -extVec m k C (tag s₁) = extVec m k C (tag s₁) := by
            calc -extVec m k C (tag s₁) = M.col s₁.1 := h1.symm
              _ = M.col s₂.1 := by rw [hs12]
              _ = extVec m k C (tag s₂) := h2
              _ = extVec m k C (tag s₁) := by rw [heq]
          have heval := congrFun hce (extIdx m k (tag s₁))
          rw [Pi.neg_apply, extVec_def, Pi.single_eq_same] at heval; linarith
        · have hlin2 := Fintype.linearIndependent_iff.mp hM_lin
            (fun s ↦ if s = s₁.1 ∨ s = s₂.1 then 1 else 0)
          have hsum2 : ∑ s : Fin (m + 1 + k),
              (if s = s₁.1 ∨ s = s₂.1 then (1 : ℝ) else 0) • M.col s = 0 := by
            rw [Finset.sum_eq_add s₁.1 s₂.1 hs12]
            · simp only [or_true, true_or, ↓reduceIte, one_smul]; simpa using hzero
            · intro s _ ⟨hs1, hs2⟩; simp [hs1, hs2]
            · intro hnot; exact absurd (Finset.mem_univ s₁.1) hnot
            · intro hnot; exact absurd (Finset.mem_univ s₂.1) hnot
          have := hlin2 hsum2 s₁.1
          simp at this
      · have hcol : M.col s₁.1 = M.col s₂.1 := by rw [h1, h2, heq]
        exact Subtype.ext (hM_lin.injective hcol)
    have hT_card : T_ext.card ≤ k + 1 := by
      calc T_ext.card = Fintype.card T_ext := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (Fin (k + 1)) := Fintype.card_le_of_injective tag htag_inj
        _ = k + 1 := Fintype.card_fin (k + 1)
    have hST_sum : S_sub.card + T_ext.card = m + 1 + k := by
      dsimp [T_ext]
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (m + 1 + k))) S_sub
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
      omega
    have hS_eq : S_sub.card = m := by omega
    let eS : Fin m ≃ S_sub := (S_sub.equivFin.trans (finCongr hS_eq)).symm
    let M_sub : Matrix (Fin (m + 1)) (Fin m) ℝ :=
      Matrix.of fun i j ↦ truncLin m k (M.col (eS j).1) i
    have hM_sub_col : ∀ j : Fin m, M_sub.col j = truncLin m k (M.col (eS j).1) := fun _ ↦ rfl
    have hM_sub_pad : ∀ j : Fin m, padLin m k (M_sub.col j) = M.col (eS j).1 := fun j ↦ by
      obtain ⟨y, _, _, _, hyeq⟩ := (Finset.mem_filter.mp (eS j).2).2
      rw [hM_sub_col, hyeq, truncLin_padLin]
    have hM_sub_basis : IsLatticeBasis M_sub (shakenLattice p m σ ε) := by
      refine (isLatticeBasis_iff _ _).mpr ⟨?_, le_antisymm ?_ ?_⟩
      · have hlin_pad : LinearIndependent ℝ (fun j : Fin m ↦ padLin m k (M_sub.col j)) := by
          simp_rw [hM_sub_pad]
          exact hM_lin.comp _ (Subtype.val_injective.comp eS.injective)
        exact LinearIndependent.of_comp (padLin m k) hlin_pad
      · rw [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]; intro j
        obtain ⟨y, hyL, _, _, hyeq⟩ := (Finset.mem_filter.mp (eS j).2).2
        rw [hM_sub_col, hyeq, truncLin_padLin]; exact hyL
      · intro y hyL
        have hpad_mem : padLin m k y ∈ colSubmodule M :=
          hM_span ▸ (mem_fullRankShakenLattice_iff σ ε C _).mpr ⟨y, hyL, 0, by simp⟩
        obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum M _).mp hpad_mem
        have hy_sum_eq : y = ∑ j : Fin m, (c (eS j).1 : ℤ) • M_sub.col j := by
          obtain ⟨hy_span, -⟩ := shakenLattice_mem_props hp.pos hm σ ε hyL
          have hsub_span : ∑ j : Fin m, (c (eS j).1 : ℤ) • M_sub.col j ∈
              Submodule.span ℝ (Set.range (shakenBasis p m ε).col) := by
            refine Submodule.sum_mem _ fun j _ ↦ ?_
            rw [← Int.cast_smul_eq_zsmul ℝ]
            refine Submodule.smul_mem _ _ ?_
            obtain ⟨y', hy'L, _, _, hy'eq⟩ := (Finset.mem_filter.mp (eS j).2).2
            rw [hM_sub_col, hy'eq, truncLin_padLin]
            exact (shakenLattice_mem_props hp.pos hm σ ε hy'L).1
          refine eq_of_mem_span_shakenBasis_of_init_eq' hp.pos ε hy_span hsub_span ?_
          ext i
          have hi := congrFun hc (Fin.castAdd k (Fin.castSucc i))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
          rw [padLin_castAdd] at hi
          have hsplit :
              ∑ s : Fin (m + 1 + k), (c s : ℝ) * M.col s (Fin.castAdd k (Fin.castSucc i)) =
              ∑ j : Fin m, (c (eS j).1 : ℝ) * M_sub.col j (Fin.castSucc i) := by
            rw [← Finset.sum_sdiff (Finset.subset_univ S_sub)]
            have hT_zero : ∑ s ∈ Finset.univ \ S_sub,
                (c s : ℝ) * M.col s (Fin.castAdd k (Fin.castSucc i)) = 0 := by
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              obtain ⟨r, hr | hr⟩ := hT_ext s hs
              · rw [hr, extVec_castAdd_castSucc, mul_zero]
              · rw [hr, Pi.neg_apply, extVec_castAdd_castSucc, neg_zero, mul_zero]
            rw [hT_zero, zero_add]
            refine (Finset.sum_bij (fun j _ ↦ (eS j).1) (fun j _ ↦ (eS j).2)
              (fun j₁ j₂ _ _ h ↦ eS.injective (Subtype.ext h))
              (fun s hs ↦ ⟨eS.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩)
              fun j _ ↦ ?_).symm
            rw [hM_sub_col, truncLin_apply]
          have hinit_sum : Fin.init (∑ j : Fin m, (c (eS j).1 : ℤ) • M_sub.col j) i =
              ∑ j : Fin m, (c (eS j).1 : ℝ) * M_sub.col j (Fin.castSucc i) := by
            simp [Fin.init, Finset.sum_apply]
          rw [hinit_sum]
          exact hi.symm.trans hsplit
        rw [hy_sum_eq]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (colSubmodule_def _ ▸ Submodule.subset_span ⟨j, rfl⟩)
    have hM_sub_MR' : maxColLqNorm q M_sub < R' := by
      obtain ⟨j₀, hj₀⟩ := exists_col_lqNorm_eq_maxColLqNorm q hm M_sub
      rw [← hj₀, hM_sub_col]
      exact (lqNorm_truncLin_le hq _).trans_lt
        ((lqNorm_col_le_maxColLqNorm q M _).trans_lt hMR')
    have hexcl_sub_M := hexcl_sub M_sub hM_sub_basis hM_sub_MR'
    by_cases hs₀ : s₀ ∈ S_sub
    · let j₀ : Fin m := eS.symm ⟨s₀, hs₀⟩
      have heS_eq : (eS j₀).1 = s₀ := by simp [j₀]
      have hnot := hexcl_sub_M j₀
      refine ⟨fun h ↦ hnot.1 ?_, fun h ↦ hnot.2 ?_⟩
      · rw [hM_sub_col, heS_eq, h, truncLin_padLin]
      · rw [hM_sub_col, heS_eq, h, show truncLin m k (-padLin m k ((shakenBasis p m ε).col
            ⟨0, hm⟩)) = -truncLin m k (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) from
            map_neg _ _, truncLin_padLin]
    · obtain ⟨r, hr | hr⟩ := hT_ext s₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₀, hs₀⟩)
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hc : lqNorm q (M.col s₀) = C := by rw [hr, lqNorm_extVec hq, abs_of_pos hC_pos]
          have hv : lqNorm q (M.col s₀) = lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) := by
            rw [h, lqNorm_padLin hq]
          linarith
        · have hc : lqNorm q (M.col s₀) = C := by rw [hr, lqNorm_extVec hq, abs_of_pos hC_pos]
          have hv : lqNorm q (M.col s₀) = lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) := by
            rw [h, lqNorm_neg, lqNorm_padLin hq]
          linarith
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hc : lqNorm q (M.col s₀) = C := by
            rw [hr, lqNorm_neg, lqNorm_extVec hq, abs_of_pos hC_pos]
          have hv : lqNorm q (M.col s₀) = lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) := by
            rw [h, lqNorm_padLin hq]
          linarith
        · have hc : lqNorm q (M.col s₀) = C := by
            rw [hr, lqNorm_neg, lqNorm_extVec hq, abs_of_pos hC_pos]
          have hv : lqNorm q (M.col s₀) = lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) := by
            rw [h, lqNorm_neg, lqNorm_padLin hq]
          linarith
  refine ⟨hexcl, fun {d} M hM s ↦ ?_⟩
  obtain ⟨hM_basis, hM_min⟩ := (isShortestBasis_iff q M _).mp hM
  obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM_basis
  have hMR' : maxColLqNorm q M < R' := by
    refine (hM_min _ (isLatticeBasis_fullRankLiftAltBasis hp.pos hm σ ε hC_pos.ne')).trans_lt ?_
    obtain ⟨j, hj⟩ := exists_col_lqNorm_eq_maxColLqNorm q (by omega : 0 < m + 1 + k)
      (fullRankLiftAltBasis p m k σ ε C)
    exact hj ▸ hcols_lt j
  have hmem : M.col s ∈ fullRankShakenLattice p m k σ ε C :=
    hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨s, rfl⟩
  have hlt : lqNorm q (M.col s) < R' := (lqNorm_col_le_maxColLqNorm q M s).trans_lt hMR'
  have hne_v0 := hexcl M hM_basis hMR' s
  rw [lqSuccessiveMin_zero_fullRankShakenLattice hq hp hp3 hm hσ_box hσ_norm hR_ball hR'_gt
    hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt]
  rcases hball_lift (M.col s) hmem hlt with h0 | ⟨y, hyL, _, hy0, hyeq⟩ | ⟨r, hr | hr⟩
  · exact absurd h0 (hM_lin.ne_zero s)
  · have hy_mem : y ∈ shakenLattice p m σ ε := hyL
    have hy_lt : lqNorm q y < R' := (lqNorm_padLin hq y).symm.trans_lt (hyeq ▸ hlt)
    rw [hyeq, lqNorm_padLin hq, lqNorm_padLin hq]
    rcases hball y hy_mem hy_lt with rfl | ⟨j, hj | hj⟩ | hu | hu
    · exact absurd rfl hy0
    · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.1 (by rw [hyeq, hj]; congr 2; exact Fin.ext h0)
      rw [hj]; exact hv0_lt_vj j hj0
    · have hj0 : j.val ≠ 0 := fun h0 ↦
        hne_v0.2 (by rw [hyeq, hj, map_neg]; congr 3; exact Fin.ext h0)
      rw [hj, lqNorm_neg]; exact hv0_lt_vj j hj0
    · rw [hu]; exact hv0_lt_u
    · rw [hu, lqNorm_neg]; exact hv0_lt_u
  · rw [hr, lqNorm_extVec hq, abs_of_pos hC_pos, lqNorm_padLin hq]; exact hC_gt
  · rw [hr, lqNorm_neg, lqNorm_extVec hq, abs_of_pos hC_pos, lqNorm_padLin hq]; exact hC_gt

/-- Under the hypotheses of `fullRankShakenLattice_no_shortest_basis`, `fullRankShakenLattice` is
not $\ell^q$-standard. -/
theorem not_isLqStandard_fullRankShakenLattice {q p m k : ℕ} (hq : 1 ≤ q) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    {R R' ε C : ℝ}
    (hR_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ)
    (hR'_gt : (p : ℝ) < R') (hR'_le : R' ≤ R)
    (hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q)
    (hε_pos : 0 < ε) (hε_half : ε < (R' - (p : ℝ)) / 2)
    (hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q)
    (hε_tail1 : 2 * ε < (p : ℝ) / 2)
    (hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1)
    (hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C) (hC_lt : C < R') :
    ¬ IsLqStandard q (fullRankShakenLattice p m k σ ε C) := by
  have hC_pos : 0 < C := (lqNorm_nonneg _ _).trans_lt hC_gt
  have hpos : 0 < Module.finrank ℤ (fullRankShakenLattice p m k σ ε C) := by
    rw [finrank_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne']; omega
  exact not_isLqStandard_of_forall_isShortestBasis_gt hq hpos fun M hM ↦
    (fullRankShakenLattice_no_shortest_basis (k := k) hq hp hp3 hm hσ_box hσ_norm hσ_ne_pm1
      hR_ball hR'_gt hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p
      hC_gt hC_lt).2 M hM

/-- Existence of `ε, C > 0` such that no $\ell^{q'}$-minimal basis (`1 ≤ q'`) of
`fullRankShakenLattice p m k σ ε C` contains a shortest nonzero vector. -/
theorem fullRankShakenLattice_no_min_lq_basis {q p m : ℕ} (k : ℕ) {q' : ℝ} (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {σ : Fin (m - 1) → ℤ}
    (hσ_box : ∀ i, |(σ i : ℝ)| ≤ ((p : ℝ) - 1) / 2)
    (hσ_norm : lqNormMod q p (fun i ↦ (σ i : ℝ)) = ((p : ℝ) ^ q - 1) ^ (1 / (q : ℝ)))
    (hσ_ne_pm1 : ∀ i, σ i ≠ 1 ∧ σ i ≠ -1)
    {R : ℝ} (hR : (p : ℝ) < R)
    (hR_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ)
    (hsum_gt_p : (p : ℝ) < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {d : ℕ} (M : Matrix (Fin (m + 1 + k)) (Fin d) ℝ),
        IsMinLqBasis q q' M (fullRankShakenLattice p m k σ ε C) →
          ∀ s : Fin d,
            lqSuccessiveMin q (fullRankShakenLattice p m k σ ε C) 0 < lqNorm q (M.col s) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsum_pos : 0 < 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq'_pos : (0 : ℝ) < q' := lt_of_lt_of_le zero_lt_one hq'
  let R' : ℝ := min R (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ)))
  have hR'_gt : (p : ℝ) < R' := by
    refine lt_min hR (lt_of_pow_lt_pow_left₀ q (by positivity) ?_)
    calc (p : ℝ) ^ q < (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q :=
          by linarith [pow_pos (by positivity : (0 : ℝ) < (p : ℝ) / 2) q]
      _ = (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) ^ q := by
        rw [← Real.rpow_natCast (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) q,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hR'_le : R' ≤ R := min_le_left _ _
  have hR'_pow : R' ^ q ≤ (p : ℝ) ^ q + ((p : ℝ) / 2) ^ q := by
    have hle := min_le_right R (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ)))
    have hpow := pow_le_pow_left₀ (hp_pos.le.trans hR'_gt.le) hle q
    rw [← Real.rpow_natCast (((p : ℝ) ^ q + ((p : ℝ) / 2) ^ q) ^ (1 / (q : ℝ))) q,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hRp_q : 0 < R' ^ q - (p : ℝ) ^ q :=
    sub_pos.mpr (pow_lt_pow_left₀ hR'_gt hp_pos.le (by omega))
  have hRp_q' : 0 < R' ^ q' - (p : ℝ) ^ q' :=
    sub_pos.mpr (Real.rpow_lt_rpow hp_pos.le hR'_gt hq'_pos)
  let K : ℝ := max (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) (2 * (p : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let f : ℝ → ℝ := fun t ↦
    ((m + 1 + k : ℕ) : ℝ) * ((p : ℝ) ^ q + (K / (p : ℝ) * t) ^ q) ^ (q' / (q : ℝ))
  have hf_cont : Continuous f := by
    refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by positivity))
  have hf_zero : f 0 = ((m + 1 + k : ℕ) : ℝ) * (p : ℝ) ^ q' := by
    dsimp [f]
    rw [mul_zero, zero_pow (by omega), add_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, mul_div_cancel₀ _ hq_pos.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0))
    (R' ^ q' - (p : ℝ) ^ q') hRp_q'
  let B₀ : ℝ := (R' ^ q - (p : ℝ) ^ q) / (2 * (K / (p : ℝ)) ^ q)
  have hB₀_pos : 0 < B₀ := div_pos hRp_q (by positivity)
  let T₀ : ℝ := (p : ℝ) / (4 * max 2 ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)))
  have hT₀_pos : 0 < T₀ := div_pos hp_pos (by positivity)
  let ε : ℝ := min (min (min (min ((R' - (p : ℝ)) / 4) (δ / 2)) 1) B₀) T₀
  have hε_pos : 0 < ε :=
    lt_min (lt_min (lt_min (lt_min (by linarith) (by linarith)) zero_lt_one) hB₀_pos) hT₀_pos
  have hε_half : ε < (R' - (p : ℝ)) / 2 := by
    have : ε ≤ (R' - (p : ℝ)) / 4 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (min_le_left _ _)))
    linarith
  have hε_δ : ε < δ := by
    have : ε ≤ δ / 2 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (min_le_right _ _)))
    linarith
  have hε_le1 : ε ≤ 1 :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le_B₀ : ε ≤ B₀ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le_T₀ : ε ≤ T₀ := min_le_right _ _
  have hε_bound : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q <
      R' ^ q - (p : ℝ) ^ q := by
    have h1 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) / (p : ℝ) ≤ K / (p : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hp_pos.le
    have h2 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q ≤ (K / (p : ℝ)) ^ q := by
      rw [← div_pow]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hnum_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 := by
        nlinarith [show (0 : ℝ) ≤ (m - 1 : ℕ) from Nat.cast_nonneg _]
      exact pow_le_pow_left₀ (div_nonneg hnum_nn hp_pos.le) h1 q
    have h3 : ε ^ q ≤ ε := pow_le_of_le_one hε_pos.le hε_le1 (by omega)
    have h4 : (K / (p : ℝ)) ^ q * ε ≤ (R' ^ q - (p : ℝ) ^ q) / 2 := by
      have := mul_le_mul_of_nonneg_left hε_le_B₀ (by positivity : 0 ≤ (K / (p : ℝ)) ^ q)
      have hcancel : (K / (p : ℝ)) ^ q * B₀ = (R' ^ q - (p : ℝ) ^ q) / 2 := by
        dsimp [B₀]; field_simp
      linarith
    have h5 : (K / (p : ℝ)) ^ q * ε ^ q ≤ (K / (p : ℝ)) ^ q * ε :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1) ^ q / (p : ℝ) ^ q * ε ^ q ≤
        (K / (p : ℝ)) ^ q * ε ^ q :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hε_pos.le q)
    linarith
  have hM_pos : 0 < max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) := by
    positivity
  have hε_tail1 : 2 * ε < (p : ℝ) / 2 := by
    have hle : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε ≤
        (p : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hε_le_T₀ hM_pos.le
      have hcancel : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * T₀ =
          (p : ℝ) / 4 := by
        dsimp [T₀]; field_simp
      linarith
    have h2m : 2 * ε ≤ max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
    linarith
  have hε_tail2 : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε < (p : ℝ) / 2 := by
    have hle : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε ≤
        (p : ℝ) / 4 := by
      have := mul_le_mul_of_nonneg_left hε_le_T₀ hM_pos.le
      have hcancel : max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * T₀ =
          (p : ℝ) / 4 := by
        dsimp [T₀]; field_simp
      linarith
    have h2m : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε ≤
        max (2 : ℝ) ((2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ)) * ε :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
    linarith
  let C : ℝ := ((p : ℝ) ^ q + (2 * ε) ^ q) ^ (1 / (q : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hR'_ball : ∀ x ∈ amendedGridLattice p m σ, lqNorm q x < R' →
      x = 0 ∨ (∃ i : Fin m, x = Pi.single i (p : ℝ) ∨ x = -Pi.single i (p : ℝ)) ∨
        x = stageOneVec m σ ∨ x = -stageOneVec m σ :=
    fun x hx hlt ↦ hR_ball x hx (lt_of_lt_of_le hlt hR'_le)
  obtain ⟨-, hv_lt_R', hv0_lt_vj, -, -, -⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR'_gt hR'_ball hε_pos hε_half
      hε_bound hsum_gt_p
  have hC_gt : lqNorm q ((shakenBasis p m ε).col ⟨0, hm⟩) < C := by
    rw [lqNorm_shakenBasis_zero hq hm hε_pos.le]
    refine Real.rpow_lt_rpow (by positivity) ?_ (one_div_pos.mpr hq_pos)
    linarith [pow_lt_pow_left₀ (by linarith : ε < 2 * ε) hε_pos.le (by omega : q ≠ 0)]
  have hC_lt : C < R' := by
    let e0 : Fin 2 → ℝ := Pi.single 0 (p : ℝ)
    let e1 : Fin 2 → ℝ := Pi.single 1 (2 * ε)
    have hnorm_sum : lqNorm q (e0 + e1) = C := by
      have hpow : lqNorm q (e0 + e1) ^ q = (p : ℝ) ^ q + (2 * ε) ^ q := by
        rw [lqNorm_pow_eq_sum hq, Fin.sum_univ_two]
        simp [e0, e1, abs_of_pos hp_pos, abs_of_pos hε_pos]
      calc lqNorm q (e0 + e1)
          = (lqNorm q (e0 + e1) ^ q) ^ (1 / (q : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _),
              mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ = C := by rw [hpow]
    have htri : C ≤ (p : ℝ) + 2 * ε := by
      calc C = lqNorm q (e0 + e1) := hnorm_sum.symm
        _ ≤ lqNorm q e0 + lqNorm q e1 := lqNorm_add_le hq e0 e1
        _ = (p : ℝ) + 2 * ε := by
            rw [lqNorm_single hq, lqNorm_single hq, abs_of_pos hp_pos,
              abs_of_pos (by positivity : 0 < 2 * ε)]
    linarith
  obtain ⟨-, hball_lift, hmin_lift⟩ :=
    fullRankShakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR_ball hR'_gt hR'_le
      hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt
  obtain ⟨hexcl, -⟩ :=
    fullRankShakenLattice_no_shortest_basis hq hp hp3 hm hσ_box hσ_norm hσ_ne_pm1 hR_ball hR'_gt
      hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt
  obtain ⟨-, -, _, hv0_lt_u, hball, -⟩ :=
    shakenLattice_ball_and_shortest hq hp hp3 hm hσ_box hσ_norm hR'_gt hR'_ball hε_pos hε_half
      hε_bound hsum_gt_p
  refine ⟨ε, C, hε_pos, hC_pos, fun {d} M hM s ↦ ?_⟩
  obtain ⟨hM_basis, hM_min⟩ := (isMinLqBasis_iff q q' M _).mp hM
  obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M _).mp hM_basis
  rw [lqSuccessiveMin_zero_fullRankShakenLattice hq hp hp3 hm hσ_box hσ_norm hR_ball hR'_gt
    hR'_le hR'_pow hε_pos hε_half hε_bound hε_tail1 hε_tail2 hsum_gt_p hC_gt hC_lt]
  have hmem : M.col s ∈ fullRankShakenLattice p m k σ ε C :=
    hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨s, rfl⟩
  by_cases hMR' : maxColLqNorm q M < R'
  · have hne_v0 := hexcl M hM_basis hMR' s
    have hlt : lqNorm q (M.col s) < R' := (lqNorm_col_le_maxColLqNorm q M s).trans_lt hMR'
    rcases hball_lift (M.col s) hmem hlt with h0 | ⟨y, hyL, _, hy0, hyeq⟩ | ⟨r, hr | hr⟩
    · exact absurd h0 (hM_lin.ne_zero s)
    · have hy_lt : lqNorm q y < R' := (lqNorm_padLin hq y).symm.trans_lt (hyeq ▸ hlt)
      rw [hyeq, lqNorm_padLin hq, lqNorm_padLin hq]
      rcases hball y hyL hy_lt with rfl | ⟨j, hj | hj⟩ | hu | hu
      · exact absurd rfl hy0
      · have hj0 : j.val ≠ 0 := fun h0 ↦ hne_v0.1 (by rw [hyeq, hj]; congr 2; exact Fin.ext h0)
        rw [hj]; exact hv0_lt_vj j hj0
      · have hj0 : j.val ≠ 0 :=
          fun h0 ↦ hne_v0.2 (by rw [hyeq, hj, map_neg]; congr 3; exact Fin.ext h0)
        rw [hj, lqNorm_neg]; exact hv0_lt_vj j hj0
      · rw [hu]; exact hv0_lt_u
      · rw [hu, lqNorm_neg]; exact hv0_lt_u
    · rw [hr, lqNorm_extVec hq, abs_of_pos hC_pos, lqNorm_padLin hq]; exact hC_gt
    · rw [hr, lqNorm_neg, lqNorm_extVec hq, abs_of_pos hC_pos, lqNorm_padLin hq]; exact hC_gt
  · push Not at hMR'
    have hd_eq : d = m + 1 + k :=
      hM_basis.card_eq_finrank.trans (finrank_fullRankShakenLattice hp.pos hm σ ε hC_pos.ne')
    subst d
    obtain ⟨r₀, hr₀⟩ := exists_col_lqNorm_eq_maxColLqNorm q (by omega : 0 < m + 1 + k) M
    have hr₀_ge_R' : R' ≤ lqNorm q (M.col r₀) := hr₀ ▸ hMR'
    have hsum_M : R' ^ q' + ((m + k : ℕ) : ℝ) * (p : ℝ) ^ q' ≤
        ∑ j : Fin (m + 1 + k), lqNorm q (M.col j) ^ q' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      refine add_le_add (Real.rpow_le_rpow (hp_pos.le.trans hR'_gt.le) hr₀_ge_R' hq'_pos.le) ?_
      have herase_card : ((Finset.univ : Finset (Fin (m + 1 + k))).erase r₀).card = m + k := by
        simp [Finset.card_erase_of_mem]
      calc ((m + k : ℕ) : ℝ) * (p : ℝ) ^ q'
          = ∑ _ ∈ (Finset.univ : Finset (Fin (m + 1 + k))).erase r₀, (p : ℝ) ^ q' := by
            rw [Finset.sum_const, herase_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (m + 1 + k))).erase r₀, lqNorm q (M.col j) ^ q' := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hp_le_col : (p : ℝ) ≤ lqNorm q (M.col j) := by
              have hp_le_v0 :
                  (p : ℝ) ≤ lqNorm q (padLin m k ((shakenBasis p m ε).col ⟨0, hm⟩)) := by
                rw [lqNorm_padLin hq, lqNorm_shakenBasis_zero hq hm hε_pos.le]
                calc (p : ℝ) = ((p : ℝ) ^ q) ^ (1 / (q : ℝ)) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
                        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
                  _ ≤ ((p : ℝ) ^ q + ε ^ q) ^ (1 / (q : ℝ)) :=
                      Real.rpow_le_rpow (by positivity) (by linarith [pow_nonneg hε_pos.le q])
                        (by positivity)
              exact hp_le_v0.trans (hmin_lift (M.col j)
                (hM_span ▸ colSubmodule_def M ▸ Submodule.subset_span ⟨j, rfl⟩) (hM_lin.ne_zero j))
            exact Real.rpow_le_rpow hp_pos.le hp_le_col hq'_pos.le
    have hsum_alt :
        ∑ j : Fin (m + 1 + k), lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q' ≤
          f ε := by
      have hcol_le : ∀ j : Fin (m + 1 + k),
          lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q' ≤
            ((p : ℝ) ^ q + (K / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) := fun j ↦ by
        have hpow_le : lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q ≤
            (p : ℝ) ^ q + (K / (p : ℝ) * ε) ^ q := by
          by_cases hj : j.val < m
          · rw [fullRankLiftAltBasis_col_lt σ ε C hj, lqNorm_padLin hq, shakenAltBasis_col]
            split_ifs with hj0
            · have hlast_nn : 0 ≤ (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε :=
                mul_nonneg (div_nonneg hsum_pos.le hp_pos.le) hε_pos.le
              rw [lqNorm_snoc_pow hq, init_shakenUVec,
                lqNorm_stageOneVec hq hp3 hm hσ_box hσ_norm, last_shakenUVec,
                abs_of_nonneg hlast_nn]
              have hsum_le : 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 ≤ K := by
                have h1 : ∑ i : Fin (m - 1), (σ i : ℝ) ≤
                    ((m - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by
                  calc ∑ i : Fin (m - 1), (σ i : ℝ)
                      ≤ ∑ _ : Fin (m - 1), (((p : ℝ) - 1) / 2) :=
                        Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hσ_box i)
                    _ = ((m - 1 : ℕ) : ℝ) * (((p : ℝ) - 1) / 2) := by simp
                have h2 : 2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1 ≤
                    ((m - 1 : ℕ) : ℝ) * ((p : ℝ) - 1) + 1 := by linarith
                exact h2.trans (le_max_left _ _)
              have hcoeff : (2 * (∑ i : Fin (m - 1), (σ i : ℝ)) + 1) / (p : ℝ) * ε ≤
                  K / (p : ℝ) * ε :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_le hp_pos.le) hε_pos.le
              linarith [pow_le_pow_left₀ hlast_nn hcoeff q]
            · rw [lqNorm_shakenBasis_of_ne_zero hq hε_pos.le hj0, ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
              have hcoeff : 2 * ε ≤ K / (p : ℝ) * ε := by
                have h2p : 2 ≤ K / (p : ℝ) := by
                  rw [le_div_iff₀ hp_pos]; exact le_max_right _ _
                nlinarith
              linarith [pow_le_pow_left₀ (by positivity) hcoeff q]
          · rw [fullRankLiftAltBasis_col_ge σ ε C hj, lqNorm_extVec hq, abs_of_pos hC_pos,
              ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            have hcoeff : 2 * ε ≤ K / (p : ℝ) * ε := by
              have h2p : 2 ≤ K / (p : ℝ) := by
                rw [le_div_iff₀ hp_pos]; exact le_max_right _ _
              nlinarith
            linarith [pow_le_pow_left₀ (by positivity) hcoeff q]
        calc lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q'
            = (lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q) ^ (q' / (q : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (lqNorm_nonneg _ _),
                mul_div_cancel₀ _ hq_pos.ne']
          _ ≤ ((p : ℝ) ^ q + (K / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (lqNorm_nonneg _ _) q) hpow_le (by positivity)
      calc ∑ j : Fin (m + 1 + k), lqNorm q ((fullRankLiftAltBasis p m k σ ε C).col j) ^ q'
          ≤ ∑ _ : Fin (m + 1 + k), ((p : ℝ) ^ q + (K / (p : ℝ) * ε) ^ q) ^ (q' / (q : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ hcol_le j
        _ = f ε := by simp [f]
    have hf_lt : f ε < R' ^ q' + ((m + k : ℕ) : ℝ) * (p : ℝ) ^ q' := by
      have hdist : |f ε - f 0| < R' ^ q' - (p : ℝ) ^ q' := by
        simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ)
      have hsub : f ε - f 0 < R' ^ q' - (p : ℝ) ^ q' := (le_abs_self _).trans_lt hdist
      have hcast : ((m + 1 + k : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hf_zero, hcast] at hsub; linarith
    have hle_alt := ((isMinLqBasis_iff_sum_rpow_le hq'_pos M _).mp hM).2
      (fullRankLiftAltBasis p m k σ ε C)
      (isLatticeBasis_fullRankLiftAltBasis hp.pos hm σ ε hC_pos.ne')
    linarith

end Papers.arxiv_2305_19777
