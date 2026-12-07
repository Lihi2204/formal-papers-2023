module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v3),
   https://arxiv.org/abs/2310.19809v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.CircularConvolution

/-!
# Boundary Conditions, Multi-Channel 2D Convolutions, and LayerNorm (`arXiv:2310.19809v3`)

This module formalizes the discrete 2D multi-channel grid and convolution primitives for
Juncai He, Xinliang Liu, and Jinchao Xu,
*MgNO: Efficient Parameterization of Linear Operators via Multigrid* (`arXiv:2310.19809v3`):

## Main declarations

- **Boundary conditions and 2D grids**:
  `Papers.arxiv_2310_19809.BoundaryCond` (`dirichlet`, `neumann`, `periodic`),
  `Papers.arxiv_2310_19809.Grid2D`,
  `Papers.arxiv_2310_19809.grid2DInner`,
  `Papers.arxiv_2310_19809.padGrid2D`.
- **Multi-channel 2D convolutions and exact adjointness**:
  `Papers.arxiv_2310_19809.Kernel2D`,
  `Papers.arxiv_2310_19809.conv2D`,
  `Papers.arxiv_2310_19809.conv2DLM`,
  `Papers.arxiv_2310_19809.conv2DStride2`,
  `Papers.arxiv_2310_19809.convTranspose2DStride2`,
  `Papers.arxiv_2310_19809.kernelChannelTranspose`,
  `Papers.arxiv_2310_19809.grid2DInner_conv2DStride2_eq`,
  `Papers.arxiv_2310_19809.grid2DInner_conv2DStride2_dirichlet_eq`,
  `Papers.arxiv_2310_19809.conv2D_periodic_circShift2D`.
- **Channelwise LayerNorm and complexity counts**:
  `Papers.arxiv_2310_19809.layerNormGrid2D`,
  `Papers.arxiv_2310_19809.kernel2DParams`,
  `Papers.arxiv_2310_19809.conv2DFlops`,
  `Papers.arxiv_2310_19809.conv2DStride2Flops`.

## Source correspondence

- `NOwNeuron.tex` (Section 3.1--3.2) and `Appendix_Approx.tex`
  (`\label{alg:mgnet}`, Section C).
-/

public section

namespace Papers.arxiv_2310_19809

/-! ### 1. Boundary Conditions and Multi-Channel 2D Grid Arrays -/

section GridAndPadding

/-- Discretization boundary conditions on 2D grids (`dirichlet`, `neumann`, `periodic`). -/
inductive BoundaryCond : Type
  | dirichlet
  | neumann
  | periodic
  deriving DecidableEq, Repr

/-- Multi-channel 2D grid array on `Fin h × Fin w` with `c` channels (`ℝ^{h × w × c}`). -/
abbrev Grid2D (h w c : ℕ) : Type := Fin h × Fin w → Fin c → ℝ

/-- Frobenius inner product on `Grid2D h w c`. -/
def grid2DInner {h w c : ℕ} (u v : Grid2D h w c) : ℝ :=
  ∑ i : Fin h, ∑ j : Fin w, ∑ k : Fin c, u (i, j) k * v (i, j) k

theorem grid2DInner_def {h w c : ℕ} (u v : Grid2D h w c) :
    grid2DInner u v = ∑ i : Fin h, ∑ j : Fin w, ∑ k : Fin c, u (i, j) k * v (i, j) k := by
  unfold grid2DInner
  rfl

theorem grid2DInner_symm {h w c : ℕ} (u v : Grid2D h w c) :
    grid2DInner u v = grid2DInner v u := by
  simp only [grid2DInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem grid2DInner_self_nonneg {h w c : ℕ} (u : Grid2D h w c) : 0 ≤ grid2DInner u u := by
  rw [grid2DInner_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _

theorem grid2DInner_add_left {h w c : ℕ} (u₁ u₂ v : Grid2D h w c) :
    grid2DInner (u₁ + u₂) v = grid2DInner u₁ v + grid2DInner u₂ v := by
  simp only [grid2DInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem grid2DInner_smul_left {h w c : ℕ} (a : ℝ) (u v : Grid2D h w c) :
    grid2DInner (a • u) v = a * grid2DInner u v := by
  simp only [grid2DInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Extensionality for `Grid2D h w c` via Frobenius inner products against all test grids. -/
theorem grid2D_eq_of_grid2DInner_eq {h w c : ℕ} {v₁ v₂ : Grid2D h w c}
    (hinner : ∀ u : Grid2D h w c, grid2DInner u v₁ = grid2DInner u v₂) : v₁ = v₂ := by
  ext ⟨i, j⟩ k
  let δ : Grid2D h w c := fun p ch ↦ if p.1 = i ∧ p.2 = j ∧ ch = k then 1 else 0
  have hδ := hinner δ
  have eval_δ : ∀ v : Grid2D h w c, grid2DInner δ v = v (i, j) k := fun v ↦ by
    rw [grid2DInner_def, Finset.sum_eq_single i, Finset.sum_eq_single j, Finset.sum_eq_single k]
    · simp [δ]
    · intro k' _ hk'; simp [δ, hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; simp [δ, hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
      simp [δ, hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [eval_δ v₁, eval_δ v₂] at hδ
  exact hδ

/-- Maps an integer coordinate `r : ℤ` on a 1D axis of length `n : ℕ` to an in-bounds `Fin n`
index under boundary condition `bc` (`none` outside `[0, n)` for `.dirichlet` or when `n = 0`). -/
def padCoord? (bc : BoundaryCond) (n : ℕ) (r : ℤ) : Option (Fin n) :=
  match bc with
  | .dirichlet =>
      if hr : 0 ≤ r ∧ r < n then some ⟨r.toNat, by omega⟩ else none
  | .neumann =>
      if hn : n = 0 then none
      else
        let rr : ℕ := (r % (2 * n : ℤ)).toNat
        let r' : ℕ := if rr < n then rr else 2 * n - 1 - rr
        have hr' : r' < n := by
          dsimp [r', rr]
          have hpos : (0 : ℤ) < 2 * n := by omega
          have h1 := Int.emod_nonneg r hpos.ne'
          have h2 := Int.emod_lt_of_pos r hpos
          split_ifs <;> omega
        some ⟨r', hr'⟩
  | .periodic =>
      if hn : n = 0 then none
      else
        have hr' : (r % (n : ℤ)).toNat < n := by
          have hpos : (0 : ℤ) < n := by omega
          have h1 := Int.emod_nonneg r hpos.ne'
          have h2 := Int.emod_lt_of_pos r hpos
          omega
        some ⟨(r % (n : ℤ)).toNat, hr'⟩

theorem padCoord?_dirichlet_eq_some {n : ℕ} (r : ℤ) (i : Fin n) :
    padCoord? .dirichlet n r = some i ↔ r = (i.1 : ℤ) := by
  unfold padCoord?
  dsimp only
  split_ifs with hr
  · constructor
    · intro h
      have hv := congrArg Fin.val (Option.some.inj h)
      dsimp only at hv
      omega
    · intro h
      subst h
      simp
  · constructor
    · intro h; cases h
    · intro h; subst h; exfalso; exact hr ⟨by positivity, by exact_mod_cast i.isLt⟩

theorem padCoord?_interior (bc : BoundaryCond) {n : ℕ} (i : Fin n) :
    padCoord? bc n (i.1 : ℤ) = some i := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt i.pos
  unfold padCoord?
  cases bc with
  | dirichlet =>
      simp only [Int.natCast_nonneg, Nat.cast_lt, i.isLt, and_self,
        ↓reduceDIte, Int.toNat_natCast, Fin.eta]
  | neumann =>
      simp only [hn0, ↓reduceDIte]
      have hrm : ((i.1 : ℤ) % (2 * n : ℤ)).toNat = i.1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      simp [hrm, i.isLt]
  | periodic =>
      simp only [hn0, ↓reduceDIte]
      have hrm : ((i.1 : ℤ) % (n : ℤ)).toNat = i.1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      simp [hrm]

/-- Padded 2D grid evaluation at integer coordinates `(r, s) : ℤ × ℤ` under `bc`:
zero padding for `dirichlet`, period-`2n` symmetric reflection for `neumann`, and modular
wrap-around for `periodic`. -/
def padGrid2D (bc : BoundaryCond) {h w c : ℕ} (u : Grid2D h w c) (r s : ℤ) (k : Fin c) : ℝ :=
  match padCoord? bc h r, padCoord? bc w s with
  | some i, some j => u (i, j) k
  | _, _ => 0

theorem padGrid2D_dirichlet_eq {h w c : ℕ} (u : Grid2D h w c) (r s : ℤ) (k : Fin c) :
    padGrid2D .dirichlet u r s k =
      if hr : 0 ≤ r ∧ r < h then
        if hs : 0 ≤ s ∧ s < w then u (⟨r.toNat, by omega⟩, ⟨s.toNat, by omega⟩) k else 0
      else 0 := by
  unfold padGrid2D padCoord?
  dsimp only
  split_ifs <;> rfl

theorem padGrid2D_eq_sum_padCoord? (bc : BoundaryCond) {h w c : ℕ} (u : Grid2D h w c)
    (r s : ℤ) (k : Fin c) :
    padGrid2D bc u r s k =
      ∑ i : Fin h, ∑ j : Fin w,
        if padCoord? bc h r = some i ∧ padCoord? bc w s = some j then u (i, j) k else 0 := by
  unfold padGrid2D
  cases hr : padCoord? bc h r with
  | none => simp
  | some i₀ =>
      cases hs : padCoord? bc w s with
      | none => simp
      | some j₀ =>
          simp only [Option.some.injEq]
          rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ ?_; simp [Ne.symm hi']
          · intro hi; exact absurd (Finset.mem_univ i₀) hi

@[simp]
theorem padGrid2D_zero (bc : BoundaryCond) {h w c : ℕ} (r s : ℤ) (k : Fin c) :
    padGrid2D bc (0 : Grid2D h w c) r s k = 0 := by
  unfold padGrid2D
  cases padCoord? bc h r <;> cases padCoord? bc w s <;> simp

@[simp]
theorem padGrid2D_add (bc : BoundaryCond) {h w c : ℕ} (u v : Grid2D h w c) (r s : ℤ) (k : Fin c) :
    padGrid2D bc (u + v) r s k = padGrid2D bc u r s k + padGrid2D bc v r s k := by
  unfold padGrid2D
  cases padCoord? bc h r <;> cases padCoord? bc w s <;> simp

@[simp]
theorem padGrid2D_smul (bc : BoundaryCond) {h w c : ℕ} (a : ℝ) (u : Grid2D h w c)
    (r s : ℤ) (k : Fin c) :
    padGrid2D bc (a • u) r s k = a * padGrid2D bc u r s k := by
  unfold padGrid2D
  cases padCoord? bc h r <;> cases padCoord? bc w s <;> simp

theorem padGrid2D_interior (bc : BoundaryCond) {h w c : ℕ} (u : Grid2D h w c)
    (i : Fin h) (j : Fin w) (k : Fin c) :
    padGrid2D bc u (i.1 : ℤ) (j.1 : ℤ) k = u (i, j) k := by
  unfold padGrid2D
  rw [padCoord?_interior, padCoord?_interior]

theorem padGrid2D_periodic_shift {h w c : ℕ} (u : Grid2D h w c) (s : Fin h × Fin w)
    (r t : ℤ) (k : Fin c) :
    padGrid2D .periodic (fun p ch ↦ Matrix.circShift2D s (fun q ↦ u q ch) p) r t k =
      padGrid2D .periodic u (r - (s.1.1 : ℤ)) (t - (s.2.1 : ℤ)) k := by
  have hh0 : h ≠ 0 := Nat.ne_of_gt s.1.pos
  have hw0 : w ≠ 0 := Nat.ne_of_gt s.2.pos
  unfold padGrid2D padCoord?
  simp only [hh0, ↓reduceDIte, hw0, Matrix.circShift2D_apply]
  have hr_eq :
      (⟨(r % (h : ℤ)).toNat, by
          have hpos : (0 : ℤ) < h := by omega
          have h1 := Int.emod_nonneg r hpos.ne'
          have h2 := Int.emod_lt_of_pos r hpos
          omega⟩ - s.1 : Fin h).1 =
        ((r - (s.1.1 : ℤ)) % (h : ℤ)).toNat := by
    have hr_nn : 0 ≤ r % (h : ℤ) := Int.emod_nonneg r (by omega)
    have hr_lt : r % (h : ℤ) < (h : ℤ) := Int.emod_lt_of_pos r (by omega)
    have hrs_nn : 0 ≤ (r - (s.1.1 : ℤ)) % (h : ℤ) := Int.emod_nonneg _ (by omega)
    have hsub_fin : (⟨(r % (h : ℤ)).toNat, by omega⟩ - s.1 : Fin h).1 =
        ((r % (h : ℤ)).toNat + (h - s.1.1)) % h := by
      simp only [Fin.sub_def]
      rw [Nat.add_comm]
    rw [hsub_fin, ← Int.ofNat_inj, Int.toNat_of_nonneg hrs_nn]
    push_cast
    rw [Int.toNat_of_nonneg hr_nn,
      Nat.cast_sub s.1.isLt.le, show r % (h : ℤ) + ((h : ℤ) - (s.1.1 : ℤ)) =
        (r % (h : ℤ) - (s.1.1 : ℤ)) + (h : ℤ) by ring,
      Int.add_emod_right, Int.emod_sub_emod]
  have hs_eq :
      (⟨(t % (w : ℤ)).toNat, by
          have hpos : (0 : ℤ) < w := by omega
          have h1 := Int.emod_nonneg t hpos.ne'
          have h2 := Int.emod_lt_of_pos t hpos
          omega⟩ - s.2 : Fin w).1 =
        ((t - (s.2.1 : ℤ)) % (w : ℤ)).toNat := by
    have ht_nn : 0 ≤ t % (w : ℤ) := Int.emod_nonneg t (by omega)
    have ht_lt : t % (w : ℤ) < (w : ℤ) := Int.emod_lt_of_pos t (by omega)
    have hts_nn : 0 ≤ (t - (s.2.1 : ℤ)) % (w : ℤ) := Int.emod_nonneg _ (by omega)
    have hsub_fin : (⟨(t % (w : ℤ)).toNat, by omega⟩ - s.2 : Fin w).1 =
        ((t % (w : ℤ)).toNat + (w - s.2.1)) % w := by
      simp only [Fin.sub_def]
      rw [Nat.add_comm]
    rw [hsub_fin, ← Int.ofNat_inj, Int.toNat_of_nonneg hts_nn]
    push_cast
    rw [Int.toNat_of_nonneg ht_nn,
      Nat.cast_sub s.2.isLt.le, show t % (w : ℤ) + ((w : ℤ) - (s.2.1 : ℤ)) =
        (t % (w : ℤ) - (s.2.1 : ℤ)) + (w : ℤ) by ring,
      Int.add_emod_right, Int.emod_sub_emod]
  congr 1
  ext <;> [exact hr_eq; exact hs_eq]

/-- Pointwise reflection formula for `padGrid2D .neumann` on nonempty grids (`0 < h`, `0 < w`). -/
theorem padGrid2D_neumann_eq {h w c : ℕ} (hh : 0 < h) (hw : 0 < w)
    (u : Grid2D h w c) (r s : ℤ) (k : Fin c) :
    padGrid2D .neumann u r s k =
      let rr : ℕ := (r % (2 * h : ℤ)).toNat
      let r' : ℕ := if rr < h then rr else 2 * h - 1 - rr
      let ss : ℕ := (s % (2 * w : ℤ)).toNat
      let s' : ℕ := if ss < w then ss else 2 * w - 1 - ss
      u (⟨r', by dsimp [r', rr]; split_ifs <;> omega⟩,
         ⟨s', by dsimp [s', ss]; split_ifs <;> omega⟩) k := by
  unfold padGrid2D padCoord?
  simp [Nat.ne_of_gt hh, Nat.ne_of_gt hw]

end GridAndPadding

/-! ### 2. Multi-Channel 2D Convolutions, Adjointness, and Shift Equivariance -/

section Convolution2D

/-- Multi-channel 2D convolution kernel of spatial size `kh × kw` mapping `cin` input channels to
`cout` output channels. -/
abbrev Kernel2D (kh kw cout cin : ℕ) : Type :=
  Fin kh → Fin kw → Fin cout → Fin cin → ℝ

/-- Same-size `3 × 3` padded 2D multi-channel convolution with kernel `K : Kernel2D 3 3 cout cin`,
padding `1` according to `bc`:
`(conv2D bc K u) (i, j) coutIdx = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin cin,
  K a b coutIdx k * padGrid2D bc u (i + a - 1) (j + b - 1) k`. -/
def conv2D (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (u : Grid2D h w cin) : Grid2D h w cout :=
  fun (i, j) o ↦
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin cin,
      K a b o k * padGrid2D bc u ((i.1 : ℤ) + (a.1 : ℤ) - 1) ((j.1 : ℤ) + (b.1 : ℤ) - 1) k

theorem conv2D_def (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (u : Grid2D h w cin) :
    conv2D bc K u = fun (i, j) o ↦
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin cin,
        K a b o k * padGrid2D bc u ((i.1 : ℤ) + (a.1 : ℤ) - 1) ((j.1 : ℤ) + (b.1 : ℤ) - 1) k := by
  unfold conv2D
  rfl

@[simp]
theorem conv2D_apply (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (u : Grid2D h w cin) (i : Fin h) (j : Fin w) (o : Fin cout) :
    conv2D bc K u (i, j) o =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin cin,
        K a b o k * padGrid2D bc u ((i.1 : ℤ) + (a.1 : ℤ) - 1) ((j.1 : ℤ) + (b.1 : ℤ) - 1) k := by
  unfold conv2D
  rfl

@[simp]
theorem conv2D_zero_grid (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin) :
    conv2D bc K (0 : Grid2D h w cin) = 0 := by
  ext ⟨i, j⟩ o
  simp

theorem conv2D_add_grid (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (u v : Grid2D h w cin) :
    conv2D bc K (u + v) = conv2D bc K u + conv2D bc K v := by
  ext ⟨i, j⟩ o
  simp [conv2D_apply, mul_add, Finset.sum_add_distrib]

theorem conv2D_smul_grid (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (c : ℝ) (u : Grid2D h w cin) :
    conv2D bc K (c • u) = c • conv2D bc K u := by
  ext ⟨i, j⟩ o
  simp only [conv2D_apply, padGrid2D_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Linear map packaging `conv2D bc K` between 2D multi-channel grid spaces. -/
noncomputable def conv2DLM (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin) :
    Grid2D h w cin →ₗ[ℝ] Grid2D h w cout where
  toFun := conv2D bc K
  map_add' := conv2D_add_grid bc K
  map_smul' := conv2D_smul_grid bc K

@[simp]
theorem conv2DLM_apply (bc : BoundaryCond) {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (u : Grid2D h w cin) :
    conv2DLM (h := h) (w := w) bc K u = conv2D bc K u := by
  unfold conv2DLM
  rfl

/-- Periodic `conv2D` commutes with 2D circular shifts `Matrix.circShift2D`. -/
theorem conv2D_periodic_circShift2D {h w cout cin : ℕ} (K : Kernel2D 3 3 cout cin)
    (s : Fin h × Fin w) (u : Grid2D h w cin) (i : Fin h) (j : Fin w) (o : Fin cout) :
    conv2D .periodic K (fun p k ↦ Matrix.circShift2D s (fun q ↦ u q k) p) (i, j) o =
      Matrix.circShift2D s (fun q ↦ conv2D .periodic K u q o) (i, j) := by
  have hh0 : h ≠ 0 := Nat.ne_of_gt i.pos
  have hw0 : w ≠ 0 := Nat.ne_of_gt j.pos
  simp only [conv2D_apply, Matrix.circShift2D_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hshift := padGrid2D_periodic_shift u s
    ((i.1 : ℤ) + (a.1 : ℤ) - 1) ((j.1 : ℤ) + (b.1 : ℤ) - 1) k
  simp only [Matrix.circShift2D_apply] at hshift
  rw [hshift]
  unfold padGrid2D padCoord?
  simp only [hh0, ↓reduceDIte, hw0]
  have hrm :
      (((i.1 : ℤ) + (a.1 : ℤ) - 1 - (s.1.1 : ℤ)) % (h : ℤ)).toNat =
        ((((i - s.1).1 : ℤ) + (a.1 : ℤ) - 1) % (h : ℤ)).toNat := by
    have his : ((i - s.1).1 : ℤ) % (h : ℤ) = ((i.1 : ℤ) - (s.1.1 : ℤ)) % (h : ℤ) := by
      have hsub : (i - s.1).1 = (i.1 + (h - s.1.1)) % h := by
        simp only [Fin.sub_def]
        rw [Nat.add_comm]
      rw [hsub, Int.natCast_emod, Nat.cast_add, Nat.cast_sub s.1.isLt.le,
        show (i.1 : ℤ) + ((h : ℤ) - (s.1.1 : ℤ)) = ((i.1 : ℤ) - (s.1.1 : ℤ)) + (h : ℤ) by ring,
        Int.add_emod_right, Int.emod_emod]
    have hmod :
        ((i.1 : ℤ) + (a.1 : ℤ) - 1 - (s.1.1 : ℤ)) % (h : ℤ) =
          (((i - s.1).1 : ℤ) + (a.1 : ℤ) - 1) % (h : ℤ) := by
      rw [show (i.1 : ℤ) + (a.1 : ℤ) - 1 - (s.1.1 : ℤ) =
        ((i.1 : ℤ) - (s.1.1 : ℤ)) + ((a.1 : ℤ) - 1) by ring,
        show ((i - s.1).1 : ℤ) + (a.1 : ℤ) - 1 =
          ((i - s.1).1 : ℤ) + ((a.1 : ℤ) - 1) by ring,
        Int.add_emod ((i.1 : ℤ) - (s.1.1 : ℤ)),
        Int.add_emod ((i - s.1).1 : ℤ), his]
    rw [hmod]
  have hsm :
      (((j.1 : ℤ) + (b.1 : ℤ) - 1 - (s.2.1 : ℤ)) % (w : ℤ)).toNat =
        ((((j - s.2).1 : ℤ) + (b.1 : ℤ) - 1) % (w : ℤ)).toNat := by
    have hjs : ((j - s.2).1 : ℤ) % (w : ℤ) = ((j.1 : ℤ) - (s.2.1 : ℤ)) % (w : ℤ) := by
      have hsub : (j - s.2).1 = (j.1 + (w - s.2.1)) % w := by
        simp only [Fin.sub_def]
        rw [Nat.add_comm]
      rw [hsub, Int.natCast_emod, Nat.cast_add, Nat.cast_sub s.2.isLt.le,
        show (j.1 : ℤ) + ((w : ℤ) - (s.2.1 : ℤ)) = ((j.1 : ℤ) - (s.2.1 : ℤ)) + (w : ℤ) by ring,
        Int.add_emod_right, Int.emod_emod]
    have hmod :
        ((j.1 : ℤ) + (b.1 : ℤ) - 1 - (s.2.1 : ℤ)) % (w : ℤ) =
          (((j - s.2).1 : ℤ) + (b.1 : ℤ) - 1) % (w : ℤ) := by
      rw [show (j.1 : ℤ) + (b.1 : ℤ) - 1 - (s.2.1 : ℤ) =
        ((j.1 : ℤ) - (s.2.1 : ℤ)) + ((b.1 : ℤ) - 1) by ring,
        show ((j - s.2).1 : ℤ) + (b.1 : ℤ) - 1 =
          ((j - s.2).1 : ℤ) + ((b.1 : ℤ) - 1) by ring,
        Int.add_emod ((j.1 : ℤ) - (s.2.1 : ℤ)),
        Int.add_emod ((j - s.2).1 : ℤ), hjs]
    rw [hmod]
  congr 1
  ext <;> [exact hrm; exact hsm]

/-- Stride-2 `kh × kw` multi-channel restriction convolution with zero, symmetric, or periodic
padding `pad : ℕ`, outputting on `Fin hc × Fin wc` from `Fin hf × Fin wf`. -/
def conv2DStride2 (bc : BoundaryCond) (pad : ℕ) {kh kw hf wf : ℕ} (hc wc : ℕ) {cout cin : ℕ}
    (K : Kernel2D kh kw cout cin) (u : Grid2D hf wf cin) : Grid2D hc wc cout :=
  fun (i, j) o ↦
    ∑ a : Fin kh, ∑ b : Fin kw, ∑ k : Fin cin,
      K a b o k * padGrid2D bc u
        ((2 * i.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ)) ((2 * j.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) k

@[simp]
theorem conv2DStride2_apply (bc : BoundaryCond) (pad : ℕ) {kh kw hf wf : ℕ} (hc wc : ℕ)
    {cout cin : ℕ} (K : Kernel2D kh kw cout cin) (u : Grid2D hf wf cin)
    (i : Fin hc) (j : Fin wc) (o : Fin cout) :
    conv2DStride2 bc pad hc wc K u (i, j) o =
      ∑ a : Fin kh, ∑ b : Fin kw, ∑ k : Fin cin,
        K a b o k * padGrid2D bc u
          ((2 * i.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ))
          ((2 * j.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) k := by
  unfold conv2DStride2
  rfl

theorem conv2DStride2_add (bc : BoundaryCond) (pad : ℕ) {kh kw hf wf : ℕ} (hc wc : ℕ)
    {cout cin : ℕ} (K : Kernel2D kh kw cout cin) (u v : Grid2D hf wf cin) :
    conv2DStride2 bc pad hc wc K (u + v) =
      conv2DStride2 bc pad hc wc K u + conv2DStride2 bc pad hc wc K v := by
  ext ⟨i, j⟩ o
  simp [conv2DStride2_apply, mul_add, Finset.sum_add_distrib]

theorem conv2DStride2_smul (bc : BoundaryCond) (pad : ℕ) {kh kw hf wf : ℕ} (hc wc : ℕ)
    {cout cin : ℕ} (K : Kernel2D kh kw cout cin) (c : ℝ) (u : Grid2D hf wf cin) :
    conv2DStride2 bc pad hc wc K (c • u) = c • conv2DStride2 bc pad hc wc K u := by
  ext ⟨i, j⟩ o
  simp only [conv2DStride2_apply, padGrid2D_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact stride-2 transposed convolution under boundary condition `bc`: Frobenius-adjoint
scatter of `K` relative to `conv2DStride2 bc pad` across Dirichlet, Neumann, and periodic BCs. -/
def convTranspose2DStride2 (bc : BoundaryCond) (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) (v : Grid2D hc wc cin) :
    Grid2D hf wf cout :=
  fun (i, j) o ↦
    ∑ ic : Fin hc, ∑ jc : Fin wc, ∑ a : Fin kh, ∑ b : Fin kw, ∑ k : Fin cin,
      if padCoord? bc hf ((2 * ic.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ)) = some i ∧
         padCoord? bc wf ((2 * jc.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) = some j then
        K a b o k * v (ic, jc) k
      else 0

theorem convTranspose2DStride2_apply (bc : BoundaryCond) (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) (v : Grid2D hc wc cin)
    (i : Fin hf) (j : Fin wf) (o : Fin cout) :
    convTranspose2DStride2 bc pad hf wf K v (i, j) o =
      ∑ ic : Fin hc, ∑ jc : Fin wc, ∑ a : Fin kh, ∑ b : Fin kw, ∑ k : Fin cin,
        if padCoord? bc hf ((2 * ic.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ)) = some i ∧
           padCoord? bc wf ((2 * jc.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) = some j then
          K a b o k * v (ic, jc) k
        else 0 := by
  unfold convTranspose2DStride2
  rfl

/-- Explicit scatter formula for Dirichlet-padded `convTranspose2DStride2 .dirichlet`. -/
@[simp]
theorem convTranspose2DStride2_dirichlet_apply (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) (v : Grid2D hc wc cin)
    (i : Fin hf) (j : Fin wf) (o : Fin cout) :
    convTranspose2DStride2 .dirichlet pad hf wf K v (i, j) o =
      ∑ ic : Fin hc, ∑ jc : Fin wc, ∑ k : Fin cin,
        let r : ℤ := (i.1 : ℤ) + (pad : ℤ) - (2 * ic.1 : ℤ)
        let s : ℤ := (j.1 : ℤ) + (pad : ℤ) - (2 * jc.1 : ℤ)
        if hr : 0 ≤ r ∧ r < kh then
          if hs : 0 ≤ s ∧ s < kw then
            K ⟨r.toNat, by omega⟩ ⟨s.toNat, by omega⟩ o k * v (ic, jc) k
          else 0
        else 0 := by
  rw [convTranspose2DStride2_apply]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦ ?_
  dsimp only
  simp only [padCoord?_dirichlet_eq_some]
  by_cases hr : 0 ≤ (i.1 : ℤ) + (pad : ℤ) - (2 * ic.1 : ℤ) ∧
      (i.1 : ℤ) + (pad : ℤ) - (2 * ic.1 : ℤ) < kh
  · by_cases hs : 0 ≤ (j.1 : ℤ) + (pad : ℤ) - (2 * jc.1 : ℤ) ∧
        (j.1 : ℤ) + (pad : ℤ) - (2 * jc.1 : ℤ) < kw
    · let a₀ : Fin kh := ⟨((i.1 : ℤ) + (pad : ℤ) - (2 * ic.1 : ℤ)).toNat, by omega⟩
      let b₀ : Fin kw := ⟨((j.1 : ℤ) + (pad : ℤ) - (2 * jc.1 : ℤ)).toNat, by omega⟩
      rw [Finset.sum_eq_single a₀, Finset.sum_eq_single b₀]
      · have hcond : (2 * ic.1 : ℤ) + (a₀.1 : ℤ) - (pad : ℤ) = (i.1 : ℤ) ∧
            (2 * jc.1 : ℤ) + (b₀.1 : ℤ) - (pad : ℤ) = (j.1 : ℤ) := by
          dsimp [a₀, b₀]; constructor <;> omega
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcond hn, dite_eq_left hr, dite_eq_left hs]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hcond ↦ ?_
        exfalso; apply hb'; ext; have h2 := hcond.2; dsimp [b₀] at *; omega
      · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        refine ite_eq_right_iff.mpr fun hcond ↦ ?_
        exfalso; apply ha'; ext; have h1 := hcond.1; dsimp [a₀] at *; omega
      · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀
    · refine Eq.trans (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hcond ↦ False.elim (hs (by omega)))
        (Finset.sum_eq_zero fun k _ ↦ by rw [dite_eq_left hr, dite_eq_right hs]).symm
  · refine Eq.trans (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hcond ↦ False.elim (hr (by omega)))
      (Finset.sum_eq_zero fun k _ ↦ by rw [dite_eq_right hr]).symm

theorem convTranspose2DStride2_add (bc : BoundaryCond) (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) (u v : Grid2D hc wc cin) :
    convTranspose2DStride2 bc pad hf wf K (u + v) =
      convTranspose2DStride2 bc pad hf wf K u + convTranspose2DStride2 bc pad hf wf K v := by
  ext ⟨i, j⟩ o
  simp only [convTranspose2DStride2_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

theorem convTranspose2DStride2_smul (bc : BoundaryCond) (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) (c : ℝ) (u : Grid2D hc wc cin) :
    convTranspose2DStride2 bc pad hf wf K (c • u) =
      c • convTranspose2DStride2 bc pad hf wf K u := by
  ext ⟨i, j⟩ o
  simp only [convTranspose2DStride2_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Transpose a multi-channel kernel across output and input channels:
`(kernelChannelTranspose K) a b i o = K a b o i`. -/
def kernelChannelTranspose {kh kw cout cin : ℕ} (K : Kernel2D kh kw cout cin) :
    Kernel2D kh kw cin cout :=
  fun a b i o ↦ K a b o i

@[simp]
theorem kernelChannelTranspose_apply {kh kw cout cin : ℕ} (K : Kernel2D kh kw cout cin)
    (a : Fin kh) (b : Fin kw) (i : Fin cin) (o : Fin cout) :
    kernelChannelTranspose K a b i o = K a b o i := by
  unfold kernelChannelTranspose
  rfl

@[simp]
theorem kernelChannelTranspose_kernelChannelTranspose {kh kw cout cin : ℕ}
    (K : Kernel2D kh kw cout cin) :
    kernelChannelTranspose (kernelChannelTranspose K) = K := by
  rfl

/-- Exact Frobenius-inner-product adjointness between stride-2 restriction and stride-2
transposed convolution across **all** boundary conditions (`dirichlet`, `neumann`, `periodic`):
`⟪conv2DStride2 bc pad hc wc K u, v⟫ =`
`  ⟪u, convTranspose2DStride2 bc pad hf wf (kernelChannelTranspose K) v⟫`. -/
theorem grid2DInner_conv2DStride2_eq (bc : BoundaryCond) (pad : ℕ)
    {kh kw hf wf hc wc c₁ c₂ : ℕ} (K : Kernel2D kh kw c₂ c₁)
    (u : Grid2D hf wf c₁) (v : Grid2D hc wc c₂) :
    grid2DInner (conv2DStride2 bc pad hc wc K u) v =
      grid2DInner u (convTranspose2DStride2 bc pad hf wf (kernelChannelTranspose K) v) := by
  let term (ic : Fin hc) (jc : Fin wc) (a : Fin kh) (b : Fin kw)
      (i : Fin hf) (j : Fin wf) (k : Fin c₁) (o : Fin c₂) : ℝ :=
    if padCoord? bc hf ((2 * ic.1 : ℤ) + (a.1 : ℤ) - (pad : ℤ)) = some i ∧
       padCoord? bc wf ((2 * jc.1 : ℤ) + (b.1 : ℤ) - (pad : ℤ)) = some j then
      K a b o k * u (i, j) k * v (ic, jc) o
    else 0
  have hL : grid2DInner (conv2DStride2 bc pad hc wc K u) v =
      ∑ p : Fin hc × Fin wc × Fin c₂ × Fin kh × Fin kw × Fin c₁ × Fin hf × Fin wf,
        term p.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2
          p.2.2.2.2.2.1 p.2.2.1 := by
    rw [grid2DInner_def]
    simp only [conv2DStride2_apply, padGrid2D_eq_sum_padCoord? bc u, Finset.mul_sum,
      Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun jc _ ↦
      Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [term]; split_ifs <;> ring
  have hR : grid2DInner u (convTranspose2DStride2 bc pad hf wf (kernelChannelTranspose K) v) =
      ∑ q : Fin hf × Fin wf × Fin c₁ × Fin hc × Fin wc × Fin kh × Fin kw × Fin c₂,
        term q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.1 q.2.1 q.2.2.1
          q.2.2.2.2.2.2.2 := by
    rw [grid2DInner_def]
    simp only [convTranspose2DStride2_apply, kernelChannelTranspose_apply, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ic _ ↦
      Finset.sum_congr rfl fun jc _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
    dsimp [term]; split_ifs <;> ring
  let e : (Fin hc × Fin wc × Fin c₂ × Fin kh × Fin kw × Fin c₁ × Fin hf × Fin wf) ≃
      (Fin hf × Fin wf × Fin c₁ × Fin hc × Fin wc × Fin kh × Fin kw × Fin c₂) :=
    Equiv.ofBijective
      (fun x ↦ (x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2, x.2.2.2.2.2.1,
        x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.1))
      ⟨fun x y h ↦ by
        rcases x with ⟨ic1, jc1, o1, a1, b1, k1, i1, j1⟩
        rcases y with ⟨ic2, jc2, o2, a2, b2, k2, i2, j2⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl,
       fun y ↦ by
        rcases y with ⟨i, j, k, ic, jc, a, b, o⟩
        exact ⟨(ic, jc, o, a, b, k, i, j), rfl⟩⟩
  rw [hL, hR]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  rfl

/-- Specialization of `grid2DInner_conv2DStride2_eq` to Dirichlet boundary conditions. -/
theorem grid2DInner_conv2DStride2_dirichlet_eq (pad : ℕ) {kh kw hf wf hc wc c₁ c₂ : ℕ}
    (K : Kernel2D kh kw c₂ c₁) (u : Grid2D hf wf c₁) (v : Grid2D hc wc c₂) :
    grid2DInner (conv2DStride2 .dirichlet pad hc wc K u) v =
      grid2DInner u (convTranspose2DStride2 .dirichlet pad hf wf (kernelChannelTranspose K) v) :=
  grid2DInner_conv2DStride2_eq .dirichlet pad K u v

end Convolution2D

/-! ### 3. Channelwise LayerNorm and Convolution Parameter/FLOP Counts -/

section LayerNormAndCounts

/-- Channelwise layer normalization on `Grid2D h w c` via `NeuralNetwork.layerNormVec`,
normalizing across the channel vector `u p` at each spatial node `p : Fin h × Fin w`. -/
noncomputable def layerNormGrid2D {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    (u : Grid2D h w c) : Grid2D h w c :=
  fun p k ↦ NeuralNetwork.layerNormVec ε γ β (WithLp.toLp 2 (u p)) k

@[simp]
theorem layerNormGrid2D_apply {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    (u : Grid2D h w c) (p : Fin h × Fin w) (k : Fin c) :
    layerNormGrid2D ε γ β u p k =
      NeuralNetwork.layerNormVec ε γ β (WithLp.toLp 2 (u p)) k := by
  unfold layerNormGrid2D
  rfl

/-- Channelwise layer normalization on periodic grids commutes with `Matrix.circShift2D`. -/
theorem layerNormGrid2D_circShift2D {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    (s : Fin h × Fin w) (u : Grid2D h w c) (p : Fin h × Fin w) (k : Fin c) :
    layerNormGrid2D ε γ β (fun q ch ↦ Matrix.circShift2D s (fun r ↦ u r ch) q) p k =
      Matrix.circShift2D s (fun r ↦ layerNormGrid2D ε γ β u r k) p := by
  simp only [layerNormGrid2D_apply, Matrix.circShift2D_apply]

/-- Channelwise layer normalization is invariant under per-pixel constant channel shifts. -/
theorem layerNormGrid2D_add_const {h w c : ℕ} (ε : ℝ) (γ β : Fin c → ℝ)
    (u : Grid2D h w c) (constShift : Fin h × Fin w → ℝ) :
    layerNormGrid2D ε γ β (fun p k ↦ u p k + constShift p) = layerNormGrid2D ε γ β u := by
  ext p k
  simp only [layerNormGrid2D_apply]
  have hvec : (WithLp.toLp 2 fun j : Fin c ↦ u p j + constShift p) =
      WithLp.toLp 2 (u p) + WithLp.toLp 2 (fun _ : Fin c ↦ constShift p) := by
    ext j
    simp [PiLp.add_apply]
  rw [hvec, NeuralNetwork.layerNormVec_add_const]

/-- Parameter count of a `kh × kw` multi-channel 2D kernel mapping `cin` to `cout` channels. -/
def kernel2DParams (kh kw cout cin : ℕ) : ℕ :=
  kh * kw * cout * cin

/-- Multiply-add operation count of a `3 × 3` same-size convolution on `Grid2D d d cin` to
`Grid2D d d cout`. -/
def conv2DFlops (d cout cin : ℕ) : ℕ :=
  9 * d * d * cout * cin

/-- Multiply-add operation count of a `kh × kw` stride-2 convolution with output spatial grid
`hc × wc`. -/
def conv2DStride2Flops (kh kw hc wc cout cin : ℕ) : ℕ :=
  kh * kw * hc * wc * cout * cin

@[simp]
theorem kernel2DParams_three (n : ℕ) : kernel2DParams 3 3 n n = 9 * n ^ 2 := by
  unfold kernel2DParams
  ring

@[simp]
theorem conv2DFlops_sq (d n : ℕ) : conv2DFlops d n n = 9 * d ^ 2 * n ^ 2 := by
  unfold conv2DFlops
  ring

end LayerNormAndCounts

end Papers.arxiv_2310_19809
