module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.StdSimplex

/-!
# Computational Protein Design and QSAP Formulation

Lean 4 formalization of the block-vector formulation, support/argmax sets, and CPD-to-QSAP
matrix equivalence in Sections 2–4 of Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v1`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

Positions on the protein backbone are indexed by a finite type `ι` and rotamers at position `i` by
a finite type `κ i`, using block-indexed assignment vectors `x : (Σ i : ι, κ i) → ℝ`.

## Main declarations

- **Block vector operations**: `Papers.arxiv_2308_00360.blockVec`,
  `Papers.arxiv_2308_00360.blockUpdate`, `Papers.arxiv_2308_00360.blockUpdate_comm`,
  `Papers.arxiv_2308_00360.sum_eq_sum_blocks`,
  `Papers.arxiv_2308_00360.dotProduct_eq_sum_blockVec`.
- **Support, sparsity, and argmax sets**: `Papers.arxiv_2308_00360.l0Norm`,
  `Papers.arxiv_2308_00360.blockL0Norm`, `Papers.arxiv_2308_00360.l0Norm_eq_sum_blockL0Norm`,
  `Papers.arxiv_2308_00360.posSupport`, `Papers.arxiv_2308_00360.blockPosSupport`,
  `Papers.arxiv_2308_00360.zeroSupport`, `Papers.arxiv_2308_00360.blockArgmax`,
  `Papers.arxiv_2308_00360.argmaxSupport`, `Papers.arxiv_2308_00360.blockArgmax_nonempty`,
  `Papers.arxiv_2308_00360.card_posSupport_eq_l0Norm`,
  `Papers.arxiv_2308_00360.blockL0Norm_blockUpdate_same`,
  `Papers.arxiv_2308_00360.blockL0Norm_blockUpdate_ne`,
  `Papers.arxiv_2308_00360.blockL0Norm_single`,
  `Papers.arxiv_2308_00360.blockL0Norm_blockUpdate_single`,
  `Papers.arxiv_2308_00360.l0Norm_blockUpdate_single_lt`.
- **CPD energy and QSAP matrix formulation**: `Papers.arxiv_2308_00360.cpdObj`,
  `Papers.arxiv_2308_00360.cpdLinearVec`, `Papers.arxiv_2308_00360.cpdInteractionMat`,
  `Papers.arxiv_2308_00360.IsBlockHollow`, `Papers.arxiv_2308_00360.isSymm_cpdInteractionMat`,
  `Papers.arxiv_2308_00360.isBlockHollow_cpdInteractionMat`,
  `Papers.arxiv_2308_00360.qsapObj`, `Papers.arxiv_2308_00360.continuous_qsapObj`,
  `Papers.arxiv_2308_00360.qsapObj_cpd_eq_cpdObj`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v1`):

- Section 2, eqs. `\label{vectorx}`–`\label{objective}`:
  - Block decomposition and updates: `blockVec`, `blockUpdate`,
    `dotProduct_eq_sum_blockVec`, `sum_eq_sum_blocks`.
  - Direct CPD energy: `cpdObj`.
  - Matrix QSAP parameters and objective:
    `cpdLinearVec`, `cpdInteractionMat`, `IsBlockHollow`, `isSymm_cpdInteractionMat`,
    `isBlockHollow_cpdInteractionMat`, `qsapObj`, `qsapObj_cpd_eq_cpdObj`.
- Section 3: sparsity $\Vert x\Vert_0$ and block positive support $\Gamma_i(x)$:
  `l0Norm`, `blockL0Norm`, `l0Norm_eq_sum_blockL0Norm`, `blockPosSupport`,
  `l0Norm_blockUpdate_single_lt`.
- Section 4, lines 370–378: positive support $\Gamma(x)$, zero support
  $\Omega(x)$, and block/global argmax sets $J_i(x)$ and $J(x)$: `posSupport`, `zeroSupport`,
  `blockArgmax`, `argmaxSupport`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### 1. Block vector operations -/

section BlockVec

variable {ι : Type*} {κ : ι → Type*}

/-- The `i`-th block slice `x^{(i)} : κ i → ℝ` of a block-indexed vector `x`. -/
def blockVec (x : (Σ i, κ i) → ℝ) (i : ι) : κ i → ℝ :=
  fun r ↦ x ⟨i, r⟩

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockVec`. -/
theorem blockVec_def (x : (Σ i, κ i) → ℝ) (i : ι) :
    blockVec x i = fun r ↦ x ⟨i, r⟩ := rfl

/-- Coordinate evaluation of `Papers.arxiv_2308_00360.blockVec`. -/
@[simp, grind =]
lemma blockVec_apply (x : (Σ i, κ i) → ℝ) (i : ι) (r : κ i) :
    blockVec x i r = x ⟨i, r⟩ := rfl

/-- Replaces the `i`-th block of `x : (Σ j, κ j) → ℝ` with `u : κ i → ℝ`, keeping all other
blocks unchanged. -/
def blockUpdate [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι) (u : κ i → ℝ) :
    (Σ j, κ j) → ℝ :=
  fun p ↦ if h : p.1 = i then u (h ▸ p.2) else x p

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockUpdate`. -/
theorem blockUpdate_def [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι) (u : κ i → ℝ) :
    blockUpdate x i u = fun p ↦ if h : p.1 = i then u (h ▸ p.2) else x p := rfl

/-- Evaluating `blockUpdate x i u` on block `i` yields `u`. -/
@[simp, grind =]
lemma blockUpdate_same [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι) (u : κ i → ℝ) (r : κ i) :
    blockUpdate x i u ⟨i, r⟩ = u r := by
  simp [blockUpdate_def]

/-- Evaluating `blockUpdate x i u` on a block `j ≠ i` recovers `x`. -/
@[simp, grind =]
lemma blockUpdate_ne [DecidableEq ι] (x : (Σ k, κ k) → ℝ) {i j : ι} (hij : j ≠ i)
    (u : κ i → ℝ) (r : κ j) :
    blockUpdate x i u ⟨j, r⟩ = x ⟨j, r⟩ := by
  simp [blockUpdate_def, hij]

/-- Taking the `i`-th block slice of `blockUpdate x i u` yields `u`. -/
@[simp, grind =]
lemma blockVec_blockUpdate_same [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι) (u : κ i → ℝ) :
    blockVec (blockUpdate x i u) i = u := by
  ext r
  simp

/-- Taking the `j`-th block slice of `blockUpdate x i u` for `j ≠ i` yields `blockVec x j`. -/
@[simp, grind =]
lemma blockVec_blockUpdate_ne [DecidableEq ι] (x : (Σ k, κ k) → ℝ) {i j : ι} (hij : j ≠ i)
    (u : κ i → ℝ) :
    blockVec (blockUpdate x i u) j = blockVec x j := by
  ext r
  simp [hij]

/-- Updating the `i`-th block of `x` with its own slice `blockVec x i` leaves `x` unchanged. -/
@[simp, grind =]
lemma blockUpdate_blockVec [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι) :
    blockUpdate x i (blockVec x i) = x := by
  ext ⟨j, r⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Overwriting the same block `i` twice keeps only the outer update `v`. -/
@[simp, grind =]
lemma blockUpdate_blockUpdate_same [DecidableEq ι] (x : (Σ j, κ j) → ℝ) (i : ι)
    (u v : κ i → ℝ) :
    blockUpdate (blockUpdate x i u) i v = blockUpdate x i v := by
  ext ⟨j, r⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Updating two distinct blocks commutes. -/
theorem blockUpdate_comm [DecidableEq ι] (x : (Σ k, κ k) → ℝ) {i j : ι} (hij : i ≠ j)
    (u : κ i → ℝ) (v : κ j → ℝ) :
    blockUpdate (blockUpdate x i u) j v = blockUpdate (blockUpdate x j v) i u := by
  ext ⟨k, r⟩
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- Sum over the dependent sigma type `Σ i, κ i` splits into nested sums over blocks and
rotamers. -/
theorem sum_eq_sum_blocks [Fintype ι] [∀ i, Fintype (κ i)] (f : (Σ i, κ i) → ℝ) :
    ∑ p, f p = ∑ i, ∑ r, f ⟨i, r⟩ :=
  Fintype.sum_sigma f

/-- Dot product on `(Σ i, κ i) → ℝ` decomposes as the sum of blockwise dot products. -/
theorem dotProduct_eq_sum_blockVec [Fintype ι] [∀ i, Fintype (κ i)]
    (x y : (Σ i, κ i) → ℝ) :
    x ⬝ᵥ y = ∑ i, blockVec x i ⬝ᵥ blockVec y i := by
  simp only [dotProduct, blockVec_apply]
  exact Fintype.sum_sigma _

end BlockVec

/-! ### 2. Support, sparsity (`‖x‖₀`), and argmax sets -/

section SupportAndArgmax

variable {ι : Type*} {κ : ι → Type*}

/-- Global $\ell_0$ support cardinality `‖x‖₀ = |{p | x p ≠ 0}|`. -/
noncomputable def l0Norm [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) : ℕ :=
  (Finset.univ.filter fun p ↦ x p ≠ 0).card

/-- Definitional unfolding of `Papers.arxiv_2308_00360.l0Norm`. -/
theorem l0Norm_def [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    l0Norm x = (Finset.univ.filter fun p ↦ x p ≠ 0).card := rfl

/-- Blockwise $\ell_0$ support cardinality `‖x^{(i)}‖₀ = |{r | x ⟨i, r⟩ ≠ 0}|`. -/
noncomputable def blockL0Norm [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) : ℕ :=
  (Finset.univ.filter fun r ↦ x ⟨i, r⟩ ≠ 0).card

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockL0Norm`. -/
theorem blockL0Norm_def [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) :
    blockL0Norm x i = (Finset.univ.filter fun r ↦ x ⟨i, r⟩ ≠ 0).card := rfl

/-- The global $\ell_0$ count equals the sum of blockwise $\ell_0$ counts. -/
theorem l0Norm_eq_sum_blockL0Norm [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    l0Norm x = ∑ i, blockL0Norm x i := by
  rw [l0Norm_def]
  simp only [blockL0Norm_def, Finset.card_filter]
  exact Fintype.sum_sigma _

/-- Positive support `Γ(x) = {p | 0 < x p}`. -/
noncomputable def posSupport [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    Finset (Σ i, κ i) :=
  Finset.univ.filter fun p ↦ 0 < x p

/-- Definitional unfolding of `Papers.arxiv_2308_00360.posSupport`. -/
theorem posSupport_def [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    posSupport x = Finset.univ.filter fun p ↦ 0 < x p := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.posSupport`. -/
@[simp, grind =]
lemma mem_posSupport_iff [Fintype ι] [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    {p : Σ i, κ i} :
    p ∈ posSupport x ↔ 0 < x p := by
  simp [posSupport_def]

/-- Blockwise positive support `Γ_i(x) = {r | 0 < x ⟨i, r⟩}`. -/
noncomputable def blockPosSupport [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) :
    Finset (κ i) :=
  Finset.univ.filter fun r ↦ 0 < x ⟨i, r⟩

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockPosSupport`. -/
theorem blockPosSupport_def [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) :
    blockPosSupport x i = Finset.univ.filter fun r ↦ 0 < x ⟨i, r⟩ := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.blockPosSupport`. -/
@[simp, grind =]
lemma mem_blockPosSupport_iff [∀ i, Fintype (κ i)] {x : (Σ j, κ j) → ℝ} {i : ι} {r : κ i} :
    r ∈ blockPosSupport x i ↔ 0 < x ⟨i, r⟩ := by
  simp [blockPosSupport_def]

/-- Zero-entry support `Ω(x) = {p | x p = 0}`. -/
noncomputable def zeroSupport [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    Finset (Σ i, κ i) :=
  Finset.univ.filter fun p ↦ x p = 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.zeroSupport`. -/
theorem zeroSupport_def [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    zeroSupport x = Finset.univ.filter fun p ↦ x p = 0 := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.zeroSupport`. -/
@[simp, grind =]
lemma mem_zeroSupport_iff [Fintype ι] [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    {p : Σ i, κ i} :
    p ∈ zeroSupport x ↔ x p = 0 := by
  simp [zeroSupport_def]

/-- Blockwise argmax rotamer set `J_i(x) = \arg\max_r x^{(i)}_r`. -/
noncomputable def blockArgmax [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) :
    Finset (κ i) :=
  Finset.univ.filter fun r ↦ ∀ s, x ⟨i, s⟩ ≤ x ⟨i, r⟩

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockArgmax`. -/
theorem blockArgmax_def [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι) :
    blockArgmax x i = Finset.univ.filter fun r ↦ ∀ s, x ⟨i, s⟩ ≤ x ⟨i, r⟩ := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.blockArgmax`. -/
@[simp, grind =]
lemma mem_blockArgmax_iff [∀ i, Fintype (κ i)] {x : (Σ j, κ j) → ℝ} {i : ι} {r : κ i} :
    r ∈ blockArgmax x i ↔ ∀ s, x ⟨i, s⟩ ≤ x ⟨i, r⟩ := by
  simp [blockArgmax_def]

/-- Global argmax index set `J(x) = {⟨i, r⟩ | r ∈ blockArgmax x i}`. -/
noncomputable def argmaxSupport [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    Finset (Σ i, κ i) :=
  Finset.univ.filter fun p ↦ ∀ s, x ⟨p.1, s⟩ ≤ x p

/-- Definitional unfolding of `Papers.arxiv_2308_00360.argmaxSupport`. -/
theorem argmaxSupport_def [Fintype ι] [∀ i, Fintype (κ i)] (x : (Σ i, κ i) → ℝ) :
    argmaxSupport x = Finset.univ.filter fun p ↦ ∀ s, x ⟨p.1, s⟩ ≤ x p := rfl

/-- Membership characterization for `Papers.arxiv_2308_00360.argmaxSupport`. -/
@[simp, grind =]
lemma mem_argmaxSupport_iff [Fintype ι] [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    {p : Σ i, κ i} :
    p ∈ argmaxSupport x ↔ p.2 ∈ blockArgmax x p.1 := by
  simp [argmaxSupport_def, mem_blockArgmax_iff]

/-- Every nonempty finite block has at least one argmax index. -/
theorem blockArgmax_nonempty [∀ i, Fintype (κ i)] (x : (Σ j, κ j) → ℝ) (i : ι)
    [Nonempty (κ i)] :
    (blockArgmax x i).Nonempty := by
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (κ i)) (fun s ↦ x ⟨i, s⟩) Finset.univ_nonempty
  exact ⟨r, mem_blockArgmax_iff.mpr fun s ↦ hr s (Finset.mem_univ s)⟩

/-- For any entrywise nonnegative vector, the cardinality of `posSupport x` equals `l0Norm x`. -/
theorem card_posSupport_eq_l0Norm [Fintype ι] [∀ i, Fintype (κ i)] {x : (Σ i, κ i) → ℝ}
    (hx : ∀ p, 0 ≤ x p) :
    (posSupport x).card = l0Norm x := by
  rw [posSupport_def, l0Norm_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact lt_iff_le_and_ne.trans ⟨fun h ↦ h.2.symm, fun h ↦ ⟨hx p, h.symm⟩⟩

/-- Evaluating `blockL0Norm` on a block update at the updated block `j` counts nonzero entries of
`u`. -/
theorem blockL0Norm_blockUpdate_same [DecidableEq ι] [∀ i, Fintype (κ i)]
    (x : (Σ k, κ k) → ℝ) (j : ι) (u : κ j → ℝ) :
    blockL0Norm (blockUpdate x j u) j = (Finset.univ.filter fun r ↦ u r ≠ 0).card := by
  rw [blockL0Norm_def]
  congr 1
  ext r
  simp

/-- Evaluating `blockL0Norm` on a block update at another block `i ≠ j` preserves `blockL0Norm`. -/
theorem blockL0Norm_blockUpdate_ne [DecidableEq ι] [∀ i, Fintype (κ i)]
    (x : (Σ k, κ k) → ℝ) {i j : ι} (hij : i ≠ j) (u : κ j → ℝ) :
    blockL0Norm (blockUpdate x j u) i = blockL0Norm x i := by
  rw [blockL0Norm_def, blockL0Norm_def]
  congr 1
  ext r
  simp [hij]

/-- A single nonzero basis vector `Pi.single ⟨j, s₀⟩ c` has block $\ell_0$ count `1` in block `j`
when `c ≠ 0`. -/
theorem blockL0Norm_single [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (j : ι) (s₀ : κ j) {c : ℝ} (hc : c ≠ 0) :
    blockL0Norm (Pi.single (M := fun _ : Σ i, κ i ↦ ℝ) ⟨j, s₀⟩ c) j = 1 := by
  rw [blockL0Norm_def]
  have hfilter : (Finset.univ.filter fun r : κ j ↦
      (Pi.single (M := fun _ : Σ i, κ i ↦ ℝ) ⟨j, s₀⟩ c) ⟨j, r⟩ ≠ 0) = {s₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases eq_or_ne r s₀ with rfl | hrs
    · simp [hc]
    · simp [hrs]
  rw [hfilter, Finset.card_singleton]

/-- Updating block `j` to the basis vector `Pi.single s₀ (1 : ℝ)` sets `blockL0Norm` on block `j`
to `1`. -/
theorem blockL0Norm_blockUpdate_single [DecidableEq ι] [∀ i, Fintype (κ i)]
    (x : (Σ k, κ k) → ℝ) (j : ι) [DecidableEq (κ j)] (s₀ : κ j) :
    blockL0Norm (blockUpdate x j (Pi.single s₀ (1 : ℝ))) j = 1 := by
  rw [blockL0Norm_blockUpdate_same]
  have hfilter : (Finset.univ.filter fun r : κ j ↦
      (Pi.single s₀ (1 : ℝ) : κ j → ℝ) r ≠ 0) = {s₀} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases eq_or_ne r s₀ with rfl | hrs
    · simp
    · simp [hrs]
  rw [hfilter, Finset.card_singleton]

/-- Replacing a block `j` with `1 < blockL0Norm x j` by the single-rotamer basis vector
`Pi.single s₀ (1 : ℝ)` strictly decreases `l0Norm`. -/
theorem l0Norm_blockUpdate_single_lt [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    {x : (Σ i, κ i) → ℝ} {j : ι} [DecidableEq (κ j)] (hj : 1 < blockL0Norm x j) (s₀ : κ j) :
    l0Norm (blockUpdate x j (Pi.single s₀ (1 : ℝ))) < l0Norm x := by
  rw [l0Norm_eq_sum_blockL0Norm, l0Norm_eq_sum_blockL0Norm]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · rw [blockL0Norm_blockUpdate_single]
      exact hj.le
    · rw [blockL0Norm_blockUpdate_ne x hij]
  · rw [blockL0Norm_blockUpdate_single]
    exact hj

end SupportAndArgmax

/-! ### 3. CPD Energy Model and Matrix QSAP Formulation -/

section CPDAndQSAP

variable {ι : Type*} {κ : ι → Type*}

/-- Direct computational protein design (CPD) energy objective combining rotamer self-energies
`u i r` and upper-triangular pairwise interaction energies `w i j h r s` (`i < j`). -/
def cpdObj [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (u : (i : ι) → κ i → ℝ) (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    (x : (Σ i, κ i) → ℝ) : ℝ :=
  (∑ i, ∑ r, u i r * x ⟨i, r⟩) +
    ∑ i, ∑ j, if h : i < j then ∑ r, ∑ s, w i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.cpdObj`. -/
theorem cpdObj_def [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (u : (i : ι) → κ i → ℝ) (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    (x : (Σ i, κ i) → ℝ) :
    cpdObj u w x = (∑ i, ∑ r, u i r * x ⟨i, r⟩) +
      ∑ i, ∑ j, if h : i < j then ∑ r, ∑ s, w i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0 := rfl

/-- Linear cost vector `a` associated with rotamer self-energies `u`. -/
def cpdLinearVec (u : (i : ι) → κ i → ℝ) : (Σ i, κ i) → ℝ :=
  fun p ↦ u p.1 p.2

/-- Definitional unfolding of `Papers.arxiv_2308_00360.cpdLinearVec`. -/
theorem cpdLinearVec_def (u : (i : ι) → κ i → ℝ) :
    cpdLinearVec u = fun p ↦ u p.1 p.2 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2308_00360.cpdLinearVec`. -/
@[simp, grind =]
lemma cpdLinearVec_apply (u : (i : ι) → κ i → ℝ) (p : Σ i, κ i) :
    cpdLinearVec u p = u p.1 p.2 := rfl

/-- Symmetric block-hollow interaction matrix `B` associated with pairwise energies `w` (`i < j`).
Diagonal blocks (`i = j`) vanish, off-diagonal upper blocks store `w i j _`, and lower blocks store
the transpose. -/
def cpdInteractionMat [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ) :
    Matrix (Σ i, κ i) (Σ i, κ i) ℝ :=
  Matrix.of fun p q ↦
    if h₁ : p.1 < q.1 then w p.1 q.1 h₁ p.2 q.2
    else if h₂ : q.1 < p.1 then w q.1 p.1 h₂ q.2 p.2
    else 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.cpdInteractionMat`. -/
theorem cpdInteractionMat_def [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ) :
    cpdInteractionMat w = Matrix.of fun p q ↦
      if h₁ : p.1 < q.1 then w p.1 q.1 h₁ p.2 q.2
      else if h₂ : q.1 < p.1 then w q.1 p.1 h₂ q.2 p.2
      else 0 := rfl

/-- Diagonal blocks of `cpdInteractionMat w` are identically zero. -/
@[simp, grind =]
lemma cpdInteractionMat_apply_same [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    (i : ι) (r s : κ i) :
    cpdInteractionMat w ⟨i, r⟩ ⟨i, s⟩ = 0 := by
  simp [cpdInteractionMat_def]

/-- Upper-block entry evaluation of `cpdInteractionMat w` for `i < j`. -/
lemma cpdInteractionMat_apply_lt [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    {i j : ι} (hij : i < j) (r : κ i) (s : κ j) :
    cpdInteractionMat w ⟨i, r⟩ ⟨j, s⟩ = w i j hij r s := by
  simp [cpdInteractionMat_def, hij]

/-- Lower-block entry evaluation of `cpdInteractionMat w` for `j < i`. -/
lemma cpdInteractionMat_apply_gt [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ)
    {i j : ι} (hij : j < i) (r : κ i) (s : κ j) :
    cpdInteractionMat w ⟨i, r⟩ ⟨j, s⟩ = w j i hij s r := by
  have hnot : ¬ i < j := not_lt.mpr hij.le
  simp [cpdInteractionMat_def, hnot, hij]

/-- Predicate asserting that every diagonal block `(i, i)` of `B` is identically zero. -/
def IsBlockHollow (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) : Prop :=
  ∀ i r s, B ⟨i, r⟩ ⟨i, s⟩ = 0

/-- Definitional unfolding of `Papers.arxiv_2308_00360.IsBlockHollow`. -/
theorem isBlockHollow_def (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    IsBlockHollow B = (∀ i r s, B ⟨i, r⟩ ⟨i, s⟩ = 0) := rfl

/-- Characterization of `Papers.arxiv_2308_00360.IsBlockHollow`. -/
@[simp, grind =]
lemma isBlockHollow_iff {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} :
    IsBlockHollow B ↔ ∀ i r s, B ⟨i, r⟩ ⟨i, s⟩ = 0 := Iff.rfl

/-- The CPD pairwise interaction matrix `cpdInteractionMat w` is symmetric. -/
theorem isSymm_cpdInteractionMat [LinearOrder ι] (w : (i j : ι) → i < j → κ i → κ j → ℝ) :
    (cpdInteractionMat w).IsSymm := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [cpdInteractionMat_apply_lt, cpdInteractionMat_apply_gt, hij]
  · simp
  · simp [cpdInteractionMat_apply_lt, cpdInteractionMat_apply_gt, hij]

/-- The CPD pairwise interaction matrix `cpdInteractionMat w` is block-hollow. -/
theorem isBlockHollow_cpdInteractionMat [LinearOrder ι]
    (w : (i j : ι) → i < j → κ i → κ j → ℝ) :
    IsBlockHollow (cpdInteractionMat w) := by
  intro i r s
  exact cpdInteractionMat_apply_same w i r s

/-- Quadratic semi-assignment problem (QSAP) objective `f(x) = (1 / 2) xᵀ B x + aᵀ x`. -/
noncomputable def qsapObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (B *ᵥ x)) + a ⬝ᵥ x

/-- Definitional unfolding of `Papers.arxiv_2308_00360.qsapObj`. -/
theorem qsapObj_def [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) (x : (Σ i, κ i) → ℝ) :
    qsapObj a B x = (1 / 2 : ℝ) * (x ⬝ᵥ (B *ᵥ x)) + a ⬝ᵥ x := rfl

/-- The QSAP objective `qsapObj a B` is continuous on `(Σ i, κ i) → ℝ`. -/
@[continuity, fun_prop]
theorem continuous_qsapObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ) :
    Continuous (qsapObj a B) := by
  rw [show qsapObj a B = fun x ↦ (1 / 2 : ℝ) * (∑ p, x p * ∑ q, B p q * x q) + ∑ p, a p * x p
    from funext fun x ↦ rfl]
  fun_prop

/-- The QSAP matrix objective evaluated at `(cpdLinearVec u, cpdInteractionMat w)` equals the
direct CPD energy `cpdObj u w x`. -/
theorem qsapObj_cpd_eq_cpdObj [LinearOrder ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (u : (i : ι) → κ i → ℝ) (w : (i j : ι) → i < j → κ i → κ j → ℝ) (x : (Σ i, κ i) → ℝ) :
    qsapObj (cpdLinearVec u) (cpdInteractionMat w) x = cpdObj u w x := by
  rw [qsapObj_def, cpdObj_def]
  have hlin : cpdLinearVec u ⬝ᵥ x = ∑ i, ∑ r, u i r * x ⟨i, r⟩ := by
    simp only [dotProduct, cpdLinearVec_apply]
    exact Fintype.sum_sigma _
  let S : ℝ :=
    ∑ i, ∑ j, if h : i < j then ∑ r, ∑ s, w i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0
  have hquad : x ⬝ᵥ (cpdInteractionMat w *ᵥ x) = 2 * S := by
    have h1 : x ⬝ᵥ (cpdInteractionMat w *ᵥ x) =
        ∑ i, ∑ j, ∑ r, ∑ s, cpdInteractionMat w ⟨i, r⟩ ⟨j, s⟩ * x ⟨i, r⟩ * x ⟨j, s⟩ := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Fintype.sum_sigma, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    have hsplit : ∀ i j : ι,
        (∑ r, ∑ s, cpdInteractionMat w ⟨i, r⟩ ⟨j, s⟩ * x ⟨i, r⟩ * x ⟨j, s⟩) =
          (if h : i < j then ∑ r, ∑ s, w i j h r s * x ⟨i, r⟩ * x ⟨j, s⟩ else 0) +
          (if h : j < i then ∑ s, ∑ r, w j i h s r * x ⟨j, s⟩ * x ⟨i, r⟩ else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hnot : ¬ j < i := not_lt.mpr hij.le
        simp only [hij, ↓reduceDIte, hnot, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [cpdInteractionMat_apply_lt w hij]
      · simp
      · have hnot : ¬ i < j := not_lt.mpr hij.le
        simp only [hnot, ↓reduceDIte, hij, zero_add]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [cpdInteractionMat_apply_gt w hij]
        ring
    rw [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i, ∑ j, if h : j < i then
        ∑ s, ∑ r, w j i h s r * x ⟨j, s⟩ * x ⟨i, r⟩ else 0) = S := Finset.sum_comm
    rw [hswap]
    ring
  rw [hquad, hlin]
  ring

end CPDAndQSAP

end Papers.arxiv_2308_00360
