module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Liu, Christina M Cole, Chris
   Peterson, Michael Kirby, "ReLU Neural Networks, Polyhedral Decompositions, and Persistent
   Homology", arXiv:2306.17418, https://arxiv.org/abs/2306.17418v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17418.DualGraph

/-!
# Bounded-Box Polyhedra, Bit-Vector Search Algorithms, and Section 3 Discrepancies

Formalizes Section 3 and Appendix A of Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`,
`arXiv.tex`, lines 325–371, 558–598): bounded-box polyhedra
(`\tilde{A} x ≤ \tilde{c}`), Algorithm 1,
Algorithm 2, general-depth (`L : ℕ`) completeness under
`ReluFFNN.NoCodimOneDoubleZero` (`ReluFFNN.alg2NeighborEquiv`,
`ReluFFNN.card_activeBits_eq_degree_dualGraph`,
`ReluFFNN.alg2Reachable_eq_range_cellBitVec_of_mem_interior`,
`ReluFFNN.alg2Reachable_eq_range_cellBitVec`,
`ReluFFNN.alg2Loop_eq_range_cellBitVec_of_mem_interior`,
`ReluFFNN.alg2Loop_eq_range_cellBitVec`), `1`-hidden-layer specializations (`*_layer_one`), and
Discrepancies 7–8.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_17418
open Set Filter Topology Matrix Optimization.LatticeFree
open scoped BigOperators

/-! ### 1. Bounded-Box Polyhedra -/
/-- 2D box constraint matrix `B = [[1, -1, 0, 0], [0, 0, 1, -1]]ᵀ` (`arXiv.tex` lines 348–351). -/
def boxMatrix2D : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
lemma boxMatrix2D_def : boxMatrix2D = Matrix.of ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]] := by rfl
/-- 2D box right-hand side vector `d = [b₁, -a₁, b₂, -a₂]ᵀ` (`arXiv.tex` lines 351–353). -/
def boxRHS2D (a₁ b₁ a₂ b₂ : ℝ) : Fin 4 → ℝ := ![b₁, -a₁, b₂, -a₂]
lemma boxRHS2D_def (a₁ b₁ a₂ b₂ : ℝ) : boxRHS2D a₁ b₁ a₂ b₂ = ![b₁, -a₁, b₂, -a₂] := by rfl
/-- Closed axis-aligned box `[a, b] = {x ∈ ℝ^m | ∀ k, a k ≤ x k ∧ x k ≤ b k}`. -/
def boxSet {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) := {x | ∀ k, a k ≤ x k ∧ x k ≤ b k}
lemma boxSet_def {m : ℕ} (a b : Fin m → ℝ) :
    boxSet a b = {x | ∀ k, a k ≤ x k ∧ x k ≤ b k} := by rfl
@[simp, grind =] lemma mem_boxSet_iff {m : ℕ} {a b x : Fin m → ℝ} :
    x ∈ boxSet a b ↔ ∀ k, a k ≤ x k ∧ x k ≤ b k := Iff.rfl
/-- Half-space normal rows for `boxSet a b`. -/
def boxRow {m : ℕ} (k : Fin m ⊕ Fin m) : Fin m → ℝ :=
  Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ -Pi.single i 1) k
lemma boxRow_def {m : ℕ} (k : Fin m ⊕ Fin m) :
    boxRow k = Sum.elim (fun i ↦ Pi.single i 1) (fun i ↦ -Pi.single i 1) k := by rfl
/-- Half-space right-hand sides `[b, -a]` paired with `boxRow`. -/
def boxBound {m : ℕ} (a b : Fin m → ℝ) (k : Fin m ⊕ Fin m) : ℝ := Sum.elim b (fun i ↦ -a i) k
lemma boxBound_def {m : ℕ} (a b : Fin m → ℝ) (k : Fin m ⊕ Fin m) :
    boxBound a b k = Sum.elim b (fun i ↦ -a i) k := by rfl
@[simp] lemma boxRow_inl_dotProduct {m : ℕ} (i : Fin m) (x : Fin m → ℝ) :
    boxRow (Sum.inl i) ⬝ᵥ x = x i := by rw [boxRow_def, Sum.elim_inl, single_dotProduct, one_mul]
@[simp] lemma boxRow_inr_dotProduct {m : ℕ} (i : Fin m) (x : Fin m → ℝ) :
    boxRow (Sum.inr i) ⬝ᵥ x = -x i := by
  rw [boxRow_def, Sum.elim_inr, neg_dotProduct, single_dotProduct, one_mul]
/-- Half-space representation of `boxSet a b`. -/
theorem boxSet_eq_halfspaceInter {m : ℕ} (a b : Fin m → ℝ) :
    boxSet a b = halfspaceInter boxRow (boxBound a b) := by
  ext x; simp only [mem_boxSet_iff, mem_halfspaceInter_iff, Sum.forall, boxRow_inl_dotProduct,
    boxRow_inr_dotProduct, boxBound_def, Sum.elim_inl, Sum.elim_inr, neg_le_neg_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩, fun h i ↦ ⟨h.2 i, h.1 i⟩⟩
/-- Explicit 2D half-space representation of `boxSet ![a₁, a₂] ![b₁, b₂]`. -/
theorem boxSet2D_eq_halfspaceInter (a₁ b₁ a₂ b₂ : ℝ) : boxSet ![a₁, a₂] ![b₁, b₂] =
    halfspaceInter (fun i ↦ boxMatrix2D i) (boxRHS2D a₁ b₁ a₂ b₂) := by
  ext x; simp only [mem_boxSet_iff, mem_halfspaceInter_iff, Fin.forall_fin_two, boxMatrix2D_def,
    boxRHS2D_def, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ i ↦ by fin_cases i <;> simp <;> linarith, fun h ↦ ?_⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; norm_num at h0 h1 h2 h3
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
/-- Every coordinate-wise closed box `boxSet a b` is compact. -/
theorem isCompact_boxSet {m : ℕ} (a b : Fin m → ℝ) : IsCompact (boxSet a b) := by
  rw [show boxSet a b = Set.pi Set.univ fun k ↦ Set.Icc (a k) (b k) by
    ext x; simp only [mem_boxSet_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- Every coordinate-wise closed box `boxSet a b` is closed. -/
theorem isClosed_boxSet {m : ℕ} (a b : Fin m → ℝ) : IsClosed (boxSet a b) :=
  (isCompact_boxSet a b).isClosed
/-- Every coordinate-wise closed box `boxSet a b` is convex. -/
theorem convex_boxSet {m : ℕ} (a b : Fin m → ℝ) : Convex ℝ (boxSet a b) := by
  rw [boxSet_eq_halfspaceInter]; exact convex_halfspaceInter boxRow (boxBound a b)

namespace ReluFFNN
section BoundedPolyhedra
variable {L : ℕ} (N : ReluFFNN L)
/-- Bounded activation polyhedron `N.polyhedron s ∩ boxSet a b` (`arXiv.tex` lines 347–353). -/
def boundedPolyhedron (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    Set (Fin N.inputDim → ℝ) := N.polyhedron s ∩ boxSet a b
lemma boundedPolyhedron_def (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    N.boundedPolyhedron s a b = N.polyhedron s ∩ boxSet a b := by rfl
@[simp, grind =] lemma mem_boundedPolyhedron_iff {s : N.HiddenNode → Bool}
    {a b x : Fin N.inputDim → ℝ} :
    x ∈ N.boundedPolyhedron s a b ↔ x ∈ N.polyhedron s ∧ x ∈ boxSet a b := Iff.rfl
/-- Concatenated half-space representation `(\tilde{A}, \tilde{c})` of `N.boundedPolyhedron`. -/
theorem boundedPolyhedron_eq_halfspaceInter (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    N.boundedPolyhedron s a b = halfspaceInter (Sum.elim (N.constraintRow s) boxRow)
      (Sum.elim (N.constraintRHS s) (boxBound a b)) := by
  ext x; simp only [mem_boundedPolyhedron_iff, mem_polyhedron_iff, boxSet_eq_halfspaceInter,
    mem_halfspaceInter_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
/-- Explicit 2D concatenated half-space representation with `boxMatrix2D` and `boxRHS2D`. -/
theorem boundedPolyhedron2D_eq_halfspaceInter (hm : N.inputDim = 2) (s : N.HiddenNode → Bool)
    (a₁ b₁ a₂ b₂ : ℝ) :
    N.boundedPolyhedron s (![a₁, a₂] ∘ Fin.cast hm) (![b₁, b₂] ∘ Fin.cast hm) =
      halfspaceInter (Sum.elim (N.constraintRow s) fun i : Fin 4 ↦ boxMatrix2D i ∘ Fin.cast hm)
        (Sum.elim (N.constraintRHS s) (boxRHS2D a₁ b₁ a₂ b₂)) := by
  ext x; let e := finCongr hm; let x' : Fin 2 → ℝ := x ∘ e.symm
  have hdot (i : Fin 4) : (boxMatrix2D i ∘ Fin.cast hm) ⬝ᵥ x = boxMatrix2D i ⬝ᵥ x' :=
    Fintype.sum_equiv e _ (fun j ↦ boxMatrix2D i j * x (e.symm j)) fun k ↦ by simp [e]
  have hleft : x ∈ boxSet (![a₁, a₂] ∘ Fin.cast hm) (![b₁, b₂] ∘ Fin.cast hm) ↔
      x' ∈ boxSet ![a₁, a₂] ![b₁, b₂] := ⟨fun h j ↦ e.apply_symm_apply j ▸ h (e.symm j),
    fun h k ↦ (congrArg x (e.symm_apply_apply k)).symm ▸ h (e k)⟩
  simp only [mem_boundedPolyhedron_iff, hleft, boxSet2D_eq_halfspaceInter, mem_halfspaceInter_iff,
    Sum.forall, mem_polyhedron_iff, Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by rw [hdot i]
/-- Every bounded activation polyhedron is a convex polyhedron. -/
theorem isConvexPolyhedron_boundedPolyhedron (s : N.HiddenNode → Bool)
    (a b : Fin N.inputDim → ℝ) : TauCeti.IsConvexPolyhedron (N.boundedPolyhedron s a b) := by
  rw [N.boundedPolyhedron_eq_halfspaceInter]; exact isConvexPolyhedron_halfspaceInter _ _
/-- Every bounded activation polyhedron is compact. -/
theorem isCompact_boundedPolyhedron (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    IsCompact (N.boundedPolyhedron s a b) :=
  (isCompact_boxSet a b).inter_left (N.isClosed_polyhedron s)
/-- Every bounded activation polyhedron is convex. -/
theorem convex_boundedPolyhedron (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    Convex ℝ (N.boundedPolyhedron s a b) := (N.convex_polyhedron s).inter (convex_boxSet a b)
/-- A bounded polyhedron hits `∂([a, b])` if some point lies on `x_k = a_k` or `x_k = b_k`. -/
def HitsBoxBoundary (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) : Prop :=
  ∃ x ∈ N.boundedPolyhedron s a b, ∃ k, x k = a k ∨ x k = b k
lemma hitsBoxBoundary_def (s : N.HiddenNode → Bool) (a b : Fin N.inputDim → ℝ) :
    N.HitsBoxBoundary s a b =
      (∃ x ∈ N.boundedPolyhedron s a b, ∃ k, x k = a k ∨ x k = b k) := by rfl
private lemma isOpen_openBox {m : ℕ} (a b : Fin m → ℝ) :
    IsOpen {x : Fin m → ℝ | ∀ k, a k < x k ∧ x k < b k} := by
  rw [show {x : Fin m → ℝ | ∀ k, a k < x k ∧ x k < b k} =
    ⋂ k : Fin m, ({x | a k < x k} ∩ {x | x k < b k}) by ext x; simp]
  exact isOpen_iInter_of_finite fun k ↦ (isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_lt (continuous_apply k) continuous_const)
/-- **Interior-cell containment lemma**: if `N.boundedPolyhedron s a b` has nonempty interior and
does not hit `∂([a, b])`, then `N.polyhedron s` lies strictly inside `(a, b)`. -/
theorem polyhedron_subset_openBox_of_not_hitsBoxBoundary {s : N.HiddenNode → Bool}
    {a b : Fin N.inputDim → ℝ} (hint : (interior (N.boundedPolyhedron s a b)).Nonempty)
    (hno : ¬ N.HitsBoxBoundary s a b) : N.polyhedron s ⊆ {x | ∀ k, a k < x k ∧ x k < b k} := by
  obtain ⟨x₀, hx₀_int⟩ := hint; intro y hy
  let γ : ℝ → Fin N.inputDim → ℝ := fun t ↦ (1 - t) • x₀ + t • y
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ boxSet a b}; let t := sSup T
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩; have hγ : Continuous γ := by fun_prop
  have htT : t ∈ T := (isClosed_Icc.inter ((isClosed_boxSet a b).preimage hγ)).csSup_mem
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using (interior_subset hx₀_int).2⟩ hT_bdd
  have ht_bd : γ t ∈ N.boundedPolyhedron s a b := ⟨N.convex_polyhedron s
    (interior_subset hx₀_int).1 hy (sub_nonneg.mpr htT.1.2) htT.1.1 (by ring), htT.2⟩
  have ht_open : ∀ k, a k < γ t k ∧ γ t k < b k := fun k ↦
    ⟨lt_of_le_of_ne (htT.2 k).1 fun h ↦ hno ⟨γ t, ht_bd, k, Or.inl h.symm⟩,
     lt_of_le_of_ne (htT.2 k).2 fun h ↦ hno ⟨γ t, ht_bd, k, Or.inr h⟩⟩
  rcases eq_or_lt_of_le htT.1.2 with ht1 | ht_lt1
  · simpa [γ, ht1] using ht_open
  · obtain ⟨δ, _, hδ⟩ := Metric.isOpen_iff.mp ((isOpen_openBox a b).preimage hγ) t ht_open
    let u := min 1 (t + δ / 2); have htu : t < u := lt_min ht_lt1 (by linarith)
    have hu := hδ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
                      linarith [min_le_right (1 : ℝ) (t + δ / 2)])
    exact absurd (le_csSup hT_bdd ⟨⟨htT.1.1.trans htu.le, min_le_left _ _⟩,
      fun k ↦ ⟨(hu k).1.le, (hu k).2.le⟩⟩) htu.not_ge
/-- Clipping to `boxSet a b` leaves `N.polyhedron s` unchanged for interior non-boundary cells. -/
theorem boundedPolyhedron_eq_polyhedron_of_not_hitsBoxBoundary {s : N.HiddenNode → Bool}
    {a b : Fin N.inputDim → ℝ} (hint : (interior (N.boundedPolyhedron s a b)).Nonempty)
    (hno : ¬ N.HitsBoxBoundary s a b) : N.boundedPolyhedron s a b = N.polyhedron s :=
  inter_eq_left.mpr <| (N.polyhedron_subset_openBox_of_not_hitsBoxBoundary hint hno).trans
    fun _ hx k ↦ ⟨(hx k).1.le, (hx k).2.le⟩
/-- Every `N.dualGraph`-neighbor of a non-boundary cell intersects `boxSet a b` in full dim. -/
theorem interior_boundedPolyhedron_nonempty_of_adj_of_not_hitsBoxBoundary {C C' : N.FullDimCell}
    {a b : Fin N.inputDim → ℝ}
    (hint : (interior (N.boundedPolyhedron (N.cellBitVec C) a b)).Nonempty)
    (hno : ¬ N.HitsBoxBoundary (N.cellBitVec C) a b) (hadj : N.dualGraph.Adj C C') :
    (interior (N.boundedPolyhedron (N.cellBitVec C') a b)).Nonempty := by
  obtain ⟨_, F, hF₁, hF₂⟩ := hadj; obtain ⟨p, hpF⟩ := (Convex.isFacet_iff.mp hF₁).2.1
  have hconvC' : Convex ℝ C'.1 := (N.polyhedron_cellBitVec C') ▸ N.convex_polyhedron _
  have hclC' : IsClosed C'.1 := (N.polyhedron_cellBitVec C') ▸ N.isClosed_polyhedron _
  have hp_cl : p ∈ closure (interior C'.1) := by
    rw [hconvC'.closure_interior_eq_closure_of_nonempty_interior C'.2.2, hclC'.closure_eq]
    exact (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₂).1).subset hpF
  obtain ⟨z, hz_o, hz_i⟩ := mem_closure_iff.mp hp_cl _ (isOpen_openBox a b)
    (N.polyhedron_subset_openBox_of_not_hitsBoxBoundary hint hno ((N.polyhedron_cellBitVec C).symm
      ▸ (Convex.isFace_iff.mp (Convex.isFacet_iff.mp hF₁).1).subset hpF))
  have hsub : interior C'.1 ∩ {x | ∀ k, a k < x k ∧ x k < b k} ⊆
      N.boundedPolyhedron (N.cellBitVec C') a b := fun y ⟨hy_i, hy_o⟩ ↦
    ⟨(N.polyhedron_cellBitVec C').symm ▸ interior_subset hy_i,
      fun k ↦ ⟨(hy_o k).1.le, (hy_o k).2.le⟩⟩
  exact ⟨z, interior_maximal hsub (isOpen_interior.inter (isOpen_openBox a b)) ⟨hz_i, hz_o⟩⟩
end BoundedPolyhedra

/-! ### 2. Algorithm 1: Brute-Force LP Enumeration -/
section AlgorithmOne
variable {L : ℕ} (N : ReluFFNN L)
/-- Feasibility predicate of a binary pattern `s` in Algorithm 1: `P_s ≠ ∅`. -/
def IsFeasiblePattern (s : N.HiddenNode → Bool) : Prop := (N.polyhedron s).Nonempty
lemma isFeasiblePattern_def (s : N.HiddenNode → Bool) :
    N.IsFeasiblePattern s = (N.polyhedron s).Nonempty := by rfl
/-- Zero-objective LP feasibility: `min 0 s.t. A x ≤ c` attains `0` iff
`N.IsFeasiblePattern s`. -/
theorem isFeasiblePattern_iff_zero_lp (s : N.HiddenNode → Bool) :
    N.IsFeasiblePattern s ↔ ((fun _ ↦ (0 : ℝ)) '' N.polyhedron s).Nonempty ∧
      sSup ((fun _ ↦ (0 : ℝ)) '' N.polyhedron s) = 0 := by
  rw [isFeasiblePattern_def]; refine ⟨fun hne ↦ ?_, fun ⟨hne, _⟩ ↦ Set.image_nonempty.mp hne⟩
  simp [show (fun _ ↦ (0 : ℝ)) '' N.polyhedron s = {0} by ext y; simp [hne]]
/-- Output set of Algorithm 1: patterns with full-dim polyhedra. -/
def bruteForceFullDimPatterns : Finset (N.HiddenNode → Bool) :=
  @Finset.filter _ (fun s ↦ (interior (N.polyhedron s)).Nonempty)
    (Classical.decPred _) Finset.univ
lemma bruteForceFullDimPatterns_def : N.bruteForceFullDimPatterns = @Finset.filter _
    (fun s ↦ (interior (N.polyhedron s)).Nonempty) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_bruteForceFullDimPatterns_iff_interior {s : N.HiddenNode → Bool} :
    s ∈ N.bruteForceFullDimPatterns ↔
      (interior (N.polyhedron s)).Nonempty := by simp [bruteForceFullDimPatterns_def]
/-- Membership in `N.bruteForceFullDimPatterns` equals `N.IsFullDimPolyhedron`. -/
theorem mem_bruteForceFullDimPatterns_iff {s : N.HiddenNode → Bool} :
    s ∈ N.bruteForceFullDimPatterns ↔ N.IsFullDimPolyhedron (N.polyhedron s) := by
  rw [mem_bruteForceFullDimPatterns_iff_interior, isFullDimPolyhedron_def]
  exact ⟨fun h ↦ ⟨⟨s, rfl⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
/-- Realized full-dim patterns: patterns in `Set.range N.bitVec` with nonempty interior. -/
def bruteForceRealizedFullDimPatterns : Finset (N.HiddenNode → Bool) :=
  @Finset.filter _ (fun s ↦ s ∈ Set.range N.bitVec ∧ (interior (N.polyhedron s)).Nonempty)
    (Classical.decPred _) Finset.univ
lemma bruteForceRealizedFullDimPatterns_def : N.bruteForceRealizedFullDimPatterns =
    @Finset.filter _ (fun s ↦ s ∈ Set.range N.bitVec ∧ (interior (N.polyhedron s)).Nonempty)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_bruteForceRealizedFullDimPatterns_iff {s : N.HiddenNode → Bool} :
    s ∈ N.bruteForceRealizedFullDimPatterns ↔
      s ∈ Set.range N.bitVec ∧ (interior (N.polyhedron s)).Nonempty := by
  simp [bruteForceRealizedFullDimPatterns_def]
/-- Every realized full-dimensional pattern belongs to `N.bruteForceFullDimPatterns`. -/
theorem bruteForceRealizedFullDimPatterns_subset :
    N.bruteForceRealizedFullDimPatterns ⊆ N.bruteForceFullDimPatterns := fun _ hs ↦
  N.mem_bruteForceFullDimPatterns_iff_interior.mpr
    (N.mem_bruteForceRealizedFullDimPatterns_iff.mp hs).2
/-- Bounded-region output of Algorithm 1 (`arXiv.tex` lines 347–353). -/
def bruteForceBoundedPatterns (a b : Fin N.inputDim → ℝ) : Finset (N.HiddenNode → Bool) :=
  @Finset.filter _ (fun s ↦ (interior (N.boundedPolyhedron s a b)).Nonempty)
    (Classical.decPred _) Finset.univ
lemma bruteForceBoundedPatterns_def (a b : Fin N.inputDim → ℝ) : N.bruteForceBoundedPatterns a b =
    @Finset.filter _ (fun s ↦ (interior (N.boundedPolyhedron s a b)).Nonempty)
      (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_bruteForceBoundedPatterns_iff {a b : Fin N.inputDim → ℝ}
    {s : N.HiddenNode → Bool} : s ∈ N.bruteForceBoundedPatterns a b ↔
      (interior (N.boundedPolyhedron s a b)).Nonempty := by simp [bruteForceBoundedPatterns_def]
/-- Every bounded full-dimensional pattern is globally full-dimensional. -/
theorem bruteForceBoundedPatterns_subset_bruteForceFullDimPatterns (a b : Fin N.inputDim → ℝ) :
    N.bruteForceBoundedPatterns a b ⊆ N.bruteForceFullDimPatterns := fun _ hs ↦
  N.mem_bruteForceFullDimPatterns_iff_interior.mpr
    ((N.mem_bruteForceBoundedPatterns_iff.mp hs).mono (interior_mono inter_subset_left))
private lemma bitVec_eq_of_strict_layerOne (N : ReluFFNN 1) (s : N.HiddenNode → Bool)
    (x : Fin N.inputDim → ℝ) (hs : ∀ j, signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j < 0) :
    N.bitVec x = s := by
  ext ⟨i, j⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; have h := hs j
  cases hsj : s ⟨0, j⟩
  · rw [hsj, signOfBit_false, one_mul] at h; exact N.bitVec_mk_eq_false_iff.mpr h.le
  · rw [hsj, signOfBit_true, neg_mul, one_mul, neg_lt_zero] at h
    exact N.bitVec_mk_eq_true_iff.mpr h
/-- **Algorithm 1 Exactness (`L = 1`)**: for `N : ReluFFNN 1` with nonzero weights,
`N.bruteForceFullDimPatterns` equals `Set.range N.cellBitVec`. -/
theorem bruteForceFullDimPatterns_eq_range_cellBitVec_of_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0) :
    (N.bruteForceFullDimPatterns : Set (N.HiddenNode → Bool)) = Set.range N.cellBitVec := by
  ext s; simp only [Finset.mem_coe, mem_bruteForceFullDimPatterns_iff_interior, Set.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ by rw [← hC, N.polyhedron_cellBitVec C]; exact C.2.2⟩
  exact ⟨⟨N.polyhedron s, ⟨s, rfl⟩, ⟨x, hx⟩⟩, (N.cellBitVec_eq_of_mem_interior hx).trans
    (bitVec_eq_of_strict_layerOne N s x ((N.mem_interior_polyhedron_layerOne_iff hw s x).mp hx))⟩
/-- **Algorithm 1 Exactness (general depth)**: realized full-dimensional patterns equal
`Set.range N.cellBitVec`. -/
theorem bruteForceRealizedFullDimPatterns_eq_range_cellBitVec :
    (N.bruteForceRealizedFullDimPatterns : Set (N.HiddenNode → Bool)) =
      Set.range N.cellBitVec := by
  ext s; simp only [Finset.mem_coe, mem_bruteForceRealizedFullDimPatterns_iff, Set.mem_range]
  refine ⟨fun ⟨hs_rng, x, hx⟩ ↦ ?_, fun ⟨C, hC⟩ ↦
    ⟨hC ▸ N.cellBitVec_mem_range C, by rw [← hC, N.polyhedron_cellBitVec C]; exact C.2.2⟩⟩
  exact ⟨⟨N.polyhedron s, ⟨s, rfl⟩, ⟨x, hx⟩⟩, (N.cellBitVec_eq_of_mem_interior hx).trans
    (N.bitVec_eq_self_of_mem_interior_polyhedron hs_rng hx)⟩
end AlgorithmOne
end ReluFFNN

/-! ### 3. Algorithm 2: Traversal-and-Pruning and Completeness -/
/-- Flip a single Boolean coordinate `p` in a bit vector `s`. -/
def flipBit {α : Type*} [DecidableEq α] (s : α → Bool) (p : α) : α → Bool :=
  Function.update s p (!(s p))
lemma flipBit_def {α : Type*} [DecidableEq α] (s : α → Bool) (p : α) :
    flipBit s p = Function.update s p (!(s p)) := by rfl
@[simp, grind =] lemma flipBit_self {α : Type*} [DecidableEq α] (s : α → Bool) (p : α) :
    flipBit s p p = !(s p) := by rw [flipBit_def, Function.update_self]
@[simp] lemma flipBit_of_ne {α : Type*} [DecidableEq α] (s : α → Bool) {p q : α} (hq : q ≠ p) :
    flipBit s p q = s q := by rw [flipBit_def, Function.update_of_ne hq]
@[simp] lemma flipBit_flipBit {α : Type*} [DecidableEq α] (s : α → Bool) (p : α) :
    flipBit (flipBit s p) p = s := by ext q; rcases eq_or_ne q p with rfl | hq <;> simp [*]
/-- Flipping distinct coordinates produces distinct bit vectors. -/
theorem flipBit_injective {α : Type*} [DecidableEq α] (s : α → Bool) :
    Function.Injective (flipBit s) := fun p q hpq ↦ by_contra fun hne ↦ by
  have h1 := congrFun hpq p; rw [flipBit_self, flipBit_of_ne s hne] at h1
  cases hs : s p <;> simp [hs] at h1
/-- Flipping one coordinate changes a bit vector at Hamming distance `1`. -/
theorem hammingDist_flipBit {α : Type*} [Fintype α] [DecidableEq α] (s : α → Bool) (p : α) :
    hammingDist s (flipBit s p) = 1 := by
  have hflt : Finset.univ.filter (fun q : α ↦ s q ≠ flipBit s p q) = {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases eq_or_ne q p with rfl | hq <;> simp [*]
  rw [hammingDist, hflt, Finset.card_singleton]

namespace ReluFFNN
section TraversalAndPruning
variable {L : ℕ} (N : ReluFFNN L)
/-- Finite set of active hidden-node bits of a pattern `s`. -/
def activeBitFinset (s : N.HiddenNode → Bool) : Finset N.HiddenNode :=
  @Finset.filter _ (fun p ↦ N.IsActiveBit s p) (Classical.decPred _) Finset.univ
lemma activeBitFinset_def (s : N.HiddenNode → Bool) : N.activeBitFinset s =
    @Finset.filter _ (fun p ↦ N.IsActiveBit s p) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] theorem mem_activeBitFinset_iff {s : N.HiddenNode → Bool} {p : N.HiddenNode} :
    p ∈ N.activeBitFinset s ↔ N.IsActiveBit s p := by simp [activeBitFinset_def]
/-- Neighbor bit vectors of `s` produced by flipping one active bit. -/
def alg2Neighbors (s : N.HiddenNode → Bool) : Set (N.HiddenNode → Bool) :=
  {s' | ∃ p : N.HiddenNode, N.IsActiveBit s p ∧ s' = flipBit s p}
lemma alg2Neighbors_def (s : N.HiddenNode → Bool) : N.alg2Neighbors s =
    {s' | ∃ p : N.HiddenNode, N.IsActiveBit s p ∧ s' = flipBit s p} := by rfl
@[simp, grind =] theorem mem_alg2Neighbors_iff {s s' : N.HiddenNode → Bool} :
    s' ∈ N.alg2Neighbors s ↔ ∃ p : N.HiddenNode, N.IsActiveBit s p ∧ s' = flipBit s p := Iff.rfl
/-- Subsystem-restricted neighbor bit vectors obtained by flipping bits in `J`. -/
def alg2NeighborsIn (J : Finset N.HiddenNode) (s : N.HiddenNode → Bool) :
    Set (N.HiddenNode → Bool) :=
  {s' | ∃ p : N.HiddenNode, N.IsActiveBitIn J p ∧ s' = flipBit s p}
lemma alg2NeighborsIn_def (J : Finset N.HiddenNode) (s : N.HiddenNode → Bool) :
    N.alg2NeighborsIn J s = {s' | ∃ p, N.IsActiveBitIn J p ∧ s' = flipBit s p} := by rfl
@[simp, grind =] theorem mem_alg2NeighborsIn_iff {J : Finset N.HiddenNode}
    {s s' : N.HiddenNode → Bool} : s' ∈ N.alg2NeighborsIn J s ↔
      ∃ p, N.IsActiveBitIn J p ∧ s' = flipBit s p := Iff.rfl
/-- Minimal irredundant subsystem neighbor bits agree with global active-bit neighbors. -/
theorem alg2NeighborsIn_eq_alg2Neighbors {s : N.HiddenNode → Bool} {J : Finset N.HiddenNode}
    (hint : (interior (N.polyhedron s)).Nonempty)
    (hprop : PairwiseNonPosProportional (N.constraintRow s) (N.constraintRHS s))
    (hJ : IsMinimalIrredundantSubset (N.constraintRow s) (N.constraintRHS s) J) :
    N.alg2NeighborsIn J s = N.alg2Neighbors s := by
  ext s'; simp [N.isActiveBitIn_iff_isActiveBit hint hprop hJ]
/-- Reflexive-transitive reachability closure under `alg2Neighbors` starting from `s₀`. -/
def alg2Reachable (s₀ : N.HiddenNode → Bool) : Set (N.HiddenNode → Bool) :=
  {s | Relation.ReflTransGen (fun u v ↦ v ∈ N.alg2Neighbors u) s₀ s}
lemma alg2Reachable_def (s₀ : N.HiddenNode → Bool) : N.alg2Reachable s₀ =
    {s | Relation.ReflTransGen (fun u v ↦ v ∈ N.alg2Neighbors u) s₀ s} := by rfl
@[simp, grind =] theorem mem_alg2Reachable_iff {s₀ s : N.HiddenNode → Bool} :
    s ∈ N.alg2Reachable s₀ ↔ Relation.ReflTransGen (fun u v ↦ v ∈ N.alg2Neighbors u) s₀ s :=
  Iff.rfl
/-- Starting pattern `s₀` is trivially reachable in zero steps. -/
theorem mem_alg2Reachable_self (s₀ : N.HiddenNode → Bool) : s₀ ∈ N.alg2Reachable s₀ :=
  Relation.ReflTransGen.refl
/-- Any `alg2Neighbors` step from a reachable pattern remains reachable. -/
theorem mem_alg2Reachable_step {s₀ u v : N.HiddenNode → Bool} (hu : u ∈ N.alg2Reachable s₀)
    (huv : v ∈ N.alg2Neighbors u) : v ∈ N.alg2Reachable s₀ := Relation.ReflTransGen.tail hu huv
/-- One step of Algorithm 2 on `(visited, unlabeled)` pairs. -/
def alg2Step (state : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) :
    Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool) :=
  if h : state.2.Nonempty then let s := Classical.choose h
    let nbrs := (N.activeBitFinset s).image (flipBit s)
    (state.1 ∪ (nbrs \ state.1), (state.2.erase s) ∪ (nbrs \ state.1)) else state
lemma alg2Step_def (state : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) :
    N.alg2Step state = if h : state.2.Nonempty then
      let s := Classical.choose h; let nbrs := (N.activeBitFinset s).image (flipBit s)
      (state.1 ∪ (nbrs \ state.1), (state.2.erase s) ∪ (nbrs \ state.1)) else state := by rfl
private lemma mem_image_activeBitFinset_iff (s s' : N.HiddenNode → Bool) :
    s' ∈ (N.activeBitFinset s).image (flipBit s) ↔ s' ∈ N.alg2Neighbors s := by classical
  simp only [Finset.mem_image, mem_activeBitFinset_iff, mem_alg2Neighbors_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
/-- Bounded worklist loop iterating `N.alg2Step` `n` times. -/
def alg2Loop (state : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) :
    ℕ → Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)
  | 0 => state
  | n + 1 => alg2Loop (N.alg2Step state) n
@[simp] lemma alg2Loop_zero (st : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) :
    N.alg2Loop st 0 = st := by rfl
@[simp] lemma alg2Loop_succ (st : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool))
    (n : ℕ) : N.alg2Loop st (n + 1) = N.alg2Loop (N.alg2Step st) n := by rfl
private def alg2Inv (s₀ : N.HiddenNode → Bool)
    (st : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) : Prop :=
  st.2 ⊆ st.1 ∧ s₀ ∈ st.1 ∧ (∀ s ∈ st.1, s ∈ N.alg2Reachable s₀) ∧
    (∀ s ∈ st.1 \ st.2, ∀ s' ∈ N.alg2Neighbors s, s' ∈ st.1)
private lemma alg2Step_inv (s₀ : N.HiddenNode → Bool)
    {st : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)}
    (hinv : N.alg2Inv s₀ st) (hne : st.2.Nonempty) :
    N.alg2Inv s₀ (N.alg2Step st) ∧
      ((N.alg2Step st).1 \ (N.alg2Step st).2).card = (st.1 \ st.2).card + 1 := by classical
  obtain ⟨hsub, hs₀, hreach, hclosed⟩ := hinv
  let s := Classical.choose hne; let nbrs := (N.activeBitFinset s).image (flipBit s)
  have hs : s ∈ st.2 := Classical.choose_spec hne
  have hst : N.alg2Step st = (st.1 ∪ (nbrs \ st.1), (st.2.erase s) ∪ (nbrs \ st.1)) := by
    rw [alg2Step_def]; split_ifs; rfl
  have hsdiff : (N.alg2Step st).1 \ (N.alg2Step st).2 = insert s (st.1 \ st.2) := by
    rw [hst]; ext x; have hmem : s ∈ st.1 := hsub hs
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases hx : x = s <;> [simp [hx, hmem]; (simp [hx]; tauto)]
  refine ⟨⟨?_, ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩,
    by rw [hsdiff, Finset.card_insert_of_notMem fun h ↦ (Finset.mem_sdiff.mp h).2 hs]⟩
  · rw [hst]; exact Finset.union_subset ((Finset.erase_subset _ _).trans
      (hsub.trans Finset.subset_union_left)) Finset.subset_union_right
  · rw [hst]; exact Finset.mem_union_left _ hs₀
  · rw [hst] at hu; rcases Finset.mem_union.mp hu with ha | hb
    exacts [hreach u ha, N.mem_alg2Reachable_step (hreach s (hsub hs))
      ((N.mem_image_activeBitFinset_iff s u).mp (Finset.mem_sdiff.mp hb).1)]
  · rw [hsdiff, Finset.mem_insert] at hu; rw [hst]; rcases hu with rfl | hu'
    · by_cases hv1 : v ∈ st.1
      exacts [Finset.mem_union_left _ hv1, Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨(N.mem_image_activeBitFinset_iff s v).mpr hv, hv1⟩)]
    · exact Finset.mem_union_left _ (hclosed u hu' v hv)
private lemma alg2Loop_inv_and_term (s₀ : N.HiddenNode → Bool) (n : ℕ)
    (st : Finset (N.HiddenNode → Bool) × Finset (N.HiddenNode → Bool)) (hinv : N.alg2Inv s₀ st) :
    N.alg2Inv s₀ (N.alg2Loop st n) ∧
      (2 ^ N.totalHiddenNodes ≤ (st.1 \ st.2).card + n → (N.alg2Loop st n).2 = ∅) := by
  classical
  induction n generalizing st with
  | zero =>
    refine ⟨hinv, fun hcard ↦ Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
    have heq : st.1 \ st.2 = Finset.univ := Finset.eq_univ_of_card _
      (by have := Finset.card_le_univ (st.1 \ st.2); rw [N.card_bitPattern] at this ⊢; omega)
    exact (Finset.mem_sdiff.mp (heq.symm ▸ Finset.mem_univ x)).2 hx
  | succ n ih =>
    by_cases hne : st.2.Nonempty
    · obtain ⟨hinv', hcard'⟩ := N.alg2Step_inv s₀ hinv hne
      obtain ⟨r1, r2⟩ := ih (N.alg2Step st) hinv'
      rw [alg2Loop_succ]; exact ⟨r1, fun _ ↦ r2 (by omega)⟩
    · have hstp : N.alg2Step st = st := by rw [alg2Step_def]; split_ifs; rfl
      have hfix : ∀ k, N.alg2Loop st k = st := fun k ↦
        Nat.rec rfl (fun _ ihk ↦ by rw [alg2Loop_succ, hstp, ihk]) k
      rw [hfix (n + 1)]; exact ⟨hinv, fun _ ↦ Finset.not_nonempty_iff_eq_empty.mp hne⟩
/-- **Algorithm 2 Termination and Fixpoint**: starting from `({s₀}, {s₀})`, `N.alg2Loop` empties
the `label = 0` worklist within `2 ^ N.totalHiddenNodes` steps at `N.alg2Reachable s₀`. -/
theorem alg2Loop_eq_alg2Reachable (s₀ : N.HiddenNode → Bool) {n : ℕ}
    (hn : 2 ^ N.totalHiddenNodes ≤ n) :
    (N.alg2Loop ({s₀}, {s₀}) n).2 = ∅ ∧
      ((N.alg2Loop ({s₀}, {s₀}) n).1 : Set (N.HiddenNode → Bool)) = N.alg2Reachable s₀ := by
  classical
  obtain ⟨⟨_, hs₀_out, hreach_out, hclosed_out⟩, hterm⟩ :=
    N.alg2Loop_inv_and_term s₀ n ({s₀}, {s₀}) ⟨Subset.rfl, Finset.mem_singleton_self s₀,
      fun _ hs ↦ Finset.mem_singleton.mp hs ▸ N.mem_alg2Reachable_self s₀, by simp⟩
  have hempty := hterm (by simp; omega)
  refine ⟨hempty, Subset.antisymm hreach_out fun s hs ↦ ?_⟩
  rw [mem_alg2Reachable_iff] at hs; induction hs with
  | refl => exact hs₀_out
  | tail _ hstep ih => exact hclosed_out _ (by rw [hempty, Finset.sdiff_empty]; exact ih) _ hstep
end TraversalAndPruning

private lemma continuous_layerOutput {L : ℕ} (N : ReluFFNN L) (k : Fin (L + 1)) :
    Continuous (N.layerOutput k) := by
  induction k using Fin.induction with
  | zero => rw [show N.layerOutput 0 = id from funext N.layerOutput_zero]; exact continuous_id
  | succ i ih =>
    have hcomp : ∀ r, Continuous fun x ↦ N.layerOutput i.castSucc x r :=
      fun r ↦ (continuous_apply r).comp ih
    have hpre : Continuous (N.preActivation i) := by
      rw [show N.preActivation i = fun x j ↦
        N.hiddenWeight i j ⬝ᵥ N.layerOutput i.castSucc x + N.hiddenBias i j from
        funext fun x ↦ funext fun j ↦ N.preActivation_apply i x j]
      refine continuous_pi fun j ↦ ?_; simp only [dotProduct]; fun_prop
    rw [show N.layerOutput i.succ = TauCeti.Neuromanifold.reluActivation () ∘ N.preActivation i
      from funext (N.layerOutput_succ i)]
    exact continuous_reluActivation.comp hpre
private lemma continuous_preActivation {L : ℕ} (N : ReluFFNN L) (p : N.HiddenNode) :
    Continuous fun x ↦ N.preActivation p.1 x p.2 := by
  have hcomp : ∀ r, Continuous fun x ↦ N.layerOutput p.1.castSucc x r :=
    fun r ↦ (continuous_apply r).comp (N.continuous_layerOutput p.1.castSucc)
  simp only [preActivation_apply, dotProduct]; fun_prop
/-- Any input `x` at which all hidden pre-activations are nonzero lies in `interior (N.polyhedron
(N.bitVec x))`, even if some effective weight rows vanish. -/
theorem mem_interior_polyhedron_of_forall_preActivation_ne_zero {L : ℕ} (N : ReluFFNN L)
    {x : Fin N.inputDim → ℝ} (hx : ∀ p : N.HiddenNode, N.preActivation p.1 x p.2 ≠ 0) :
    x ∈ interior (N.polyhedron (N.bitVec x)) := by
  let U : Set (Fin N.inputDim → ℝ) :=
    {z | ∀ p : N.HiddenNode, signOfBit (N.bitVec x p) * N.preActivation p.1 z p.2 < 0}
  have hU_sub : U ⊆ N.polyhedron (N.bitVec x) := fun z hz ↦ N.mem_polyhedron_of_bitVec_eq <| by
    ext p; have hp := hz p
    cases hb : N.bitVec x p <;> simp only [hb, signOfBit_false, signOfBit_true, one_mul, neg_mul,
      neg_lt_zero] at hp
    · exact N.bitVec_eq_false_iff.mpr hp.le
    · exact N.bitVec_eq_true_iff.mpr hp
  have hU_open : IsOpen U := by
    rw [show U = ⋂ p : N.HiddenNode,
        {z | signOfBit (N.bitVec x p) * N.preActivation p.1 z p.2 < 0} by ext z; simp [U]]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_const.mul (N.continuous_preActivation p)) continuous_const
  have hxU : x ∈ U := fun p ↦ by
    have hle := (N.mem_polyhedron_iff.mp (N.mem_polyhedron_bitVec x)) p
    rw [constraintRow_dotProduct_le_iff,
      ← N.preActivation_apply_of_mem_polyhedron (N.mem_polyhedron_bitVec x) p.1 p.2] at hle
    exact lt_of_le_of_ne hle (mul_ne_zero (signOfBit_ne_zero _) (hx p))
  exact interior_maximal hU_sub hU_open hxU
private lemma walk_alg2Reachable {L : ℕ} (N : ReluFFNN L) (hgp : N.NoCodimOneDoubleZero)
    {C₀ C : N.FullDimCell} (w : N.dualGraph.Walk C₀ C) :
    N.cellBitVec C ∈ N.alg2Reachable (N.cellBitVec C₀) := by
  rw [mem_alg2Reachable_iff]; induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons huv _ ih =>
    obtain ⟨p, ⟨hp, hupd⟩, _⟩ := N.isActiveBit_of_adj hgp huv; exact .head ⟨p, hp, hupd⟩ ih
/-- **Active-bit / dual-graph-neighbor bijection (general depth)** (`arXiv.tex` line 337). -/
def alg2NeighborEquiv {L : ℕ} (N : ReluFFNN L) (hgp : N.NoCodimOneDoubleZero)
    (C : N.FullDimCell) :
    {p : N.HiddenNode // N.IsActiveBit (N.cellBitVec C) p} ≃
      {C' : N.FullDimCell // N.dualGraph.Adj C C'} where
  toFun p := let h := N.exists_adj_of_isActiveBit hgp p.2; ⟨h.choose, h.choose_spec.2⟩
  invFun C' := let h := N.isActiveBit_of_adj hgp C'.2; ⟨h.choose, h.choose_spec.1.1⟩
  left_inv p := Subtype.ext <| by
    let hC' := (N.exists_adj_of_isActiveBit hgp p.2).choose_spec
    exact ((N.isActiveBit_of_adj hgp hC'.2).choose_spec.2 p.1 ⟨p.2, hC'.1⟩).symm
  right_inv C' := Subtype.ext (N.cellBitVec_injective <| by
    let hp := (N.isActiveBit_of_adj hgp C'.2).choose_spec.1
    exact (N.exists_adj_of_isActiveBit hgp hp.1).choose_spec.1.trans hp.2.symm)
/-- Applying `N.alg2NeighborEquiv` flips bit `p.1` of `N.cellBitVec C`. -/
theorem alg2NeighborEquiv_apply {L : ℕ} (N : ReluFFNN L) (hgp : N.NoCodimOneDoubleZero)
    (C : N.FullDimCell) (p : {p : N.HiddenNode // N.IsActiveBit (N.cellBitVec C) p}) :
    N.cellBitVec (N.alg2NeighborEquiv hgp C p).1 = flipBit (N.cellBitVec C) p.1 :=
  (N.exists_adj_of_isActiveBit hgp p.2).choose_spec.1
/-- **Active-bit count equals dual-graph degree (general depth)** (`arXiv.tex` line 337). -/
theorem card_activeBits_eq_degree_dualGraph {L : ℕ} (N : ReluFFNN L)
    (hgp : N.NoCodimOneDoubleZero) (C : N.FullDimCell) [Fintype (N.dualGraph.neighborSet C)] :
    (N.activeBitFinset (N.cellBitVec C)).card = N.dualGraph.degree C := by classical
  have e1 : {p // p ∈ N.activeBitFinset (N.cellBitVec C)} ≃
      {p // N.IsActiveBit (N.cellBitVec C) p} := Equiv.subtypeEquivRight fun _ ↦ by simp
  have e2 : {C' // N.dualGraph.Adj C C'} ≃ N.dualGraph.neighborSet C :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe (N.activeBitFinset (N.cellBitVec C)),
    Fintype.card_congr ((e1.trans (N.alg2NeighborEquiv hgp C)).trans e2)]
  exact N.dualGraph.card_neighborSet_eq_degree (v := C)
/-- **Algorithm 2 Completeness from an interior starting point (general depth)**: under
`N.NoCodimOneDoubleZero`, `N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec`. -/
theorem alg2Reachable_eq_range_cellBitVec_of_mem_interior {L : ℕ} (N : ReluFFNN L)
    (hgp : N.NoCodimOneDoubleZero) {x₀ : Fin N.inputDim → ℝ}
    (hx₀ : x₀ ∈ interior (N.polyhedron (N.bitVec x₀))) :
    N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec := by
  let C₀ : N.FullDimCell := ⟨N.polyhedron (N.bitVec x₀), ⟨N.bitVec x₀, rfl⟩, ⟨x₀, hx₀⟩⟩
  have hbit0 : N.cellBitVec C₀ = N.bitVec x₀ := N.cellBitVec_eq_of_mem_interior hx₀
  refine Subset.antisymm (fun s hs ↦ ?_) (fun s ⟨C, hC⟩ ↦ ?_)
  · rw [mem_alg2Reachable_iff, ← hbit0] at hs; induction hs with
    | refl => exact ⟨C₀, rfl⟩
    | @tail u v _ huv ih =>
      obtain ⟨C, rfl⟩ := ih; obtain ⟨p, hp, rfl⟩ := huv
      obtain ⟨C', hC', _⟩ := N.exists_adj_of_isActiveBit hgp hp; exact ⟨C', hC'⟩
  · obtain ⟨w⟩ := N.connected_dualGraph hgp C₀ C
    exact hC ▸ hbit0 ▸ N.walk_alg2Reachable hgp w
/-- **Algorithm 2 Completeness (general depth)**: from any `x₀` with nonvanishing
pre-activations, `N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec`. -/
theorem alg2Reachable_eq_range_cellBitVec {L : ℕ} (N : ReluFFNN L)
    (hgp : N.NoCodimOneDoubleZero) {x₀ : Fin N.inputDim → ℝ}
    (hx₀ : ∀ p : N.HiddenNode, N.preActivation p.1 x₀ p.2 ≠ 0) :
    N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec :=
  N.alg2Reachable_eq_range_cellBitVec_of_mem_interior hgp
    (N.mem_interior_polyhedron_of_forall_preActivation_ne_zero hx₀)
/-- Full Algorithm 2 loop completeness from an interior starting point (general depth). -/
theorem alg2Loop_eq_range_cellBitVec_of_mem_interior {L : ℕ} (N : ReluFFNN L)
    (hgp : N.NoCodimOneDoubleZero) {x₀ : Fin N.inputDim → ℝ}
    (hx₀ : x₀ ∈ interior (N.polyhedron (N.bitVec x₀))) {n : ℕ}
    (hn : 2 ^ N.totalHiddenNodes ≤ n) :
    (N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).2 = ∅ ∧
      ((N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).1 : Set (N.HiddenNode → Bool)) =
        Set.range N.cellBitVec := by
  have h := N.alg2Loop_eq_alg2Reachable (N.bitVec x₀) hn
  rwa [N.alg2Reachable_eq_range_cellBitVec_of_mem_interior hgp hx₀] at h
/-- Full Algorithm 2 loop completeness on general-depth networks. -/
theorem alg2Loop_eq_range_cellBitVec {L : ℕ} (N : ReluFFNN L)
    (hgp : N.NoCodimOneDoubleZero) {x₀ : Fin N.inputDim → ℝ}
    (hx₀ : ∀ p : N.HiddenNode, N.preActivation p.1 x₀ p.2 ≠ 0) {n : ℕ}
    (hn : 2 ^ N.totalHiddenNodes ≤ n) :
    (N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).2 = ∅ ∧
      ((N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).1 : Set (N.HiddenNode → Bool)) =
        Set.range N.cellBitVec :=
  N.alg2Loop_eq_range_cellBitVec_of_mem_interior hgp
    (N.mem_interior_polyhedron_of_forall_preActivation_ne_zero hx₀) hn
/-- **Active-bit / dual-graph-neighbor bijection (1-hidden-layer)** (`arXiv.tex` line 337). -/
def alg2NeighborEquiv_layer_one (N : ReluFFNN 1)
    (hgp : N.NoCodimOneDoubleZero) (C : N.FullDimCell) :
    {p : N.HiddenNode // N.IsActiveBit (N.cellBitVec C) p} ≃
      {C' : N.FullDimCell // N.dualGraph.Adj C C'} := N.alg2NeighborEquiv hgp C
/-- Applying `N.alg2NeighborEquiv_layer_one` flips bit `p.1` of `N.cellBitVec C`. -/
theorem alg2NeighborEquiv_layer_one_apply (N : ReluFFNN 1) (hgp : N.NoCodimOneDoubleZero)
    (C : N.FullDimCell) (p : {p : N.HiddenNode // N.IsActiveBit (N.cellBitVec C) p}) :
    N.cellBitVec (N.alg2NeighborEquiv_layer_one hgp C p).1 = flipBit (N.cellBitVec C) p.1 :=
  N.alg2NeighborEquiv_apply hgp C p
/-- **Active-bit count equals dual-graph degree (1-hidden-layer)** (`arXiv.tex` line 337). -/
theorem card_activeBits_eq_degree_dualGraph_layer_one (N : ReluFFNN 1)
    (hgp : N.NoCodimOneDoubleZero) (C : N.FullDimCell) [Fintype (N.dualGraph.neighborSet C)] :
    (N.activeBitFinset (N.cellBitVec C)).card = N.dualGraph.degree C :=
  N.card_activeBits_eq_degree_dualGraph hgp C
/-- **Algorithm 2 Completeness (1-hidden-layer)**: from any `x₀` with nonvanishing
pre-activations, `N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec`. -/
theorem alg2Reachable_eq_range_cellBitVec_layer_one (N : ReluFFNN 1)
    (hgp : N.NoCodimOneDoubleZero) {x₀ : Fin N.inputDim → ℝ}
    (hx₀ : ∀ j : Fin (N.hiddenWidth 0), N.preActivation 0 x₀ j ≠ 0) :
    N.alg2Reachable (N.bitVec x₀) = Set.range N.cellBitVec :=
  N.alg2Reachable_eq_range_cellBitVec hgp fun p ↦ by
    obtain ⟨i, j⟩ := p; obtain rfl : i = 0 := Subsingleton.elim i 0; exact hx₀ j
/-- Full Algorithm 2 loop completeness on 1-hidden-layer networks. -/
theorem alg2Loop_eq_range_cellBitVec_layer_one (N : ReluFFNN 1) (hgp : N.NoCodimOneDoubleZero)
    {x₀ : Fin N.inputDim → ℝ} (hx₀ : ∀ j : Fin (N.hiddenWidth 0), N.preActivation 0 x₀ j ≠ 0)
    {n : ℕ} (hn : 2 ^ N.totalHiddenNodes ≤ n) :
    (N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).2 = ∅ ∧
      ((N.alg2Loop ({N.bitVec x₀}, {N.bitVec x₀}) n).1 : Set (N.HiddenNode → Bool)) =
        Set.range N.cellBitVec :=
  N.alg2Loop_eq_range_cellBitVec hgp (fun p ↦ by
    obtain ⟨i, j⟩ := p; obtain rfl : i = 0 := Subsingleton.elim i 0; exact hx₀ j) hn
end ReluFFNN

/-! ### 4. Section 3 Discrepancy Counterexamples (Discrepancies 7 and 8) -/
private def pt2 {m : ℕ} (u v : ℝ) (k : Fin m) : ℝ := if k.1 = 0 then u else v
private lemma boundedCell_of_strict_layerOne (N : ReluFFNN 1) (hw : ∀ j, N.hiddenWeight 0 j ≠ 0)
    (a b : Fin N.inputDim → ℝ) (s : N.HiddenNode → Bool) (x : Fin N.inputDim → ℝ)
    (hs : ∀ j, signOfBit (s ⟨0, j⟩) * N.preActivation 0 x j < 0)
    (hx_box : ∀ k, a k < x k ∧ x k < b k) :
    ∃ C : N.FullDimCell, N.cellBitVec C = s ∧
      (interior (N.boundedPolyhedron (N.cellBitVec C) a b)).Nonempty := by
  have hx_int := (N.mem_interior_polyhedron_layerOne_iff hw s x).mpr hs
  let C : N.FullDimCell := ⟨N.polyhedron s, ⟨s, rfl⟩, ⟨x, hx_int⟩⟩
  have hbit : N.cellBitVec C = s := (N.cellBitVec_eq_of_mem_interior hx_int).trans
    (ReluFFNN.bitVec_eq_of_strict_layerOne N s x hs)
  have hsub : interior (N.polyhedron s) ∩ {z | ∀ k, a k < z k ∧ z k < b k} ⊆
      N.boundedPolyhedron (N.cellBitVec C) a b := fun z ⟨hz_i, hz_o⟩ ↦
    ⟨hbit ▸ interior_subset hz_i, fun k ↦ ⟨(hz_o k).1.le, (hz_o k).2.le⟩⟩
  exact ⟨C, hbit, ⟨x, interior_maximal hsub
    (isOpen_interior.inter (ReluFFNN.isOpen_openBox a b)) ⟨hx_int, hx_box⟩⟩⟩
/-- **Discrepancy 7**: in the 5-cone `L = 2` network (`width = ![2, 2, 1, 1]`, `W₁ = I₂`,
`W₂ = [[1, -1]]`, `b = 0`), `C₃ = {x₀ ≤ 0 ∧ x₁ ≤ 0}` has active bit `p = ⟨0, 0⟩`, yet flipping
`p` yields `(true, false, false)` whose polyhedron `{0} × (-∞, 0]` has empty interior. -/
theorem exists_alg2Neighbor_not_fullDim :
    ∃ (N : ReluFFNN 2) (C : N.FullDimCell) (p : N.HiddenNode),
      (∀ i j, N.hiddenWeight i j ≠ 0) ∧ N.IsActiveBit (N.cellBitVec C) p ∧
      flipBit (N.cellBitVec C) p ∈ N.alg2Neighbors (N.cellBitVec C) ∧
      ¬ N.IsFullDimPolyhedron (N.polyhedron (flipBit (N.cellBitVec C) p)) ∧
      flipBit (N.cellBitVec C) p ∉ Set.range N.cellBitVec ∧
      flipBit (N.cellBitVec C) p ∉ Set.range N.bitVec := by
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let W₂ : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
  let N : ReluFFNN 2 := { width := ![2, 2, 1, 1], params := fun k ↦ match k with
    | ⟨0, _⟩ => (W₁, 0) | ⟨1, _⟩ => (W₂, 0) | ⟨2, _⟩ => ((1 : Matrix (Fin 1) (Fin 1) ℝ), 0) }
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let r1 : Fin N.inputDim := ⟨1, by decide⟩
  let j0 : Fin (N.hiddenWidth 0) := ⟨0, by decide⟩
  let j1 : Fin (N.hiddenWidth 0) := ⟨1, by decide⟩
  let k0 : Fin (N.hiddenWidth (0 : Fin 1).succ) := ⟨0, by decide⟩
  let n0 : N.HiddenNode := ⟨0, j0⟩; let n1 : N.HiddenNode := ⟨0, j1⟩
  let n2 : N.HiddenNode := ⟨(0 : Fin 1).succ, k0⟩
  have hw : ∀ i j, N.hiddenWeight i j ≠ 0 := fun i j h0 ↦ by
    rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def] at h0; fin_cases i <;> fin_cases j
    · have h : W₁ 0 0 = 0 := congrFun h0 r0; norm_num [W₁] at h
    · have h : W₁ 1 1 = 0 := congrFun h0 r1; norm_num [W₁] at h
    · have h : W₂ 0 0 = 0 := congrFun h0 j0; norm_num [W₂] at h
  have hpre0 (z : Fin N.inputDim → ℝ) (j : Fin (N.hiddenWidth 0)) :
      N.preActivation 0 z j = z ⟨j.1, j.2⟩ := by
    let z' : Fin 2 → ℝ := z
    have hm : (W₁ *ᵥ z' + (0 : Fin 2 → ℝ)) ⟨j.1, j.2⟩ = z' ⟨j.1, j.2⟩ := by
      rw [Matrix.one_mulVec, add_zero]
    exact (congrArg (fun u ↦ (N.hiddenWeight 0 *ᵥ u + N.hiddenBias 0) j)
      (N.layerOutput_zero z)).trans hm
  have hpre1 (z : Fin N.inputDim → ℝ) :
      N.preActivation (0 : Fin 1).succ z k0 = Real.relu (z r0) - Real.relu (z r1) := by
    have hl (j : Fin (N.hiddenWidth 0)) : N.layerOutput (0 : Fin 1).succ.castSucc z j =
        Real.relu (z ⟨j.1, j.2⟩) := by
      change N.layerOutput (0 : Fin 2).succ z j = _; rw [N.layerOutput_succ_apply_relu, hpre0]
    have hdot : N.hiddenWeight (0 : Fin 1).succ k0 ⬝ᵥ N.layerOutput (0 : Fin 1).succ.castSucc z =
        W₂ 0 0 * N.layerOutput (0 : Fin 1).succ.castSucc z j0 +
        W₂ 0 1 * N.layerOutput (0 : Fin 1).succ.castSucc z j1 := by
      rw [dotProduct]; exact Fin.sum_univ_two _
    rw [N.preActivation_apply, hdot, show N.hiddenBias (0 : Fin 1).succ k0 = 0 from rfl,
      hl j0, hl j1]; norm_num [W₂]; ring
  let s : N.HiddenNode → Bool := fun _ ↦ false
  have hrow0 (t : N.HiddenNode → Bool) (x : Fin N.inputDim → ℝ) (j : Fin (N.hiddenWidth 0)) :
      (N.constraintRow t ⟨0, j⟩ ⬝ᵥ x ≤ N.constraintRHS t ⟨0, j⟩) ↔
        signOfBit (t ⟨0, j⟩) * x ⟨j.1, j.2⟩ ≤ 0 := by
    rw [ReluFFNN.constraintRow_dotProduct_le_iff, ReluFFNN.effectiveHiddenWeight_zero,
      ReluFFNN.effectiveHiddenBias_zero, ← N.preActivation_zero_apply x j, hpre0 x j]
  have hd : (Matrix.diagonal fun j : Fin (N.hiddenWidth (Fin.castSucc 0)) ↦
      bitToReal (s ⟨Fin.castSucc 0, j⟩)) = 0 := by ext a b; by_cases h : a = b <;> simp [h, s]
  have hW1_s : N.effectiveHiddenWeight s (0 : Fin 1).succ k0 = 0 := by
    rw [ReluFFNN.effectiveHiddenWeight_succ N s 0, hd, Matrix.mul_zero, Matrix.zero_mul]; rfl
  have hb1_s : N.effectiveHiddenBias s (0 : Fin 1).succ k0 = 0 := by
    rw [ReluFFNN.effectiveHiddenBias_succ N s 0, hd]; simp; rfl
  have hpoly_s : N.polyhedron s = {x : Fin N.inputDim → ℝ | x r0 ≤ 0 ∧ x r1 ≤ 0} := by
    ext x; rw [ReluFFNN.mem_polyhedron_iff]
    refine ⟨fun hx ↦ ⟨by simpa [s] using (hrow0 s x j0).mp (hx n0),
        by simpa [s] using (hrow0 s x j1).mp (hx n1)⟩, fun ⟨hx0, hx1⟩ ⟨i, j⟩ ↦ ?_⟩
    obtain rfl | rfl : i = 0 ∨ i = (0 : Fin 1).succ := by fin_cases i <;> [left; right] <;> rfl
    · fin_cases j <;> exact (hrow0 s x _).mpr (by simpa [s] using ‹_›)
    · obtain rfl : j = k0 := by fin_cases j; rfl
      rw [ReluFFNN.constraintRow_dotProduct_le_iff, hW1_s, hb1_s]; simp
  let x₃ : Fin N.inputDim → ℝ := pt2 (-1) (-1)
  have hx₃_int : x₃ ∈ interior (N.polyhedron s) := interior_maximal
    (fun z hz ↦ hpoly_s ▸ ⟨hz.1.le, hz.2.le⟩) ((isOpen_lt (continuous_apply r0)
      continuous_const).inter (isOpen_lt (continuous_apply r1) continuous_const))
    ⟨by norm_num [x₃, pt2, r0], by norm_num [x₃, pt2, r1]⟩
  let C : N.FullDimCell := ⟨N.polyhedron s, ⟨s, rfl⟩, ⟨x₃, hx₃_int⟩⟩
  have hbit_C : N.cellBitVec C = s := by
    rw [N.cellBitVec_eq_of_mem_interior hx₃_int]; ext ⟨i, j⟩
    obtain rfl | rfl : i = 0 ∨ i = (0 : Fin 1).succ := by fin_cases i <;> [left; right] <;> rfl
    · fin_cases j <;> exact N.bitVec_mk_eq_false_iff.mpr (by rw [hpre0]; norm_num [x₃, pt2])
    · obtain rfl : j = k0 := by fin_cases j; rfl
      exact N.bitVec_mk_eq_false_iff.mpr (by rw [hpre1 x₃]; simp [x₃, pt2, r0, r1])
  let a₂ : Fin 2 → Fin N.inputDim → ℝ := fun i ↦ Pi.single ⟨i.1, i.2⟩ 1
  have ha₂ (i : Fin 2) (x : Fin N.inputDim → ℝ) : a₂ i ⬝ᵥ x = x ⟨i.1, i.2⟩ := by
    rw [single_dotProduct, one_mul]
  have hirr : IsIrredundantHalfspaceRep a₂ 0 := isIrredundantHalfspaceRep_iff.mpr
    ⟨fun i h ↦ by have := congrFun h ⟨i.1, i.2⟩; simp [a₂] at this,
     ⟨x₃, fun i ↦ by fin_cases i <;> norm_num [ha₂, x₃, pt2]⟩, fun i ↦ by
      fin_cases i <;> [exact ⟨pt2 0 (-1), by norm_num [ha₂, pt2], fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; norm_num [ha₂, pt2]]⟩;
        exact ⟨pt2 (-1) 0, by norm_num [ha₂, pt2], fun j hj ↦ by
          fin_cases j <;> [norm_num [ha₂, pt2]; exact absurd rfl hj]⟩]⟩
  have hP₂ : N.polyhedron s = halfspaceInter a₂ 0 := by
    ext x; simp only [hpoly_s, mem_ofPred_eq, mem_halfspaceInter_iff, Fin.forall_fin_two, ha₂,
      Pi.zero_apply]; rfl
  have hc0 (x : Fin N.inputDim → ℝ) : N.constraintRow s n0 ⬝ᵥ x = x r0 := by
    rw [ReluFFNN.constraintRow_def, ReluFFNN.effectiveHiddenWeight_zero]
    simp only [n0, s, signOfBit_false, one_smul]; have hb : N.hiddenBias 0 j0 = 0 := rfl
    linarith [(N.preActivation_zero_apply x j0).symm.trans (hpre0 x j0)]
  have hF₂ : halfspaceFacet (N.constraintRow s) (N.constraintRHS s) n0 =
      halfspaceFacet a₂ 0 0 := by
    ext x; simp only [mem_halfspaceFacet_iff, ← ReluFFNN.mem_polyhedron_iff, hP₂,
      mem_halfspaceInter_iff, ha₂, Pi.zero_apply]
    refine and_congr_right fun _ ↦ ?_
    rw [hc0 x, show N.constraintRHS s n0 = 0 by
      rw [ReluFFNN.constraintRHS_def, ReluFFNN.effectiveHiddenBias_zero]
      simp [n0, s, show N.hiddenBias 0 j0 = 0 from rfl]]; rfl
  have hact : N.IsActiveBit (N.cellBitVec C) n0 := by
    rw [ReluFFNN.isActiveBit_def, hbit_C, hP₂, hF₂]; exact halfspaceFacet_isFacet hirr 0
  let s' := flipBit (N.cellBitVec C) n0
  have hs'_val : s' n0 = true ∧ s' n1 = false ∧ s' n2 = false := by
    simp [s', hbit_C, s, n0, n1, n2, j0, j1]
  have hsub_ray : ∀ x ∈ N.polyhedron s', x r0 = 0 := fun x hx ↦ by
    have hx0 := (hrow0 s' x j0).mp ((N.mem_polyhedron_iff.mp hx) n0)
    have hx1 := (hrow0 s' x j1).mp ((N.mem_polyhedron_iff.mp hx) n1)
    have h2 := (N.mem_polyhedron_iff.mp hx) n2
    rw [hs'_val.1, signOfBit_true, neg_mul, one_mul, neg_nonpos] at hx0
    rw [hs'_val.2.1, signOfBit_false, one_mul] at hx1
    rw [ReluFFNN.constraintRow_dotProduct_le_iff, hs'_val.2.2, signOfBit_false, one_mul,
      ← N.preActivation_apply_of_mem_polyhedron hx (0 : Fin 1).succ k0, hpre1 x,
      Real.relu_of_nonneg hx0, Real.relu_of_nonpos hx1, sub_zero] at h2
    exact le_antisymm h2 hx0
  have hno_int : ¬ (interior (N.polyhedron s')).Nonempty := fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : Fin N.inputDim → ℝ := fun k ↦ if k = r0 then x r0 + r / 2 else x k
    have hy : y ∈ Metric.ball x r := Metric.mem_ball.mpr <| (dist_pi_lt_iff hr).mpr fun k ↦ by
      by_cases hk : k = r0; · subst hk; simp [y, abs_of_pos hr]; linarith
      · simp [y, hk, hr]
    have hy0 := hsub_ray y (interior_subset (hball hy))
    have hx0' := hsub_ray x (interior_subset hx); simp only [y, ↓reduceIte] at hy0; linarith
  have hnot_bit : s' ∉ Set.range N.bitVec := fun ⟨x, hx⟩ ↦ by
    have hx0 := hpre0 x j0 ▸ N.bitVec_mk_eq_true_iff.mp ((congrFun hx n0).trans hs'_val.1)
    have hx1 := hpre0 x j1 ▸ N.bitVec_mk_eq_false_iff.mp ((congrFun hx n1).trans hs'_val.2.1)
    have h2 := N.bitVec_mk_eq_false_iff.mp ((congrFun hx n2).trans hs'_val.2.2)
    rw [hpre1 x, Real.relu_of_nonneg hx0.le, Real.relu_of_nonpos hx1, sub_zero] at h2; linarith
  have hnot_cell : s' ∉ Set.range N.cellBitVec := fun ⟨C', hC'⟩ ↦
    hno_int (by rw [← hC', N.polyhedron_cellBitVec C']; exact C'.2.2)
  exact ⟨N, C, n0, hw, hact, ⟨n0, hact, rfl⟩, fun hfd ↦ hno_int hfd.2, hnot_cell, hnot_bit⟩
/-- **Discrepancy 8**: on `[-1, 1]²`, for the 4-line network `x₀ = ±1/2`, `x₁ = ±1/2`, the center
cell `C₀ = [-1/2, 1/2]²` stays inside `(-1, 1)²` while the corner cell `C_c = [1/2, ∞) × [1/2, ∞)`
intersects `[-1, 1]²` in full dimension, hits `∂([-1, 1]²)`, and has every `N.dualGraph`-neighbor
also hitting `∂([-1, 1]²)` — so halting expansion on boundary-hitting cells (`arXiv.tex` line 370)
cannot reach `C_c` from `C₀`. -/
theorem exists_boundedCornerCell_missed_if_boundaryHalts :
    ∃ (N : ReluFFNN 1) (C₀ C_c : N.FullDimCell) (hm : N.inputDim = 2),
      (∀ j, N.hiddenWeight 0 j ≠ 0) ∧ N.NoCodimOneDoubleZero ∧
      let a : Fin N.inputDim → ℝ := ![-1, -1] ∘ Fin.cast hm
      let b : Fin N.inputDim → ℝ := ![1, 1] ∘ Fin.cast hm
      (interior (N.boundedPolyhedron (N.cellBitVec C₀) a b)).Nonempty ∧
      ¬ N.HitsBoxBoundary (N.cellBitVec C₀) a b ∧
      (interior (N.boundedPolyhedron (N.cellBitVec C_c) a b)).Nonempty ∧
      N.HitsBoxBoundary (N.cellBitVec C_c) a b ∧
      (∀ C' : N.FullDimCell, N.dualGraph.Adj C_c C' → N.HitsBoxBoundary (N.cellBitVec C') a b) ∧
      ¬ Relation.ReflTransGen
        (fun C₁ C₂ ↦ ¬ N.HitsBoxBoundary (N.cellBitVec C₁) a b ∧ N.dualGraph.Adj C₁ C₂) C₀ C_c ∧
      (∃ C₁ : N.FullDimCell, N.dualGraph.Adj C₀ C₁ ∧ N.dualGraph.Adj C₁ C_c ∧
        (interior (N.boundedPolyhedron (N.cellBitVec C₁) a b)).Nonempty) := by
  let W₀ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  let b₀ : Fin 4 → ℝ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
  let N : ReluFFNN 1 := { width := ![2, 4, 1], params := fun k ↦ match k with
    | ⟨0, _⟩ => (W₀, b₀) | ⟨1, _⟩ => (Matrix.of (fun (_ : Fin 1) (_ : Fin 4) ↦ 1), 0) }
  let r0 : Fin N.inputDim := ⟨0, by decide⟩; let r1 : Fin N.inputDim := ⟨1, by decide⟩
  let F := Fin (N.hiddenWidth 0)
  let j0 : F := ⟨0, by decide⟩; let j1 : F := ⟨1, by decide⟩
  let j2 : F := ⟨2, by decide⟩; let j3 : F := ⟨3, by decide⟩
  have hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0 := fun j h0 ↦ by
    rw [ReluFFNN.hiddenWeight_def, ReluFFNN.weight_def] at h0
    fin_cases j <;> [have h : W₀ 0 0 = 0 := congrFun h0 r0;
      have h : W₀ 1 0 = 0 := congrFun h0 r0; have h : W₀ 2 1 = 0 := congrFun h0 r1;
      have h : W₀ 3 1 = 0 := congrFun h0 r1] <;> norm_num [W₀] at h
  have hpre (x : Fin N.inputDim → ℝ) :
      N.preActivation 0 x j0 = x r0 + 1 / 2 ∧ N.preActivation 0 x j1 = x r0 - 1 / 2 ∧
      N.preActivation 0 x j2 = x r1 + 1 / 2 ∧ N.preActivation 0 x j3 = x r1 - 1 / 2 := by
    let x' : Fin 2 → ℝ := x; have hx0 : x' 0 = x r0 := rfl; have hx1 : x' 1 = x r1 := rfl
    have h (j : Fin (N.hiddenWidth 0)) : N.preActivation 0 x j = W₀ ⟨j.1, j.2⟩ ⬝ᵥ x' +
        b₀ ⟨j.1, j.2⟩ := by rw [N.preActivation_zero_apply]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;>
      norm_num [W₀, b₀, dotProduct, Fin.sum_univ_two, hx0, hx1] <;> ring
  have hgp : N.NoCodimOneDoubleZero := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hpq S ⟨x, hxS⟩ hboth
    obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0; obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
    have hne : k₁ ≠ k₂ := fun h ↦ hpq (by subst h; rfl)
    rcases hboth x hxS with ⟨_, _⟩; rcases hpre x with ⟨_, _, _, _⟩
    have hpt (hxy : ∀ y ∈ S, y = x) : Convex.affineDim S + 1 < N.inputDim := by
      have hsub : vectorSpan ℝ S = ⊥ := by
        rw [vectorSpan_def, Submodule.span_eq_bot]; rintro _ ⟨u, hu, w, hw, rfl⟩
        rw [vsub_eq_zero_iff_eq, hxy u hu, hxy w hw]
      rw [Convex.affineDim_def, hsub, finrank_bot]; change 0 + 1 < 2; norm_num
    fin_cases k₁ <;> fin_cases k₂ <;> first | exact False.elim (hne rfl) | linarith |
      exact hpt fun y hy ↦ by
        rcases hboth y hy with ⟨_, _⟩; rcases hpre y with ⟨_, _, _, _⟩
        ext k; fin_cases k <;> linarith
  let hm : N.inputDim = 2 := rfl
  let a : Fin N.inputDim → ℝ := ![-1, -1] ∘ Fin.cast hm
  let b : Fin N.inputDim → ℝ := ![1, 1] ∘ Fin.cast hm
  have ha_eq (k : Fin N.inputDim) : a k = -1 := by fin_cases k <;> rfl
  have hb_eq (k : Fin N.inputDim) : b k = 1 := by fin_cases k <;> rfl
  have hpt0 (u v : ℝ) : pt2 u v r0 = u := rfl; have hpt1 (u v : ℝ) : pt2 u v r1 = v := rfl
  have h4 (P : Fin (N.hiddenWidth 0) → Prop) : (∀ j, P j) ↔ P j0 ∧ P j1 ∧ P j2 ∧ P j3 :=
    ⟨fun h ↦ ⟨h j0, h j1, h j2, h j3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by
      fin_cases j <;> [exact h0; exact h1; exact h2; exact h3]⟩
  have h2 (P : Fin N.inputDim → Prop) : (∀ k, P k) ↔ P r0 ∧ P r1 :=
    ⟨fun h ↦ ⟨h r0, h r1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> [exact h0; exact h1]⟩
  have hmem_pt (s : N.HiddenNode → Bool) (u v : ℝ) : pt2 u v ∈ N.polyhedron s ↔
      signOfBit (s ⟨0, j0⟩) * (u + 1 / 2) ≤ 0 ∧ signOfBit (s ⟨0, j1⟩) * (u - 1 / 2) ≤ 0 ∧
      signOfBit (s ⟨0, j2⟩) * (v + 1 / 2) ≤ 0 ∧ signOfBit (s ⟨0, j3⟩) * (v - 1 / 2) ≤ 0 := by
    rw [N.mem_polyhedron_layerOne_iff, h4, (hpre _).1, (hpre _).2.1, (hpre _).2.2.1,
      (hpre _).2.2.2, hpt0, hpt1]
  have hbox_pt (u v : ℝ) : pt2 u v ∈ boxSet a b ↔ -1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 := by
    rw [mem_boxSet_iff, h2, ha_eq, ha_eq, hb_eq, hb_eq, hpt0, hpt1]; tauto
  have mkCell (s : N.HiddenNode → Bool) (u v : ℝ) (hs : signOfBit (s ⟨0, j0⟩) * (u + 1 / 2) < 0 ∧
      signOfBit (s ⟨0, j1⟩) * (u - 1 / 2) < 0 ∧ signOfBit (s ⟨0, j2⟩) * (v + 1 / 2) < 0 ∧
      signOfBit (s ⟨0, j3⟩) * (v - 1 / 2) < 0) (hu : -1 < u ∧ u < 1) (hv : -1 < v ∧ v < 1) :=
    boundedCell_of_strict_layerOne N hw a b s (pt2 u v) ((h4 _).mpr <| by
      rw [(hpre _).1, (hpre _).2.1, (hpre _).2.2.1, (hpre _).2.2.2, hpt0, hpt1]; exact hs)
      ((h2 _).mpr ⟨by rw [ha_eq, hb_eq]; exact hu, by rw [ha_eq, hb_eq]; exact hv⟩)
  let s₀ : N.HiddenNode → Bool := fun p ↦ decide (p.2.1 = 0 ∨ p.2.1 = 2)
  let s₁ : N.HiddenNode → Bool := fun p ↦ decide (p.2.1 ≠ 1)
  let s_c : N.HiddenNode → Bool := fun _ ↦ true
  obtain ⟨C₀, hC₀_bit, hC₀_int⟩ :=
    mkCell s₀ 0 0 (by simp [s₀, j0, j1, j2, j3]) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁_bit, hC₁_int⟩ :=
    mkCell s₁ 0 (3 / 4) (by simp [s₁, j0, j1, j2, j3]; norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_c, hCc_bit, hCc_int⟩ :=
    mkCell s_c (3 / 4) (3 / 4) (by simp [s_c]; norm_num) (by norm_num) (by norm_num)
  have hC₀_nohit : ¬ N.HitsBoxBoundary (N.cellBitVec C₀) a b := by
    rintro ⟨y, hy, k, hk⟩; have hyp := (N.mem_polyhedron_layerOne_iff s₀ y).mp (hC₀_bit ▸ hy.1)
    have h0 := (hpre y).1 ▸ hyp j0; have h1 := (hpre y).2.1 ▸ hyp j1
    have h2 := (hpre y).2.2.1 ▸ hyp j2; have h3 := (hpre y).2.2.2 ▸ hyp j3
    simp [s₀, j0, j1, j2, j3] at h0 h1 h2 h3; rw [ha_eq k, hb_eq k] at hk
    fin_cases k <;> rcases hk with hk | hk <;> linarith
  have hCc_hit : N.HitsBoxBoundary (N.cellBitVec C_c) a b :=
    ⟨pt2 1 1, ⟨(hmem_pt _ 1 1).mpr (by simp [hCc_bit, s_c]; norm_num),
      (hbox_pt 1 1).mpr (by norm_num)⟩, r0, Or.inr (hb_eq r0)⟩
  have hCc_nbrs : ∀ C' : N.FullDimCell, N.dualGraph.Adj C_c C' →
      N.HitsBoxBoundary (N.cellBitVec C') a b := fun C' hadj ↦ by
    obtain ⟨⟨i, j⟩, ⟨_, hupd⟩, _⟩ := N.isActiveBit_of_adj hgp hadj
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hC'_bit : N.cellBitVec C' = flipBit s_c ⟨0, j⟩ := by rw [hupd, hCc_bit]; rfl
    obtain ⟨y, hy⟩ := C'.2.2; have hyp := (N.mem_polyhedron_layerOne_iff (N.cellBitVec C') y).mp
      ((N.polyhedron_cellBitVec C').symm ▸ interior_subset hy)
    obtain rfl | rfl | rfl | rfl : j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3 := by
      fin_cases j <;> simp [j0, j1, j2, j3]
    · have h0 := (hpre y).1 ▸ hyp j0; have h1 := (hpre y).2.1 ▸ hyp j1
      rw [hC'_bit] at h0 h1; simp [s_c, j0, j1] at h0 h1; linarith
    · exact ⟨pt2 0 1, ⟨(hmem_pt _ 0 1).mpr (by simp [hC'_bit, s_c, j0, j1, j2, j3]; norm_num),
        (hbox_pt 0 1).mpr (by norm_num)⟩, r1, Or.inr (hb_eq r1)⟩
    · have h2 := (hpre y).2.2.1 ▸ hyp j2; have h3 := (hpre y).2.2.2 ▸ hyp j3
      rw [hC'_bit] at h2 h3; simp [s_c, j2, j3] at h2 h3; linarith
    · exact ⟨pt2 1 0, ⟨(hmem_pt _ 1 0).mpr (by simp [hC'_bit, s_c, j0, j1, j2, j3]; norm_num),
        (hbox_pt 1 0).mpr (by norm_num)⟩, r0, Or.inr (hb_eq r0)⟩
  have hnot_reach : ¬ Relation.ReflTransGen
      (fun C₁ C₂ ↦ ¬ N.HitsBoxBoundary (N.cellBitVec C₁) a b ∧ N.dualGraph.Adj C₁ C₂) C₀ C_c := by
    intro hreach; rcases hreach.cases_tail with rfl | ⟨C', _, hnot_hit, hadj⟩
    exacts [hC₀_nohit hCc_hit, hnot_hit (hCc_nbrs C' hadj.symm)]
  have mkAdj (C₁ C₂ : N.FullDimCell) (j' : Fin (N.hiddenWidth 0))
      (h : ∀ j, (N.cellBitVec C₁ ⟨0, j⟩ ≠ N.cellBitVec C₂ ⟨0, j⟩) ↔ j = j') :
      N.dualGraph.Adj C₁ C₂ := by
    have hflt : Finset.univ.filter (fun p : N.HiddenNode ↦
        N.cellBitVec C₁ p ≠ N.cellBitVec C₂ p) = {⟨0, j'⟩} := by
      ext ⟨i, j⟩; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [h j, Fin.ext_iff]
    rw [N.dualGraph_adj_iff, N.sharesFacet_iff_hammingDist_eq_one_layer_one' hw hgp,
      hammingDist, hflt, Finset.card_singleton]
  have hadj01 : N.dualGraph.Adj C₀ C₁ := mkAdj C₀ C₁ j3 fun j ↦ by
    fin_cases j <;> simp [hC₀_bit, hC₁_bit, s₀, s₁, j3, Fin.ext_iff]
  have hadj1c : N.dualGraph.Adj C₁ C_c := mkAdj C₁ C_c j1 fun j ↦ by
    fin_cases j <;> simp [hC₁_bit, hCc_bit, s₁, s_c, j1, Fin.ext_iff]
  exact ⟨N, C₀, C_c, hm, hw, hgp, hC₀_int, hC₀_nohit, hCc_int, hCc_hit, hCc_nbrs, hnot_reach,
    C₁, hadj01, hadj1c, hC₁_int⟩
end Papers.arxiv_2306_17418
