module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.EulerianDigraphs

/-!
# Base Eulerian Digraph Characterization, Motif Decomposition, and Parity-Closed Walks

This module continues Section 4.1 of `arXiv:2302.10496` (v1), establishing:

1. **Divisibility, edge-count bound, and nonemptiness** (Lemma 4.3):
   `dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults`,
   `mem_baseEulerianArcMults_iff_characterization`, and `powerEulerianArcMults_nonempty_iff`.
2. **Spectral moment vanishing and motif decomposition** (eq. (2.5)):
   `hypergraphMomentCoeff_powerHypergraph_eq_zero_of_not_dvd`,
   `hypergraphMomentCoeff_powerHypergraph_eq_zero_of_lt`, `powerSpectralMoment_eq_zero_of_not_dvd`,
   `motifHypergraphMomentCoeff`, and `powerSpectralMoment_eq_sum_graphMotif`.
3. **Parity-closed walk reduction via BEST** (Lemma 4.4):
   `coveringParityClosedWalkCount_eq_sum_baseEulerianArcMults`.
4. **Digraph-isomorphism-class form of Lemma 2.3**:
   `hypergraphMomentCoeff_eq_sum_eulerianDigraphClasses` over `eulerianDigraphClasses H k d`.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including spectral-moment corollaries invoking `powerSpectralMoment` via
`Hypermatrix.exists_hypermatrixDetPoly` and `Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum`
(both proved in `PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped Finset

/-! ### 3a. Digraph-Isomorphism-Class Formulation of Lemma 2.3 -/

/-- Directed-multigraph isomorphism on arc-multiplicity matrices `m₁, m₂ : W → W → ℕ`. -/
def ArcMultIso {W : Type*} (m₁ m₂ : W → W → ℕ) : Prop :=
  ∃ e : Equiv.Perm W, ∀ u v : W, m₁ (e u) (e v) = m₂ u v

/-- Setoid of directed-multigraph isomorphism on `W → W → ℕ`. -/
def arcMultIsoSetoid (W : Type*) : Setoid (W → W → ℕ) where
  r := ArcMultIso
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ _ ↦ rfl⟩
      symm := fun ⟨e, he⟩ ↦ ⟨e⁻¹, fun u v ↦ by simpa using (he (e⁻¹ u) (e⁻¹ v)).symm⟩
      trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ * e₂, fun u v ↦ by
        simp only [Equiv.Perm.mul_apply]; exact (h₁ (e₂ u) (e₂ v)).trans (h₂ u v)⟩ }

theorem arcMultIso_outdeg {W : Type*} [Fintype W] [DecidableEq W]
    {m₁ m₂ : W → W → ℕ} (e : Equiv.Perm W) (he : ∀ u v : W, m₁ (e u) (e v) = m₂ u v) (u : W) :
    (DirectedMultigraph.ofArcMult m₂).outdeg u =
      (DirectedMultigraph.ofArcMult m₁).outdeg (e u) := by
  simp only [DirectedMultigraph.outdeg_ofArcMult]
  exact Fintype.sum_bijective e e.bijective (fun v ↦ m₂ u v) (fun v ↦ m₁ (e u) v)
    fun v ↦ (he u v).symm

theorem arcMultIso_isBalanced {W : Type*} [Fintype W] [DecidableEq W]
    {m₁ m₂ : W → W → ℕ} (h : ArcMultIso m₁ m₂)
    (hbal : (DirectedMultigraph.ofArcMult m₁).IsBalanced) :
    (DirectedMultigraph.ofArcMult m₂).IsBalanced := by
  obtain ⟨e, he⟩ := h; intro u
  have hin : (DirectedMultigraph.ofArcMult m₂).indeg u =
      (DirectedMultigraph.ofArcMult m₁).indeg (e u) := by
    simp only [DirectedMultigraph.indeg_ofArcMult]
    exact Fintype.sum_bijective e e.bijective (fun v ↦ m₂ v u) (fun v ↦ m₁ v (e u))
      fun v ↦ (he v u).symm
  rw [arcMultIso_outdeg e he u, hin]; exact hbal (e u)

theorem arcMultIso_spanningTreeCount {W : Type*} [Fintype W] [DecidableEq W]
    {m₁ m₂ : W → W → ℕ} (h : ArcMultIso m₁ m₂)
    (hbal₁ : (DirectedMultigraph.ofArcMult m₁).IsBalanced) :
    (DirectedMultigraph.ofArcMult m₁).spanningTreeCount =
      (DirectedMultigraph.ofArcMult m₂).spanningTreeCount := by
  by_cases hne : Nonempty W
  · have hbal₂ := arcMultIso_isBalanced h hbal₁; obtain ⟨e, he⟩ := h
    let r : W := Classical.arbitrary W
    let e' : { v : W // v ≠ r } ≃ { v : W // v ≠ e r } :=
      ⟨fun v ↦ ⟨e v.1, fun h0 ↦ v.2 (e.injective h0)⟩,
       fun w ↦ ⟨e.symm w.1, fun h0 ↦ w.2 (e.symm_apply_eq.mp h0)⟩,
       fun v ↦ Subtype.ext (e.symm_apply_apply v.1),
       fun w ↦ Subtype.ext (e.apply_symm_apply w.1)⟩
    have hdet :
        (((DirectedMultigraph.ofArcMult m₂).outLaplacianMatrix
            (1 : (Σ p : W × W, Fin (m₂ p.1 p.2)) → ℤ)).submatrix
            (Subtype.val : { v : W // v ≠ r } → W) Subtype.val).det =
          (((DirectedMultigraph.ofArcMult m₁).outLaplacianMatrix
            (1 : (Σ p : W × W, Fin (m₁ p.1 p.2)) → ℤ)).submatrix
            (Subtype.val : { v : W // v ≠ e r } → W) Subtype.val).det := by
      rw [← Matrix.det_reindex_self e']; congr 1; ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
        DirectedMultigraph.outLaplacianMatrix_one_apply, DirectedMultigraph.arcMult_ofArcMult, e']
      by_cases huv : (u : W) = (v : W)
      · have hs : e.symm (u : W) = e.symm (v : W) := congrArg e.symm huv
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true huv)]
        rw [arcMultIso_outdeg e he (e.symm u.1), e.apply_symm_apply u.1,
          ← he (e.symm u.1) (e.symm v.1), e.apply_symm_apply u.1, e.apply_symm_apply v.1]
      · have hs : e.symm (u : W) ≠ e.symm (v : W) := fun h0 ↦ huv (e.symm.injective h0)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs),
          ite_eq_right_of_eq_false _ _ (eq_false huv)]
        rw [← he (e.symm u.1) (e.symm v.1), e.apply_symm_apply u.1, e.apply_symm_apply v.1]
    have hcast : ((DirectedMultigraph.ofArcMult m₁).spanningTreeCount : ℤ) =
        ((DirectedMultigraph.ofArcMult m₂).spanningTreeCount : ℤ) := by
      rw [hbal₁.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (R := ℤ) (e r),
        hbal₂.spanningTreeCount_cast_eq_det_submatrix_outLaplacianMatrix (R := ℤ) r, hdet]
    exact Int.ofNat.inj hcast
  · have : IsEmpty W := not_nonempty_iff.mp hne
    simp [DirectedMultigraph.spanningTreeCount_of_isEmpty]

/-- Quotient set `𝔇_d(H)` of isomorphism classes of Eulerian multi-digraphs `D_f` (Lemma 2.3). -/
noncomputable def eulerianDigraphClasses {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    Finset (Quotient (arcMultIsoSetoid W)) := by
  classical exact (eulerianArcMults H k d).image (Quotient.mk (arcMultIsoSetoid W))

private lemma eulerianDigraphClasses_def {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ) :
    eulerianDigraphClasses H k d = by
      classical exact (eulerianArcMults H k d).image (Quotient.mk (arcMultIsoSetoid W)) := rfl

private lemma mem_eulerianDigraphClasses_iff {W : Type*} [Fintype W] (H : Hypergraph W) (k d : ℕ)
    (q : Quotient (arcMultIsoSetoid W)) :
    q ∈ eulerianDigraphClasses H k d ↔
      ∃ m ∈ eulerianArcMults H k d, Quotient.mk (arcMultIsoSetoid W) m = q := by
  classical
  rw [eulerianDigraphClasses_def]
  exact Finset.mem_image

/-- Covering rooted families `f ∈ ℱ_d(H)` whose multi-digraph `D_f` lies in class `q`. -/
noncomputable def coveringRootedFamiliesInClass {W : Type*} [Fintype W] (H : Hypergraph W)
    (k d : ℕ) (q : Quotient (arcMultIsoSetoid W)) :
    Finset (Hypermatrix.RootedTupleFamily W k d) := by
  classical
  exact (coveringRootedFamilies H k d).filter fun L ↦
    Quotient.mk (arcMultIsoSetoid W) (Hypermatrix.rootedTupleArcMult L) = q

private lemma mem_coveringRootedFamiliesInClass_iff {W : Type*} [Fintype W] (H : Hypergraph W)
    (k d : ℕ) (q : Quotient (arcMultIsoSetoid W)) (L : Hypermatrix.RootedTupleFamily W k d) :
    L ∈ coveringRootedFamiliesInClass H k d q ↔
      L ∈ coveringRootedFamilies H k d ∧
        Quotient.mk (arcMultIsoSetoid W) (Hypermatrix.rootedTupleArcMult L) = q := by
  classical
  exact Finset.mem_filter

/-- Spanning tree count `t(D)` on an isomorphism class of balanced directed multigraphs. -/
noncomputable def eulerianClassSpanningTreeCount {W : Type*} [Fintype W] [DecidableEq W]
    (q : Quotient (arcMultIsoSetoid W)) : ℕ :=
  Quotient.liftOn q (fun m ↦
    @ite ℕ ((DirectedMultigraph.ofArcMult m).IsBalanced) (Classical.propDecidable _)
      (DirectedMultigraph.ofArcMult m).spanningTreeCount 0)
    (fun m₁ m₂ h ↦ by
      by_cases h₁ : (DirectedMultigraph.ofArcMult m₁).IsBalanced <;>
      by_cases h₂ : (DirectedMultigraph.ofArcMult m₂).IsBalanced
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂)]
        exact arcMultIso_spanningTreeCount h h₁
      · exact absurd (arcMultIso_isBalanced h h₁) h₂
      · exact absurd (arcMultIso_isBalanced ((arcMultIsoSetoid W).symm h) h₂) h₁
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
          ite_eq_right_of_eq_false _ _ (eq_false h₂)])

private lemma eulerianClassSpanningTreeCount_mk {W : Type*} [Fintype W] [DecidableEq W]
    {m : W → W → ℕ} (hbal : (DirectedMultigraph.ofArcMult m).IsBalanced) :
    eulerianClassSpanningTreeCount (Quotient.mk (arcMultIsoSetoid W) m) =
      (DirectedMultigraph.ofArcMult m).spanningTreeCount := by
  unfold eulerianClassSpanningTreeCount
  rw [Quotient.liftOn_mk]
  exact ite_eq_left_of_eq_true _ _ (eq_true hbal)

/-- Outdegree product `∏ v, deg_D^+(v)` on a directed-multigraph isomorphism class. -/
noncomputable def eulerianClassOutdegProd {W : Type*} [Fintype W] [DecidableEq W]
    (q : Quotient (arcMultIsoSetoid W)) : ℕ :=
  Quotient.liftOn q (fun m ↦ ∏ v : W, (DirectedMultigraph.ofArcMult m).outdeg v)
    (fun m₁ m₂ ⟨e, he⟩ ↦
      (Fintype.prod_bijective e e.bijective
        (fun v ↦ (DirectedMultigraph.ofArcMult m₂).outdeg v)
        (fun v ↦ (DirectedMultigraph.ofArcMult m₁).outdeg v)
        fun v ↦ arcMultIso_outdeg e he v).symm)

private lemma eulerianClassOutdegProd_mk {W : Type*} [Fintype W] [DecidableEq W]
    (m : W → W → ℕ) :
    eulerianClassOutdegProd (Quotient.mk (arcMultIsoSetoid W) m) =
      ∏ v : W, (DirectedMultigraph.ofArcMult m).outdeg v := rfl

private lemma arcMultIso_walkCount_pos {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {m₁ m₂ : W → W → ℕ} (h : ArcMultIso m₁ m₂)
    (hbal₂ : (DirectedMultigraph.ofArcMult m₂).IsBalanced)
    (hpos₂ : ∀ v : W, 0 < (DirectedMultigraph.ofArcMult m₂).outdeg v)
    (hw₂ : 0 < Hypermatrix.multiArcClosedWalkCount m₂) :
    0 < Hypermatrix.multiArcClosedWalkCount m₁ := by
  have hbal₁ := arcMultIso_isBalanced ((arcMultIsoSetoid W).symm h) hbal₂
  obtain ⟨e, he⟩ := h
  have hpos₁ : ∀ v : W, 0 < (DirectedMultigraph.ofArcMult m₁).outdeg v := fun v ↦ by
    have := arcMultIso_outdeg e he (e.symm v)
    rw [e.apply_symm_apply v] at this
    rw [← this]
    exact hpos₂ (e.symm v)
  rw [multiArcClosedWalkCount_eq_multiArcWalkCount, DirectedMultigraph.multiArcWalkCount_def]
  rw [multiArcClosedWalkCount_eq_multiArcWalkCount, DirectedMultigraph.multiArcWalkCount_def]
    at hw₂
  have ht₁ : 0 < (DirectedMultigraph.ofArcMult m₁).spanningTreeCount := by
    rw [arcMultIso_spanningTreeCount ⟨e, he⟩ hbal₁]; by_contra h0
    have hz : (DirectedMultigraph.ofArcMult m₂).spanningTreeCount = 0 := by omega
    have hc := hbal₂.card_multiEulerianWalk_cast_eq (K := ℝ) hpos₂
    rw [hz, Nat.cast_zero, mul_zero, zero_mul, Nat.cast_eq_zero] at hc; omega
  have hE : 0 < Fintype.card (Σ p : W × W, Fin (m₁ p.1 p.2)) := by
    rw [DirectedMultigraph.card_edge_ofArcMult]
    exact Finset.sum_pos (fun v _ ↦ by simpa using hpos₁ v) Finset.univ_nonempty
  have hpos_rhs : (0 : ℝ) <
      (Fintype.card (Σ p : W × W, Fin (m₁ p.1 p.2)) : ℝ) /
        ((DirectedMultigraph.ofArcMult m₁).arcMultFactorialProd : ℝ) *
        ((DirectedMultigraph.ofArcMult m₁).spanningTreeCount : ℝ) *
        ∏ v : W, (((DirectedMultigraph.ofArcMult m₁).outdeg v - 1).factorial : ℝ) := by
    have hE' : (0 : ℝ) < Fintype.card (Σ p : W × W, Fin (m₁ p.1 p.2)) := Nat.cast_pos.mpr hE
    have hF' : (0 : ℝ) < (DirectedMultigraph.ofArcMult m₁).arcMultFactorialProd :=
      Nat.cast_pos.mpr (DirectedMultigraph.ofArcMult m₁).arcMultFactorialProd_pos
    have ht' : (0 : ℝ) < (DirectedMultigraph.ofArcMult m₁).spanningTreeCount :=
      Nat.cast_pos.mpr ht₁
    have hp' :
        (0 : ℝ) < ∏ v : W, (((DirectedMultigraph.ofArcMult m₁).outdeg v - 1).factorial : ℝ) :=
      Finset.prod_pos fun v _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [← hbal₁.card_multiEulerianWalk_cast_eq (K := ℝ) hpos₁] at hpos_rhs
  exact_mod_cast hpos_rhs

/-- Lemma 2.3 (digraph-isomorphism-class form): `c_d(H)` expressed over the set
`eulerianDigraphClasses H k d` of isomorphism classes of Eulerian multi-digraphs `D_f`. -/
theorem hypergraphMomentCoeff_eq_sum_eulerianDigraphClasses {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] {H : Hypergraph W} {k d : ℕ} (hk : 2 ≤ k)
    (hcov : ∀ v : W, ∃ e ∈ H.edgeSet, v ∈ e) :
    hypergraphMomentCoeff H k d =
      (d * (k - 1) : ℝ) * (((k - 1).factorial : ℝ) ^ d)⁻¹ *
        ∑ q ∈ eulerianDigraphClasses H k d,
          ((#(coveringRootedFamiliesInClass H k d q) : ℝ) *
            (eulerianClassSpanningTreeCount q : ℝ)) /
            (eulerianClassOutdegProd q : ℝ) := by
  let _ : DecidableEq (Quotient (arcMultIsoSetoid W)) := Classical.decEq _
  rw [hypergraphMomentCoeff_eq_sum_eulerianArcMults hk hcov]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to fun m hm ↦
    (mem_eulerianDigraphClasses_iff H k d _).mpr ⟨m, hm, rfl⟩]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rcases (mem_eulerianDigraphClasses_iff H k d q).mp hq with ⟨m₀, hm₀, rfl⟩
  obtain ⟨hbal₀, hpos₀, _⟩ :=
    @eulerianArcMult_properties W _ (Classical.decEq W) H k d hk hcov m₀ hm₀
  rcases (mem_eulerianArcMults_iff H k d m₀).mp hm₀ with ⟨L₀, _, hw₀, heq₀⟩
  rw [Hypermatrix.rootedTupleWalkCount_def, heq₀] at hw₀
  have hterm : ∀ m ∈ (eulerianArcMults H k d).filter
      (fun m ↦ Quotient.mk (arcMultIsoSetoid W) m = Quotient.mk (arcMultIsoSetoid W) m₀),
      ((#(rootedFamiliesWithArcMult H k d m) : ℝ) *
        ((DirectedMultigraph.ofArcMult m).spanningTreeCount : ℝ)) /
        (∏ v : W, ((DirectedMultigraph.ofArcMult m).outdeg v : ℝ)) =
      (#(rootedFamiliesWithArcMult H k d m) : ℝ) *
        ((eulerianClassSpanningTreeCount (Quotient.mk (arcMultIsoSetoid W) m₀) : ℝ) /
          (eulerianClassOutdegProd (Quotient.mk (arcMultIsoSetoid W) m₀) : ℝ)) := by
    intro m hm
    have hm_mem := (Finset.mem_filter.mp hm).1; have hq_eq := (Finset.mem_filter.mp hm).2
    have hbal := (eulerianArcMult_properties hk hcov hm_mem).1
    have hst : (DirectedMultigraph.ofArcMult m).spanningTreeCount =
        eulerianClassSpanningTreeCount (Quotient.mk (arcMultIsoSetoid W) m₀) := by
      rw [← hq_eq, eulerianClassSpanningTreeCount_mk hbal]
    have hout : (∏ v : W, (DirectedMultigraph.ofArcMult m).outdeg v) =
        eulerianClassOutdegProd (Quotient.mk (arcMultIsoSetoid W) m₀) := by
      rw [← hq_eq, eulerianClassOutdegProd_mk]
    rw [hst, ← hout]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hmapsL : ∀ L ∈ coveringRootedFamiliesInClass H k d (Quotient.mk (arcMultIsoSetoid W) m₀),
      Hypermatrix.rootedTupleArcMult L ∈ (eulerianArcMults H k d).filter
        (fun m ↦ Quotient.mk (arcMultIsoSetoid W) m = Quotient.mk (arcMultIsoSetoid W) m₀) := by
    intro L hL
    rw [mem_coveringRootedFamiliesInClass_iff] at hL
    have hwL : 0 < Hypermatrix.rootedTupleWalkCount L := by
      rw [Hypermatrix.rootedTupleWalkCount_def]
      exact @arcMultIso_walkCount_pos W _ (Classical.decEq W) _ _ _
        (Quotient.exact hL.2) hbal₀ hpos₀ hw₀
    exact Finset.mem_filter.mpr ⟨(mem_eulerianArcMults_iff H k d _).mpr
      ⟨L, (mem_coveringRootedFamilies_iff H k d L).mp hL.1, hwL, rfl⟩, hL.2⟩
  have hcard : #(coveringRootedFamiliesInClass H k d (Quotient.mk (arcMultIsoSetoid W) m₀)) =
      ∑ m ∈ (eulerianArcMults H k d).filter
        (fun m ↦ Quotient.mk (arcMultIsoSetoid W) m = Quotient.mk (arcMultIsoSetoid W) m₀),
        #(rootedFamiliesWithArcMult H k d m) := by
    rw [Finset.card_eq_sum_card_fiberwise hmapsL]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; congr 1; ext L
    simp only [mem_coveringRootedFamiliesInClass_iff, mem_rootedFamiliesWithArcMult_iff,
      Finset.mem_filter, mem_coveringRootedFamilies_iff]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
      fun h ↦ ⟨⟨h.1, by rw [h.2]; exact (Finset.mem_filter.mp hm).2⟩, h.2⟩⟩
  rw [hcard]; push_cast; ring

/-! ### 4. Lemma 4.3, Eq. (2.5), and Lemma 4.4 -/

/-- Lemma 4.3 (forward direction): if `m ∈ 𝔇_d(H^{(k)})` (`3 ≤ k`), then
`k ∣ d`, `#H.edgeFinset ≤ d / k`, and `∑ i, ∑ j, restrictArcMult m i j = 2 * (d / k)`. -/
theorem dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {k d : ℕ} (hk : 3 ≤ k)
    {m : PowerVert H k → PowerVert H k → ℕ} (hm : m ∈ powerEulerianArcMults H k d) :
    k ∣ d ∧ #H.edgeFinset ≤ d / k ∧
      ∑ i : W, ∑ j : W, restrictArcMult m i j = 2 * (d / k) := by
  classical
  rcases (mem_eulerianArcMults_iff (powerHypergraph H k) k d m).mp
      ((mem_powerEulerianArcMults_iff H k d m).mp hm) with ⟨L, _, _, hLm⟩
  have htot : ∑ x : PowerVert H k, ∑ y : PowerVert H k, m x y = d * (k - 1) := by
    rw [← hLm]; exact sum_sum_rootedTupleArcMult L
  obtain ⟨hsupp, _⟩ := restrictArcMult_supp_and_even hk hm
  have hlift := liftArcMult_restrictArcMult hk hm
  let c : H.edgeSet → ℕ := fun e ↦
    Sym2.lift ⟨fun i j ↦ (restrictArcMult m i j + restrictArcMult m j i) / 2,
      fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1
  have hc_prop : ∀ e : H.edgeSet, ∀ (i j : W), e.1 = s(i, j) →
      2 * c e = restrictArcMult m i j + restrictArcMult m j i ∧ 1 ≤ c e := by
    intro ⟨e, he⟩ i j hij
    subst hij
    have hcore := powerEulerian_core_arcMult hk hm (H.mem_edgeSet.mp he) ⟨0, by omega⟩
    have hc_val : c ⟨s(i, j), he⟩ = (restrictArcMult m i j + restrictArcMult m j i) / 2 := rfl
    rw [hc_val]
    simp only [restrictArcMult_apply] at *
    omega
  have hbase_sum : ∑ i : W, ∑ j : W, restrictArcMult m i j = 2 * ∑ e : H.edgeSet, c e := by
    rw [sum_adj_eq_sum_edgeSet H (restrictArcMult m) hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j => exact (hc_prop ⟨s(i, j), he⟩ i j rfl).1.symm
  have hcore_sum : ∑ p : H.edgeSet × Fin (k - 2), ∑ y : PowerVert H k, m (Sum.inr p) y =
      (k - 2) * (k - 1) * ∑ e : H.edgeSet, c e := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ (e : H.edgeSet) (t : Fin (k - 2)),
        ∑ y : PowerVert H k, m (Sum.inr (e, t)) y = (k - 1) * c e := by
      intro ⟨e, he⟩ t
      induction e using Sym2.ind with
      | _ i j =>
        rw [← hlift]
        exact sum_out_liftArcMult_inr hk (restrictArcMult m) (H.mem_edgeSet.mp he) t
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, ← Finset.mul_sum]
  rw [sum_powerVert H k] at htot
  have hleft : ∑ i : W, ∑ y : PowerVert H k, m (Sum.inl i) y =
      (k - 1) * (2 * ∑ e : H.edgeSet, c e) := by
    have h1 : ∀ i : W, ∑ y : PowerVert H k, m (Sum.inl i) y =
        (k - 1) * ∑ j : W, restrictArcMult m i j := fun i ↦ by
      conv_lhs => rw [← hlift]
      exact sum_out_liftArcMult_inl hk hsupp i
    simp_rw [h1, ← Finset.mul_sum, hbase_sum]
  rw [hleft, hcore_sum] at htot
  set S := ∑ e : H.edgeSet, c e
  have hd_eq : d = k * S := by
    have hmul : k * (k - 1) * S = d * (k - 1) := by
      have hk22 : 2 + (k - 2) = k := by omega
      calc
        k * (k - 1) * S = (2 + (k - 2)) * (k - 1) * S := by rw [hk22]
        _ = (k - 1) * (2 * S) + (k - 2) * (k - 1) * S := by ring
        _ = d * (k - 1) := htot
    have hmul' : (k * S) * (k - 1) = d * (k - 1) := by
      calc (k * S) * (k - 1) = k * (k - 1) * S := by ring
        _ = d * (k - 1) := hmul
    exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1) hmul').symm
  have hd_div : d / k = S := by
    rw [hd_eq, Nat.mul_div_cancel_left S (by omega : 0 < k)]
  refine ⟨⟨S, hd_eq⟩, ?_, ?_⟩
  · rw [hd_div]
    have hcard : #H.edgeFinset = ∑ _e : H.edgeSet, (1 : ℕ) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Set.toFinset_card]
      rfl
    rw [hcard]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j => exact (hc_prop ⟨s(i, j), he⟩ i j rfl).2
  · rw [hd_div, hbase_sum]

/-- Explicit characterization of `baseEulerianArcMults H k (ℓ * k)` for connected `H` with at
least one edge (`3 ≤ k`). -/
theorem mem_baseEulerianArcMults_iff_characterization {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) (hedge : H.edgeSet.Nonempty)
    {k ℓ : ℕ} (hk : 3 ≤ k) (mStar : W → W → ℕ) :
    mStar ∈ baseEulerianArcMults H k (ℓ * k) ↔
      (∀ i j : W, ¬ H.Adj i j → mStar i j = 0) ∧
      (DirectedMultigraph.ofArcMult mStar).IsBalanced ∧
      (∀ i j : W, H.Adj i j → 0 < mStar i j + mStar j i ∧ Even (mStar i j + mStar j i)) ∧
      ∑ i : W, ∑ j : W, mStar i j = 2 * ℓ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  have hk2 : 2 ≤ k := by omega
  constructor
  · intro hmStar
    obtain ⟨m, hm, rfl⟩ := (mem_baseEulerianArcMults_iff H k (ℓ * k) mStar).mp hmStar
    obtain ⟨hsupp, heven⟩ := restrictArcMult_supp_and_even hk hm
    refine ⟨hsupp, isBalanced_restrictArcMult_of_mem_powerEulerianArcMults hk hm, fun i j hij ↦ ?_,
      ?_⟩
    · have hcore := powerEulerian_core_arcMult hk hm hij ⟨0, by omega⟩
      exact ⟨by simp only [restrictArcMult_apply]; omega, heven i j hij⟩
    · have h := (dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults hk hm).2.2
      rwa [Nat.mul_div_cancel ℓ (by omega : 0 < k)] at h
  · rintro ⟨hsupp, hbal, hpar, hsum⟩
    have heven : ∀ i j : W, H.Adj i j → Even (mStar i j + mStar j i) := fun i j hij ↦
      (hpar i j hij).2
    let m := liftArcMult H k mStar
    have hrestrict : restrictArcMult m = mStar := by
      funext i j
      dsimp only [m]
      rw [restrictArcMult_apply, liftArcMult_inl_inl]
      split_ifs with hij
      · rfl
      · exact (hsupp i j hij).symm
    let c : H.edgeSet → ℕ := fun e ↦
      Sym2.lift ⟨fun i j ↦ (mStar i j + mStar j i) / 2,
        fun _ _ ↦ by dsimp only; rw [add_comm]⟩ e.1
    have hc_prop : ∀ (i j : W) (hij : H.Adj i j),
        2 * c ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ = mStar i j + mStar j i ∧
          1 ≤ c ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := by
      intro i j hij
      obtain ⟨hpos, ⟨r, hr⟩⟩ := hpar i j hij
      have hval : c ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ = (mStar i j + mStar j i) / 2 := rfl
      rw [hval]
      omega
    have hsum_c : ∑ e : H.edgeSet, c e = ℓ := by
      have h2 := sum_adj_eq_sum_edgeSet H mStar hsupp
      rw [hsum] at h2
      have h2c : 2 * ∑ e : H.edgeSet, c e = 2 * ℓ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ i j => exact (hc_prop i j (H.mem_edgeSet.mp he)).1
      omega
    let tailOf : (e : H.edgeSet) → (v : PowerVert H k) → v ∈ powerHyperedge H k e →
        Fin (k - 1) → PowerVert H k := fun e v hv ↦
      have hcard : #((powerHyperedgeFinset H k e).erase v) = k - 1 := by
        rw [Finset.card_erase_of_mem ((mem_powerHyperedgeFinset_iff H k e v).mpr hv),
          card_powerHyperedgeFinset H hk2 e]
      let eFin : { x // x ∈ (powerHyperedgeFinset H k e).erase v } ≃ Fin (k - 1) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)
      fun t ↦ (eFin.symm t).1
    have htailOf_range : ∀ (e : H.edgeSet) (v : PowerVert H k) (hv : v ∈ powerHyperedge H k e),
        Set.range (Hypermatrix.rootedIdx v (tailOf e v hv)) = powerHyperedge H k e := by
      intro e v hv
      have hcard : #((powerHyperedgeFinset H k e).erase v) = k - 1 := by
        rw [Finset.card_erase_of_mem ((mem_powerHyperedgeFinset_iff H k e v).mpr hv),
          card_powerHyperedgeFinset H hk2 e]
      let eFin : { x // x ∈ (powerHyperedgeFinset H k e).erase v } ≃ Fin (k - 1) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)
      ext x
      constructor
      · rintro ⟨idx, rfl⟩
        rw [Hypermatrix.rootedIdx_apply]
        split_ifs with h0
        · exact hv
        · exact (mem_powerHyperedgeFinset_iff H k e _).mp
            (Finset.mem_erase.mp (eFin.symm _).2).2
      · intro hx
        by_cases hxv : x = v
        · exact ⟨⟨0, by omega⟩, by simp [Hypermatrix.rootedIdx_apply, hxv]⟩
        · have hx' : x ∈ (powerHyperedgeFinset H k e).erase v :=
            Finset.mem_erase.mpr ⟨hxv, (mem_powerHyperedgeFinset_iff H k e x).mpr hx⟩
          let t := eFin ⟨x, hx'⟩
          refine ⟨⟨t.1 + 1, by omega⟩, ?_⟩
          simp only [Hypermatrix.rootedIdx_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, tailOf]
          exact congrArg Subtype.val (eFin.symm_apply_apply ⟨x, hx'⟩)
    let rowList : PowerVert H k → List (Fin (k - 1) → PowerVert H k) := fun x ↦
      match x with
      | Sum.inl i =>
        ((Finset.univ.filter fun j : W ↦ H.Adj i j).toList.map fun j ↦
          if hj : H.Adj i j then
            List.replicate (mStar i j) (tailOf ⟨s(i, j), H.mem_edgeSet.mpr hj⟩ (Sum.inl i)
              ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j)))
          else []).flatten
      | Sum.inr (e, t) =>
        List.replicate (c e) (tailOf e (Sum.inr (e, t))
          ((mem_powerHyperedge_inr_iff H k e (e, t)).mpr rfl))
    have hrow_len_inl : ∀ i : W, (rowList (Sum.inl i)).length = ∑ j : W, mStar i j := fun i ↦ by
      dsimp only [rowList]
      rw [List.length_flatten, List.map_map]
      have hmap : (((Finset.univ.filter fun j : W ↦ H.Adj i j).toList).map
          (List.length ∘ fun j ↦ if hj : H.Adj i j then
            List.replicate (mStar i j) (tailOf ⟨s(i, j), H.mem_edgeSet.mpr hj⟩ (Sum.inl i)
              ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j)))
          else [])).sum =
          ∑ j ∈ Finset.univ.filter (fun j : W ↦ H.Adj i j), mStar i j := by
        have hfl : ∑ j ∈ Finset.univ.filter (fun j : W ↦ H.Adj i j), mStar i j =
            (((Finset.univ.filter fun j : W ↦ H.Adj i j).toList).map fun j ↦ mStar i j).sum := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [hfl]
        congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hadj : H.Adj i j := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        simp [Function.comp_apply, hadj]
      rw [hmap]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hsupp i j (by simpa using hj)
    have hrow_len_inr : ∀ p : H.edgeSet × Fin (k - 2), (rowList (Sum.inr p)).length = c p.1 :=
      fun _ ↦ by simp [rowList]
    have htotal_len : ∑ x : PowerVert H k, (rowList x).length = ℓ * k := by
      rw [sum_powerVert H k]
      simp_rw [hrow_len_inl, hrow_len_inr]
      rw [hsum, Fintype.sum_prod_type_right]
      simp_rw [hsum_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hk22 : 2 + (k - 2) = k := by omega
      calc
        2 * ℓ + (k - 2) * ℓ = (2 + (k - 2)) * ℓ := by ring
        _ = k * ℓ := by rw [hk22]
        _ = ℓ * k := mul_comm k ℓ
    let L : Hypermatrix.RootedTupleFamily (PowerVert H k) k (ℓ * k) := ⟨rowList, htotal_len⟩
    have hLcov : IsCoveringRootedFamily (powerHypergraph H k) k (ℓ * k) L := by
      rw [isCoveringRootedFamily_iff]
      constructor
      · intro x tail htail
        cases x with
        | inl i =>
          dsimp only [L, rowList] at htail
          obtain ⟨l, hl, htl⟩ := List.mem_flatten.mp htail
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
          have hadj : H.Adj i j := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
          simp only [hadj, ↓reduceDIte] at htl
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp htl
          exact (mem_edgeSet_powerHypergraph_iff H k _).mpr
            ⟨⟨s(i, j), H.mem_edgeSet.mpr hadj⟩,
              (htailOf_range ⟨s(i, j), H.mem_edgeSet.mpr hadj⟩ (Sum.inl i)
                ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j))).symm⟩
        | inr p =>
          rcases p with ⟨e, t⟩
          dsimp only [L, rowList] at htail
          obtain ⟨_, rfl⟩ := List.mem_replicate.mp htail
          exact (mem_edgeSet_powerHypergraph_iff H k _).mpr
            ⟨e, (htailOf_range e (Sum.inr (e, t))
              ((mem_powerHyperedge_inr_iff H k e (e, t)).mpr rfl)).symm⟩
      · intro s hs
        obtain ⟨e, rfl⟩ := (mem_edgeSet_powerHypergraph_iff H k s).mp hs
        let t₀ : Fin (k - 2) := ⟨0, by omega⟩
        refine ⟨Sum.inr (e, t₀), tailOf e (Sum.inr (e, t₀))
          ((mem_powerHyperedge_inr_iff H k e _).mpr rfl), ?_,
          htailOf_range e (Sum.inr (e, t₀))
            ((mem_powerHyperedge_inr_iff H k e (e, t₀)).mpr rfl)⟩
        dsimp only [L, rowList]
        have hpos_c : c e ≠ 0 := by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ i j => exact Nat.ne_of_gt (hc_prop i j (H.mem_edgeSet.mp he)).2
        exact List.mem_replicate.mpr ⟨hpos_c, rfl⟩
    have hLmult : Hypermatrix.rootedTupleArcMult L = m := by
      funext x y
      by_cases hxy : x = y
      · subst hxy
        rw [rootedTupleArcMult_eq_zero_of_no_common_hyperedge hk2 hLcov (Or.inl rfl)]
        exact (liftArcMult_self H k mStar x).symm
      · by_cases hsame : ∃ e : H.edgeSet, x ∈ powerHyperedge H k e ∧ y ∈ powerHyperedge H k e
        · rcases hsame with ⟨e, hx, hy⟩
          rw [rootedTupleArcMult_eq_countP_of_mem_powerHyperedge hk2 hLcov hxy hx hy]
          cases x with
          | inl i =>
            have hi : i ∈ e.1 := (mem_powerHyperedge_inl_iff H k e i).mp hx
            obtain ⟨j, hs⟩ : ∃ j : W, s(i, j) = e.1 := ⟨Sym2.Mem.other hi, Sym2.other_spec hi⟩
            have hij : H.Adj i j := H.mem_edgeSet.mp (hs.symm ▸ e.2)
            have he_eq : e = ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := Subtype.ext hs.symm
            clear hs hi
            subst he_eq
            have hLsum : ((L.1 (Sum.inl i)).map fun tail ↦
                if Set.range (Hypermatrix.rootedIdx (Sum.inl i) tail) =
                  powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ then 1 else 0).sum =
                mStar i j := by
              dsimp only [L, rowList]
              rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
              have hmap : (((Finset.univ.filter fun j' : W ↦ H.Adj i j').toList).map
                  (List.sum ∘ List.map (fun tail ↦
                    if Set.range (Hypermatrix.rootedIdx (Sum.inl i) tail) =
                      powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ then 1 else 0) ∘
                    fun j' ↦ if hj' : H.Adj i j' then
                      List.replicate (mStar i j')
                        (tailOf ⟨s(i, j'), H.mem_edgeSet.mpr hj'⟩ (Sum.inl i)
                          ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j')))
                    else [])).sum =
                  ∑ j' ∈ Finset.univ.filter (fun j' : W ↦ H.Adj i j'),
                    if j' = j then mStar i j else 0 := by
                have hfl : ∑ j' ∈ Finset.univ.filter (fun j' : W ↦ H.Adj i j'),
                    (if j' = j then mStar i j else 0) =
                    (((Finset.univ.filter fun j' : W ↦ H.Adj i j').toList).map
                      fun j' ↦ if j' = j then mStar i j else 0).sum := by
                  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
                rw [hfl]
                congr 1
                refine List.map_congr_left fun j' hj' ↦ ?_
                have hadj' : H.Adj i j' := (Finset.mem_filter.mp (Finset.mem_toList.mp hj')).2
                simp only [Function.comp_apply, hadj', ↓reduceDIte, List.map_replicate,
                  List.sum_replicate, smul_eq_mul,
                  htailOf_range ⟨s(i, j'), H.mem_edgeSet.mpr hadj'⟩ (Sum.inl i)
                    ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j'))]
                by_cases hjj : j' = j
                · subst hjj; simp
                · have hne : powerHyperedge H k ⟨s(i, j'), H.mem_edgeSet.mpr hadj'⟩ ≠
                      powerHyperedge H k ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ := fun h ↦ by
                    have hs' : s(i, j') = s(i, j) :=
                      congrArg Subtype.val (powerHyperedge_injective H k h)
                    rcases Sym2.eq_iff.mp hs' with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hjj h2
                    · exact H.ne_of_adj hij h1
                  simp [hne, hjj]
              rw [Function.comp_assoc, hmap, Finset.sum_ite_eq']
              simp [hij]
            rw [hLsum]
            cases y with
            | inl j' =>
              have hj' : j' ∈ s(i, j) := (mem_powerHyperedge_inl_iff H k _ j').mp hy
              simp only [Sym2.mem_iff] at hj'
              rcases hj' with hji | hjj
              · exact absurd (congrArg Sum.inl hji.symm) hxy
              · rw [hjj]; simp [m, liftArcMult_inl_inl, hij]
            | inr p =>
              rcases p with ⟨e', t⟩
              have he' : e' = ⟨s(i, j), H.mem_edgeSet.mpr hij⟩ :=
                (mem_powerHyperedge_unique_of_inr hy).symm
              subst he'
              exact (liftArcMult_inl_inr_of_adj H k mStar hij t).symm
          | inr p =>
            rcases p with ⟨e', t⟩
            have he' : e = e' := mem_powerHyperedge_unique_of_inr hx
            subst he'
            dsimp only [L, rowList]
            rw [List.map_replicate, List.sum_replicate, smul_eq_mul,
              htailOf_range e (Sum.inr (e, t))
                ((mem_powerHyperedge_inr_iff H k e (e, t)).mpr rfl)]
            simp only [↓reduceIte, mul_one]
            rcases e with ⟨e₀, he⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              have hab : H.Adj a b := H.mem_edgeSet.mp he
              exact (liftArcMult_inr_of_mem H k mStar hab t hy hxy).symm
        · push Not at hsame
          rw [rootedTupleArcMult_eq_zero_of_no_common_hyperedge hk2 hLcov
            (Or.inr fun e ⟨h1, h2⟩ ↦ hsame e h1 h2)]
          symm
          cases x with
          | inl i =>
            cases y with
            | inl j =>
              dsimp only [m]
              rw [liftArcMult_inl_inl]
              split_ifs with hij
              · exfalso
                exact hsame ⟨s(i, j), H.mem_edgeSet.mpr hij⟩
                  ((mem_powerHyperedge_inl_iff H k _ i).mpr (Sym2.mem_mk_left i j))
                  ((mem_powerHyperedge_inl_iff H k _ j).mpr (Sym2.mem_mk_right i j))
              · rfl
            | inr p =>
              rcases p with ⟨e, t⟩
              have hi : i ∉ e.1 := fun hi ↦
                hsame e ((mem_powerHyperedge_inl_iff H k e i).mpr hi)
                  ((mem_powerHyperedge_inr_iff H k e _).mpr rfl)
              exact liftArcMult_inl_inr_of_not_mem H k mStar hi t
          | inr p =>
            rcases p with ⟨e, t⟩
            have hnot : y ∉ powerHyperedge H k e := fun hy ↦
              hsame e ((mem_powerHyperedge_inr_iff H k e _).mpr rfl) hy
            exact liftArcMult_inr_of_not_mem H k mStar t hnot
    have hm_bal : (DirectedMultigraph.ofArcMult m).IsBalanced := by
      refine (DirectedMultigraph.isBalanced_ofArcMult_iff m).mpr fun x ↦ ?_
      cases x with
      | inl i =>
        have hout := sum_out_liftArcMult_inl hk hsupp i
        have hin := two_mul_sum_in_liftArcMult_inl hk hsupp heven i
        have hbi : (∑ j : W, mStar j i) = ∑ j : W, mStar i j :=
          (DirectedMultigraph.isBalanced_ofArcMult_iff mStar).mp hbal i
        rw [hbi] at hin
        set S := ∑ j : W, mStar i j
        have hrel : 2 * ((k - 1) * S) = (k - 2) * S + k * S := by
          have h2k : 2 * (k - 1) = (k - 2) + k := by omega
          calc
            2 * ((k - 1) * S) = (2 * (k - 1)) * S := by ring
            _ = ((k - 2) + k) * S := by rw [h2k]
            _ = (k - 2) * S + k * S := by ring
        dsimp only [m]
        rw [hout]
        omega
      | inr p =>
        rcases p with ⟨⟨e, he⟩, t⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp he
          dsimp only [m]
          rw [sum_in_liftArcMult_inr hk mStar hab (heven a b hab) t,
            sum_out_liftArcMult_inr hk mStar hab t]
    have hm_pos : ∀ x : PowerVert H k, 0 < (DirectedMultigraph.ofArcMult m).outdeg x := by
      intro x
      cases x with
      | inl i =>
        obtain ⟨j, hij⟩ := exists_adj_of_connected_edgeSet_nonempty hconn hedge i
        have hpos_ij := (hpar i j hij).1
        rw [DirectedMultigraph.outdeg_ofArcMult]
        by_cases h1 : 0 < mStar i j
        · have hmij : m (Sum.inl i) (Sum.inl j) = mStar i j := by
            simp [m, liftArcMult_inl_inl, hij]
          exact lt_of_lt_of_le (hmij.symm ▸ h1)
            (Finset.single_le_sum (f := fun y ↦ m (Sum.inl i) y) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (Sum.inl j)))
        · have h2 : 0 < mStar j i := by omega
          have hbal_i := (DirectedMultigraph.isBalanced_ofArcMult_iff mStar).mp hbal i
          have hout_i : 0 < ∑ v : W, mStar i v := by
            rw [← hbal_i]
            exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun u ↦ mStar u i)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
          obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hout_i.ne'
          have hiv : H.Adj i v := by
            by_contra hnot; exact hv (hsupp i v hnot)
          have hmiv : m (Sum.inl i) (Sum.inl v) = mStar i v := by
            simp [m, liftArcMult_inl_inl, hiv]
          exact lt_of_lt_of_le (hmiv.symm ▸ Nat.pos_of_ne_zero hv)
            (Finset.single_le_sum (f := fun y ↦ m (Sum.inl i) y) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (Sum.inl v)))
      | inr p =>
        rcases p with ⟨⟨e, he⟩, t⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp he
          rw [DirectedMultigraph.outdeg_ofArcMult]
          have hpos_c : 0 < m (Sum.inr (⟨s(a, b), he⟩, t)) (Sum.inl a) := by
            dsimp only [m]
            rw [liftArcMult_inr_of_mem H k mStar hab t
              ((mem_powerHyperedge_inl_iff H k _ a).mpr (Sym2.mem_mk_left a b)) Sum.inr_ne_inl]
            exact (hc_prop a b hab).2
          exact lt_of_lt_of_le hpos_c
            (Finset.single_le_sum (f := fun y ↦ m (Sum.inr (⟨s(a, b), he⟩, t)) y)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Sum.inl a)))
    have hm_conn : ∀ S : Finset (PowerVert H k), S.Nonempty → S ≠ Finset.univ →
        ∃ u ∈ S, ∃ v ∉ S, 0 < m u v + m v u := by
      intro S hSne hSuniv
      have hcore_edge : ∀ (e : H.edgeSet) (t : Fin (k - 2)) (a : W), a ∈ e.1 →
          0 < m (Sum.inr (e, t)) (Sum.inl a) := by
        intro ⟨e, he⟩ t a ha
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : H.Adj x y := H.mem_edgeSet.mp he
          dsimp only [m]
          rw [liftArcMult_inr_of_mem H k mStar hxy t
            ((mem_powerHyperedge_inl_iff H k _ a).mpr ha) Sum.inr_ne_inl]
          exact (hc_prop x y hxy).2
      by_cases h1 : ∃ (e : H.edgeSet) (t : Fin (k - 2)) (a : W) (_ : a ∈ e.1),
          (Sum.inr (e, t) ∈ S ∧ Sum.inl a ∉ S) ∨ (Sum.inl a ∈ S ∧ Sum.inr (e, t) ∉ S)
      · rcases h1 with ⟨e, t, a, ha, ⟨hS1, hS2⟩ | ⟨hS1, hS2⟩⟩
        · exact ⟨Sum.inr (e, t), hS1, Sum.inl a, hS2,
            Nat.add_pos_left (hcore_edge e t a ha) _⟩
        · exact ⟨Sum.inl a, hS1, Sum.inr (e, t), hS2,
            Nat.add_pos_right _ (hcore_edge e t a ha)⟩
      · push Not at h1
        have hS_inl_ne : ∃ a : W, Sum.inl a ∈ S := by
          obtain ⟨x, hx⟩ := hSne
          cases x with
          | inl a => exact ⟨a, hx⟩
          | inr p =>
            rcases p with ⟨⟨e, he⟩, t⟩
            induction e using Sym2.ind with
            | _ a b =>
              exact ⟨a, (h1 ⟨s(a, b), he⟩ t a (Sym2.mem_mk_left a b)).1 hx⟩
        have hS_inl_not : ∃ b : W, Sum.inl b ∉ S := by
          have hex : ∃ y : PowerVert H k, y ∉ S := by
            by_contra h; push Not at h; exact hSuniv (Finset.eq_univ_iff_forall.mpr h)
          obtain ⟨y, hy⟩ := hex
          cases y with
          | inl b => exact ⟨b, hy⟩
          | inr p =>
            rcases p with ⟨⟨e, he⟩, t⟩
            induction e using Sym2.ind with
            | _ a b =>
              by_contra h
              push Not at h
              exact hy ((h1 ⟨s(a, b), he⟩ t a (Sym2.mem_mk_left a b)).2 (h a))
        obtain ⟨a, ha⟩ := hS_inl_ne
        obtain ⟨b, hb⟩ := hS_inl_not
        obtain ⟨p⟩ := hconn a b
        have hcross : ∀ {u v : W} (q : H.Walk u v), Sum.inl u ∈ S → Sum.inl v ∉ S →
            ∃ x y : W, Sum.inl x ∈ S ∧ Sum.inl y ∉ S ∧ H.Adj x y := by
          intro u v q
          induction q with
          | nil => intro hu hv; exact absurd hu hv
          | @cons x y z hxy _ ih =>
            intro hx hz
            by_cases hy : Sum.inl y ∈ S
            · exact ih hy hz
            · exact ⟨x, y, hx, hy, hxy⟩
        obtain ⟨x, y, hxS, hyS, hxy⟩ := hcross p ha hb
        refine ⟨Sum.inl x, hxS, Sum.inl y, hyS, ?_⟩
        simp only [m, liftArcMult_inl_inl, hxy, hxy.symm, ↓reduceIte]
        exact (hpar x y hxy).1
    have : Nonempty (PowerVert H k) := ⟨Sum.inl (Classical.choice hconn.nonempty)⟩
    have hm_walk : 0 < Hypermatrix.rootedTupleWalkCount L := by
      rw [Hypermatrix.rootedTupleWalkCount_def, hLmult]
      have hpos_w := multiArcWalkCount_pos_of_isBalanced_weaklyConnected hm_bal hm_pos hm_conn
      rw [← multiArcClosedWalkCount_eq_multiArcWalkCount] at hpos_w
      convert hpos_w using 2
    refine (mem_baseEulerianArcMults_iff H k (ℓ * k) mStar).mpr ⟨m, ?_, hrestrict⟩
    exact (mem_powerEulerianArcMults_iff H k (ℓ * k) m).mpr
      ((mem_eulerianArcMults_iff (powerHypergraph H k) k (ℓ * k) m).mpr
        ⟨L, hLcov, hm_walk, hLmult⟩)

/-- Lemma 4.3 (nonemptiness characterization): for connected `H` with at
least one edge and `3 ≤ k`, `𝔇_d(H^{(k)})` is nonempty iff `k ∣ d` and `#H.edgeFinset ≤ d / k`. -/
theorem powerEulerianArcMults_nonempty_iff {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hedge : 1 ≤ #H.edgeFinset)
    {k d : ℕ} (hk : 3 ≤ k) :
    (powerEulerianArcMults H k d).Nonempty ↔ k ∣ d ∧ #H.edgeFinset ≤ d / k := by
  classical
  have hedge_ne : H.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hedge
    exact ⟨e, H.mem_edgeFinset.mp he⟩
  constructor
  · rintro ⟨m, hm⟩
    have h := dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults hk hm
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨⟨ℓ, hd_eq⟩, hle⟩
    have hd_eq' : d = ℓ * k := hd_eq.trans (mul_comm k ℓ)
    have hℓ_div : d / k = ℓ := by rw [hd_eq', Nat.mul_div_cancel ℓ (by omega : 0 < k)]
    rw [hℓ_div] at hle
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hedge
    let mStar : W → W → ℕ := fun i j ↦
      if H.Adj i j then
        if s(i, j) = e₀ then 1 + (ℓ - #H.edgeFinset) else 1
      else 0
    have hmStar_mem : mStar ∈ baseEulerianArcMults H k (ℓ * k) := by
      rw [mem_baseEulerianArcMults_iff_characterization hconn hedge_ne hk]
      refine ⟨fun i j hnot ↦ by simp [mStar, hnot], ?_, fun i j hij ↦ ?_, ?_⟩
      · refine (DirectedMultigraph.isBalanced_ofArcMult_iff mStar).mpr fun v ↦ ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [mStar]
        by_cases huv : H.Adj u v
        · simp [huv, huv.symm, Sym2.eq_swap]
        · have hvu : ¬ H.Adj v u := fun h ↦ huv h.symm
          simp [huv, hvu]
      · dsimp only [mStar]
        simp only [hij, hij.symm, ↓reduceIte, Sym2.eq_swap]
        split_ifs
        · exact ⟨by omega, ⟨1 + (ℓ - #H.edgeFinset), by ring⟩⟩
        · exact ⟨by omega, ⟨1, by ring⟩⟩
      · rw [sum_adj_eq_sum_edgeSet H mStar (fun i j hnot ↦ by simp [mStar, hnot])]
        have hterm : ∀ e : H.edgeSet,
            Sym2.lift ⟨fun i j ↦ mStar i j + mStar j i, fun _ _ ↦ add_comm _ _⟩ e.1 =
              2 + if e.1 = e₀ then 2 * (ℓ - #H.edgeFinset) else 0 := by
          intro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ i j =>
            have hij : H.Adj i j := H.mem_edgeSet.mp he
            simp only [Sym2.lift_mk, mStar, hij, hij.symm, ↓reduceIte, Sym2.eq_swap]
            split_ifs <;> omega
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
        have hcard : Fintype.card H.edgeSet = #H.edgeFinset := by
          rw [← Set.toFinset_card]; rfl
        have hite : ∑ e : H.edgeSet, (if e.1 = e₀ then 2 * (ℓ - #H.edgeFinset) else 0) =
            2 * (ℓ - #H.edgeFinset) := by
          rw [Finset.sum_eq_single (⟨e₀, H.mem_edgeFinset.mp he₀⟩ : H.edgeSet)]
          · simp
          · intro e _ hene
            have : e.1 ≠ e₀ := fun h ↦ hene (Subtype.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcard, hite]
        omega
    rw [hd_eq']
    obtain ⟨m, hm, _⟩ := (mem_baseEulerianArcMults_iff H k (ℓ * k) mStar).mp hmStar_mem
    exact ⟨m, hm⟩

/-- If `¬ (k ∣ d)` (`3 ≤ k`), then `hypergraphMomentCoeff (powerHypergraph H k) k d = 0`. -/
theorem hypergraphMomentCoeff_powerHypergraph_eq_zero_of_not_dvd {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected) (hedge : H.edgeSet.Nonempty)
    {k d : ℕ} (hk : 3 ≤ k) (hndvd : ¬ k ∣ d) :
    hypergraphMomentCoeff (powerHypergraph H k) k d = 0 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have : Nonempty (PowerVert H k) := ⟨Sum.inl (Classical.choice hconn.nonempty)⟩
  rw [hypergraphMomentCoeff_eq_sum_eulerianArcMults (by omega : 2 ≤ k)
    (powerHypergraph_vertex_covered hconn hedge k)]
  have hemp : eulerianArcMults (powerHypergraph H k) k d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    exact hndvd (dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults hk
      ((mem_powerEulerianArcMults_iff H k d m).mpr hm)).1
  simp [hemp]

/-- If `d / k < Nat.card H.edgeSet` (`3 ≤ k`), then
`hypergraphMomentCoeff (powerHypergraph H k) k d = 0`. -/
theorem hypergraphMomentCoeff_powerHypergraph_eq_zero_of_lt {W : Type*} [Finite W]
    {H : SimpleGraph W} (hconn : H.Connected) (hedge : H.edgeSet.Nonempty)
    {k d : ℕ} (hk : 3 ≤ k) (hlt : d / k < Nat.card H.edgeSet) :
    hypergraphMomentCoeff (powerHypergraph H k) k d = 0 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have : Nonempty (PowerVert H k) := ⟨Sum.inl (Classical.choice hconn.nonempty)⟩
  rw [hypergraphMomentCoeff_eq_sum_eulerianArcMults (by omega : 2 ≤ k)
    (powerHypergraph_vertex_covered hconn hedge k)]
  have hemp : eulerianArcMults (powerHypergraph H k) k d = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    have hle := (dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults hk
      ((mem_powerEulerianArcMults_iff H k d m).mpr hm)).2.1
    have hcard : #H.edgeFinset = Nat.card H.edgeSet := by
      simp only [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
    omega
  simp [hemp]

/-- Corollary of Lemma 4.3 (spectral moment vanishing): for `3 ≤ k`, `1 ≤ d`, and `¬ (k ∣ d)`,
`powerSpectralMoment G k d = 0`. -/
theorem powerSpectralMoment_eq_zero_of_not_dvd {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k d : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d) (hndvd : ¬ k ∣ d) :
    powerSpectralMoment G k d = 0 := by
  classical
  rw [powerSpectralMoment_eq_sum_connectedEdgeSubgraph G (by omega : 2 ≤ k) hd]
  have hzero : ∀ H : ConnectedEdgeSubgraph G,
      (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k d : ℂ) = 0 := fun H ↦ by
    have hedge : H.1.coe.edgeSet.Nonempty := by
      rcases H.2.2 with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.1.Adj u v := H.1.mem_edgeSet.mp he
        exact ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), huv⟩
    rw [hypergraphMomentCoeff_powerHypergraph_eq_zero_of_not_dvd H.2.1 hedge hk hndvd]
    simp
  simp [hzero]

/-- The hypergraph spectral moment coefficient `c_d(M^{(k)})` of a graph motif `M`. -/
noncomputable def motifHypergraphMomentCoeff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) (k d : ℕ) : ℝ :=
  Quotient.liftOn M (fun H ↦ hypergraphMomentCoeff (powerHypergraph H.1.1.coe k) k d)
    fun _ _ h ↦
      let ⟨e⟩ := (motifSetoid_iff G m _ _).mp h
      hypergraphMomentCoeff_powerHypergraph_congr e k d

/-- Evaluation of `motifHypergraphMomentCoeff` on a quotient class. -/
@[simp]
theorem motifHypergraphMomentCoeff_mk {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ m }) (k d : ℕ) :
    motifHypergraphMomentCoeff (Quotient.mk (motifSetoid G m) H) k d =
      hypergraphMomentCoeff (powerHypergraph H.1.1.coe k) k d := by
  rfl

/-- Evaluation of `motifHypergraphMomentCoeff` at the representative `M.out`. -/
theorem motifHypergraphMomentCoeff_eq_out {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (M : GraphMotif G m) (k d : ℕ) :
    motifHypergraphMomentCoeff M k d =
      hypergraphMomentCoeff (powerHypergraph M.out.1.1.coe k) k d := by
  conv_lhs => rw [← Quotient.out_eq M]
  rfl

/-- Eq. (2.5): for `3 ≤ k` and `1 ≤ ℓ`, the `(ℓ * k)`-th spectral moment of
`G^{(k)}` decomposes over `GraphMotif G ℓ`. -/
theorem powerSpectralMoment_eq_sum_graphMotif {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    powerSpectralMoment G k (ℓ * k) =
      ((k - 1 : ℂ) ^ (Fintype.card (PowerVert G k) - 1)) *
        ∑ M : GraphMotif G ℓ,
          (motifHypergraphMomentCoeff M k (ℓ * k) : ℂ) * (subgraphIsoCount G M : ℂ) := by
  classical
  have hd : 1 ≤ ℓ * k := Nat.mul_pos hℓ (by omega)
  rw [powerSpectralMoment_eq_sum_connectedEdgeSubgraph G (by omega : 2 ≤ k) hd]
  congr 1
  set S : Finset (ConnectedEdgeSubgraph G) :=
    Finset.univ.filter fun H : ConnectedEdgeSubgraph G ↦ Nat.card H.1.coe.edgeSet ≤ ℓ
  have hfilt : (∑ H : ConnectedEdgeSubgraph G,
        (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k (ℓ * k) : ℂ)) =
      ∑ H ∈ S, (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k (ℓ * k) : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun H _ hnot ↦ ?_
    have hgt : ℓ < Nat.card H.1.coe.edgeSet := by
      have : ¬ Nat.card H.1.coe.edgeSet ≤ ℓ := fun hle ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      omega
    have hlt : ℓ * k / k < Nat.card H.1.coe.edgeSet := by
      rwa [Nat.mul_div_cancel ℓ (by omega : 0 < k)]
    have hedge : H.1.coe.edgeSet.Nonempty := by
      rcases H.2.2 with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.1.Adj u v := H.1.mem_edgeSet.mp he
        exact ⟨s(⟨u, H.1.edge_vert huv⟩, ⟨v, H.1.edge_vert huv.symm⟩), huv⟩
    rw [hypergraphMomentCoeff_powerHypergraph_eq_zero_of_lt H.2.1 hedge hk hlt]
    simp
  rw [hfilt]
  have hsub : (∑ H ∈ S, (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k (ℓ * k) : ℂ)) =
      ∑ H : { H : ConnectedEdgeSubgraph G // Nat.card H.1.coe.edgeSet ≤ ℓ },
        (hypergraphMomentCoeff (powerHypergraph H.1.1.coe k) k (ℓ * k) : ℂ) := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_equiv
      { toFun := fun H ↦ ⟨H.1, (Finset.mem_filter.mp H.2).2⟩
        invFun := fun H ↦ ⟨H.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } (fun _ ↦ by simp only [Finset.mem_univ]) (fun _ _ ↦ rfl)
  rw [hsub, sum_connectedEdgeSubgraph_eq_sum_graphMotif G ℓ
    (fun H ↦ (hypergraphMomentCoeff (powerHypergraph H.1.coe k) k (ℓ * k) : ℂ))
    (fun _ _ ⟨e⟩ ↦
      congrArg Complex.ofReal (hypergraphMomentCoeff_powerHypergraph_congr e k (ℓ * k)))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [mul_comm]
  exact Quotient.inductionOn M fun _ ↦ rfl

/-- Lemma 4.4: for connected `H` with at least one edge,
`3 ≤ k`, and `1 ≤ ℓ`, the number `p_{2ℓ}(H)` of covering parity-closed walks of length `2ℓ` in `H`
equals the BEST sum over `𝔇*_{ℓk}(H^{(k)})`. -/
theorem coveringParityClosedWalkCount_eq_sum_baseEulerianArcMults {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hedge : 1 ≤ #H.edgeFinset) {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    (coveringParityClosedWalkCount H (2 * ℓ) : ℝ) =
      ∑ mStar ∈ baseEulerianArcMults H k (ℓ * k),
        ((2 * ℓ : ℝ) / ((DirectedMultigraph.ofArcMult mStar).arcMultFactorialProd : ℝ)) *
          (∏ v : W, (((DirectedMultigraph.ofArcMult mStar).outdeg v - 1).factorial : ℝ)) *
          ((DirectedMultigraph.ofArcMult mStar).spanningTreeCount : ℝ) := by
  classical
  have : Nonempty W := hconn.nonempty
  have hedge_ne : H.edgeSet.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hedge
    exact ⟨e, H.mem_edgeFinset.mp he⟩
  rw [coveringParityClosedWalkCount_def]
  set S : Finset (ClosedWalkOfLength H (2 * ℓ)) :=
    Finset.univ.filter fun w : ClosedWalkOfLength H (2 * ℓ) ↦
      IsParityClosedWalk w ∧ IsCoveringWalk w
  have hmaps : ∀ w ∈ S, walkArcCount w ∈ baseEulerianArcMults H k (ℓ * k) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hpar, hcov⟩
    rw [isParityClosedWalk_iff] at hpar
    rw [isCoveringWalk_iff] at hcov
    rw [mem_baseEulerianArcMults_iff_characterization hconn hedge_ne hk]
    refine ⟨fun i j hnot ↦ ?_, ?_, fun i j hij ↦ ?_, sum_walkArcCount_eq_length w⟩
    · rw [walkArcCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ht
      exact hnot (ht.1 ▸ ht.2 ▸ w.2.2 t)
    · exact (DirectedMultigraph.isBalanced_ofArcMult_iff (walkArcCount w)).mpr
        (sum_walkArcCount_right_eq_left w)
    · rw [← walkEdgeCount_mk_of_ne w (H.ne_of_adj hij)]
      exact ⟨hcov s(i, j) (H.mem_edgeSet.mpr hij), hpar s(i, j)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun mStar hmStar ↦ ?_
  obtain ⟨m, hm, rfl⟩ := (mem_baseEulerianArcMults_iff H k (ℓ * k) mStar).mp hmStar
  have hchar := (mem_baseEulerianArcMults_iff_characterization hconn hedge_ne hk
    (restrictArcMult m)).mp hmStar
  rcases hchar with ⟨hsupp, hbal, hpar, hsum⟩
  have hpos : ∀ v : W, 0 < (DirectedMultigraph.ofArcMult (restrictArcMult m)).outdeg v :=
    outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults hconn hedge_ne hk hm
  have hfib_card : #(S.filter fun w ↦ walkArcCount w = restrictArcMult m) =
      Fintype.card (DirectedMultigraph.ofArcMult (restrictArcMult m)).MultiEulerianWalk := by
    rw [← DirectedMultigraph.multiArcWalkCount_def,
      DirectedMultigraph.multiArcWalkCount_eq_card_of_pos (by omega : 1 ≤ ∑ u, ∑ v, _)]
    have hL : ∑ u : W, ∑ v : W, restrictArcMult m u v = 2 * ℓ := hsum
    have hL1 : ∑ u : W, ∑ v : W, restrictArcMult m u v + 1 = 2 * ℓ + 1 := by omega
    refine Finset.card_bij
      (fun w hw ↦ (⟨fun i ↦ w.1 (Fin.cast hL1 i),
        by
          have h0 : Fin.cast hL1 0 = 0 := Fin.ext rfl
          have hlast : Fin.cast hL1 (Fin.last _) = Fin.last (2 * ℓ) := Fin.ext (by simp)
          dsimp only
          rw [h0, hlast, w.2.1],
        fun u v ↦ by
          have hwm : walkArcCount w = restrictArcMult m := (Finset.mem_filter.mp hw).2
          conv_rhs => rw [← hwm]
          rw [walkArcCount_def]
          refine Finset.card_bij (fun t _ ↦ Fin.cast hL t)
            (fun t ht ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have hc1 : (Fin.cast hL t).castSucc = Fin.cast hL1 t.castSucc := Fin.ext rfl
              have hc2 : (Fin.cast hL t).succ = Fin.cast hL1 t.succ := Fin.ext rfl
              rwa [hc1, hc2])
            (fun t₁ _ t₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun t ht ↦ ⟨Fin.cast hL.symm t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have hc1 : Fin.cast hL1 (Fin.cast hL.symm t).castSucc = t.castSucc := Fin.ext rfl
              have hc2 : Fin.cast hL1 (Fin.cast hL.symm t).succ = t.succ := Fin.ext rfl
              rwa [hc1, hc2],
              Fin.ext rfl⟩)⟩ :
          { f : Fin ((∑ u : W, ∑ v : W, restrictArcMult m u v) + 1) → W //
            f 0 = f (Fin.last _) ∧
              ∀ u v : W, #{t : Fin (∑ u, ∑ v, restrictArcMult m u v) |
                f t.castSucc = u ∧ f t.succ = v} = restrictArcMult m u v }))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ _ w₂ _ heq
      ext i
      have h := congrFun (congrArg Subtype.val heq) (Fin.cast hL1.symm i)
      simpa using h
    · intro f _
      have hadj : ∀ t : Fin (2 * ℓ),
          H.Adj (f.1 (Fin.cast hL1.symm t.castSucc)) (f.1 (Fin.cast hL1.symm t.succ)) := by
        intro t
        by_contra hnot
        let t' : Fin (∑ u : W, ∑ v : W, restrictArcMult m u v) := Fin.cast hL.symm t
        have hpos_m : 0 < restrictArcMult m (f.1 t'.castSucc) (f.1 t'.succ) := by
          rw [← f.2.2]
          exact Finset.card_pos.mpr ⟨t', by simp⟩
        have hc1 : Fin.cast hL1.symm t.castSucc = t'.castSucc := Fin.ext rfl
        have hc2 : Fin.cast hL1.symm t.succ = t'.succ := Fin.ext rfl
        rw [hc1, hc2] at hnot
        exact hpos_m.ne' (hsupp _ _ hnot)
      let w : ClosedWalkOfLength H (2 * ℓ) :=
        ⟨fun i ↦ f.1 (Fin.cast hL1.symm i),
          by
            have h0 : Fin.cast hL1.symm 0 = 0 := Fin.ext rfl
            have hlast : Fin.cast hL1.symm (Fin.last (2 * ℓ)) = Fin.last _ :=
              Fin.ext (by simp)
            dsimp only
            rw [h0, hlast, f.2.1],
          hadj⟩
      have hw_arc : walkArcCount w = restrictArcMult m := by
        funext u v
        rw [walkArcCount_def, ← f.2.2 u v]
        refine Finset.card_bij (fun t _ ↦ Fin.cast hL.symm t)
          (fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hc1 : (Fin.cast hL.symm t).castSucc = Fin.cast hL1.symm t.castSucc := Fin.ext rfl
            have hc2 : (Fin.cast hL.symm t).succ = Fin.cast hL1.symm t.succ := Fin.ext rfl
            dsimp only [w] at ht
            rwa [hc1, hc2])
          (fun t₁ _ t₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun t ht ↦ ⟨Fin.cast hL t, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            have hc1 : Fin.cast hL1.symm (Fin.cast hL t).castSucc = t.castSucc := Fin.ext rfl
            have hc2 : Fin.cast hL1.symm (Fin.cast hL t).succ = t.succ := Fin.ext rfl
            dsimp only [w]
            rwa [hc1, hc2],
            Fin.ext rfl⟩)
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩,
        hw_arc⟩, ?_⟩
      · rw [isParityClosedWalk_iff]
        intro e
        by_cases he : e ∈ H.edgeSet
        · induction e using Sym2.ind with
          | _ i j =>
            have hij : H.Adj i j := H.mem_edgeSet.mp he
            rw [walkEdgeCount_mk_of_ne w (H.ne_of_adj hij), hw_arc]
            exact (hpar i j hij).2
        · rw [walkEdgeCount_eq_zero_of_not_mem w he]
          exact Even.zero
      · rw [isCoveringWalk_iff]
        intro e he
        induction e using Sym2.ind with
        | _ i j =>
          have hij : H.Adj i j := H.mem_edgeSet.mp he
          rw [walkEdgeCount_mk_of_ne w (H.ne_of_adj hij), hw_arc]
          exact (hpar i j hij).1
      · apply Subtype.ext; funext i
        simp [w]
  rw [hfib_card, hbal.card_multiEulerianWalk_cast_eq hpos, DirectedMultigraph.card_edge_ofArcMult,
    hsum]
  push_cast
  ring

end Papers.arxiv_2302_10496
