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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2306_17418.DualGraph
public import Papers.arxiv_2306_17418.VietorisRipsPersistence

/-!
# Activation-Hamming Persistence, Network Witnesses, and Manifold Samplings

Formalizes the activation-Hamming pseudometric and matrix, the `ReluFFNN` Hamming persistence
bridge, cross-metric sensitivity (`coordReluNet`), the `Fin 4` circle `ReluFFNN` witness
(`circleQuadNet`, `β₀ = 1, β₁ = 1` at `t = 2`, `β₁ = 0` at `t = 4`), monotone Boolean matrix
combinations (`maxDistMatrix`, `minDistMatrix`, `exists_minDistMatrix_not_triangle`), and
parametric circle and Clifford `2`-torus samplings from Section 4.2, Section 5, and Appendix C of
Liu–Cole–Peterson–Kirby (`arXiv:2306.17418v1`, `arXiv.tex`).

## Main declarations

- `activationHammingDist`, `activationHammingMatrix`, `ReluFFNN.hammingMatrix`,
  `ReluFFNN.hammingMatrix_eq_zero_of_mem_interior`,
  `ReluFFNN.hammingMatrix_pos_natCast_of_distinct_interiors`,
  `ReluFFNN.hammingMatrix_le_dist_dualGraph`,
  `ReluFFNN.hammingMatrix_eq_dist_dualGraph_layer_one`,
  `ReluFFNN.exists_barcode_networkHammingPersistenceModule`, `coordReluNet`,
  `exists_euclideanIsometry_networkHammingMatrix_ne`, `circleQuadNet`,
  `bettiNumber_vietorisRipsComplex_circleQuad_two_zero`,
  `bettiNumber_vietorisRipsComplex_circleQuad_two_one`, `bettiNumber_top_succ`,
  `bettiNumber_vietorisRipsComplex_circleQuad_four_one`,
  `bettiNumber_vietorisRipsComplex_circleQuadNet`, `maxDistMatrix`, `minDistMatrix`,
  `exists_minDistMatrix_not_triangle`, `circleSample`, `torusSample`,
  `sampleDistMatrix_circleSample_shift`, `injOn_circleSample_Ico`, `injOn_torusSample_Ico`.

## Source correspondence

Section 4.2 (`arXiv.tex` lines 443–527), Section 5 (`\label{sec:concl}`, lines 530–532),
Appendix C (`\label{appendix:example}`, lines 617–631). Formalization notes: None.
-/

public section
noncomputable section
universe u v
namespace Papers.arxiv_2306_17418
open Polynomial
open scoped DirectSum

/-! ### 1. Activation-Hamming pseudometric and distance matrix -/

section ActivationHamming
variable {X κ ι : Type*} [Fintype κ]

/-- Activation-Hamming distance `d_H(s(x), s(y))` between `x, y : X`. -/
def activationHammingDist (bitMap : X → (κ → Bool)) (x y : X) : ℕ :=
  hammingDist (bitMap x) (bitMap y)
theorem activationHammingDist_def (bitMap : X → (κ → Bool)) (x y : X) :
    activationHammingDist bitMap x y = hammingDist (bitMap x) (bitMap y) := by rfl
@[simp] theorem activationHammingDist_self (bitMap : X → (κ → Bool)) (x : X) :
    activationHammingDist bitMap x x = 0 := hammingDist_self (bitMap x)
theorem activationHammingDist_comm (bitMap : X → (κ → Bool)) (x y : X) :
    activationHammingDist bitMap x y = activationHammingDist bitMap y x := hammingDist_comm _ _
theorem activationHammingDist_triangle (bitMap : X → (κ → Bool)) (x y z : X) :
    activationHammingDist bitMap x z ≤
      activationHammingDist bitMap x y + activationHammingDist bitMap y z :=
  hammingDist_triangle _ _ _
@[simp] theorem activationHammingDist_eq_zero_iff {bitMap : X → (κ → Bool)} {x y : X} :
    activationHammingDist bitMap x y = 0 ↔ bitMap x = bitMap y := hammingDist_eq_zero
theorem activationHammingDist_pos_iff {bitMap : X → (κ → Bool)} {x y : X} :
    0 < activationHammingDist bitMap x y ↔ bitMap x ≠ bitMap y := hammingDist_pos
theorem activationHammingDist_le_card (bitMap : X → (κ → Bool)) (x y : X) :
    activationHammingDist bitMap x y ≤ Fintype.card κ := hammingDist_le_card_fintype

/-- Network-driven pairwise activation-Hamming distance matrix on a sample `x : ι → X`. -/
def activationHammingMatrix (bitMap : X → (κ → Bool)) (x : ι → X) : Matrix ι ι ℝ :=
  sampleDistMatrix (fun a b ↦ (activationHammingDist bitMap a b : ℝ)) x
theorem activationHammingMatrix_def (bitMap : X → (κ → Bool)) (x : ι → X) :
    activationHammingMatrix bitMap x =
      sampleDistMatrix (fun a b ↦ (activationHammingDist bitMap a b : ℝ)) x := by rfl
@[simp, grind =] theorem activationHammingMatrix_apply (bitMap : X → (κ → Bool)) (x : ι → X)
    (i j : ι) :
    activationHammingMatrix bitMap x i j = (activationHammingDist bitMap (x i) (x j) : ℝ) := by
  rfl
theorem activationHammingMatrix_diag (bitMap : X → (κ → Bool)) (x : ι → X) (i : ι) :
    activationHammingMatrix bitMap x i i = 0 := by simp [activationHammingMatrix_apply]
theorem activationHammingMatrix_comm (bitMap : X → (κ → Bool)) (x : ι → X) (i j : ι) :
    activationHammingMatrix bitMap x i j = activationHammingMatrix bitMap x j i := by
  simp [activationHammingMatrix_apply, activationHammingDist_comm]
/-- `activationHammingMatrix bitMap x` is symmetric. -/
theorem isSymm_activationHammingMatrix (bitMap : X → (κ → Bool)) (x : ι → X) :
    (activationHammingMatrix bitMap x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ activationHammingMatrix_comm bitMap x j i
theorem activationHammingMatrix_nonneg (bitMap : X → (κ → Bool)) (x : ι → X) (i j : ι) :
    0 ≤ activationHammingMatrix bitMap x i j := by rw [activationHammingMatrix_apply]; positivity
/-- Entries of `activationHammingMatrix bitMap x` satisfy the triangle inequality. -/
theorem activationHammingMatrix_triangle (bitMap : X → (κ → Bool)) (x : ι → X) (i j k : ι) :
    activationHammingMatrix bitMap x i k ≤
      activationHammingMatrix bitMap x i j + activationHammingMatrix bitMap x j k := by
  simp only [activationHammingMatrix_apply, ← Nat.cast_add, Nat.cast_le]
  exact activationHammingDist_triangle bitMap (x i) (x j) (x k)
theorem activationHammingMatrix_eq_zero_iff {bitMap : X → (κ → Bool)} {x : ι → X} {i j : ι} :
    activationHammingMatrix bitMap x i j = 0 ↔ bitMap (x i) = bitMap (x j) := by
  rw [activationHammingMatrix_apply, Nat.cast_eq_zero, activationHammingDist_eq_zero_iff]
theorem activationHammingMatrix_pos_iff {bitMap : X → (κ → Bool)} {x : ι → X} {i j : ι} :
    0 < activationHammingMatrix bitMap x i j ↔ bitMap (x i) ≠ bitMap (x j) := by
  rw [activationHammingMatrix_apply, Nat.cast_pos, activationHammingDist_pos_iff]
/-- Off-diagonal entries are positive integers for injective `bitMap ∘ x`. -/
theorem activationHammingMatrix_offDiag_pos_natCast_of_injective {bitMap : X → (κ → Bool)}
    {x : ι → X} (hInj : Function.Injective (bitMap ∘ x)) {i j : ι} (hij : i ≠ j) :
    ∃ n : ℕ, 0 < n ∧ activationHammingMatrix bitMap x i j = (n : ℝ) :=
  ⟨_, activationHammingDist_pos_iff.mpr (hInj.ne hij), by rfl⟩
theorem activationHammingMatrix_pos_of_injective {bitMap : X → (κ → Bool)} {x : ι → X}
    (hInj : Function.Injective (bitMap ∘ x)) {i j : ι} (hij : i ≠ j) :
    0 < activationHammingMatrix bitMap x i j := activationHammingMatrix_pos_iff.mpr (hInj.ne hij)
end ActivationHamming

/-! ### 2. Direct `ReluFFNN` Hamming persistence bridge -/

namespace ReluFFNN
section HammingBridge

/-- Pairwise activation-Hamming distance matrix induced by `N : ReluFFNN L` on sample `x`. -/
def hammingMatrix {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ)) :
    Matrix ι ι ℝ := activationHammingMatrix N.bitVec x
theorem hammingMatrix_def {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ)) :
    N.hammingMatrix x = activationHammingMatrix N.bitVec x := by rfl
@[simp, grind =] theorem hammingMatrix_apply {L : ℕ} (N : ReluFFNN L) {ι : Type*}
    (x : ι → (Fin N.inputDim → ℝ)) (i j : ι) :
    N.hammingMatrix x i j = (hammingDist (N.bitVec (x i)) (N.bitVec (x j)) : ℝ) := by rfl
theorem hammingMatrix_diag {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ))
    (i : ι) : N.hammingMatrix x i i = 0 := by simp [hammingMatrix_apply]
theorem isSymm_hammingMatrix {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ)) :
    (N.hammingMatrix x).IsSymm := isSymm_activationHammingMatrix N.bitVec x
theorem hammingMatrix_nonneg {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ))
    (i j : ι) : 0 ≤ N.hammingMatrix x i j := activationHammingMatrix_nonneg N.bitVec x i j
theorem hammingMatrix_triangle {L : ℕ} (N : ReluFFNN L) {ι : Type*} (x : ι → (Fin N.inputDim → ℝ))
    (i j k : ι) : N.hammingMatrix x i k ≤ N.hammingMatrix x i j + N.hammingMatrix x j k :=
  activationHammingMatrix_triangle N.bitVec x i j k
/-- Sample points in the interior of the same activation polyhedron have Hamming entry `0`. -/
theorem hammingMatrix_eq_zero_of_mem_interior {L : ℕ} (N : ReluFFNN L) {ι : Type*}
    {x : ι → (Fin N.inputDim → ℝ)} {s : N.HiddenNode → Bool} {i j : ι}
    (hi : x i ∈ interior (N.polyhedron s)) (hj : x j ∈ interior (N.polyhedron s)) :
    N.hammingMatrix x i j = 0 := by
  simp [hammingMatrix_apply, N.bitVec_eq_of_mem_interior_polyhedron hi hj]
theorem hammingMatrix_eq_zero_of_mem_interior_cell {L : ℕ} (N : ReluFFNN L) {ι : Type*}
    {x : ι → (Fin N.inputDim → ℝ)} {C : N.FullDimCell} {i j : ι}
    (hi : x i ∈ interior C.1) (hj : x j ∈ interior C.1) : N.hammingMatrix x i j = 0 := by
  simp [hammingMatrix_apply, ← N.cellBitVec_eq_of_mem_interior hi,
    ← N.cellBitVec_eq_of_mem_interior hj]
/-- Injective samples in interiors of distinct polyhedra yield a hollow, symmetric matrix with
strictly positive natural off-diagonal entries. -/
theorem hammingMatrix_pos_natCast_of_distinct_interiors {L : ℕ} (N : ReluFFNN L) {ι : Type*}
    {x : ι → (Fin N.inputDim → ℝ)} {s : ι → N.HiddenNode → Bool}
    (hs : Function.Injective (fun i ↦ N.polyhedron (s i)))
    (hx : ∀ i, x i ∈ interior (N.polyhedron (s i))) :
    (∀ i, N.hammingMatrix x i i = 0) ∧ (N.hammingMatrix x).IsSymm ∧
      (∀ {i j : ι}, i ≠ j → ∃ n : ℕ, 0 < n ∧ N.hammingMatrix x i j = (n : ℝ)) := by
  have hInj : Function.Injective (N.bitVec ∘ x) := fun i j hij ↦ by
    by_contra hne; exact N.bitVec_ne_of_mem_interior_polyhedron (hs.ne hne) (hx i) (hx j) hij
  exact ⟨N.hammingMatrix_diag x, N.isSymm_hammingMatrix x, fun hij ↦
    activationHammingMatrix_offDiag_pos_natCast_of_injective hInj hij⟩
theorem hammingMatrix_pos_natCast_of_distinct_cells {L : ℕ} (N : ReluFFNN L) {ι : Type*}
    {x : ι → (Fin N.inputDim → ℝ)} {C : ι → N.FullDimCell} (hC : Function.Injective C)
    (hx : ∀ i, x i ∈ interior (C i).1) :
    (∀ i, N.hammingMatrix x i i = 0) ∧ (N.hammingMatrix x).IsSymm ∧
      (∀ {i j : ι}, i ≠ j → ∃ n : ℕ, 0 < n ∧ N.hammingMatrix x i j = (n : ℝ)) :=
  N.hammingMatrix_pos_natCast_of_distinct_interiors (s := fun i ↦ N.cellBitVec (C i))
    (fun _ _ hij ↦ hC (Subtype.ext (by simpa [N.polyhedron_cellBitVec] using hij)))
    (fun i ↦ by simpa [N.polyhedron_cellBitVec] using hx i)
/-- Under `N.NoCodimOneDoubleZero`, for `x i ∈ interior (C i).1` with `C i` reachable from `C j`,
`N.hammingMatrix x i j ≤ N.dualGraph.dist (C i) (C j)`. -/
theorem hammingMatrix_le_dist_dualGraph {L : ℕ} (N : ReluFFNN L) (hgp : N.NoCodimOneDoubleZero)
    {ι : Type*} {x : ι → (Fin N.inputDim → ℝ)} {C : ι → N.FullDimCell}
    (hx : ∀ i, x i ∈ interior (C i).1) {i j : ι} (hreach : N.dualGraph.Reachable (C i) (C j)) :
    N.hammingMatrix x i j ≤ N.dualGraph.dist (C i) (C j) := by
  rw [hammingMatrix_apply, ← N.cellBitVec_eq_of_mem_interior (hx i),
    ← N.cellBitVec_eq_of_mem_interior (hx j), Nat.cast_le]
  exact N.hammingDist_le_dist_dualGraph hgp hreach
/-- For `L = 1` with nonzero hidden weights and `NoCodimOneDoubleZero`, `N.hammingMatrix x i j`
equals `N.dualGraph.dist (C i) (C j)` for interior cell samples. -/
theorem hammingMatrix_eq_dist_dualGraph_layer_one (N : ReluFFNN 1)
    (hw : ∀ j : Fin (N.hiddenWidth 0), N.hiddenWeight 0 j ≠ 0) (hgp : N.NoCodimOneDoubleZero)
    {ι : Type*} {x : ι → (Fin N.inputDim → ℝ)} {C : ι → N.FullDimCell}
    (hx : ∀ i, x i ∈ interior (C i).1) (i j : ι) :
    N.hammingMatrix x i j = N.dualGraph.dist (C i) (C j) := by
  rw [hammingMatrix_apply, ← N.cellBitVec_eq_of_mem_interior (hx i),
    ← N.cellBitVec_eq_of_mem_interior (hx j), N.dist_dualGraph_eq_hammingDist_layer_one hw hgp]
/-- Graded `𝔽[X]` persistence module associated to `N.hammingMatrix x`. -/
abbrev networkHammingPersistenceModule {L : ℕ} (N : ReluFFNN L) {ι : Type u} [LinearOrder ι]
    (𝔽 : Type v) [Field 𝔽] (x : ι → (Fin N.inputDim → ℝ)) (i : ℕ) {k : ℕ} {t : Fin k → ℝ}
    (ht : Monotone t) : Type (max u v) :=
  vietorisRipsPersistenceModule 𝔽 (N.isSymm_hammingMatrix x) i ht
/-- Finite generation of `N.networkHammingPersistenceModule 𝔽 x i ht` over `𝔽[X]`. -/
theorem moduleFinite_networkHammingPersistenceModule {L : ℕ} (N : ReluFFNN L) {ι : Type u}
    [Finite ι] [LinearOrder ι] (𝔽 : Type v) [Field 𝔽] (x : ι → (Fin N.inputDim → ℝ)) (i : ℕ)
    {k : ℕ} {t : Fin k → ℝ} (ht : Monotone t) :
    Module.Finite 𝔽[X] (N.networkHammingPersistenceModule 𝔽 x i ht) :=
  moduleFinite_vietorisRipsPersistenceModule 𝔽 (N.isSymm_hammingMatrix x) i ht
/-- PID interval barcode decomposition for `N.networkHammingPersistenceModule 𝔽 x i ht`. -/
theorem exists_barcode_networkHammingPersistenceModule {L : ℕ} (N : ReluFFNN L) {ι : Type u}
    [Finite ι] [LinearOrder ι] (𝔽 : Type v) [Field 𝔽] (x : ι → (Fin N.inputDim → ℝ)) (i : ℕ)
    {k : ℕ} {t : Fin k → ℝ} (ht : Monotone t) :
    ∃ (n_free n_tor : ℕ)
      (g : Fin n_free ⊕ Fin n_tor → N.networkHammingPersistenceModule 𝔽 x i ht)
      (birthFree : Fin n_free → Fin k) (birthTor deathTor : Fin n_tor → Fin k)
      (m : Fin n_tor → ℕ),
      (∀ r, g (.inl r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex (N.hammingMatrix x)
          (N.isSymm_hammingMatrix x) (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽
          (N.isSymm_hammingMatrix x) i (ht hab))).piece (-(birthFree r : ℤ))) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (N.networkHammingPersistenceModule 𝔽 x i ht) (g (.inl r)) = ⊥) ∧
      (∀ r, g (.inr r) ∈ (persistenceInternalGrading
        (V := fun j : Fin k ↦ (vietorisRipsComplex (N.hammingMatrix x)
          (N.isSymm_hammingMatrix x) (t j)).SimplicialHomology 𝔽 i)
        (fun {a b : Fin k} (hab : a ≤ b) ↦ vietorisRipsHomologyMap 𝔽
          (N.isSymm_hammingMatrix x) i (ht hab))).piece (-(birthTor r : ℤ))) ∧
      (∀ r, m r ≠ 0) ∧ (∀ r, (birthTor r : ℕ) + m r < k) ∧ (∀ r, birthTor r < deathTor r) ∧
      (∀ r, t (birthTor r) ≤ t (deathTor r)) ∧
      (∀ r, (deathTor r : ℕ) = (birthTor r : ℕ) + m r) ∧
      (∀ r, Ideal.torsionOf 𝔽[X] (N.networkHammingPersistenceModule 𝔽 x i ht) (g (.inr r)) =
        Ideal.span {X ^ m r}) ∧ DirectSum.IsInternal (fun r ↦ 𝔽[X] ∙ g r) :=
  exists_barcode_vietorisRipsPersistenceModule 𝔽 (N.isSymm_hammingMatrix x) i ht
end HammingBridge
end ReluFFNN

/-! ### 3. Cross-metric sensitivity and coordinatewise `ReluFFNN` witness -/

section CrossMetricSensitivity

private lemma hammingDist_layerOne_eq {N : ReluFFNN 1} {d : ℕ} (hd : N.hiddenWidth 0 = d)
    {f₁ f₂ : N.HiddenNode → Bool} {g₁ g₂ : Fin d → Bool}
    (h₁ : ∀ j : Fin d, f₁ ⟨0, hd ▸ j⟩ = g₁ j) (h₂ : ∀ j : Fin d, f₂ ⟨0, hd ▸ j⟩ = g₂ j) :
    hammingDist f₁ f₂ = hammingDist g₁ g₂ := by
  classical
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.2.1, by rw [← hd, Subsingleton.elim 0 p.1]; exact p.2.2⟩)
    (fun ⟨i, j⟩ hp ↦ ?_) (fun ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ h ↦ ?_)
    (fun j hj ↦ ⟨⟨0, hd ▸ j⟩, ?_, by subst hd; rfl⟩)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hj : (⟨0, hd ▸ ⟨j.1, hd ▸ j.2⟩⟩ : N.HiddenNode) = ⟨0, j⟩ := by subst hd; rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hp ⊢
    rwa [← h₁ ⟨j.1, hd ▸ j.2⟩, ← h₂ ⟨j.1, hd ▸ j.2⟩, hj]
  · simpa [h₁ j, h₂ j] using hj
  · obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
    obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj h)))

/-- Coordinatewise ReLU bit map `j ↦ decide (x j > 0)` on `EuclideanSpace ℝ (Fin d)`. -/
def coordReluBitMap {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → Bool :=
  fun j ↦ decide (x j > 0)
theorem coordReluBitMap_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordReluBitMap x = fun j ↦ decide (x j > 0) := by rfl
@[simp, grind =] theorem coordReluBitMap_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : coordReluBitMap x j = decide (x j > 0) := by rfl

/-- Genuine 1-hidden-layer `ReluFFNN 1` with `W₁ = I_d, b₁ = 0` realizing `coordReluBitMap`. -/
@[expose] def coordReluNet (d : ℕ) : ReluFFNN 1 where
  width := fun _ ↦ d
  params := fun _ ↦ ((1 : Matrix (Fin d) (Fin d) ℝ), 0)

/-- The binary activation vector of `coordReluNet d` coincides with `coordReluBitMap`. -/
theorem coordReluNet_bitVec_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (coordReluNet d).bitVec x.ofLp ⟨0, j⟩ = coordReluBitMap x j := by
  rw [ReluFFNN.bitVec_apply (coordReluNet d) x.ofLp 0 j,
    ReluFFNN.preActivation_zero_apply (coordReluNet d) x.ofLp j, ReluFFNN.hiddenWeight_def,
    ReluFFNN.weight_def, ReluFFNN.hiddenBias_def, ReluFFNN.bias_def]
  change decide (((1 : Matrix (Fin d) (Fin d) ℝ) j ⬝ᵥ x.ofLp + 0) > 0) = _
  simp [dotProduct, Matrix.one_apply]

/-- `coordReluNet d`'s `hammingMatrix` equals `activationHammingMatrix coordReluBitMap`. -/
theorem hammingMatrix_coordReluNet_eq {d : ℕ} {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin d)) :
    (coordReluNet d).hammingMatrix (fun i ↦ (x i).ofLp) =
      activationHammingMatrix coordReluBitMap x := by
  ext i j
  rw [ReluFFNN.hammingMatrix_apply (coordReluNet d) (fun i ↦ (x i).ofLp) i j,
    activationHammingMatrix_apply coordReluBitMap x i j, activationHammingDist_def]
  exact congrArg Nat.cast (hammingDist_layerOne_eq rfl
    (coordReluNet_bitVec_eq (x i)) (coordReluNet_bitVec_eq (x j)))

/-- Cross-metric sensitivity witness (`arXiv:2306.17418v1`, Section 4.2, line 494). -/
theorem exists_euclideanIsometry_activationHammingMatrix_ne :
    ∃ (f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      sampleDistMatrix dist (f ∘ x) = sampleDistMatrix dist x ∧
      activationHammingMatrix coordReluBitMap (f ∘ x) ≠
        activationHammingMatrix coordReluBitMap x := by
  let s : ℝ := 1 / Real.sqrt 2
  let f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap :=
        { toFun := fun u ↦ WithLp.toLp 2 ![s * (u 0 - u 1), s * (u 0 + u 1)]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
      norm_map' := fun u ↦ by
        have hs2 : s ^ 2 = 1 / 2 := by
          dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
          sq_abs]
        linear_combination (2 * ((u 0) ^ 2 + (u 1) ^ 2)) * hs2 }
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  refine ⟨f, x, sampleDistMatrix_comp_isometry f.isometry x, fun hEq ↦ ?_⟩
  have h01 := congrArg (fun M ↦ M 0 1) hEq
  have hs : 0 < s := by dsimp [s]; positivity
  have hneg : ¬ (-s > 0) := by linarith
  have hbit : coordReluBitMap (x 0) = ![true, false] ∧ coordReluBitMap (x 1) = ![false, true] ∧
      coordReluBitMap (f (x 0)) = ![true, true] ∧
      coordReluBitMap (f (x 1)) = ![false, true] := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [f, x, hs, hneg]
  simp only [activationHammingMatrix_apply, Function.comp_apply, activationHammingDist_def,
    hbit.1, hbit.2.1, hbit.2.2.1, hbit.2.2.2, Nat.cast_inj] at h01
  exact absurd h01 (by decide)

/-- Cross-metric sensitivity witness formulated directly on `(coordReluNet 2).hammingMatrix`. -/
theorem exists_euclideanIsometry_networkHammingMatrix_ne :
    ∃ (f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      sampleDistMatrix dist (f ∘ x) = sampleDistMatrix dist x ∧
      (coordReluNet 2).hammingMatrix (fun i ↦ (f (x i)).ofLp) ≠
        (coordReluNet 2).hammingMatrix (fun i ↦ (x i).ofLp) := by
  obtain ⟨f, x, hEucl, hHam⟩ := exists_euclideanIsometry_activationHammingMatrix_ne
  exact ⟨f, x, hEucl, fun hEq ↦ hHam <| (hammingMatrix_coordReluNet_eq (f ∘ x)).symm.trans
    (hEq.trans (hammingMatrix_coordReluNet_eq x))⟩
end CrossMetricSensitivity

/-! ### 4. Circle `Fin 4` `ReluFFNN` witness and Betti-number birth/death computation -/

section CircleQuadWitness
open TauCeti (OrderedSimplicialChain)
open AbstractSimplicialComplex (RealizationCell)

/-- Four evenly spaced sample points on the unit circle `(0, cos θ, sin θ)` in `ℝ³`. -/
def circleQuadSample : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0, 1, 0] | 1 => WithLp.toLp 2 ![0, 0, 1]
  | 2 => WithLp.toLp 2 ![0, -1, 0] | 3 => WithLp.toLp 2 ![0, 0, -1]
theorem norm_circleQuadSample (p : Fin 4) :
    circleQuadSample p 0 = 0 ∧ ‖circleQuadSample p‖ = 1 := by
  fin_cases p <;> refine ⟨rfl, ?_⟩ <;>
    (rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num [circleQuadSample])
/-- Four-neuron ReLU activation bit map partitioning `{0} × ℝ²` into four quadrants. -/
def circleQuadBitMap (x : EuclideanSpace ℝ (Fin 3)) : Fin 4 → Bool :=
  ![decide (x 1 + x 2 > 0), decide (-x 1 + x 2 > 0),
    decide (-x 1 - x 2 > 0), decide (x 1 - x 2 > 0)]
/-- Genuine 1-hidden-layer `ReluFFNN 1` with four hidden neurons realizing `circleQuadBitMap`. -/
@[expose] def circleQuadNet : ReluFFNN 1 where
  width := ![3, 4, 1]
  params := fun k ↦ match k with
    | ⟨0, _⟩ => (![![0, 1, 1], ![0, -1, 1], ![0, -1, -1], ![0, 1, -1]], 0)
    | ⟨1, _⟩ => (0, 0)
/-- The binary activation vector of `circleQuadNet` coincides with `circleQuadBitMap`. -/
theorem circleQuadNet_bitVec_eq (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    circleQuadNet.bitVec x.ofLp ⟨0, j⟩ = circleQuadBitMap x j := by
  let W : Matrix (Fin 4) (Fin 3) ℝ := ![![0, 1, 1], ![0, -1, 1], ![0, -1, -1], ![0, 1, -1]]
  have hp : circleQuadNet.preActivation 0 x.ofLp j = W j ⬝ᵥ x.ofLp := by
    rw [ReluFFNN.preActivation_zero_apply circleQuadNet x.ofLp j]; exact add_zero _
  have hdot : W j ⬝ᵥ x.ofLp = ![x 1 + x 2, -x 1 + x 2, -x 1 - x 2, x 1 - x 2] j := by
    fin_cases j <;> simp [W, dotProduct, Fin.sum_univ_three] <;> ring
  rw [ReluFFNN.bitVec_apply circleQuadNet x.ofLp 0 j, hp, hdot]; fin_cases j <;> rfl
/-- `circleQuadNet.hammingMatrix` equals `activationHammingMatrix` on `circleQuadSample`. -/
theorem hammingMatrix_circleQuadNet_eq :
    circleQuadNet.hammingMatrix (fun i ↦ (circleQuadSample i).ofLp) =
      activationHammingMatrix circleQuadBitMap circleQuadSample := by
  ext i j
  rw [ReluFFNN.hammingMatrix_apply circleQuadNet (fun i ↦ (circleQuadSample i).ofLp) i j,
    activationHammingMatrix_apply circleQuadBitMap circleQuadSample i j,
    activationHammingDist_def]
  exact congrArg Nat.cast (hammingDist_layerOne_eq rfl
    (circleQuadNet_bitVec_eq (circleQuadSample i))
    (circleQuadNet_bitVec_eq (circleQuadSample j)))

private theorem circleQuadBitMap_sample :
    circleQuadBitMap ∘ circleQuadSample =
      ![![true, false, false, true], ![true, true, false, false],
        ![false, true, true, false], ![false, false, true, true]] := by
  ext p j; fin_cases p <;> fin_cases j <;> norm_num [circleQuadBitMap, circleQuadSample]
private theorem activationHammingDist_circleQuad (i j : Fin 4) :
    activationHammingDist circleQuadBitMap (circleQuadSample i) (circleQuadSample j) =
      if i = j then 0 else if (SimpleGraph.cycleGraph 4).Adj i j then 2 else 4 := by
  rw [activationHammingDist_def]
  change hammingDist ((circleQuadBitMap ∘ circleQuadSample) i)
    ((circleQuadBitMap ∘ circleQuadSample) j) = _
  rw [circleQuadBitMap_sample]; revert i j; decide

@[simp] theorem thresholdGraph_circleQuad_two :
    thresholdGraph (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 2 =
      SimpleGraph.cycleGraph 4 := by
  ext i j
  change (i ≠ j ∧ (activationHammingDist circleQuadBitMap (circleQuadSample i)
    (circleQuadSample j) : ℝ) ≤ ((2 : ℕ) : ℝ)) ↔ (SimpleGraph.cycleGraph 4).Adj i j
  rw [Nat.cast_le, activationHammingDist_circleQuad]; revert i j; decide
@[simp] theorem vietorisRipsComplex_circleQuad_two :
    vietorisRipsComplex (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 2 =
      (SimpleGraph.cycleGraph 4).cliqueComplex := by
  rw [vietorisRipsComplex_def, thresholdGraph_circleQuad_two]
@[simp] theorem vietorisRipsComplex_circleQuad_four :
    vietorisRipsComplex (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 4 = ⊤ := by
  have htop : thresholdGraph (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 4 = ⊤ := by
    ext i j
    change (i ≠ j ∧ (activationHammingDist circleQuadBitMap (circleQuadSample i)
      (circleQuadSample j) : ℝ) ≤ ((4 : ℕ) : ℝ)) ↔ i ≠ j
    rw [Nat.cast_le, activationHammingDist_circleQuad]; revert i j; decide
  rw [vietorisRipsComplex_def, htop, SimpleGraph.cliqueComplex_top]

private theorem single_vertex_sub_mem_range_boundary_of_edge {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {u v : ι} (hlt : u < v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    Finsupp.single (RealizationCell.vertex K v) (1 : 𝔽) -
      Finsupp.single (RealizationCell.vertex K u) (1 : 𝔽) ∈
      LinearMap.range (OrderedSimplicialChain.boundary (K := K) 𝔽 0) := by
  let e := (RealizationCell.vertex K u).cone v (fun w hw ↦
    (Finset.mem_singleton.mp (RealizationCell.vertex_val K u ▸ hw)) ▸ hlt)
    (by simpa [Finset.pair_comm] using hmem)
  refine ⟨Finsupp.single e 1, ?_⟩
  rw [OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
  change (-1) ^ 0 • Finsupp.single (e.face 0) 1 +
    (-1) ^ 1 • Finsupp.single (e.face (Fin.last 1)) 1 = _
  rw [RealizationCell.face_cone_zero, RealizationCell.face_cone_last]; simp [sub_eq_add_neg]

private theorem bettiNumber_zero_eq_one_of_connected_to_base {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] (v₀ : ι)
    (hconn : ∀ w : ι,
      Finsupp.single (RealizationCell.vertex K w) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex K v₀) (1 : 𝔽) ∈
        LinearMap.range (OrderedSimplicialChain.boundary (K := K) 𝔽 0)) :
    K.bettiNumber 𝔽 0 = 1 := by
  let ε : OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 := Finsupp.linearCombination 𝔽 (fun _ ↦ 1)
  have hker : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by ext x; simp
  have hrange : LinearMap.range (OrderedSimplicialChain.boundary (K := K) 𝔽 0) =
      LinearMap.ker ε := by
    refine le_antisymm (LinearMap.range_le_ker_iff.mpr
      (OrderedSimplicialChain.augmentation_comp_boundary 𝔽)) fun z hz ↦ ?_
    have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex K v₀) 1 +
        ∑ c ∈ z.support, z c • (Finsupp.single c 1 -
          Finsupp.single (RealizationCell.vertex K v₀) 1) := by
      classical
      have hε : ε z = ∑ c ∈ z.support, z c := by
        simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hε, Finset.sum_smul]; conv_lhs => rw [← z.sum_single]
      simp [Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
    rw [LinearMap.mem_ker.mp hz, zero_smul, zero_add] at hdecomp; rw [hdecomp]
    exact Submodule.sum_mem _ fun c _ ↦
      Submodule.smul_mem _ _ (by rw [c.eq_vertex]; exact hconn (c.vertexEmbedding 0))
  let eHom : K.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 := (Submodule.Quotient.equiv _ (LinearMap.ker ε)
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv) <| by
      ext x; rw [Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hx⟩ ↦ hx ▸ hrange ▸ hy,
        fun hx ↦ ⟨⟨x, hker ▸ Submodule.mem_top⟩, hrange.symm ▸ hx, rfl⟩⟩).trans
    (ε.quotKerEquivOfSurjective fun a ↦
      ⟨Finsupp.single (RealizationCell.vertex K v₀) a, by simp [ε]⟩)
  rw [K.bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

private theorem eulerChar_cliqueComplex_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).cliqueComplex.eulerChar = 0 := by
  let K := (SimpleGraph.cycleGraph 4).cliqueComplex
  have hfin : K.faces.Finite := Set.toFinite K.faces
  have hfc : ∀ (n c : ℕ) (S : Finset (Finset (Fin 4))), S.card = c →
      (∀ σ : Finset (Fin 4), (σ ∈ K ∧ σ.card = n + 1) ↔ σ ∈ S) → K.faceCount n = c := by
    intro n c S hc h
    rw [K.faceCount_eq_card_filter hfin n, ← hc]; congr 1; ext σ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    change (σ ∈ K ∧ σ.card = n + 1) ↔ σ ∈ S; exact h σ
  have hf0 : K.faceCount 0 = 4 := hfc 0 4 {{0}, {1}, {2}, {3}} (by decide) fun σ ↦ by
    rw [SimpleGraph.mem_cliqueComplex_iff]; revert σ; decide
  have hf1 : K.faceCount 1 = 4 := hfc 1 4 {{0, 1}, {1, 2}, {2, 3}, {0, 3}} (by decide) fun σ ↦ by
    rw [SimpleGraph.mem_cliqueComplex_iff]; revert σ; decide
  rw [K.eulerChar_eq_sum_faceCount hfin
    (fun _ hσ ↦ SimpleGraph.card_le_two_of_mem_cliqueComplex_cycleGraph_four hσ),
    Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]; norm_num

/-- Zeroth Betti number `β₀ = 1` of the `Fin 4` circle witness at threshold `t = 2`. -/
theorem bettiNumber_vietorisRipsComplex_circleQuad_two_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (vietorisRipsComplex (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 2).bettiNumber 𝔽 0 =
      1 := by
  rw [vietorisRipsComplex_circleQuad_two]
  let K := (SimpleGraph.cycleGraph 4).cliqueComplex
  have hedge : ∀ u v : Fin 4, u < v → (SimpleGraph.cycleGraph 4).Adj u v →
      Finsupp.single (RealizationCell.vertex K v) (1 : 𝔽) -
        Finsupp.single (RealizationCell.vertex K u) (1 : 𝔽) ∈
        LinearMap.range (OrderedSimplicialChain.boundary (K := K) 𝔽 0) :=
    fun u v hlt hadj ↦ single_vertex_sub_mem_range_boundary_of_edge 𝔽 hlt <|
      SimpleGraph.mem_cliqueComplex_iff.mpr
        ⟨by simp, by simpa [SimpleGraph.isClique_pair] using fun _ ↦ hadj⟩
  refine bettiNumber_zero_eq_one_of_connected_to_base 𝔽 (0 : Fin 4) fun w ↦ ?_
  fin_cases w
  · simp
  · exact hedge 0 1 (by decide) (by decide)
  · simpa [sub_add_sub_cancel] using
      Submodule.add_mem _ (hedge 1 2 (by decide) (by decide)) (hedge 0 1 (by decide) (by decide))
  · exact hedge 0 3 (by decide) (by decide)

/-- First Betti number `β₁ = 1` of the `Fin 4` circle witness at threshold `t = 2`. -/
theorem bettiNumber_vietorisRipsComplex_circleQuad_two_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (vietorisRipsComplex (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 2).bettiNumber 𝔽 1 =
      1 := by
  have hb0 := bettiNumber_vietorisRipsComplex_circleQuad_two_zero 𝔽
  rw [vietorisRipsComplex_circleQuad_two] at hb0 ⊢
  let K := (SimpleGraph.cycleGraph 4).cliqueComplex
  have hep := K.eulerChar_eq_sum_bettiNumber 𝔽
    fun _ hσ ↦ SimpleGraph.card_le_two_of_mem_cliqueComplex_cycleGraph_four hσ
  rw [eulerChar_cliqueComplex_cycleGraph_four, Finset.sum_range_succ, Finset.sum_range_one,
    hb0] at hep
  exact Int.ofNat.inj (by norm_num at hep; omega : (K.bettiNumber 𝔽 1 : ℤ) = 1)

/-- All positive-degree Betti numbers of the full simplex `⊤` vanish. -/
theorem bettiNumber_top_succ {ι : Type u} [LinearOrder ι] [Nonempty ι] (𝔽 : Type v)
    [DivisionRing 𝔽] (m : ℕ) : (⊤ : AbstractSimplicialComplex ι).bettiNumber 𝔽 (m + 1) = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›; let K : AbstractSimplicialComplex ι := ⊤
  let coneOp : ∀ n : ℕ, OrderedSimplicialChain K 𝔽 n →ₗ[𝔽] OrderedSimplicialChain K 𝔽 (n + 1) :=
    fun _ ↦ Finsupp.linearCombination 𝔽 fun c ↦
      OrderedSimplicialChain.tupleChain (K := K) 𝔽 (Fin.cons v₀ c.vertexEmbedding)
  have hhom : ∀ c : RealizationCell K (m + 1),
      OrderedSimplicialChain.boundary (K := K) 𝔽 (m + 1) (coneOp (m + 1) (Finsupp.single c 1)) +
        coneOp m (OrderedSimplicialChain.boundary (K := K) 𝔽 m (Finsupp.single c 1)) =
      Finsupp.single c (1 : 𝔽) := fun c ↦ by
    have hmem : Finset.univ.image (Fin.cons v₀ c.vertexEmbedding) ∈ K :=
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image _)
    rw [show coneOp (m + 1) (Finsupp.single c 1) = OrderedSimplicialChain.tupleChain (K := K) 𝔽
      (Fin.cons v₀ c.vertexEmbedding) by simp [coneOp],
      OrderedSimplicialChain.boundary_tupleChain hmem, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      one_smul, show Fin.cons v₀ c.vertexEmbedding ∘ (0 : Fin (m + 3)).succAbove =
        c.vertexEmbedding by ext k; simp, OrderedSimplicialChain.tupleChain_vertexEmbedding]
    have htail : (∑ i : Fin (m + 2), (-1 : 𝔽) ^ (i.succ : ℕ) •
          OrderedSimplicialChain.tupleChain (K := K) 𝔽
            (Fin.cons v₀ c.vertexEmbedding ∘ i.succ.succAbove)) +
        coneOp m (OrderedSimplicialChain.boundary (K := K) 𝔽 m (Finsupp.single c 1)) = 0 := by
      rw [OrderedSimplicialChain.boundary_single, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hface : i.removeNth (⇑c.vertexEmbedding) = ⇑(c.face i).vertexEmbedding := by
        rw [RealizationCell.vertexEmbedding_face]; rfl
      simp [coneOp, Fin.cons_comp_succ_succAbove, hface, Fin.val_succ, pow_succ, neg_smul]
    rw [add_assoc, htail, add_zero]
  have hlin : (OrderedSimplicialChain.boundary (K := K) 𝔽 (m + 1)).comp (coneOp (m + 1)) +
      (coneOp m).comp (OrderedSimplicialChain.boundary (K := K) 𝔽 m) = LinearMap.id :=
    Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring (by simpa using hhom c)
  have htop_sub : (LinearMap.range (OrderedSimplicialChain.boundary (K := K) 𝔽 (m + 1))).comap
      (LinearMap.ker (K.orderedOutBoundary 𝔽 (m + 1))).subtype = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ ⟨coneOp (m + 1) z.1, by
      have hz : OrderedSimplicialChain.boundary (K := K) 𝔽 m z.1 = 0 := LinearMap.mem_ker.mp z.2
      change _ = z.1; simpa [hz] using LinearMap.congr_fun hlin z.1⟩
  have : Subsingleton (K.SimplicialHomology 𝔽 (m + 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop_sub
  rw [K.bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- First Betti number `β₁ = 0` of the `Fin 4` circle witness at threshold `t = 4`. -/
theorem bettiNumber_vietorisRipsComplex_circleQuad_four_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (vietorisRipsComplex (activationHammingMatrix circleQuadBitMap circleQuadSample)
      (isSymm_activationHammingMatrix circleQuadBitMap circleQuadSample) 4).bettiNumber 𝔽 1 =
      0 := by
  rw [vietorisRipsComplex_circleQuad_four]; exact bettiNumber_top_succ 𝔽 0

/-- Direct `ReluFFNN` witness: `circleQuadNet.hammingMatrix` gives `β₀ = 1, β₁ = 1` at `t = 2`
and `β₁ = 0` at `t = 4`. -/
theorem bettiNumber_vietorisRipsComplex_circleQuadNet (𝔽 : Type v) [DivisionRing 𝔽] :
    (vietorisRipsComplex (circleQuadNet.hammingMatrix (fun i ↦ (circleQuadSample i).ofLp))
        (circleQuadNet.isSymm_hammingMatrix _) 2).bettiNumber 𝔽 0 = 1 ∧
      (vietorisRipsComplex (circleQuadNet.hammingMatrix (fun i ↦ (circleQuadSample i).ofLp))
        (circleQuadNet.isSymm_hammingMatrix _) 2).bettiNumber 𝔽 1 = 1 ∧
      (vietorisRipsComplex (circleQuadNet.hammingMatrix (fun i ↦ (circleQuadSample i).ofLp))
        (circleQuadNet.isSymm_hammingMatrix _) 4).bettiNumber 𝔽 1 = 0 := by
  simp only [hammingMatrix_circleQuadNet_eq]
  exact ⟨bettiNumber_vietorisRipsComplex_circleQuad_two_zero 𝔽,
    bettiNumber_vietorisRipsComplex_circleQuad_two_one 𝔽,
    bettiNumber_vietorisRipsComplex_circleQuad_four_one 𝔽⟩
end CircleQuadWitness

/-! ### 5. Monotone Boolean combinations (`max`/`and` and `min`/`or`) of distance matrices -/

section BooleanCombinations
variable {ι : Type*}

/-- Entrywise maximum `G^3_{i, j} = max(D₁_{i, j}, D₂_{i, j})` of two distance matrices. -/
def maxDistMatrix (D₁ D₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ max (D₁ i j) (D₂ i j)
theorem maxDistMatrix_def (D₁ D₂ : Matrix ι ι ℝ) :
    maxDistMatrix D₁ D₂ = Matrix.of fun i j ↦ max (D₁ i j) (D₂ i j) := by rfl
@[simp, grind =] theorem maxDistMatrix_apply (D₁ D₂ : Matrix ι ι ℝ) (i j : ι) :
    maxDistMatrix D₁ D₂ i j = max (D₁ i j) (D₂ i j) := by rfl
theorem maxDistMatrix_diag {D₁ D₂ : Matrix ι ι ℝ} (h₁ : ∀ i, D₁ i i = 0) (h₂ : ∀ i, D₂ i i = 0)
    (i : ι) : maxDistMatrix D₁ D₂ i i = 0 := by simp [maxDistMatrix_apply, h₁ i, h₂ i]
theorem isSymm_maxDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm) (h₂ : D₂.IsSymm) :
    (maxDistMatrix D₁ D₂).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [maxDistMatrix_apply, h₁.apply j i, h₂.apply j i]
theorem maxDistMatrix_nonneg {D₁ : Matrix ι ι ℝ} (D₂ : Matrix ι ι ℝ) (h₁ : ∀ i j, 0 ≤ D₁ i j)
    (i j : ι) : 0 ≤ maxDistMatrix D₁ D₂ i j := le_max_of_le_left (h₁ i j)
/-- `maxDistMatrix` preserves the triangle inequality. -/
theorem maxDistMatrix_triangle {D₁ D₂ : Matrix ι ι ℝ} (h₁ : ∀ i j k, D₁ i k ≤ D₁ i j + D₁ j k)
    (h₂ : ∀ i j k, D₂ i k ≤ D₂ i j + D₂ j k) (i j k : ι) :
    maxDistMatrix D₁ D₂ i k ≤ maxDistMatrix D₁ D₂ i j + maxDistMatrix D₁ D₂ j k :=
  maxDistMatrix_apply D₁ D₂ i k ▸ max_le
    ((h₁ i j k).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h₂ i j k).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
@[simp] theorem thresholdGraph_maxDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm)
    (h₂ : D₂.IsSymm) (t : ℝ) :
    thresholdGraph (maxDistMatrix D₁ D₂) (isSymm_maxDistMatrix h₁ h₂) t =
      thresholdGraph D₁ h₁ t ⊓ thresholdGraph D₂ h₂ t := by
  ext i j
  simp only [thresholdGraph_adj, SimpleGraph.inf_adj, maxDistMatrix_apply, max_le_iff]; tauto
@[simp] theorem vietorisRipsComplex_maxDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm)
    (h₂ : D₂.IsSymm) (t : ℝ) :
    vietorisRipsComplex (maxDistMatrix D₁ D₂) (isSymm_maxDistMatrix h₁ h₂) t =
      vietorisRipsComplex D₁ h₁ t ⊓ vietorisRipsComplex D₂ h₂ t := by
  rw [vietorisRipsComplex_def (maxDistMatrix D₁ D₂) _, vietorisRipsComplex_def D₁ h₁ t,
    vietorisRipsComplex_def D₂ h₂ t, thresholdGraph_maxDistMatrix, SimpleGraph.cliqueComplex_inf]

/-- Entrywise minimum `G^4_{i, j} = min(D₁_{i, j}, D₂_{i, j})` of two distance matrices. -/
def minDistMatrix (D₁ D₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ min (D₁ i j) (D₂ i j)
theorem minDistMatrix_def (D₁ D₂ : Matrix ι ι ℝ) :
    minDistMatrix D₁ D₂ = Matrix.of fun i j ↦ min (D₁ i j) (D₂ i j) := by rfl
@[simp, grind =] theorem minDistMatrix_apply (D₁ D₂ : Matrix ι ι ℝ) (i j : ι) :
    minDistMatrix D₁ D₂ i j = min (D₁ i j) (D₂ i j) := by rfl
theorem minDistMatrix_diag {D₁ D₂ : Matrix ι ι ℝ} (h₁ : ∀ i, D₁ i i = 0) (h₂ : ∀ i, D₂ i i = 0)
    (i : ι) : minDistMatrix D₁ D₂ i i = 0 := by simp [minDistMatrix_apply, h₁ i, h₂ i]
theorem isSymm_minDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm) (h₂ : D₂.IsSymm) :
    (minDistMatrix D₁ D₂).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [minDistMatrix_apply, h₁.apply j i, h₂.apply j i]
theorem minDistMatrix_nonneg {D₁ D₂ : Matrix ι ι ℝ} (h₁ : ∀ i j, 0 ≤ D₁ i j)
    (h₂ : ∀ i j, 0 ≤ D₂ i j) (i j : ι) : 0 ≤ minDistMatrix D₁ D₂ i j := le_min (h₁ i j) (h₂ i j)
@[simp] theorem thresholdGraph_minDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm)
    (h₂ : D₂.IsSymm) (t : ℝ) :
    thresholdGraph (minDistMatrix D₁ D₂) (isSymm_minDistMatrix h₁ h₂) t =
      thresholdGraph D₁ h₁ t ⊔ thresholdGraph D₂ h₂ t := by
  ext i j
  simp only [thresholdGraph_adj, SimpleGraph.sup_adj, minDistMatrix_apply, min_le_iff]; tauto
/-- Both individual Vietoris–Rips complexes lie inside that of `minDistMatrix D₁ D₂`. -/
theorem sup_vietorisRipsComplex_le_minDistMatrix {D₁ D₂ : Matrix ι ι ℝ} (h₁ : D₁.IsSymm)
    (h₂ : D₂.IsSymm) (t : ℝ) :
    vietorisRipsComplex D₁ h₁ t ⊔ vietorisRipsComplex D₂ h₂ t ≤
      vietorisRipsComplex (minDistMatrix D₁ D₂) (isSymm_minDistMatrix h₁ h₂) t := by
  rw [vietorisRipsComplex_def D₁ h₁ t, vietorisRipsComplex_def D₂ h₂ t,
    vietorisRipsComplex_def (minDistMatrix D₁ D₂) _, thresholdGraph_minDistMatrix h₁ h₂ t]
  exact sup_le (SimpleGraph.cliqueComplex_mono le_sup_left)
    (SimpleGraph.cliqueComplex_mono le_sup_right)
/-- Concrete `Fin 3` witness showing `minDistMatrix` can violate the triangle inequality even when
both input matrices are symmetric, hollow, non-negative, and satisfy the triangle inequality. -/
theorem exists_minDistMatrix_not_triangle :
    ∃ (D₁ D₂ : Matrix (Fin 3) (Fin 3) ℝ),
      D₁.IsSymm ∧ D₂.IsSymm ∧ (∀ i, D₁ i i = 0) ∧ (∀ i, D₂ i i = 0) ∧
      (∀ i j, 0 ≤ D₁ i j) ∧ (∀ i j, 0 ≤ D₂ i j) ∧
      (∀ i j k, D₁ i k ≤ D₁ i j + D₁ j k) ∧ (∀ i j k, D₂ i k ≤ D₂ i j + D₂ j k) ∧
      ∃ i j k, minDistMatrix D₁ D₂ i j + minDistMatrix D₁ D₂ j k < minDistMatrix D₁ D₂ i k := by
  let p₁ : Fin 3 → ℝ := ![0, 1, 3]; let p₂ : Fin 3 → ℝ := ![0, 2, 3]
  refine ⟨sampleDistMatrix dist p₁, sampleDistMatrix dist p₂, isSymm_sampleDistMatrix_dist p₁,
    isSymm_sampleDistMatrix_dist p₂, sampleDistMatrix_dist_diag p₁, sampleDistMatrix_dist_diag p₂,
    sampleDistMatrix_dist_nonneg p₁, sampleDistMatrix_dist_nonneg p₂,
    sampleDistMatrix_dist_triangle p₁, sampleDistMatrix_dist_triangle p₂, 0, 1, 2, ?_⟩
  simp [minDistMatrix_apply, sampleDistMatrix_apply, Real.dist_eq, p₁, p₂]; norm_num
end BooleanCombinations

/-! ### 6. Parametric circle and Clifford `2`-torus embeddings -/

section ParametricSamplingsLinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Parametric circle `A₃ + sin θ • A₁ + cos θ • A₂` in a real vector space `E`. -/
def circleSample (A₃ A₁ A₂ : E) (θ : ℝ) : E := A₃ + Real.sin θ • A₁ + Real.cos θ • A₂
theorem circleSample_def (A₃ A₁ A₂ : E) (θ : ℝ) :
    circleSample A₃ A₁ A₂ θ = A₃ + Real.sin θ • A₁ + Real.cos θ • A₂ := by rfl
@[simp, grind =] theorem circleSample_zero_center (A₁ A₂ : E) (θ : ℝ) :
    circleSample 0 A₁ A₂ θ = Real.sin θ • A₁ + Real.cos θ • A₂ := by simp [circleSample_def]
/-- Entrywise positivity for center-shifted tensor circle samples. -/
theorem circleSample_apply_pos {α : Type*} {A₃ A₁ A₂ : α → ℝ}
    (hA : ∀ k, |A₁ k| + |A₂ k| < A₃ k) (θ : ℝ) (k : α) : 0 < circleSample A₃ A₁ A₂ θ k := by
  have h1 : |Real.sin θ * A₁ k| ≤ |A₁ k| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ))
  have h2 : |Real.cos θ * A₂ k| ≤ |A₂ k| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))
  simp only [circleSample_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [neg_le_of_abs_le h1, neg_le_of_abs_le h2, hA k]
/-- Parametric Clifford `2`-torus embedding
`A₅ + α • (sin θ₁ • A₁ + cos θ₁ • A₂ + sin θ₂ • A₃ + cos θ₂ • A₄)`. -/
def torusSample (A₅ : E) (α : ℝ) (A₁ A₂ A₃ A₄ : E) (θ₁ θ₂ : ℝ) : E :=
  A₅ + α • (Real.sin θ₁ • A₁ + Real.cos θ₁ • A₂ + Real.sin θ₂ • A₃ + Real.cos θ₂ • A₄)
theorem torusSample_def (A₅ : E) (α : ℝ) (A₁ A₂ A₃ A₄ : E) (θ₁ θ₂ : ℝ) :
    torusSample A₅ α A₁ A₂ A₃ A₄ θ₁ θ₂ =
      A₅ + α • (Real.sin θ₁ • A₁ + Real.cos θ₁ • A₂ + Real.sin θ₂ • A₃ + Real.cos θ₂ • A₄) := by
  rfl
end ParametricSamplingsLinear

section ParametricSamplingsInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating a circle sampling by `A₃` preserves its Euclidean pairwise distance matrix. -/
theorem sampleDistMatrix_circleSample_center {ι : Type*} (A₃ A₁ A₂ : E) (θ : ι → ℝ) :
    sampleDistMatrix dist (fun i ↦ circleSample A₃ A₁ A₂ (θ i)) =
      sampleDistMatrix dist (fun i ↦ circleSample 0 A₁ A₂ (θ i)) := by
  ext i j
  simp only [sampleDistMatrix_apply, circleSample_def, zero_add, dist_eq_norm]; congr 1; abel
/-- For orthonormal `A₁, A₂`, `circleSample A₃ A₁ A₂ θ` lies on the unit sphere around `A₃`. -/
theorem norm_circleSample_sub_center (A₃ : E) {A₁ A₂ : E} (hO : Orthonormal ℝ ![A₁, A₂]) (θ : ℝ) :
    ‖circleSample A₃ A₁ A₂ θ - A₃‖ = 1 := by
  have hsum : circleSample A₃ A₁ A₂ θ - A₃ =
      ∑ i : Fin 2, (![Real.sin θ, Real.cos θ] i) • (![A₁, A₂] i) := by
    rw [Fin.sum_univ_two, circleSample_def]; simp; abel
  have hsq : ‖circleSample A₃ A₁ A₂ θ - A₃‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hsum, hO.inner_sum, Fin.sum_univ_two]; simp
    linear_combination Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (circleSample A₃ A₁ A₂ θ - A₃)]
/-- Chordal squared-distance formula for `circleSample` on orthonormal `A₁, A₂`. -/
theorem norm_circleSample_sub_sq (A₃ : E) {A₁ A₂ : E} (hO : Orthonormal ℝ ![A₁, A₂]) (θ φ : ℝ) :
    ‖circleSample A₃ A₁ A₂ θ - circleSample A₃ A₁ A₂ φ‖ ^ 2 = 2 - 2 * Real.cos (θ - φ) := by
  have hsum : circleSample A₃ A₁ A₂ θ - circleSample A₃ A₁ A₂ φ =
      ∑ i : Fin 2, (![Real.sin θ - Real.sin φ, Real.cos θ - Real.cos φ] i) • (![A₁, A₂] i) := by
    rw [Fin.sum_univ_two, circleSample_def, circleSample_def]; simp [sub_smul]; abel
  rw [← real_inner_self_eq_norm_sq, hsum, hO.inner_sum, Fin.sum_univ_two]; simp [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq φ
/-- Shifting every angle `θ i` by `δ` preserves `sampleDistMatrix` of `circleSample`. -/
theorem sampleDistMatrix_circleSample_shift {ι : Type*} (A₃ : E) {A₁ A₂ : E}
    (hO : Orthonormal ℝ ![A₁, A₂]) (θ : ι → ℝ) (δ : ℝ) :
    sampleDistMatrix dist (fun i ↦ circleSample A₃ A₁ A₂ (θ i + δ)) =
      sampleDistMatrix dist (fun i ↦ circleSample A₃ A₁ A₂ (θ i)) := by
  ext i j; simp only [sampleDistMatrix_apply, dist_eq_norm]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_circleSample_sub_sq A₃ hO,
    norm_circleSample_sub_sq A₃ hO, add_sub_add_right_eq_sub]
/-- Injectivity of `circleSample A₃ A₁ A₂` on `[0, 2π)` for orthonormal `A₁, A₂`. -/
theorem injOn_circleSample_Ico (A₃ : E) {A₁ A₂ : E} (hO : Orthonormal ℝ ![A₁, A₂]) :
    Set.InjOn (circleSample A₃ A₁ A₂) (Set.Ico 0 (2 * Real.pi)) := fun θ hθ φ hφ hEq ↦ by
  have hsq : 2 - 2 * Real.cos (θ - φ) = 0 := by
    rw [← norm_circleSample_sub_sq A₃ hO, hEq, sub_self, norm_zero, sq, mul_zero]
  have hsub := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, hφ.2])
    (by linarith [hθ.2, hφ.1])).mp (by linarith : Real.cos (θ - φ) = 1)
  linarith
/-- Constant-radius sphere containment for `torusSample` on orthonormal `A₁, A₂, A₃, A₄`. -/
theorem norm_torusSample_sub_center (A₅ : E) (α : ℝ) {A₁ A₂ A₃ A₄ : E}
    (hO : Orthonormal ℝ ![A₁, A₂, A₃, A₄]) (θ₁ θ₂ : ℝ) :
    ‖torusSample A₅ α A₁ A₂ A₃ A₄ θ₁ θ₂ - A₅‖ = Real.sqrt 2 * |α| := by
  let c : Fin 4 → ℝ := ![α * Real.sin θ₁, α * Real.cos θ₁, α * Real.sin θ₂, α * Real.cos θ₂]
  have hsum : torusSample A₅ α A₁ A₂ A₃ A₄ θ₁ θ₂ - A₅ =
      ∑ i : Fin 4, c i • (![A₁, A₂, A₃, A₄] i) := by
    rw [Fin.sum_univ_four, torusSample_def]; simp [c, smul_add, mul_smul]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, hsum,
    hO.inner_sum, Fin.sum_univ_four, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; simp [c]
  linear_combination α ^ 2 * Real.sin_sq_add_cos_sq θ₁ + α ^ 2 * Real.sin_sq_add_cos_sq θ₂
/-- Exact chordal squared-distance formula for the Clifford `2`-torus sampling. -/
theorem norm_torusSample_sub_sq (A₅ : E) (α : ℝ) {A₁ A₂ A₃ A₄ : E}
    (hO : Orthonormal ℝ ![A₁, A₂, A₃, A₄]) (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    ‖torusSample A₅ α A₁ A₂ A₃ A₄ θ₁ θ₂ - torusSample A₅ α A₁ A₂ A₃ A₄ φ₁ φ₂‖ ^ 2 =
      α ^ 2 * (4 - 2 * Real.cos (θ₁ - φ₁) - 2 * Real.cos (θ₂ - φ₂)) := by
  let d : Fin 4 → ℝ := ![α * (Real.sin θ₁ - Real.sin φ₁), α * (Real.cos θ₁ - Real.cos φ₁),
    α * (Real.sin θ₂ - Real.sin φ₂), α * (Real.cos θ₂ - Real.cos φ₂)]
  have hsum : torusSample A₅ α A₁ A₂ A₃ A₄ θ₁ θ₂ - torusSample A₅ α A₁ A₂ A₃ A₄ φ₁ φ₂ =
      ∑ i : Fin 4, d i • (![A₁, A₂, A₃, A₄] i) := by
    rw [Fin.sum_univ_four, torusSample_def, torusSample_def]
    simp [d, mul_sub, sub_smul, smul_add, mul_smul]; abel
  rw [← real_inner_self_eq_norm_sq, hsum, hO.inner_sum, Fin.sum_univ_four]; simp [d, Real.cos_sub]
  linear_combination α ^ 2 * (Real.sin_sq_add_cos_sq θ₁ + Real.sin_sq_add_cos_sq φ₁ +
    Real.sin_sq_add_cos_sq θ₂ + Real.sin_sq_add_cos_sq φ₂)
/-- Injectivity of `torusSample A₅ α A₁ A₂ A₃ A₄` on `[0, 2π) × [0, 2π)` when `α ≠ 0`. -/
theorem injOn_torusSample_Ico (A₅ : E) {α : ℝ} (hα : α ≠ 0) {A₁ A₂ A₃ A₄ : E}
    (hO : Orthonormal ℝ ![A₁, A₂, A₃, A₄]) :
    Set.InjOn (fun p : ℝ × ℝ ↦ torusSample A₅ α A₁ A₂ A₃ A₄ p.1 p.2)
      (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi)) := by
  rintro ⟨θ₁, θ₂⟩ ⟨hθ₁, hθ₂⟩ ⟨φ₁, φ₂⟩ ⟨hφ₁, hφ₂⟩ hEq
  have hsq : α ^ 2 * (4 - 2 * Real.cos (θ₁ - φ₁) - 2 * Real.cos (θ₂ - φ₂)) = 0 := by
    rw [← norm_torusSample_sub_sq A₅ α hO]; dsimp only at hEq; simp [hEq]
  have hz : 4 - 2 * Real.cos (θ₁ - φ₁) - 2 * Real.cos (θ₂ - φ₂) = 0 :=
    (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hα)
  have hc1 := Real.cos_le_one (θ₁ - φ₁); have hc2 := Real.cos_le_one (θ₂ - φ₂)
  have hd1 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ₁.1, hφ₁.2])
    (by linarith [hθ₁.2, hφ₁.1])).mp (by linarith : Real.cos (θ₁ - φ₁) = 1)
  have hd2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ₂.1, hφ₂.2])
    (by linarith [hθ₂.2, hφ₂.1])).mp (by linarith : Real.cos (θ₂ - φ₂) = 1)
  exact Prod.ext (by linarith) (by linarith)
end ParametricSamplingsInnerProduct

end Papers.arxiv_2306_17418
