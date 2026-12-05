module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Babecki, Stefan Steinerberger,
   Rekha R. Thomas, "Spectrahedral Geometry of Graph Sparsifiers", arXiv:2306.06204v1,
   https://arxiv.org/abs/2306.06204v1, DOI: https://doi.org/10.1137/23m1610069. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import Papers.arxiv_2306_06204.StructureTheorem

/-!
# Band-Limited Quadratic-Form Sparsifiers and the Edge-Weight Polyhedron $P_G^{Q(x)}(k)$

This module formalizes band-limited quadratic-form sparsifiers ($Q_k(x)$-sparsifiers), the
spectrahedron $S_A(\Lambda)$ of PSD matrices matching a quadratic form on a subspace, the symbolic
edge-weight Laplacian $L(\mathtt{w})$, and the polyhedral face and reduced-minor determinant
geometry of $P_G^{Q(x)}(k)$ in `Papers.«arxiv-2306.06204»` under standard Lean axioms.

## Source correspondence

`main.tex`:
- `\label{def:Q(x)k sparsifier}`: `IsQkSparsifier`, `qkSparsifierLaplacianSet`,
  `IsKIsospectralSubgraph.isQkSparsifier`, `IsQkSparsifier.eq_self_of_card_le`.
- `\label{lem:SALambda is a spectrahedron}`: `quadFormMatchSet`, `quadFormMatchAffineSubspace`,
  `quadFormMatchSet_eq_psdCone_inter`, `IsOrderedEigenbasis.mem_quadFormMatchSet_lowEigenSpan_iff`.
- `\label{lem:facts about Lw}`: `IsLaplacianEigenbasis.quadForm_symbolicLaplacian_phi_zero`,
  `IsLaplacianEigenbasis.dotProduct_symbolicLaplacian_phi_zero`,
  `trace_symbolicLaplacian_mul_vecMulVec_comm`, `trace_symbolicLaplacian_mul_add_vecMulVec`.
- `\label{thm:last}` & `main.tex:1023`: `qkWeightPolyhedron`, `qkWeightPolyhedralRep`,
  `qkSparsifierLaplacianSet_eq_image_qkWeightPolyhedron`, `det_reducedSymbolicLaplacian_nonneg`,
  `bijOn_faceSparsityGraph_isQkSparsifier`,
  `connected_faceSparsityGraph_iff_forall_intrinsicInterior_det_pos`,
  `isospectralLaplacianSet_subset_image_qkWeightPolyhedron`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06204

open Matrix SimpleGraph
open scoped BigOperators InnerProductSpace Matrix

/-! ### Band-Limited Quadratic-Form Sparsifiers ($Q_k(x)$-Sparsifiers) -/

section PolarizationHelpers
variable {V : Type*} [Fintype V]

private lemma trace_mul_vecMulVec (M : Matrix V V ℝ) (u v : V → ℝ) :
    (M * vecMulVec u v).trace = v ⬝ᵥ (M *ᵥ u) := by
  simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isSymm_quadForm_polarize {A : Matrix V V ℝ} (hA : A.IsSymm) (x y : V → ℝ) :
    2 * (x ⬝ᵥ (A *ᵥ y)) = (x + y) ⬝ᵥ (A *ᵥ (x + y)) - x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ y) := by
  have hsym : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_mulVec_eq, hA.eq, dotProduct_comm]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring

private lemma matrix_eq_of_isSymm_of_quadForm_eq {A B : Matrix V V ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hq : ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  have hbilin : ∀ x y : V → ℝ, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := fun x y ↦ by
    have h1 := isSymm_quadForm_polarize hA x y; have h2 := isSymm_quadForm_polarize hB x y
    rw [hq (x + y), hq x, hq y] at h1; linarith
  ext u v
  simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
    hbilin (Pi.single u 1) (Pi.single v 1)
end PolarizationHelpers

section QkSparsifiers
variable {V : Type*} [Fintype V] [DecidableEq V]

section QkDefs
variable (G : SimpleGraph V) (w : V → V → ℝ) {n : ℕ} (phi : Fin n → V → ℝ) (k : ℕ)

/-- A positively weighted subgraph `(H, w')` of `G` is a `$Q_k(x)$-sparsifier` of `(G, w)` if
`H ≤ G`, `IsPosEdgeWeight H w'`, and `weightedQuadForm` agrees on `lowEigenSpan phi k`. -/
def IsQkSparsifier (H : SimpleGraph V) (w' : V → V → ℝ) : Prop :=
  H ≤ G ∧ IsPosEdgeWeight H w' ∧
    ∀ x ∈ lowEigenSpan phi k, weightedQuadForm G w x = weightedQuadForm H w' x
/-- Definitional expansion of `IsQkSparsifier`. -/
theorem isQkSparsifier_def (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsQkSparsifier G w phi k H w' = (H ≤ G ∧ IsPosEdgeWeight H w' ∧
      ∀ x ∈ lowEigenSpan phi k, weightedQuadForm G w x = weightedQuadForm H w' x) := rfl
@[simp, grind =] theorem isQkSparsifier_iff (H : SimpleGraph V) (w' : V → V → ℝ) :
    IsQkSparsifier G w phi k H w' ↔ H ≤ G ∧ IsPosEdgeWeight H w' ∧
      ∀ x ∈ lowEigenSpan phi k, weightedQuadForm G w x = weightedQuadForm H w' x := Iff.rfl

/-- Weighted Laplacian matrices of all `$Q_k(x)$-sparsifiers` of `(G, w)` with respect to `phi`. -/
def qkSparsifierLaplacianSet : Set (Matrix V V ℝ) :=
  {L | ∃ H w', IsQkSparsifier G w phi k H w' ∧ L = H.weightedLapMatrix w'}
/-- Definitional expansion of `qkSparsifierLaplacianSet`. -/
theorem qkSparsifierLaplacianSet_def : qkSparsifierLaplacianSet G w phi k =
    {L | ∃ H w', IsQkSparsifier G w phi k H w' ∧ L = H.weightedLapMatrix w'} := rfl
@[simp, grind =] theorem mem_qkSparsifierLaplacianSet_iff (L : Matrix V V ℝ) :
    L ∈ qkSparsifierLaplacianSet G w phi k ↔
      ∃ H w', IsQkSparsifier G w phi k H w' ∧ L = H.weightedLapMatrix w' := Iff.rfl
end QkDefs

section QkSparsifierAPI
variable {G H : SimpleGraph V} {w w' : V → V → ℝ} {n : ℕ}
  {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}

/-- Subgraph inclusion `H ≤ G` from `IsQkSparsifier`. -/
theorem IsQkSparsifier.le (h : IsQkSparsifier G w phi k H w') : H ≤ G := h.1
/-- Positive edge-weight property `IsPosEdgeWeight H w'` from `IsQkSparsifier`. -/
theorem IsQkSparsifier.isPosEdgeWeight (h : IsQkSparsifier G w phi k H w') :
    IsPosEdgeWeight H w' := h.2.1
/-- Quadratic-form agreement on `lowEigenSpan phi k` from `IsQkSparsifier`. -/
theorem IsQkSparsifier.weightedQuadForm_eq (h : IsQkSparsifier G w phi k H w')
    {x : V → ℝ} (hx : x ∈ lowEigenSpan phi k) :
    weightedQuadForm G w x = weightedQuadForm H w' x := h.2.2 x hx
/-- `(G, w)` is a `$Q_k(x)$-sparsifier` of itself for every `k` when `IsPosEdgeWeight G w`. -/
theorem IsPosEdgeWeight.isQkSparsifier_self (hw : IsPosEdgeWeight G w)
    (phi : Fin n → V → ℝ) (k : ℕ) : IsQkSparsifier G w phi k G w := ⟨le_rfl, hw, fun _ _ ↦ rfl⟩
/-- Antitonicity of `IsQkSparsifier` in the cutoff `k`. -/
theorem IsQkSparsifier.anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsQkSparsifier G w phi k₂ H w') : IsQkSparsifier G w phi k₁ H w' :=
  ⟨h.le, h.isPosEdgeWeight, fun _ hx ↦ h.weightedQuadForm_eq (lowEigenSpan_mono phi hk hx)⟩

/-- `H.weightedLapMatrix w'` lies in `qkSparsifierLaplacianSet` iff `IsQkSparsifier`. -/
theorem weightedLapMatrix_mem_qkSparsifierLaplacianSet_iff (hw' : IsPosEdgeWeight H w') :
    H.weightedLapMatrix w' ∈ qkSparsifierLaplacianSet G w phi k ↔
      IsQkSparsifier G w phi k H w' := by
  rw [mem_qkSparsifierLaplacianSet_iff]
  refine ⟨fun ⟨_, _, hQk, hEq⟩ ↦ ?_, fun hQk ↦ ⟨H, w', hQk, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_weightedLapMatrix_eq hw' hQk.isPosEdgeWeight hEq; exact hQk

/-- Every `$k$-isospectral` subgraph of `(G, w)` is a `$Q_k(x)$-sparsifier` of `(G, w)`. -/
theorem IsKIsospectralSubgraph.isQkSparsifier
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi)
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') : IsQkSparsifier G w phi k H w' :=
  ⟨hIso.le, hIso.isPosEdgeWeight, fun _ hx ↦ hIso.weightedQuadForm_eq_on_lowEigenSpan hBasis hx⟩

/-- Inclusion $\mathrm{Sp}_G(k) \subseteq$ `qkSparsifierLaplacianSet G w phi k`. -/
theorem isospectralLaplacianSet_subset_qkSparsifierLaplacianSet
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi) :
    isospectralLaplacianSet G w lam phi k ⊆ qkSparsifierLaplacianSet G w phi k :=
  fun _ ⟨H, w', hIso, hL⟩ ↦ ⟨H, w', hIso.isQkSparsifier hBasis, hL⟩

/-- **Full-dimension quadratic-form rigidity**: when `n ≤ k` (in particular `k = n`), the only
`$Q_k(x)$-sparsifier` of `(G, w)` is `(G, w)` itself. -/
theorem IsQkSparsifier.eq_self_of_card_le (hk : n ≤ k) (hw : IsPosEdgeWeight G w)
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi)
    (hQk : IsQkSparsifier G w phi k H w') : H = G ∧ w' = w := by
  have htop := hBasis.lowEigenSpan_eq_top_of_le hk
  have hL : G.weightedLapMatrix w = H.weightedLapMatrix w' :=
    matrix_eq_of_isSymm_of_quadForm_eq hw.isSymm_weightedLapMatrix
      hQk.isPosEdgeWeight.isSymm_weightedLapMatrix fun x ↦ by
        simpa only [weightedQuadForm_def] using
          hQk.weightedQuadForm_eq (htop.symm ▸ Submodule.mem_top)
  exact eq_and_eq_of_weightedLapMatrix_eq hQk.isPosEdgeWeight hw hL.symm

/-- When `n ≤ k`, `qkSparsifierLaplacianSet G w phi k` collapses to `{G.weightedLapMatrix w}`. -/
theorem qkSparsifierLaplacianSet_eq_singleton_of_card_le (hk : n ≤ k) (hw : IsPosEdgeWeight G w)
    (hBasis : IsOrderedEigenbasis (G.weightedLapMatrix w) lam phi) :
    qkSparsifierLaplacianSet G w phi k = {G.weightedLapMatrix w} := by
  ext L; rw [mem_qkSparsifierLaplacianSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨H, w', hQk, hL⟩ ↦ ?_, fun hL ↦ ⟨G, w, hw.isQkSparsifier_self phi k, hL⟩⟩
  obtain ⟨rfl, rfl⟩ := hQk.eq_self_of_card_le hk hw hBasis; exact hL
end QkSparsifierAPI
end QkSparsifiers

/-! ### Spectrahedron $S_A(\Lambda)$ of Quadratic-Form Matching PSD Matrices -/

section SpectrahedronMatch
variable {V : Type*} [Fintype V]

/-- The set $S_A(\Lambda) = \{B \in \mathbb{S}^V : B \succeq 0 \;\text{and}\;
x^\top A x = x^\top B x \;\forall x \in \Lambda\}$ of PSD matrices matching `A` on `Λ`. -/
def quadFormMatchSet (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) : Set (SymmFrobenius V) :=
  {B | B.toMatrix.PosSemidef ∧ ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x)}
/-- Definitional expansion of `quadFormMatchSet`. -/
theorem quadFormMatchSet_def (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) : quadFormMatchSet A Λ =
    {B | B.toMatrix.PosSemidef ∧ ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x)} := rfl
@[simp, grind =] theorem mem_quadFormMatchSet_iff {A : Matrix V V ℝ} {Λ : Submodule ℝ (V → ℝ)}
    {B : SymmFrobenius V} : B ∈ quadFormMatchSet A Λ ↔
      B.toMatrix.PosSemidef ∧ ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x) := Iff.rfl

/-- Affine subspace of `SymmFrobenius V` cut out by $x^\top A x = x^\top B x$ on $\Lambda$. -/
noncomputable def quadFormMatchAffineSubspace (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) :
    AffineSubspace ℝ (SymmFrobenius V) where
  carrier := {B | ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x)}
  smul_vsub_vadd_mem' r B₁ B₂ B₃ h₁ h₂ h₃ x hx := by
    let vx : EuclideanSpace ℝ V := WithLp.toLp 2 x
    have e₁ := h₁ x hx; have e₂ := h₂ x hx; have e₃ := h₃ x hx
    change x ⬝ᵥ (A *ᵥ x) = vx.ofLp ⬝ᵥ ((r • (B₁ - B₂) + B₃).toMatrix *ᵥ vx.ofLp)
    rw [← SymmFrobenius.inner_outerSelf_left, inner_add_right, real_inner_smul_right,
      inner_sub_right, SymmFrobenius.inner_outerSelf_left, SymmFrobenius.inner_outerSelf_left,
      SymmFrobenius.inner_outerSelf_left]
    dsimp only [vx]; rw [← e₁, ← e₂, ← e₃]; ring

/-- Definitional carrier expansion of `quadFormMatchAffineSubspace`. -/
theorem quadFormMatchAffineSubspace_def (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) :
    (quadFormMatchAffineSubspace A Λ : Set (SymmFrobenius V)) =
      {B | ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x)} := rfl
@[simp, grind =] theorem mem_quadFormMatchAffineSubspace_iff {A : Matrix V V ℝ}
    {Λ : Submodule ℝ (V → ℝ)} {B : SymmFrobenius V} :
    B ∈ quadFormMatchAffineSubspace A Λ ↔ ∀ x ∈ Λ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B.toMatrix *ᵥ x) :=
  Iff.rfl

/-- **Spectrahedral decomposition of $S_A(\Lambda)$**: intersection of `ProperCone.psdCone V` with
`quadFormMatchAffineSubspace A Λ`. -/
theorem quadFormMatchSet_eq_psdCone_inter (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) :
    quadFormMatchSet A Λ = (ProperCone.psdCone V : Set (SymmFrobenius V)) ∩
      (quadFormMatchAffineSubspace A Λ : Set (SymmFrobenius V)) := rfl

/-- When `A.PosSemidef`, `quadFormMatchSet A Λ` is nonempty (`A ∈ S_A(Λ)`). -/
theorem nonempty_quadFormMatchSet_of_posSemidef {A : Matrix V V ℝ} (hA : A.PosSemidef)
    (Λ : Submodule ℝ (V → ℝ)) : (quadFormMatchSet A Λ).Nonempty :=
  ⟨SymmFrobenius.ofIsSymm A (isHermitian_iff_isSymm.mp hA.isHermitian), hA, fun _ _ ↦ rfl⟩

/-- `quadFormMatchSet A Λ` is convex. -/
theorem convex_quadFormMatchSet (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) :
    Convex ℝ (quadFormMatchSet A Λ) :=
  (ProperCone.psdCone V).convex.inter (quadFormMatchAffineSubspace A Λ).convex

/-- `quadFormMatchSet A Λ` is closed. -/
theorem isClosed_quadFormMatchSet (A : Matrix V V ℝ) (Λ : Submodule ℝ (V → ℝ)) :
    IsClosed (quadFormMatchSet A Λ) := by
  rw [quadFormMatchSet_eq_psdCone_inter]
  refine (ProperCone.psdCone V).isClosed.inter ?_
  have heq : (quadFormMatchAffineSubspace A Λ : Set (SymmFrobenius V)) =
      ⋂ (x : V → ℝ) (_ : x ∈ Λ),
        {B | x ⬝ᵥ (A *ᵥ x) = ⟪SymmFrobenius.outerSelf (WithLp.toLp 2 x), B⟫_ℝ} := by
    ext B; simp only [mem_quadFormMatchAffineSubspace_iff, SetLike.mem_coe, Set.mem_iInter,
      Set.mem_ofPred_eq, SymmFrobenius.inner_outerSelf_left]
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq continuous_const (continuous_const.inner continuous_id)

private lemma quadForm_eq_on_lowEigenSpan_iff_trace (A B : Matrix V V ℝ) {n : ℕ}
    (phi : Fin n → V → ℝ) (k : ℕ) :
    (∀ x ∈ lowEigenSpan phi k, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) ↔
      (∀ i : Fin n, i.1 < k →
        (B * vecMulVec (phi i) (phi i)).trace = (A * vecMulVec (phi i) (phi i)).trace) ∧
      (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j →
        (B * (vecMulVec (phi i) (phi j) + vecMulVec (phi j) (phi i))).trace =
          (A * (vecMulVec (phi i) (phi j) + vecMulVec (phi j) (phi i))).trace) := by
  let S := fun (M : Matrix V V ℝ) (x y : V → ℝ) ↦ x ⬝ᵥ (M *ᵥ y) + y ⬝ᵥ (M *ᵥ x)
  have hS_pair : ∀ (M : Matrix V V ℝ) (u v : V → ℝ),
      (M * (vecMulVec u v + vecMulVec v u)).trace = S M u v := fun M u v ↦ by
    rw [Matrix.mul_add, trace_add, trace_mul_vecMulVec, trace_mul_vecMulVec, add_comm]
  have hS_add_sq : ∀ (M : Matrix V V ℝ) (u v : V → ℝ),
      (u + v) ⬝ᵥ (M *ᵥ (u + v)) = u ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v) + S M u v := fun M u v ↦ by
    simp only [S, mulVec_add, add_dotProduct, dotProduct_add]; ring
  refine ⟨fun hq ↦ ⟨fun i hi ↦ ?_, fun i j hi hj _ ↦ ?_⟩, fun ⟨hdiag, hoff⟩ x hx ↦ ?_⟩
  · rw [trace_mul_vecMulVec, trace_mul_vecMulVec, hq (phi i) (phi_mem_lowEigenSpan phi hi)]
  · have hsum := hq (phi i + phi j)
      (Submodule.add_mem _ (phi_mem_lowEigenSpan phi hi) (phi_mem_lowEigenSpan phi hj))
    have hi_eq := hq (phi i) (phi_mem_lowEigenSpan phi hi)
    have hj_eq := hq (phi j) (phi_mem_lowEigenSpan phi hj)
    rw [hS_pair, hS_pair]; rw [hS_add_sq, hS_add_sq, hi_eq, hj_eq] at hsum; linarith
  · have hgen : ∀ i j : Fin n, i.1 < k → j.1 < k → S A (phi i) (phi j) = S B (phi i) (phi j) := by
      intro i j hi hj; by_cases hij : i = j
      · subst hij; have hd := hdiag i hi
        rw [trace_mul_vecMulVec, trace_mul_vecMulVec] at hd; simp only [S]; linarith
      · have ho := hoff i j hi hj hij; rw [hS_pair, hS_pair] at ho; exact ho.symm
    have hbilin : ∀ u ∈ lowEigenSpan phi k, ∀ v ∈ lowEigenSpan phi k, S A u v = S B u v := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨i, hi, rfl⟩; intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv => rcases hv with ⟨j, hj, rfl⟩; exact hgen i j hi hj
        | zero => simp [S]
        | add v₁ v₂ _ _ ih₁ ih₂ =>
          simp only [S, add_dotProduct, mulVec_add, dotProduct_add]; linarith
        | smul c v _ ih =>
          simp only [S, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
          linarith [congrArg (c * ·) ih]
      | zero => intro _ _; simp [S]
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        intro v hv; simp only [S, add_dotProduct, mulVec_add, dotProduct_add]
        linarith [ih₁ v hv, ih₂ v hv]
      | smul c u _ ih =>
        intro v hv; simp only [S, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
        linarith [congrArg (c * ·) (ih v hv)]
    have hxx := hbilin x hx x hx; simp only [S] at hxx; linarith

/-- Basis trace-equation characterization of `quadFormMatchSet A (lowEigenSpan phi k)`. -/
theorem mem_quadFormMatchSet_lowEigenSpan_iff (A : Matrix V V ℝ) {n : ℕ}
    (phi : Fin n → V → ℝ) (k : ℕ) {B : SymmFrobenius V} :
    B ∈ quadFormMatchSet A (lowEigenSpan phi k) ↔ B.toMatrix.PosSemidef ∧
      (∀ i : Fin n, i.1 < k →
        (B.toMatrix * vecMulVec (phi i) (phi i)).trace = (A * vecMulVec (phi i) (phi i)).trace) ∧
      (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j →
        (B.toMatrix * (vecMulVec (phi i) (phi j) + vecMulVec (phi j) (phi i))).trace =
          (A * (vecMulVec (phi i) (phi j) + vecMulVec (phi j) (phi i))).trace) := by
  rw [mem_quadFormMatchSet_iff, quadForm_eq_on_lowEigenSpan_iff_trace]

/-- **Eigenbasis trace characterization of $S_A(\mathrm{span}\{\phi_1, \dots, \phi_k\})$**. -/
theorem IsOrderedEigenbasis.mem_quadFormMatchSet_lowEigenSpan_iff {A : Matrix V V ℝ} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} (hBasis : IsOrderedEigenbasis A lam phi)
    (k : ℕ) {B : SymmFrobenius V} :
    B ∈ quadFormMatchSet A (lowEigenSpan phi k) ↔ B.toMatrix.PosSemidef ∧
      (∀ i : Fin n, i.1 < k → (B.toMatrix * vecMulVec (phi i) (phi i)).trace = lam i) ∧
      (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j →
        (B.toMatrix * (vecMulVec (phi i) (phi j) + vecMulVec (phi j) (phi i))).trace = 0) := by
  rw [Papers.arxiv_2306_06204.mem_quadFormMatchSet_lowEigenSpan_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    rw [trace_mul_vecMulVec A, hBasis.mulVec_phi i, dotProduct_smul, hBasis.dotProduct_phi_self i,
      smul_eq_mul, mul_one]
  · refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun hij ↦ ?_
    rw [Matrix.mul_add A, trace_add, trace_mul_vecMulVec A, trace_mul_vecMulVec A,
      hBasis.mulVec_phi i, hBasis.mulVec_phi j, dotProduct_smul, dotProduct_smul,
      hBasis.dotProduct_phi_of_ne hij.symm, hBasis.dotProduct_phi_of_ne hij, smul_zero,
      smul_zero, add_zero]
end SpectrahedronMatch

/-! ### Symbolic Edge-Weight Parameterization $L(\mathtt{w})$ and Ground-State/Trace Identities -/

section SymbolicEdgeWeight
variable {V : Type*} [Fintype V]

/-- Symmetric vertex-pair weight function from `w_vec : EuclideanSpace ℝ G.edgeFinsetClassical`. -/
noncomputable def weightFnOfEdgeVec (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) : V → V → ℝ := by
  classical exact fun u v ↦ if h : G.Adj u v then
    w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩ else 0
/-- Definitional formula for `weightFnOfEdgeVec` with decidable adjacency. -/
theorem weightFnOfEdgeVec_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    weightFnOfEdgeVec G w_vec = fun u v ↦ if h : G.Adj u v then
      w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩ else 0 := by
  ext u v; simp only [weightFnOfEdgeVec]
@[simp, grind =] theorem weightFnOfEdgeVec_of_adj (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) {u v : V} (h : G.Adj u v) :
    weightFnOfEdgeVec G w_vec u v =
      w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩ := by
  classical rw [weightFnOfEdgeVec_def]; simp [h]
@[simp, grind =] theorem weightFnOfEdgeVec_of_not_adj (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) {u v : V} (h : ¬G.Adj u v) :
    weightFnOfEdgeVec G w_vec u v = 0 := by classical rw [weightFnOfEdgeVec_def]; simp [h]
@[simp] private lemma weightFnOfEdgeVec_zero (G : SimpleGraph V) : weightFnOfEdgeVec G 0 = 0 := by
  ext u v; by_cases h : G.Adj u v <;> simp [h]

/-- `weightFnOfEdgeVec G w_vec` is symmetric for every `w_vec`. -/
theorem weightFnOfEdgeVec_symm (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (u v : V) :
    weightFnOfEdgeVec G w_vec u v = weightFnOfEdgeVec G w_vec v u := by
  by_cases h : G.Adj u v
  · rw [weightFnOfEdgeVec_of_adj G w_vec h, weightFnOfEdgeVec_of_adj G w_vec h.symm]
    exact congrArg w_vec.ofLp (Subtype.ext Sym2.eq_swap)
  · rw [weightFnOfEdgeVec_of_not_adj G w_vec h,
      weightFnOfEdgeVec_of_not_adj G w_vec (fun hvu ↦ h hvu.symm)]

/-- Edge-weight vector in `EuclideanSpace ℝ G.edgeFinsetClassical` extracted via `sym2Weight`. -/
noncomputable def edgeVecOfWeightFn (G : SimpleGraph V) (w' : V → V → ℝ) :
    EuclideanSpace ℝ G.edgeFinsetClassical := WithLp.toLp 2 fun e ↦ sym2Weight w' e.1
/-- Definitional expansion of `edgeVecOfWeightFn`. -/
theorem edgeVecOfWeightFn_def (G : SimpleGraph V) (w' : V → V → ℝ) :
    edgeVecOfWeightFn G w' = WithLp.toLp 2 fun e ↦ sym2Weight w' e.1 := rfl
@[simp, grind =] theorem ofLp_edgeVecOfWeightFn_apply (G : SimpleGraph V) (w' : V → V → ℝ)
    (e : G.edgeFinsetClassical) : (edgeVecOfWeightFn G w').ofLp e = sym2Weight w' e.1 := rfl

/-- Left-inverse identity `edgeVecOfWeightFn G (weightFnOfEdgeVec G w_vec) = w_vec`. -/
@[simp] theorem edgeVecOfWeightFn_weightFnOfEdgeVec (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    edgeVecOfWeightFn G (weightFnOfEdgeVec G w_vec) = w_vec := by
  ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp ((G.mem_edgeFinsetClassical _).mp he)
    rw [ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm (weightFnOfEdgeVec_symm G w_vec),
      weightFnOfEdgeVec_of_adj G w_vec hadj]

/-- Right-inverse identity `weightFnOfEdgeVec G (edgeVecOfWeightFn G w') = w'`. -/
theorem weightFnOfEdgeVec_edgeVecOfWeightFn {G : SimpleGraph V} {w' : V → V → ℝ}
    (hsym : ∀ u v, w' u v = w' v u) (hsupp : ∀ u v, ¬G.Adj u v → w' u v = 0) :
    weightFnOfEdgeVec G (edgeVecOfWeightFn G w') = w' := by
  ext u v; by_cases h : G.Adj u v
  · rw [weightFnOfEdgeVec_of_adj G _ h, ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm hsym]
  · rw [weightFnOfEdgeVec_of_not_adj G _ h, hsupp u v h]

/-- Support subgraph of `G` consisting of edges where `w_vec` is strictly positive. -/
def graphOfEdgeVec (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v,
    0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩
  symm := ⟨fun _ _ ⟨h, hpos⟩ ↦ ⟨h.symm, by convert hpos using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩
/-- Definitional expansion of adjacency in `graphOfEdgeVec`. -/
theorem graphOfEdgeVec_def (G : SimpleGraph V) (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical)
    (u v : V) : (graphOfEdgeVec G w_vec).Adj u v = (∃ h : G.Adj u v,
      0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩) := rfl
@[simp, grind =] theorem graphOfEdgeVec_adj_iff (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (u v : V) :
    (graphOfEdgeVec G w_vec).Adj u v ↔ ∃ h : G.Adj u v,
      0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩ := Iff.rfl
/-- `graphOfEdgeVec G w_vec` is always a subgraph of `G`. -/
theorem graphOfEdgeVec_le (G : SimpleGraph V) (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    graphOfEdgeVec G w_vec ≤ G := fun _ _ ⟨h, _⟩ ↦ h

/-- Sparsity-pattern graph associated to a subset `F` of edge-weight vectors. -/
def faceSparsityGraph (G : SimpleGraph V)
    (F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, ∃ w_vec ∈ F,
    0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩
  symm := ⟨fun _ _ ⟨h, w_vec, hwF, hpos⟩ ↦
    ⟨h.symm, w_vec, hwF, by convert hpos using 2; exact Subtype.ext Sym2.eq_swap⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ ↦ G.loopless.irrefl u h⟩
/-- Definitional expansion of adjacency in `faceSparsityGraph`. -/
theorem faceSparsityGraph_def (G : SimpleGraph V)
    (F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)) (u v : V) :
    (faceSparsityGraph G F).Adj u v = (∃ h : G.Adj u v, ∃ w_vec ∈ F,
      0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩) := rfl
@[simp, grind =] theorem faceSparsityGraph_adj_iff (G : SimpleGraph V)
    (F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)) (u v : V) :
    (faceSparsityGraph G F).Adj u v ↔ ∃ h : G.Adj u v, ∃ w_vec ∈ F,
      0 < w_vec.ofLp ⟨s(u, v), (G.mem_edgeFinsetClassical _).mpr (G.mem_edgeSet.mpr h)⟩ := Iff.rfl
/-- For every `w_vec ∈ F`, `graphOfEdgeVec G w_vec ≤ faceSparsityGraph G F`. -/
theorem graphOfEdgeVec_le_faceSparsityGraph {G : SimpleGraph V}
    {F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)}
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical} (hwF : w_vec ∈ F) :
    graphOfEdgeVec G w_vec ≤ faceSparsityGraph G F := fun _ _ ⟨h, hpos⟩ ↦ ⟨h, w_vec, hwF, hpos⟩

/-- Entrywise nonnegative `w_vec` defines positive edge weights on `graphOfEdgeVec G w_vec`. -/
theorem isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg {G : SimpleGraph V}
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    IsPosEdgeWeight (graphOfEdgeVec G w_vec) (weightFnOfEdgeVec G w_vec) := by
  refine ⟨weightFnOfEdgeVec_symm G w_vec, fun u v ⟨hadj, hpos⟩ ↦ ?_, fun u v hna ↦ ?_⟩
  · rwa [weightFnOfEdgeVec_of_adj G w_vec hadj]
  · by_cases hadj : G.Adj u v
    · rw [weightFnOfEdgeVec_of_adj G w_vec hadj]
      exact le_antisymm (not_lt.mp fun hpos ↦ hna ⟨hadj, hpos⟩) (hnn _)
    · exact weightFnOfEdgeVec_of_not_adj G w_vec hadj

/-- Reconstructing `graphOfEdgeVec G (edgeVecOfWeightFn G w')` recovers `H` when `H ≤ G`. -/
theorem graphOfEdgeVec_edgeVecOfWeightFn {G H : SimpleGraph V} {w' : V → V → ℝ}
    (hHG : H ≤ G) (hw' : IsPosEdgeWeight H w') :
    graphOfEdgeVec G (edgeVecOfWeightFn G w') = H := by
  ext u v; rw [graphOfEdgeVec_adj_iff]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hadjH ↦ ⟨hHG hadjH, ?_⟩⟩
  · rw [ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm hw'.symm] at hpos
    exact hw'.adj_iff_pos.mpr hpos
  · rw [ofLp_edgeVecOfWeightFn_apply, sym2Weight_mk_of_symm hw'.symm]; exact hw'.pos hadjH

/-- Bijection between nonnegative edge vectors in $\mathbb{R}^E_{\ge 0}$ and positively weighted
subgraphs `(H, w')` of `G`. -/
theorem bijOn_nonnegEdgeVec_posWeightedSubgraph (G : SimpleGraph V) :
    Set.BijOn (fun w_vec ↦ (graphOfEdgeVec G w_vec, weightFnOfEdgeVec G w_vec))
      {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical | ∀ e, 0 ≤ w_vec.ofLp e}
      {p : SimpleGraph V × (V → V → ℝ) | p.1 ≤ G ∧ IsPosEdgeWeight p.1 p.2} := by
  refine ⟨fun w_vec hnn ↦ ⟨graphOfEdgeVec_le G w_vec,
      isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn⟩,
    fun w₁ _ w₂ _ heq ↦ ?_, fun ⟨H, w'⟩ ⟨hHG, hw'⟩ ↦ ?_⟩
  · rw [← edgeVecOfWeightFn_weightFnOfEdgeVec G w₁, ← edgeVecOfWeightFn_weightFnOfEdgeVec G w₂,
      (Prod.mk.inj heq).2]
  · refine ⟨edgeVecOfWeightFn G w', fun e ↦ sym2Weight_nonneg hw'.nonneg e.1,
      Prod.ext (graphOfEdgeVec_edgeVecOfWeightFn hHG hw') ?_⟩
    exact weightFnOfEdgeVec_edgeVecOfWeightFn hw'.symm fun u v hna ↦
      hw'.eq_zero_of_not_adj fun hH ↦ hna (hHG hH)

section SymbolicLaplacian
variable [DecidableEq V]

/-- Symbolic weighted Laplacian $L(\mathtt{w})$ of `G` with weights `weightFnOfEdgeVec G w_vec`. -/
noncomputable def symbolicLaplacian (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) : Matrix V V ℝ :=
  G.weightedLapMatrix (weightFnOfEdgeVec G w_vec)
/-- Definitional expansion of `symbolicLaplacian`. -/
theorem symbolicLaplacian_def (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    symbolicLaplacian G w_vec = G.weightedLapMatrix (weightFnOfEdgeVec G w_vec) := rfl

@[simp] theorem symbolicLaplacian_zero (G : SimpleGraph V) : symbolicLaplacian G 0 = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [symbolicLaplacian_def, weightFnOfEdgeVec_zero]; ext i j; by_cases hij : i = j
  · subst hij; simp [weightedLapMatrix_apply_same]
  · simp [weightedLapMatrix_apply_of_ne _ _ hij]

/-- Additivity of `symbolicLaplacian G`. -/
theorem symbolicLaplacian_add (G : SimpleGraph V)
    (w₁ w₂ : EuclideanSpace ℝ G.edgeFinsetClassical) :
    symbolicLaplacian G (w₁ + w₂) = symbolicLaplacian G w₁ + symbolicLaplacian G w₂ := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ext i j; by_cases hij : i = j
  · subst hij; simp only [symbolicLaplacian_def, weightedLapMatrix_apply_same, Matrix.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hadj : G.Adj k i <;> simp [hadj]
  · simp only [symbolicLaplacian_def, weightedLapMatrix_apply_of_ne _ _ hij, Matrix.add_apply]
    by_cases hadj : G.Adj i j
    · simp [hadj]; ring
    · simp [hadj]

/-- Scalar homogeneity of `symbolicLaplacian G`. -/
theorem symbolicLaplacian_smul (G : SimpleGraph V) (c : ℝ)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    symbolicLaplacian G (c • w_vec) = c • symbolicLaplacian G w_vec := by
  rw [symbolicLaplacian_def, symbolicLaplacian_def, ← weightedLapMatrix_smul]
  congr 1; ext u v; by_cases h : G.Adj u v <;> simp [h]

/-- `symbolicLaplacian G` is globally injective on `EuclideanSpace ℝ G.edgeFinsetClassical`. -/
theorem symbolicLaplacian_injective (G : SimpleGraph V) :
    Function.Injective (symbolicLaplacian G) := by
  intro w₁ w₂ hL; ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp ((G.mem_edgeFinsetClassical _).mp he)
    have huv := congrFun (congrFun hL u) v
    rw [symbolicLaplacian_def, symbolicLaplacian_def, weightedLapMatrix_apply_of_adj G _ hadj,
      weightedLapMatrix_apply_of_adj G _ hadj, weightFnOfEdgeVec_of_adj G w₁ hadj,
      weightFnOfEdgeVec_of_adj G w₂ hadj, neg_inj] at huv
    exact huv

/-- `symbolicLaplacian G w_vec` is symmetric for every `w_vec`. -/
theorem isSymm_symbolicLaplacian (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) : (symbolicLaplacian G w_vec).IsSymm :=
  SimpleGraph.isSymm_weightedLapMatrix G (weightFnOfEdgeVec_symm G w_vec)

/-- `symbolicLaplacian G w_vec` annihilates the all-ones vector `1` for every `w_vec`. -/
theorem symbolicLaplacian_mulVec_one (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    symbolicLaplacian G w_vec *ᵥ (1 : V → ℝ) = 0 :=
  weightedLapMatrix_mulVec_one_of_symm G (weightFnOfEdgeVec_symm G w_vec)

/-- On nonnegative edge vectors, `symbolicLaplacian G w_vec` equals the weighted Laplacian of
`(graphOfEdgeVec G w_vec, weightFnOfEdgeVec G w_vec)`. -/
theorem symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec {G : SimpleGraph V}
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    symbolicLaplacian G w_vec =
      (graphOfEdgeVec G w_vec).weightedLapMatrix (weightFnOfEdgeVec G w_vec) := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel (graphOfEdgeVec G w_vec).Adj := Classical.decRel _
  have hw := isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn
  have hterm : ∀ a b : V,
      (if G.Adj a b then weightFnOfEdgeVec G w_vec a b else 0) =
        if (graphOfEdgeVec G w_vec).Adj a b then weightFnOfEdgeVec G w_vec a b else 0 := by
    intro a b; split_ifs with hG hH hH
    · rfl
    · exact hw.eq_zero_of_not_adj hH
    · exact absurd (graphOfEdgeVec_le G w_vec hH) hG
    · rfl
  ext i j; by_cases hij : i = j
  · subst hij; rw [symbolicLaplacian_def, weightedLapMatrix_apply_same,
      weightedLapMatrix_apply_same]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k i
  · rw [symbolicLaplacian_def, weightedLapMatrix_apply_of_ne _ _ hij,
      weightedLapMatrix_apply_of_ne _ _ hij]
    have ht := hterm i j; split_ifs at ht ⊢ <;> linarith

/-- `symbolicLaplacian G (edgeVecOfWeightFn G w')` recovers `H.weightedLapMatrix w'` (`H ≤ G`). -/
theorem symbolicLaplacian_edgeVecOfWeightFn {G H : SimpleGraph V} {w' : V → V → ℝ}
    (hHG : H ≤ G) (hw' : IsPosEdgeWeight H w') :
    symbolicLaplacian G (edgeVecOfWeightFn G w') = H.weightedLapMatrix w' := by
  have hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ (edgeVecOfWeightFn G w').ofLp e :=
    fun e ↦ sym2Weight_nonneg hw'.nonneg e.1
  rw [symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn,
    graphOfEdgeVec_edgeVecOfWeightFn hHG hw',
    weightFnOfEdgeVec_edgeVecOfWeightFn hw'.symm
      (fun u v hna ↦ hw'.eq_zero_of_not_adj fun hH ↦ hna (hHG hH))]

/-- On nonnegative edge vectors, `symbolicLaplacian G w_vec` is positive semidefinite. -/
theorem posSemidef_symbolicLaplacian_of_nonneg {G : SimpleGraph V}
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    (symbolicLaplacian G w_vec).PosSemidef := by
  rw [symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn]
  exact (isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn).posSemidef_weightedLapMatrix

/-- Ground-state annihilation $L(\mathtt{w}) \phi_1 = 0$ for any Laplacian eigenbasis (`0 < n`). -/
theorem IsLaplacianEigenbasis.symbolicLaplacian_mulVec_phi_zero
    {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (h0 : 0 < n)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    symbolicLaplacian G w_vec *ᵥ phi ⟨0, h0⟩ = 0 := by
  have hphi0 : phi ⟨0, h0⟩ = (1 / Real.sqrt (n : ℝ)) • (1 : V → ℝ) := by
    ext v; simp [hBasis.phi_zero_apply h0 v]
  rw [hphi0, mulVec_smul, symbolicLaplacian_mulVec_one, smul_zero]

/-- **Symbolic Laplacian property (1)**: $\phi_1^\top L(\mathtt{w}) \phi_1 = 0$. -/
theorem IsLaplacianEigenbasis.quadForm_symbolicLaplacian_phi_zero
    {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (h0 : 0 < n)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    phi ⟨0, h0⟩ ⬝ᵥ (symbolicLaplacian G w_vec *ᵥ phi ⟨0, h0⟩) = 0 := by
  rw [hBasis.symbolicLaplacian_mulVec_phi_zero h0 w_vec, dotProduct_zero]

/-- **Symbolic Laplacian property (2)**:
$\phi_1^\top L(\mathtt{w}) \phi_j = 0 = \phi_j^\top L(\mathtt{w}) \phi_1$ for all $j$. -/
theorem IsLaplacianEigenbasis.dotProduct_symbolicLaplacian_phi_zero
    {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ}
    (hBasis : IsLaplacianEigenbasis G w lam phi) (h0 : 0 < n)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (j : Fin n) :
    phi ⟨0, h0⟩ ⬝ᵥ (symbolicLaplacian G w_vec *ᵥ phi j) = 0 ∧
      phi j ⬝ᵥ (symbolicLaplacian G w_vec *ᵥ phi ⟨0, h0⟩) = 0 := by
  refine ⟨?_, by rw [hBasis.symbolicLaplacian_mulVec_phi_zero h0 w_vec, dotProduct_zero]⟩
  rw [dotProduct_mulVec_eq, (isSymm_symbolicLaplacian G w_vec).eq,
    hBasis.symbolicLaplacian_mulVec_phi_zero h0 w_vec, zero_dotProduct]

/-- **Symbolic Laplacian property (3a)**:
$\mathrm{tr}(L(\mathtt{w}) u v^\top) = \mathrm{tr}(L(\mathtt{w}) v u^\top)$. -/
theorem trace_symbolicLaplacian_mul_vecMulVec_comm (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (u v : V → ℝ) :
    (symbolicLaplacian G w_vec * vecMulVec u v).trace =
      (symbolicLaplacian G w_vec * vecMulVec v u).trace := by
  rw [trace_mul_vecMulVec, trace_mul_vecMulVec, dotProduct_mulVec_eq,
    (isSymm_symbolicLaplacian G w_vec).eq, dotProduct_comm]

/-- **Symbolic Laplacian property (3b)**:
$\mathrm{tr}(L(\mathtt{w})(u v^\top + v u^\top)) = 2 \mathrm{tr}(L(\mathtt{w}) u v^\top) =
2 \mathrm{tr}(L(\mathtt{w}) v u^\top)$. -/
theorem trace_symbolicLaplacian_mul_add_vecMulVec (G : SimpleGraph V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (u v : V → ℝ) :
    (symbolicLaplacian G w_vec * (vecMulVec u v + vecMulVec v u)).trace =
        2 * (symbolicLaplacian G w_vec * vecMulVec u v).trace ∧
      2 * (symbolicLaplacian G w_vec * vecMulVec u v).trace =
        2 * (symbolicLaplacian G w_vec * vecMulVec v u).trace := by
  have hc := trace_symbolicLaplacian_mul_vecMulVec_comm G w_vec u v
  exact ⟨by rw [Matrix.mul_add, trace_add, ← hc]; ring, congrArg (2 * ·) hc⟩
end SymbolicLaplacian
end SymbolicEdgeWeight

/-! ### Edge-Weight Polyhedron $P_G^{Q(x)}(k)$, Face Bijection, and Reduced Determinant -/

section QkWeightPolyhedronGeometry
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard basis vector in `EuclideanSpace ℝ G.edgeFinsetClassical` supported on edge `e`. -/
noncomputable def qkEdgeUnit (G : SimpleGraph V) (e : G.edgeFinsetClassical) :
    EuclideanSpace ℝ G.edgeFinsetClassical := WithLp.toLp 2 (Pi.single e 1)

private lemma inner_qkEdgeUnit_left {G : SimpleGraph V} (e : G.edgeFinsetClassical)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    ⟪qkEdgeUnit G e, w_vec⟫_ℝ = w_vec.ofLp e := by
  rw [PiLp.inner_apply, Finset.sum_eq_single e]
  · simp [qkEdgeUnit]
  · intro f _ hfe; simp [qkEdgeUnit, hfe]
  · intro hm; exact False.elim (hm (Finset.mem_univ e))

/-- Riesz gradient in $\mathbb{R}^E$ representing $w \mapsto \mathrm{tr}(L(w) M)$. -/
noncomputable def qkTraceGradVec (G : SimpleGraph V) (M : Matrix V V ℝ) :
    EuclideanSpace ℝ G.edgeFinsetClassical :=
  WithLp.toLp 2 fun e ↦ (symbolicLaplacian G (qkEdgeUnit G e) * M).trace

private lemma inner_qkTraceGradVec (G : SimpleGraph V) (M : Matrix V V ℝ)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    ⟪qkTraceGradVec G M, w_vec⟫_ℝ = (symbolicLaplacian G w_vec * M).trace := by
  have hexp : w_vec = ∑ e : G.edgeFinsetClassical, w_vec.ofLp e • qkEdgeUnit G e := by
    ext e; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, qkEdgeUnit]
    rw [Finset.sum_eq_single e (fun f _ hfe ↦ by simp [hfe])
      (fun hm ↦ False.elim (hm (Finset.mem_univ e))), Pi.single_eq_same, mul_one]
  have hlin : ∀ S : Finset G.edgeFinsetClassical,
      symbolicLaplacian G (∑ e ∈ S, w_vec.ofLp e • qkEdgeUnit G e) =
        ∑ e ∈ S, w_vec.ofLp e • symbolicLaplacian G (qkEdgeUnit G e) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, symbolicLaplacian_add,
        symbolicLaplacian_smul, ih]
  conv_rhs => rw [hexp, hlin Finset.univ, Finset.sum_mul, trace_sum]
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul]; simp [qkTraceGradVec]

section PolyhedronDefs
variable (G : SimpleGraph V) {n : ℕ} (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ)

/-- The edge-weight polyhedron
$P_G^{Q(x)}(k) = \{w \in \mathbb{R}^E_{\ge 0} : \mathrm{tr}(L(w)\phi_i \phi_i^\top) = \lambda_i
\;(2 \le i \le k),\; \mathrm{tr}(L(w)\phi_i \phi_j^\top) = 0 \;(2 \le i < j \le k)\}$. -/
def qkWeightPolyhedron : Set (EuclideanSpace ℝ G.edgeFinsetClassical) :=
  {w_vec | (∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) ∧
    (∀ i : Fin n, 1 ≤ i.1 → i.1 < k →
      (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi i)).trace = lam i) ∧
    (∀ i j : Fin n, 1 ≤ i.1 → i.1 < j.1 → j.1 < k →
      (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi j)).trace = 0)}
/-- Definitional expansion of `qkWeightPolyhedron`. -/
theorem qkWeightPolyhedron_def : qkWeightPolyhedron G lam phi k =
    {w_vec | (∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) ∧
      (∀ i : Fin n, 1 ≤ i.1 → i.1 < k →
        (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi i)).trace = lam i) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i.1 < j.1 → j.1 < k →
        (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi j)).trace = 0)} := rfl

/-- Paired opposite-inequality constraints encoding the trace equalities in `qkWeightPolyhedron`. -/
noncomputable def qkEqConstraints : Finset (EuclideanSpace ℝ G.edgeFinsetClassical × ℝ) := by
  classical
  let diagIdx := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < k
  let offIdx := Finset.univ.filter fun p : Fin n × Fin n ↦ 1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 < k
  let base := diagIdx.image (fun i ↦ (qkTraceGradVec G (vecMulVec (phi i) (phi i)), lam i)) ∪
    offIdx.image (fun p ↦ (qkTraceGradVec G (vecMulVec (phi p.1) (phi p.2)), (0 : ℝ)))
  exact base ∪ base.image fun c ↦ (-c.1, -c.2)

/-- Explicit finite half-space presentation `Optimization.PolyhedralRep` of
`qkWeightPolyhedron G lam phi k` in `EuclideanSpace ℝ G.edgeFinsetClassical`. -/
noncomputable def qkWeightPolyhedralRep :
    Optimization.PolyhedralRep (EuclideanSpace ℝ G.edgeFinsetClassical) := by
  classical exact
    ⟨Finset.univ.image (fun e ↦ (-qkEdgeUnit G e, (0 : ℝ))) ∪ qkEqConstraints G lam phi k⟩
end PolyhedronDefs

@[simp, grind =] theorem mem_constraints_qkWeightPolyhedralRep {G : SimpleGraph V} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    {c : EuclideanSpace ℝ G.edgeFinsetClassical × ℝ} :
    c ∈ (qkWeightPolyhedralRep G lam phi k).constraints ↔
      (∃ e : G.edgeFinsetClassical, c = (-qkEdgeUnit G e, 0)) ∨
        c ∈ qkEqConstraints G lam phi k := by
  classical
  simp only [qkWeightPolyhedralRep, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr ⟨fun ⟨e, hc⟩ ↦ ⟨e, hc.symm⟩, fun ⟨e, hc⟩ ↦ ⟨e, hc.symm⟩⟩ Iff.rfl

@[simp, grind =] theorem mem_qkWeightPolyhedron_iff {G : SimpleGraph V} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical} :
    w_vec ∈ qkWeightPolyhedron G lam phi k ↔
      (∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) ∧
      (∀ i : Fin n, 1 ≤ i.1 → i.1 < k →
        (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi i)).trace = lam i) ∧
      (∀ i j : Fin n, 1 ≤ i.1 → i.1 < j.1 → j.1 < k →
        (symbolicLaplacian G w_vec * vecMulVec (phi i) (phi j)).trace = 0) := Iff.rfl

private lemma mem_qkEqConstraints_neg {G : SimpleGraph V} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    {c : EuclideanSpace ℝ G.edgeFinsetClassical × ℝ}
    (hc : c ∈ qkEqConstraints G lam phi k) : (-c.1, -c.2) ∈ qkEqConstraints G lam phi k := by
  classical
  simp only [qkEqConstraints, Finset.mem_union, Finset.mem_image] at hc ⊢
  rcases hc with hbase | ⟨d, hd, rfl⟩
  · exact Or.inr ⟨c, hbase, rfl⟩
  · simpa using Or.inl hd

/-- The carrier of `qkWeightPolyhedralRep G lam phi k` equals `qkWeightPolyhedron G lam phi k`. -/
@[simp, grind =] theorem carrier_qkWeightPolyhedralRep (G : SimpleGraph V) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    (qkWeightPolyhedralRep G lam phi k).carrier = qkWeightPolyhedron G lam phi k := by
  classical
  ext w_vec; rw [Optimization.PolyhedralRep.mem_carrier_iff, mem_qkWeightPolyhedron_iff]
  constructor
  · intro h
    have hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e := fun e ↦ by
      have hle := h (-qkEdgeUnit G e, 0)
        (mem_constraints_qkWeightPolyhedralRep.mpr (Or.inl ⟨e, rfl⟩))
      rw [inner_neg_left, inner_qkEdgeUnit_left] at hle; linarith
    have heq_of : ∀ a b, (a, b) ∈ qkEqConstraints G lam phi k → ⟪a, w_vec⟫_ℝ = b :=
      fun a b hab ↦ by
        have h1 := h (a, b) (mem_constraints_qkWeightPolyhedralRep.mpr (Or.inr hab))
        have h2 := h (-a, -b) (mem_constraints_qkWeightPolyhedralRep.mpr
          (Or.inr (mem_qkEqConstraints_neg hab)))
        dsimp only at h1 h2; rw [inner_neg_left] at h2; linarith
    refine ⟨hnn, fun i hi1 hik ↦ ?_, fun i j hi1 hij hjk ↦ ?_⟩
    · rw [← inner_qkTraceGradVec]; refine heq_of _ _ ?_
      simp only [qkEqConstraints, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨i, ⟨hi1, hik⟩, rfl⟩)
    · rw [← inner_qkTraceGradVec]; refine heq_of _ _ ?_
      simp only [qkEqConstraints, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨(i, j), ⟨hi1, hij, hjk⟩, rfl⟩)
  · rintro ⟨hnn, hdiag, hoff⟩ c hc
    rw [mem_constraints_qkWeightPolyhedralRep] at hc
    rcases hc with ⟨e, rfl⟩ | heqC
    · rw [inner_neg_left, inner_qkEdgeUnit_left]; linarith [hnn e]
    · have hbase_eq : ∀ d : EuclideanSpace ℝ G.edgeFinsetClassical × ℝ,
          (d ∈ (Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.1 ∧ i.1 < k).image
              (fun i ↦ (qkTraceGradVec G (vecMulVec (phi i) (phi i)), lam i)) ∪
            (Finset.univ.filter fun p : Fin n × Fin n ↦
              1 ≤ p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 < k).image
              (fun p ↦ (qkTraceGradVec G (vecMulVec (phi p.1) (phi p.2)), (0 : ℝ)))) →
          ⟪d.1, w_vec⟫_ℝ = d.2 := by
        rintro d hd; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hd
        rcases hd with ⟨i, ⟨hi1, hik⟩, rfl⟩ | ⟨⟨i, j⟩, ⟨hi1, hij, hjk⟩, rfl⟩
        · dsimp only; rw [inner_qkTraceGradVec]; exact hdiag i hi1 hik
        · dsimp only; rw [inner_qkTraceGradVec]; exact hoff i j hi1 hij hjk
      simp only [qkEqConstraints] at heqC; rw [Finset.mem_union] at heqC
      rcases heqC with hb | himg
      · exact (hbase_eq c hb).le
      · rcases Finset.mem_image.mp himg with ⟨d, hd, rfl⟩
        dsimp only; rw [inner_neg_left, hbase_eq d hd]

/-- `qkWeightPolyhedron G lam phi k` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_qkWeightPolyhedron (G : SimpleGraph V) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    TauCeti.IsConvexPolyhedron (qkWeightPolyhedron G lam phi k) := by
  rw [← carrier_qkWeightPolyhedralRep]
  exact (qkWeightPolyhedralRep G lam phi k).isConvexPolyhedron_carrier

/-- `qkWeightPolyhedron G lam phi k` is convex. -/
theorem convex_qkWeightPolyhedron (G : SimpleGraph V) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    Convex ℝ (qkWeightPolyhedron G lam phi k) :=
  (isConvexPolyhedron_qkWeightPolyhedron G lam phi k).convex

/-- `qkWeightPolyhedron G lam phi k` is closed. -/
theorem isClosed_qkWeightPolyhedron (G : SimpleGraph V) {n : ℕ}
    (lam : Fin n → ℝ) (phi : Fin n → V → ℝ) (k : ℕ) :
    IsClosed (qkWeightPolyhedron G lam phi k) :=
  (isConvexPolyhedron_qkWeightPolyhedron G lam phi k).isClosed

/-- Active-face characterization for `qkWeightPolyhedralRep`: `w_vec ∈ activeFace w₀` iff `w_vec`
is feasible and vanishes on every edge where `w₀` vanishes. -/
theorem mem_activeFace_qkWeightPolyhedralRep_iff {G : SimpleGraph V} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}
    {w₀ w_vec : EuclideanSpace ℝ G.edgeFinsetClassical} :
    w_vec ∈ (qkWeightPolyhedralRep G lam phi k).activeFace w₀ ↔
      w_vec ∈ qkWeightPolyhedron G lam phi k ∧
        ∀ e : G.edgeFinsetClassical, w₀.ofLp e = 0 → w_vec.ofLp e = 0 := by
  classical
  let R := qkWeightPolyhedralRep G lam phi k
  rw [Optimization.PolyhedralRep.mem_activeFace_iff, carrier_qkWeightPolyhedralRep]
  refine and_congr_right fun hw_mem ↦ ⟨fun hact e he0 ↦ ?_, fun hzero c hc ↦ ?_⟩
  · let c : EuclideanSpace ℝ G.edgeFinsetClassical × ℝ := (-qkEdgeUnit G e, 0)
    have hc_con : c ∈ R.constraints :=
      mem_constraints_qkWeightPolyhedralRep.mpr (Or.inl ⟨e, rfl⟩)
    have heq := hact c (R.mem_activeConstraints_iff.mpr ⟨hc_con,
      by simp [c, inner_qkEdgeUnit_left, he0]⟩)
    dsimp only [c] at heq; rw [inner_neg_left, inner_qkEdgeUnit_left] at heq; linarith
  · obtain ⟨hc_con, hc0⟩ := (Optimization.PolyhedralRep.mem_activeConstraints_iff _).mp hc
    have hw_car : w_vec ∈ R.carrier := (carrier_qkWeightPolyhedralRep G lam phi k).symm ▸ hw_mem
    rw [mem_constraints_qkWeightPolyhedralRep] at hc_con
    rcases hc_con with ⟨e, rfl⟩ | heqC
    · dsimp only at hc0 ⊢; rw [inner_neg_left, inner_qkEdgeUnit_left] at hc0 ⊢
      simp [hzero e (by linarith)]
    · have h1 := hw_car c (mem_constraints_qkWeightPolyhedralRep.mpr (Or.inr heqC))
      have h2 := hw_car (-c.1, -c.2) (mem_constraints_qkWeightPolyhedralRep.mpr
        (Or.inr (mem_qkEqConstraints_neg heqC)))
      dsimp only at h2; rw [inner_neg_left] at h2; linarith

section TheoremLast
variable {G : SimpleGraph V} {w : V → V → ℝ} {n : ℕ}
  {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ}

/-- Membership in `qkWeightPolyhedron G lam phi k` iff `w_vec ≥ 0` and `(graphOfEdgeVec G w_vec,
weightFnOfEdgeVec G w_vec)` is a `$Q_k(x)$-sparsifier` of `(G, w)`. -/
theorem mem_qkWeightPolyhedron_iff_isQkSparsifier
    (hBasis : IsLaplacianEigenbasis G w lam phi)
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical} :
    w_vec ∈ qkWeightPolyhedron G lam phi k ↔
      (∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) ∧
      IsQkSparsifier G w phi k (graphOfEdgeVec G w_vec) (weightFnOfEdgeVec G w_vec) := by
  rw [mem_qkWeightPolyhedron_iff, isQkSparsifier_iff]
  refine ⟨fun ⟨hnn, hdiag, hoff⟩ ↦ ⟨hnn, graphOfEdgeVec_le G w_vec,
    isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn, ?_⟩, fun ⟨hnn, _, _, hq⟩ ↦ ?_⟩
  · let Bs : SymmFrobenius V := SymmFrobenius.ofIsSymm (symbolicLaplacian G w_vec)
      (isSymm_symbolicLaplacian G w_vec)
    have hBs : Bs ∈ quadFormMatchSet (G.weightedLapMatrix w) (lowEigenSpan phi k) := by
      rw [hBasis.isOrderedEigenbasis.mem_quadFormMatchSet_lowEigenSpan_iff]
      refine ⟨posSemidef_symbolicLaplacian_of_nonneg hnn, fun i hik ↦ ?_, fun i j hik hjk hij ↦ ?_⟩
      · by_cases hi0 : i.1 = 0
        · have h0 : 0 < n := Nat.zero_lt_of_lt i.2
          have hi : i = ⟨0, h0⟩ := Fin.ext hi0; subst hi
          simp only [Bs, SymmFrobenius.toMatrix_ofIsSymm, trace_mul_vecMulVec,
            hBasis.quadForm_symbolicLaplacian_phi_zero h0 w_vec, hBasis.lam_zero h0]
        · exact hdiag i (Nat.pos_iff_ne_zero.mpr hi0) hik
      · simp only [Bs, SymmFrobenius.toMatrix_ofIsSymm,
          (trace_symbolicLaplacian_mul_add_vecMulVec G w_vec (phi i) (phi j)).1]
        by_cases hi0 : i.1 = 0
        · have h0 : 0 < n := Nat.zero_lt_of_lt i.2
          have hi : i = ⟨0, h0⟩ := Fin.ext hi0; subst hi
          rw [trace_mul_vecMulVec, (hBasis.dotProduct_symbolicLaplacian_phi_zero h0 w_vec j).2,
            mul_zero]
        · by_cases hj0 : j.1 = 0
          · have h0 : 0 < n := Nat.zero_lt_of_lt j.2
            have hj : j = ⟨0, h0⟩ := Fin.ext hj0; subst hj
            rw [trace_mul_vecMulVec, (hBasis.dotProduct_symbolicLaplacian_phi_zero h0 w_vec i).1,
              mul_zero]
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · rw [hoff i j (Nat.pos_iff_ne_zero.mpr hi0) hlt hjk, mul_zero]
            · rw [trace_symbolicLaplacian_mul_vecMulVec_comm,
                hoff j i (Nat.pos_iff_ne_zero.mpr hj0) hgt hik, mul_zero]
    intro x hx; rw [weightedQuadForm_def, weightedQuadForm_def,
      ← symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn]
    exact (mem_quadFormMatchSet_iff.mp hBs).2 x hx
  · let Bs : SymmFrobenius V := SymmFrobenius.ofIsSymm (symbolicLaplacian G w_vec)
      (isSymm_symbolicLaplacian G w_vec)
    have hBs : Bs ∈ quadFormMatchSet (G.weightedLapMatrix w) (lowEigenSpan phi k) :=
      mem_quadFormMatchSet_iff.mpr ⟨posSemidef_symbolicLaplacian_of_nonneg hnn, fun x hx ↦ by
        simpa only [Bs, SymmFrobenius.toMatrix_ofIsSymm, weightedQuadForm_def,
          ← symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn] using hq x hx⟩
    obtain ⟨_, hd, ho⟩ := (hBasis.isOrderedEigenbasis.mem_quadFormMatchSet_lowEigenSpan_iff k).mp
      hBs
    refine ⟨hnn, fun i _ hik ↦ hd i hik, fun i j _ hij hjk ↦ ?_⟩
    have ho' := ho i j (lt_trans hij hjk) hjk fun heq ↦ (lt_irrefl _ (heq ▸ hij))
    simp only [Bs, SymmFrobenius.toMatrix_ofIsSymm,
      (trace_symbolicLaplacian_mul_add_vecMulVec G w_vec (phi i) (phi j)).1] at ho'
    linarith

/-- `IsQkSparsifier G w phi k H w'` iff `H ≤ G`, `IsPosEdgeWeight H w'`, and
`edgeVecOfWeightFn G w' ∈ qkWeightPolyhedron G lam phi k`. -/
theorem isQkSparsifier_iff_edgeVecOfWeightFn_mem
    (hBasis : IsLaplacianEigenbasis G w lam phi) {H : SimpleGraph V} {w' : V → V → ℝ} :
    IsQkSparsifier G w phi k H w' ↔
      H ≤ G ∧ IsPosEdgeWeight H w' ∧ edgeVecOfWeightFn G w' ∈ qkWeightPolyhedron G lam phi k := by
  refine ⟨fun hQk ↦ ⟨hQk.le, hQk.isPosEdgeWeight, ?_⟩, fun ⟨hHG, hw', hmem⟩ ↦ ?_⟩
  · rw [mem_qkWeightPolyhedron_iff_isQkSparsifier hBasis]
    refine ⟨fun e ↦ sym2Weight_nonneg hQk.isPosEdgeWeight.nonneg e.1, ?_⟩
    rwa [graphOfEdgeVec_edgeVecOfWeightFn hQk.le hQk.isPosEdgeWeight,
      weightFnOfEdgeVec_edgeVecOfWeightFn hQk.isPosEdgeWeight.symm
        (fun u v hna ↦ hQk.isPosEdgeWeight.eq_zero_of_not_adj fun hH ↦ hna (hQk.le hH))]
  · have hQk := ((mem_qkWeightPolyhedron_iff_isQkSparsifier hBasis).mp hmem).2
    rwa [graphOfEdgeVec_edgeVecOfWeightFn hHG hw',
      weightFnOfEdgeVec_edgeVecOfWeightFn hw'.symm
        (fun u v hna ↦ hw'.eq_zero_of_not_adj fun hH ↦ hna (hHG hH))] at hQk

/-- **Polyhedral image characterization of $Q_k(x)$-sparsifier Laplacians**:
`qkSparsifierLaplacianSet G w phi k = symbolicLaplacian G '' qkWeightPolyhedron G lam phi k`. -/
theorem qkSparsifierLaplacianSet_eq_image_qkWeightPolyhedron
    (hBasis : IsLaplacianEigenbasis G w lam phi) :
    qkSparsifierLaplacianSet G w phi k = symbolicLaplacian G '' qkWeightPolyhedron G lam phi k := by
  ext L; rw [mem_qkSparsifierLaplacianSet_iff, Set.mem_image]
  exact ⟨fun ⟨H, w', hQk, hL⟩ ↦ ⟨edgeVecOfWeightFn G w',
      ((isQkSparsifier_iff_edgeVecOfWeightFn_mem hBasis).mp hQk).2.2,
      (symbolicLaplacian_edgeVecOfWeightFn hQk.le hQk.isPosEdgeWeight).trans hL.symm⟩,
    fun ⟨w_vec, hw_mem, hL⟩ ↦ let ⟨hnn, hQk⟩ :=
      (mem_qkWeightPolyhedron_iff_isQkSparsifier hBasis).mp hw_mem
      ⟨graphOfEdgeVec G w_vec, weightFnOfEdgeVec G w_vec, hQk,
        hL.symm.trans (symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn)⟩⟩

/-- At every `w_vec ∈ intrinsicInterior ℝ F` of a face `F` of `qkWeightPolyhedron`,
`graphOfEdgeVec G w_vec` equals `faceSparsityGraph G F`. -/
theorem graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior
    {F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)}
    (hF : Optimization.IsFace (qkWeightPolyhedron G lam phi k) F)
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical} (hw : w_vec ∈ intrinsicInterior ℝ F) :
    graphOfEdgeVec G w_vec = faceSparsityGraph G F := by
  let R := qkWeightPolyhedralRep G lam phi k
  have hF_eq : F = R.activeFace w_vec := R.eq_activeFace_of_isFace_of_mem_intrinsicInterior
    ((carrier_qkWeightPolyhedralRep G lam phi k).symm ▸ hF) hw
  have hw_mem := hF.subset (intrinsicInterior_subset hw)
  refine le_antisymm (graphOfEdgeVec_le_faceSparsityGraph (intrinsicInterior_subset hw))
    fun u v ⟨hadj, w₁, hw₁F, hpos₁⟩ ↦ ⟨hadj, ?_⟩
  rw [hF_eq, mem_activeFace_qkWeightPolyhedralRep_iff] at hw₁F
  by_contra hnp
  exact hpos₁.ne' (hw₁F.2 _ (le_antisymm (not_lt.mp hnp) (hw_mem.1 _)))

/-- **Bijection between faces of $P_G^{Q(x)}(k)$ and sparsity patterns of $Q_k(x)$-sparsifiers**. -/
theorem bijOn_faceSparsityGraph_isQkSparsifier (hBasis : IsLaplacianEigenbasis G w lam phi) :
    Set.BijOn (faceSparsityGraph G)
      {F | Optimization.IsFace (qkWeightPolyhedron G lam phi k) F}
      {H | ∃ w', IsQkSparsifier G w phi k H w'} := by
  let R := qkWeightPolyhedralRep G lam phi k
  refine ⟨fun F hF ↦ ?_, fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_, fun H ⟨w', hQk⟩ ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hF.nonempty.intrinsicInterior hF.convex
    obtain ⟨_, hQk⟩ := (mem_qkWeightPolyhedron_iff_isQkSparsifier hBasis).mp
      (hF.subset (intrinsicInterior_subset hw₀))
    rw [← graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF hw₀]
    exact ⟨weightFnOfEdgeVec G w₀, hQk⟩
  · obtain ⟨w₁, hw₁⟩ := hF₁.nonempty.intrinsicInterior hF₁.convex
    obtain ⟨w₂, hw₂⟩ := hF₂.nonempty.intrinsicInterior hF₂.convex
    have hF₁_eq : F₁ = R.activeFace w₁ := R.eq_activeFace_of_isFace_of_mem_intrinsicInterior
      ((carrier_qkWeightPolyhedralRep G lam phi k).symm ▸ hF₁) hw₁
    have hF₂_eq : F₂ = R.activeFace w₂ := R.eq_activeFace_of_isFace_of_mem_intrinsicInterior
      ((carrier_qkWeightPolyhedralRep G lam phi k).symm ▸ hF₂) hw₂
    have hG12 : graphOfEdgeVec G w₁ = graphOfEdgeVec G w₂ := by
      rw [graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF₁ hw₁,
        graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF₂ hw₂, hEq]
    have hw₁P := hF₁.subset (intrinsicInterior_subset hw₁)
    have hw₂P := hF₂.subset (intrinsicInterior_subset hw₂)
    have hzero_iff : ∀ e : G.edgeFinsetClassical, w₁.ofLp e = 0 ↔ w₂.ofLp e = 0 := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp ((G.mem_edgeFinsetClassical _).mp he)
        have hadj_iff : (graphOfEdgeVec G w₁).Adj u v ↔ (graphOfEdgeVec G w₂).Adj u v := by
          rw [hG12]
        rw [graphOfEdgeVec_adj_iff, graphOfEdgeVec_adj_iff] at hadj_iff
        have hpos_iff : 0 < w₁.ofLp ⟨s(u, v), he⟩ ↔ 0 < w₂.ofLp ⟨s(u, v), he⟩ :=
          ⟨fun hp ↦ (hadj_iff.mp ⟨hadj, hp⟩).2, fun hp ↦ (hadj_iff.mpr ⟨hadj, hp⟩).2⟩
        exact ⟨fun h0 ↦ le_antisymm (not_lt.mp (mt hpos_iff.mpr (by simp [h0]))) (hw₂P.1 _),
          fun h0 ↦ le_antisymm (not_lt.mp (mt hpos_iff.mp (by simp [h0]))) (hw₁P.1 _)⟩
    rw [hF₁_eq, hF₂_eq]; ext x; dsimp only [R]
    simp only [mem_activeFace_qkWeightPolyhedralRep_iff, hzero_iff]
  · let w₀ := edgeVecOfWeightFn G w'
    have hw₀R : w₀ ∈ R.carrier := (carrier_qkWeightPolyhedralRep G lam phi k).symm ▸
      ((isQkSparsifier_iff_edgeVecOfWeightFn_mem hBasis).mp hQk).2.2
    have hF : Optimization.IsFace (qkWeightPolyhedron G lam phi k) (R.activeFace w₀) := by
      rw [← carrier_qkWeightPolyhedralRep]; exact R.isFace_activeFace hw₀R
    refine ⟨R.activeFace w₀, hF, ?_⟩
    rw [← graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF
      (R.mem_intrinsicInterior_activeFace hw₀R)]
    exact graphOfEdgeVec_edgeVecOfWeightFn hQk.le hQk.isPosEdgeWeight

/-- **Containment of $k$-isospectral subgraphs in $P_G^{Q(x)}(k)$**. -/
theorem IsKIsospectralSubgraph.edgeVecOfWeightFn_mem_qkWeightPolyhedron
    (hBasis : IsLaplacianEigenbasis G w lam phi) {H : SimpleGraph V} {w' : V → V → ℝ}
    (hIso : IsKIsospectralSubgraph G w lam phi k H w') :
    edgeVecOfWeightFn G w' ∈ qkWeightPolyhedron G lam phi k :=
  ((isQkSparsifier_iff_edgeVecOfWeightFn_mem hBasis).mp
    (hIso.isQkSparsifier hBasis.isOrderedEigenbasis)).2.2

/-- **Laplacian containment $\mathrm{Sp}_G(k) \subseteq L(P_G^{Q(x)}(k))$**. -/
theorem isospectralLaplacianSet_subset_image_qkWeightPolyhedron
    (hBasis : IsLaplacianEigenbasis G w lam phi) :
    isospectralLaplacianSet G w lam phi k ⊆
      symbolicLaplacian G '' qkWeightPolyhedron G lam phi k := by
  rw [← qkSparsifierLaplacianSet_eq_image_qkWeightPolyhedron hBasis]
  exact isospectralLaplacianSet_subset_qkSparsifierLaplacianSet hBasis.isOrderedEigenbasis
end TheoremLast
end QkWeightPolyhedronGeometry

/-! ### Reduced Symbolic Laplacian $L'(\mathtt{w})$ and Connected Sparsifier Characterization -/

section ReducedSymbolicLaplacian

section GeneralLinearOrder
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Principal `(n - 1) × (n - 1)` submatrix $L'(\mathtt{w})$ of `symbolicLaplacian G w_vec`
deleting row and column `v₀` via `SimpleGraph.eraseOrderEmb v₀`. -/
noncomputable def reducedSymbolicLaplacian (G : SimpleGraph V) (v₀ : V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    Matrix (Fin (Fintype.card V - 1)) (Fin (Fintype.card V - 1)) ℝ :=
  (symbolicLaplacian G w_vec).submatrix (SimpleGraph.eraseOrderEmb v₀)
    (SimpleGraph.eraseOrderEmb v₀)
/-- Definitional expansion of `reducedSymbolicLaplacian`. -/
theorem reducedSymbolicLaplacian_def (G : SimpleGraph V) (v₀ : V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) : reducedSymbolicLaplacian G v₀ w_vec =
      (symbolicLaplacian G w_vec).submatrix (SimpleGraph.eraseOrderEmb v₀)
        (SimpleGraph.eraseOrderEmb v₀) := rfl
@[simp, grind =] theorem reducedSymbolicLaplacian_apply (G : SimpleGraph V) (v₀ : V)
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) (i j : Fin (Fintype.card V - 1)) :
    reducedSymbolicLaplacian G v₀ w_vec i j =
      symbolicLaplacian G w_vec (SimpleGraph.eraseOrderEmb v₀ i)
        (SimpleGraph.eraseOrderEmb v₀ j) := rfl

/-- **Kirchhoff Matrix-Tree expansion of $\det(L'(\mathtt{w}))$** over spanning trees of
`graphOfEdgeVec G w_vec`. -/
theorem det_reducedSymbolicLaplacian_eq_sum_spanningTree {G : SimpleGraph V} (v₀ : V)
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    (reducedSymbolicLaplacian G v₀ w_vec).det =
      ∑ T : (graphOfEdgeVec G w_vec).SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
          sym2Weight (weightFnOfEdgeVec G w_vec) e := by
  rw [reducedSymbolicLaplacian_def, symbolicLaplacian_eq_weightedLapMatrix_graphOfEdgeVec hnn,
    SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree _ (weightFnOfEdgeVec_symm G w_vec),
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **Semialgebraic PSD determinant bound**: `0 ≤ det(L'(w_vec))` for nonnegative `w_vec`. -/
theorem det_reducedSymbolicLaplacian_nonneg_of_nonneg {G : SimpleGraph V} (v₀ : V)
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    0 ≤ (reducedSymbolicLaplacian G v₀ w_vec).det := by
  rw [det_reducedSymbolicLaplacian_eq_sum_spanningTree v₀ hnn]
  have hw := isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun e _ ↦ sym2Weight_nonneg hw.nonneg e

/-- Every `w_vec ∈ qkWeightPolyhedron G lam phi k` satisfies `0 ≤ det(L'(w_vec))`. -/
theorem det_reducedSymbolicLaplacian_nonneg {G : SimpleGraph V} {n : ℕ}
    {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ} (v₀ : V)
    {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hw : w_vec ∈ qkWeightPolyhedron G lam phi k) :
    0 ≤ (reducedSymbolicLaplacian G v₀ w_vec).det :=
  det_reducedSymbolicLaplacian_nonneg_of_nonneg v₀ hw.1

/-- For nonnegative `w_vec`, `(graphOfEdgeVec G w_vec).Connected ↔ 0 < det(L'(w_vec))`. -/
theorem connected_graphOfEdgeVec_iff_det_reducedSymbolicLaplacian_pos {G : SimpleGraph V}
    (v₀ : V) {w_vec : EuclideanSpace ℝ G.edgeFinsetClassical}
    (hnn : ∀ e : G.edgeFinsetClassical, 0 ≤ w_vec.ofLp e) :
    (graphOfEdgeVec G w_vec).Connected ↔ 0 < (reducedSymbolicLaplacian G v₀ w_vec).det := by
  rw [det_reducedSymbolicLaplacian_eq_sum_spanningTree v₀ hnn]
  have hw := isPosEdgeWeight_weightFnOfEdgeVec_of_nonneg hnn
  have hprod_pos : ∀ T : (graphOfEdgeVec G w_vec).SpanningTree,
      0 < ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, sym2Weight (weightFnOfEdgeVec G w_vec) e := by
    intro T; refine Finset.prod_pos fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
      have hadjT : T.toSimpleGraph.Adj a b :=
        T.toSimpleGraph.mem_edgeSet.mp ((T.toSimpleGraph.mem_edgeFinsetClassical _).mp he)
      rw [sym2Weight_mk_of_symm hw.symm]; exact hw.pos (T.le hadjT)
  refine ⟨fun hconn ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨T₀⟩ := hconn.nonempty_spanningTree
    exact Finset.sum_pos' (fun T _ ↦ (hprod_pos T).le) ⟨T₀, Finset.mem_univ T₀, hprod_pos T₀⟩
  · obtain ⟨T₀, _, _⟩ := Finset.sum_pos_iff_of_nonneg (fun T _ ↦ (hprod_pos T).le) |>.mp hpos
    exact T₀.isTree.connected.mono T₀.le

/-- **Connected face characterization (intrinsic interior)**: `(faceSparsityGraph G F).Connected`
iff `0 < (reducedSymbolicLaplacian G v₀ w_vec).det` across `intrinsicInterior ℝ F`. -/
theorem connected_faceSparsityGraph_iff_forall_intrinsicInterior_det_pos
    {G : SimpleGraph V} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ} (v₀ : V)
    {F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)}
    (hF : Optimization.IsFace (qkWeightPolyhedron G lam phi k) F) :
    (faceSparsityGraph G F).Connected ↔
      ∀ w_vec ∈ intrinsicInterior ℝ F, 0 < (reducedSymbolicLaplacian G v₀ w_vec).det := by
  refine ⟨fun hconn w_vec hw ↦ ?_, fun hall ↦ ?_⟩
  · rw [← connected_graphOfEdgeVec_iff_det_reducedSymbolicLaplacian_pos v₀
      (hF.subset (intrinsicInterior_subset hw)).1,
      graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF hw]
    exact hconn
  · obtain ⟨w₀, hw₀⟩ := hF.nonempty.intrinsicInterior hF.convex
    rw [← graphOfEdgeVec_eq_faceSparsityGraph_of_mem_intrinsicInterior hF hw₀,
      connected_graphOfEdgeVec_iff_det_reducedSymbolicLaplacian_pos v₀
        (hF.subset (intrinsicInterior_subset hw₀)).1]
    exact hall w₀ hw₀

/-- **Connected face characterization (existential form)**: `(faceSparsityGraph G F).Connected` iff
`0 < (reducedSymbolicLaplacian G v₀ w_vec).det` at some `w_vec ∈ F`. -/
theorem connected_faceSparsityGraph_iff_exists_det_pos
    {G : SimpleGraph V} {n : ℕ} {lam : Fin n → ℝ} {phi : Fin n → V → ℝ} {k : ℕ} (v₀ : V)
    {F : Set (EuclideanSpace ℝ G.edgeFinsetClassical)}
    (hF : Optimization.IsFace (qkWeightPolyhedron G lam phi k) F) :
    (faceSparsityGraph G F).Connected ↔
      ∃ w_vec ∈ F, 0 < (reducedSymbolicLaplacian G v₀ w_vec).det := by
  refine ⟨fun hconn ↦ ?_, fun ⟨w_vec, hwF, hpos⟩ ↦ ?_⟩
  · obtain ⟨w₀, hw₀⟩ := hF.nonempty.intrinsicInterior hF.convex
    exact ⟨w₀, intrinsicInterior_subset hw₀,
      (connected_faceSparsityGraph_iff_forall_intrinsicInterior_det_pos v₀ hF).mp hconn w₀ hw₀⟩
  · exact ((connected_graphOfEdgeVec_iff_det_reducedSymbolicLaplacian_pos v₀
      (hF.subset hwF).1).mpr hpos).mono (graphOfEdgeVec_le_faceSparsityGraph hwF)
end GeneralLinearOrder

/-- On `V = Fin (m + 1)` at `v₀ = Fin.last m`, `(reducedSymbolicLaplacian G (Fin.last m) w_vec).det`
coincides with `((symbolicLaplacian G w_vec).submatrix Fin.castSucc Fin.castSucc).det`. -/
theorem det_reducedSymbolicLaplacian_fin_last {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (w_vec : EuclideanSpace ℝ G.edgeFinsetClassical) :
    (reducedSymbolicLaplacian G (Fin.last m) w_vec).det =
      ((symbolicLaplacian G w_vec).submatrix Fin.castSucc Fin.castSucc).det := by
  let eqv : Fin (Fintype.card (Fin (m + 1)) - 1) ≃ Fin m := finCongr (by simp)
  let emb : Fin (Fintype.card (Fin (m + 1)) - 1) ↪o Fin (m + 1) :=
    ⟨⟨fun i ↦ Fin.castSucc (eqv i), fun _ _ h ↦ eqv.injective (Fin.castSucc_inj.mp h)⟩,
      by intro i j; simp [eqv]⟩
  have heq : SimpleGraph.eraseOrderEmb (Fin.last m) = emb := by
    rw [SimpleGraph.eraseOrderEmb_def]
    exact (Finset.orderEmbOfFin_unique' _ fun i ↦
      Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last (eqv i), Finset.mem_univ _⟩).symm
  rw [reducedSymbolicLaplacian_def, heq]
  exact Matrix.det_submatrix_equiv_self eqv ((symbolicLaplacian G w_vec).submatrix
    Fin.castSucc Fin.castSucc)
end ReducedSymbolicLaplacian

end Papers.arxiv_2306_06204
