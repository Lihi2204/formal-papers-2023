module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Cesa, Arash Behboodi, "Algebraic
   Topological Networks via the Persistent Local Homology Sheaf", arXiv:2311.10156 (v1),
   https://arxiv.org/abs/2311.10156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10156.LocalHomologySheaf

/-!
# Cellular Presheaf Coboundary and Sheaf Laplacian

This module formalizes Appendix A (`sec:sheaves`) and Appendix C.2 (`apx:sheaf_laplacian`) of
Gabriele Cesa and Arash Behboodi, *Algebraic Topological Networks via the Persistent Local Homology
Sheaf* (`arXiv:2311.10156v1`).

We formalize:
* `CellularPresheaf`, encoding stalks `ℱ(U_i)`, overlap spaces `ℱ(U_i ∩ U_j)`, and restriction
  maps `ℱ(U_i ∩ U_j ⊆ U_i)` and `ℱ(U_i ∩ U_j ⊆ U_j)` over an open cover `{U_i}_{i ∈ I}`, together
  with the canonical instantiation `localHomologyCellularPresheaf` on local homology stalks
  `H_k(S, S \ U_i; 𝔽)`;
* the cellular coboundary operator `(δ x)(i, j) = resLeft i j (x i) - resRight i j (x j)`
  (Appendix A, line 21) and the characterization of global sections as `ker δ`;
* the coordinate sheaf Laplacian `L_ℱ = δᵀ δ` (Appendix A, line 23), its kernel characterization
  over `ℝ` (`ker L_ℱ = ker δ`), and the exact off-diagonal block identity
  `[Δ_ℱ]_{ij} = -(resLeft i j)ᵀ * (resRight i j)` for `i ≠ j` (Appendix A, line 24, and
  Appendix C.2, line 31).
-/

public section

namespace Papers.arxiv_2311_10156

universe u v w

section CellularPresheafCoboundary

/-- A cellular presheaf `ℱ` over an open cover `{U_i}_{i ∈ I}` (Appendix A, lines 17–25),
assigning a vector space `stalk i` to each cover element `i`, an overlap space `overlap i j`
to each pair `(i, j)`, and linear restriction maps `resLeft i j : stalk i →ₗ[𝔽] overlap i j` and
`resRight i j : stalk j →ₗ[𝔽] overlap i j`. -/
structure CellularPresheaf (I : Type w) (𝔽 : Type v) [Field 𝔽] where
  /-- Stalk vector space `ℱ(U_i)` assigned to cover element `i`. -/
  stalk : I → Type*
  /-- Additive commutative group structure on each stalk `ℱ(U_i)`. -/
  [addCommGroupStalk : ∀ i, AddCommGroup (stalk i)]
  /-- `𝔽`-vector space structure on each stalk `ℱ(U_i)`. -/
  [moduleStalk : ∀ i, Module 𝔽 (stalk i)]
  /-- Overlap vector space `ℱ(U_i ∩ U_j)` assigned to pair `(i, j)`. -/
  overlap : I → I → Type*
  /-- Additive commutative group structure on each overlap space `ℱ(U_i ∩ U_j)`. -/
  [addCommGroupOverlap : ∀ i j, AddCommGroup (overlap i j)]
  /-- `𝔽`-vector space structure on each overlap space `ℱ(U_i ∩ U_j)`. -/
  [moduleOverlap : ∀ i j, Module 𝔽 (overlap i j)]
  /-- Left restriction map `ℱ(U_i ∩ U_j ⊆ U_i) : stalk i →ₗ[𝔽] overlap i j`. -/
  resLeft : ∀ i j, stalk i →ₗ[𝔽] overlap i j
  /-- Right restriction map `ℱ(U_i ∩ U_j ⊆ U_j) : stalk j →ₗ[𝔽] overlap i j`. -/
  resRight : ∀ i j, stalk j →ₗ[𝔽] overlap i j

attribute [local instance] CellularPresheaf.addCommGroupStalk CellularPresheaf.moduleStalk
  CellularPresheaf.addCommGroupOverlap CellularPresheaf.moduleOverlap

/-- Canonical instantiation of `CellularPresheaf` by the `k`-th local homology presheaf
`U_i ↦ H_k(S, S \ U_i; 𝔽)` over an Alexandrov-open cover `{U_i}_{i ∈ I}` of `S`
(Section 2 and Appendix A). -/
@[expose]
noncomputable def localHomologyCellularPresheaf {V : Type u} [LinearOrder V]
    (S : AbstractSimplicialComplex V) {I : Type w} {U : I → Set (Finset V)}
    (hU : ∀ i, IsAlexandrovOpen S (U i)) (𝔽 : Type v) [Field 𝔽] (k : ℕ) :
    CellularPresheaf I 𝔽 where
  stalk i := LocalHomologySpace S (hU i) 𝔽 k
  overlap i j := LocalHomologySpace S ((hU i).inter (hU j)) 𝔽 k
  resLeft i j :=
    (localHomologyRestriction S ((hU i).inter (hU j)) (hU i) Set.inter_subset_left 𝔽 k).hom
  resRight i j :=
    (localHomologyRestriction S ((hU i).inter (hU j)) (hU j) Set.inter_subset_right 𝔽 k).hom

/-- The sheaf coboundary operator `δ : (∀ i, stalk i) →ₗ[𝔽] (∀ p : I × I, overlap p.1 p.2)`,
defined by `(δ x) (i, j) = resLeft i j (x i) - resRight i j (x j)` (Appendix A, line 21). -/
@[expose]
def CellularPresheaf.coboundary {I : Type w} {𝔽 : Type v} [Field 𝔽]
    (ℱ : CellularPresheaf I 𝔽) :
    (∀ i, ℱ.stalk i) →ₗ[𝔽] (∀ p : I × I, ℱ.overlap p.1 p.2) where
  toFun x p := ℱ.resLeft p.1 p.2 (x p.1) - ℱ.resRight p.1 p.2 (x p.2)
  map_add' x y := by
    ext p
    simp [sub_add_sub_comm]
  map_smul' r x := by
    ext p
    simp [smul_sub]

@[simp]
lemma CellularPresheaf.coboundary_apply {I : Type w} {𝔽 : Type v} [Field 𝔽]
    (ℱ : CellularPresheaf I 𝔽) (x : ∀ i, ℱ.stalk i) (p : I × I) :
    ℱ.coboundary x p = ℱ.resLeft p.1 p.2 (x p.1) - ℱ.resRight p.1 p.2 (x p.2) :=
  rfl

/-- A cellular `0`-cochain `x : ∀ i, ℱ.stalk i` is a global section if its local values agree on
all pairwise overlaps: `resLeft i j (x i) = resRight i j (x j)` for all `i, j` (Appendix A). -/
@[expose]
def CellularPresheaf.IsGlobalSection {I : Type w} {𝔽 : Type v} [Field 𝔽]
    (ℱ : CellularPresheaf I 𝔽) (x : ∀ i, ℱ.stalk i) : Prop :=
  ∀ i j : I, ℱ.resLeft i j (x i) = ℱ.resRight i j (x j)

theorem CellularPresheaf.mem_ker_coboundary_iff {I : Type w} {𝔽 : Type v} [Field 𝔽]
    (ℱ : CellularPresheaf I 𝔽) (x : ∀ i, ℱ.stalk i) :
    x ∈ LinearMap.ker ℱ.coboundary ↔ ℱ.IsGlobalSection x := by
  simp only [LinearMap.mem_ker, funext_iff, Prod.forall, CellularPresheaf.coboundary_apply,
    Pi.zero_apply, sub_eq_zero, CellularPresheaf.IsGlobalSection]

/-- On a two-set open cover `{U, W}`, a family `(y₁, y₂)` is a global section of
`localHomologyCellularPresheaf` if and only if `y₁` and `y₂` agree on `U ∩ W`, i.e., glue to a
local homology class on `U ∪ W` by `localHomologySheaf_exact`. -/
theorem localHomologyCellularPresheaf_pair_isGlobalSection_iff_glues
    {V : Type u} [LinearOrder V] (S : AbstractSimplicialComplex V)
    {U W : Set (Finset V)} (hU : IsAlexandrovOpen S U) (hW : IsAlexandrovOpen S W)
    (𝔽 : Type v) [Field 𝔽] (k : ℕ)
    (y₁ : LocalHomologySpace S hU 𝔽 k) (y₂ : LocalHomologySpace S hW 𝔽 k) :
    (localHomologyCellularPresheaf S (U := fun b : Bool => match b with | true => U | false => W)
        (fun b : Bool => match b with | true => hU | false => hW) 𝔽 k).IsGlobalSection
        (fun b : Bool => match b with | true => y₁ | false => y₂) ↔
      ∃ x : LocalHomologySpace S (hU.union hW) 𝔽 k,
        (localHomologyRestriction S hU (hU.union hW) Set.subset_union_left 𝔽 k).hom x = y₁ ∧
        (localHomologyRestriction S hW (hU.union hW) Set.subset_union_right 𝔽 k).hom x = y₂ := by
  constructor
  · intro hglob
    have htf := hglob true false
    dsimp [localHomologyCellularPresheaf] at htf
    rcases (localHomologySheaf_exact S hU hW 𝔽 k (y₁, y₂)).mp (sub_eq_zero.mpr htf) with ⟨x, hx⟩
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · rintro ⟨x, hx₁, hx₂⟩
    have hag := (localHomologySheaf_exact S hU hW 𝔽 k (y₁, y₂)).mpr ⟨x, Prod.ext hx₁ hx₂⟩
    intro b₁ b₂
    cases b₁ with
    | false =>
      cases b₂ with
      | false => simp [localHomologyCellularPresheaf]
      | true =>
        have hcomp1 := congrArg (fun f => f.hom y₁)
          (localHomologyRestriction_comp S (hW.inter hU) (hU.inter hW) hU
            (by rw [Set.inter_comm]) Set.inter_subset_left 𝔽 k)
        have hcomp2 := congrArg (fun f => f.hom y₂)
          (localHomologyRestriction_comp S (hW.inter hU) (hU.inter hW) hW
            (by rw [Set.inter_comm]) Set.inter_subset_right 𝔽 k)
        simp only [CategoryTheory.ConcreteCategory.comp_apply] at hcomp1 hcomp2
        change (localHomologyRestriction S (hW.inter hU) hW Set.inter_subset_left 𝔽 k).hom y₂ =
          (localHomologyRestriction S (hW.inter hU) hU Set.inter_subset_right 𝔽 k).hom y₁
        rw [← hcomp1, ← hcomp2, sub_eq_zero.mp hag]
    | true =>
      cases b₂ with
      | false => exact sub_eq_zero.mp hag
      | true => simp [localHomologyCellularPresheaf]

end CellularPresheafCoboundary

section CoordinateSheafLaplacian

/-- Coordinate-basis `CellularPresheaf` with finite-dimensional stalks `Fin (d i) → 𝔽`,
overlap spaces `Fin (e i j) → 𝔽`, and restriction matrices `RLeft i j` and `RRight i j`
(Appendix A, lines 17–25). -/
@[expose]
def coordCellularPresheaf {I : Type w} {𝔽 : Type v} [Field 𝔽]
    {d : I → ℕ} {e : I → I → ℕ}
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽) :
    CellularPresheaf I 𝔽 where
  stalk i := Fin (d i) → 𝔽
  overlap i j := Fin (e i j) → 𝔽
  resLeft i j := Matrix.mulVecLin (RLeft i j)
  resRight i j := Matrix.mulVecLin (RRight i j)

/-- Global matrix of the coboundary operator `δ` on flattened `0`-cochains
`(i : I) × Fin (d i) → 𝔽` into flattened edge cochains `(p : I × I) × Fin (e p.1 p.2) → 𝔽`
(Appendix A, line 21). -/
@[expose]
def coordCoboundaryMatrix {I : Type w} [DecidableEq I] {𝔽 : Type v} [Field 𝔽]
    {d : I → ℕ} {e : I → I → ℕ}
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽) :
    Matrix ((p : I × I) × Fin (e p.1 p.2)) ((i : I) × Fin (d i)) 𝔽 :=
  Matrix.of fun ⟨⟨i', j'⟩, c⟩ ⟨i, a⟩ =>
    (if h : i = i' then RLeft i' j' c (h ▸ a) else 0) -
      (if h : i = j' then RRight i' j' c (h ▸ a) else 0)

theorem coordCoboundaryMatrix_mulVec {I : Type w} [Fintype I] [DecidableEq I]
    {𝔽 : Type v} [Field 𝔽] {d : I → ℕ} {e : I → I → ℕ}
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽)
    (x : ∀ i : I, Fin (d i) → 𝔽) (i' j' : I) (c : Fin (e i' j')) :
    (coordCoboundaryMatrix RLeft RRight).mulVec (fun ⟨i, a⟩ => x i a) ⟨(i', j'), c⟩ =
      (coordCellularPresheaf RLeft RRight).coboundary x (i', j') c := by
  simp only [Matrix.mulVec, dotProduct, coordCoboundaryMatrix, Matrix.of_apply,
    Fintype.sum_sigma, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ i : I, ∑ a : Fin (d i),
      (if h : i = i' then RLeft i' j' c (h ▸ a) else 0) * x i a) =
      ∑ a : Fin (d i'), RLeft i' j' c a * x i' a := by
    rw [Finset.sum_eq_single i']
    · simp
    · intro i _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i') hmem
  have h2 : (∑ i : I, ∑ a : Fin (d i),
      (if h : i = j' then RRight i' j' c (h ▸ a) else 0) * x i a) =
      ∑ a : Fin (d j'), RRight i' j' c a * x j' a := by
    rw [Finset.sum_eq_single j']
    · simp
    · intro i _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j') hmem
  rw [h1, h2]
  rfl

/-- The coordinate cellular sheaf Laplacian `L_ℱ = δᵀ δ` (Appendix A, line 23). -/
@[expose]
def coordSheafLaplacian {I : Type w} [Fintype I] [DecidableEq I]
    {𝔽 : Type v} [Field 𝔽] {d : I → ℕ} {e : I → I → ℕ}
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽) :
    Matrix ((i : I) × Fin (d i)) ((i : I) × Fin (d i)) 𝔽 :=
  (coordCoboundaryMatrix RLeft RRight).transpose * (coordCoboundaryMatrix RLeft RRight)

/-- Over `ℝ`, the kernel of the sheaf Laplacian `L_ℱ = δᵀ δ` coincides with `ker δ`, i.e., the
space of global sections of `ℱ` (Appendix A, line 23). -/
theorem mem_ker_coordSheafLaplacian_iff_isGlobalSection {I : Type w} [Fintype I] [DecidableEq I]
    {d : I → ℕ} {e : I → I → ℕ}
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) ℝ)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) ℝ)
    (x : ∀ i : I, Fin (d i) → ℝ) :
    (coordSheafLaplacian RLeft RRight).mulVec (fun ⟨i, a⟩ => x i a) = 0 ↔
      (coordCellularPresheaf RLeft RRight).IsGlobalSection x := by
  dsimp only [CellularPresheaf.IsGlobalSection, coordCellularPresheaf]
  constructor
  · intro hzero
    let δ := coordCoboundaryMatrix RLeft RRight
    let v : (i : I) × Fin (d i) → ℝ := fun ⟨i, a⟩ => x i a
    have hquad : dotProduct v ((δ.transpose * δ).mulVec v) = 0 := by
      change dotProduct v ((coordSheafLaplacian RLeft RRight).mulVec v) = 0
      rw [hzero, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hquad
    simp only [dotProduct] at hquad
    have hsq : ∀ q : (p : I × I) × Fin (e p.1 p.2), δ.mulVec v q = 0 := by
      intro q
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp
        hquad q (Finset.mem_univ q)
      exact mul_self_eq_zero.mp h0
    intro i' j'
    ext c
    have hc := hsq ⟨(i', j'), c⟩
    rw [coordCoboundaryMatrix_mulVec] at hc
    exact sub_eq_zero.mp hc
  · intro hδ
    have hv : (coordCoboundaryMatrix RLeft RRight).mulVec (fun ⟨i, a⟩ => x i a) = 0 := by
      ext ⟨⟨i', j'⟩, c⟩
      rw [coordCoboundaryMatrix_mulVec]
      exact sub_eq_zero.mpr (congrFun (hδ i' j') c)
    simp only [coordSheafLaplacian, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- For finite-dimensional stalks and overlaps with coordinate bases `Fin (d i)` and
`Fin (e i j)`, the `(i, j)`-th off-diagonal block of the sheaf Laplacian `L_ℱ = δᵀ δ` for
`i ≠ j` is `[Δ_ℱ]_{ij} = -(resLeft i j)ᵀ * (resRight i j)` (Appendix A, line 24, and
Appendix C.2, line 31). -/
@[expose]
def sheafLaplacianOffDiagBlock {m_i m_j m_ij : ℕ} {𝔽 : Type v} [Field 𝔽]
    (R_i : Matrix (Fin m_ij) (Fin m_i) 𝔽) (R_j : Matrix (Fin m_ij) (Fin m_j) 𝔽) :
    Matrix (Fin m_i) (Fin m_j) 𝔽 :=
  -R_i.transpose * R_j

theorem sheafLaplacianOffDiagBlock_apply {m_i m_j m_ij : ℕ} {𝔽 : Type v} [Field 𝔽]
    (R_i : Matrix (Fin m_ij) (Fin m_i) 𝔽) (R_j : Matrix (Fin m_ij) (Fin m_j) 𝔽)
    (a : Fin m_i) (b : Fin m_j) :
    sheafLaplacianOffDiagBlock R_i R_j a b = -∑ c : Fin m_ij, R_i c a * R_j c b := by
  simp [sheafLaplacianOffDiagBlock, Matrix.mul_apply]

/-- Incidence coboundary matrix over an oriented set of undirected overlap edges `E ⊆ I × I`
(containing at most one orientation for each unordered pair `{i, j}` with `i ≠ j`). -/
@[expose]
def orientedEdgeCoboundaryMatrix {I : Type w} [DecidableEq I] {𝔽 : Type v} [Field 𝔽]
    {d : I → ℕ} {e : I → I → ℕ} (E : Finset (I × I))
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽) :
    Matrix ((p : E) × Fin (e p.1.1 p.1.2)) ((i : I) × Fin (d i)) 𝔽 :=
  Matrix.of fun ⟨⟨⟨i', j'⟩, _⟩, c⟩ ⟨i, a⟩ =>
    (if h : i = i' then RLeft i' j' c (h ▸ a) else 0) -
      (if h : i = j' then RRight i' j' c (h ▸ a) else 0)

/-- Exact off-diagonal block identity (Appendix A, line 24): for an oriented overlap edge
`(i, j) ∈ E` where `i ≠ j` and `(j, i) ∉ E`, the `(i, j)`-th block of `δ_Eᵀ δ_E` equals
`sheafLaplacianOffDiagBlock (RLeft i j) (RRight i j) = -(RLeft i j)ᵀ * (RRight i j)`. -/
theorem orientedEdgeCoboundary_transpose_mul_offDiag {I : Type w} [DecidableEq I]
    {𝔽 : Type v} [Field 𝔽] {d : I → ℕ} {e : I → I → ℕ} (E : Finset (I × I))
    (RLeft : ∀ i j, Matrix (Fin (e i j)) (Fin (d i)) 𝔽)
    (RRight : ∀ i j, Matrix (Fin (e i j)) (Fin (d j)) 𝔽)
    {i j : I} (hij : i ≠ j) (hmem : (i, j) ∈ E) (hrev : (j, i) ∉ E)
    (a : Fin (d i)) (b : Fin (d j)) :
    ((orientedEdgeCoboundaryMatrix E RLeft RRight).transpose *
      orientedEdgeCoboundaryMatrix E RLeft RRight) ⟨i, a⟩ ⟨j, b⟩ =
    sheafLaplacianOffDiagBlock (RLeft i j) (RRight i j) a b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orientedEdgeCoboundaryMatrix,
    Matrix.of_apply, Fintype.sum_sigma, sheafLaplacianOffDiagBlock_apply]
  rw [Finset.sum_eq_single (⟨(i, j), hmem⟩ : E)]
  · simp [hij, hij.symm, Finset.sum_neg_distrib]
  · intro ⟨⟨i', j'⟩, hp⟩ _ hne
    have hpair : (i', j') ≠ (i, j) := fun h => hne (Subtype.ext h)
    by_cases hi1 : i = i'
    · subst hi1
      have hj1 : j ≠ j' := fun h => hpair (by simp [h])
      have hj2 : j ≠ i := hij.symm
      simp [hj1, hj2]
    · by_cases hi2 : i = j'
      · subst hi2
        have hi' : j ≠ i' := fun h => hrev (h.symm ▸ hp)
        have hj' : j ≠ i := hij.symm
        simp [hi', hj']
      · simp [hi1, hi2]
  · intro hnot
    exact absurd (Finset.mem_univ (⟨(i, j), hmem⟩ : E)) hnot

end CoordinateSheafLaplacian

end Papers.arxiv_2311_10156
