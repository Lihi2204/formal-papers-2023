module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.WellPosedness

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Comparison with Conforming FEM and Unstabilized Standard VEM Projection (Sections 1 & 4)

Formalizes the comparison between the stabilizer-free Hsieh–Clough–Tocher (HCT) VEM, standard
$P_1$ conforming FEM, and the standard VEM $H^1$ projection $\Pi_h^1$ (`arXiv:2309.09660`,
Sections 1 and 4):
1. **$k = 1$ coincidence & dimension gaps (`\label{t-V-h}`, `\label{V-h}`)**: `localVemSpace K 1`
   equals $P_1(K)$, `vemInterpSpace hmesh 1` equals $S_h^1(\mathcal{T}_h) \cap H^1_0(\Omega)$,
   while for $k \ge 2$, $\dim \tilde{V}_k(K) = \dim P_k(K) + (k - 1)$ and `lagrangeZeroSpace` is a
   proper subspace of `globalVemSpace`.
2. **Standard VEM $H^1$ projection $\Pi_h^1$ (`\label{s-i}`)**: existence, uniqueness, Green's
   identity, $P_k(K)$-reproduction, $k = 1$ isomorphism, and $(k - 1)$-dimensional local kernel.

## Main declarations

* **Section 1**: `polyToLocalVem`, `edgeNode`, `boundaryPolyToNodes`, `boundaryPolyEquivNodes`,
  `finrank_boundaryPolySpace`, `surjective_boundaryPolyOfPolyFun`, `finrank_laplacianPolySubmodule`,
  `finrank_localVemSpace`, `localVemSpace_one_eq_poly`, `localVemSpaceOneEquiv`,
  `surjective_lagrangeZeroToVem_one`, `lagrangeZeroToVemOneEquiv`,
  `vemInterpSpace_one_eq_lagrangeZero`, `not_surjective_lagrangeZeroToVem_of_two_le`,
  `finrank_lagrangeZeroSpace_lt_globalVemSpace_of_two_le`.
* **Section 2**: `localVemGrad`, `vemFrontierInt`, `stdH1Proj`, `stdH1Proj_grad_eq`,
  `stdH1Proj_boundary_integral_eq`, `stdH1Proj_green_identity`, `existsUnique_stdH1Proj`,
  `stdH1Proj_polyToHctLocal`, `stdH1ProjOneEquiv`, `not_injective_stdH1Proj_of_two_le`,
  `finrank_ker_stdH1Proj`, `exists_nonconst_localVemSpace_stdH1Proj_eq_zero`,
  `exists_ne_zero_ker_conforming_proj_of_two_le`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`): Section 1 (L107–120) and
Section 4 (`\label{s-i}`).
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Polynomial
open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### 1. $k = 1$ Coincidence and Local/Global Dimension Gaps (`\label{t-V-h}`, `\label{V-h}`) -/

section DimensionAndDegreeOneCoincidence

/-- Canonical linear embedding $P_k(K) \to \tilde{V}_k(K)$. -/
@[expose] noncomputable def polyToLocalVem (K : Tri2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] localVemSpace K k where
  toFun p := ⟨hctLocalToW1p K k (polyToHctLocal K k p), polyToHctLocal_mem_localVemSpace K k p⟩
  map_add' p₁ p₂ := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' c p := Subtype.ext (by simp only [map_smul, RingHom.id_apply]; rfl)

theorem coe_polyToLocalVem (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    ((polyToLocalVem K k p : localVemSpace K k) : TauCeti.W1p volume (hctOpen K) 2) =
      hctLocalToW1p K k (polyToHctLocal K k p) := rfl

theorem polyToLocalVem_injective (K : Tri2) (k : ℕ) : Function.Injective (polyToLocalVem K k) :=
  fun _ _ h ↦ polyToHctLocal_injective K k (hctLocalToW1p_injective K k (congrArg Subtype.val h))

theorem vemLocalTrace_polyToLocalVem (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    vemLocalTrace K k (polyToLocalVem K k p) = boundaryPolyOfPolyFun K k p :=
  vemLocalTrace_polyToHctLocal K k p

theorem vemLocalLaplacian_polyToLocalVem (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    (vemLocalLaplacian K k (polyToLocalVem K k p) : Vec2 → ℝ) = Δ p.1 :=
  vemLocalLaplacian_polyToHctLocal K k p

attribute [local irreducible] polyToLocalVem hctLocalToW1p polyToHctLocal boundaryPolyOfPolyFun

/-- Interior boundary edge node on face `i` of `K` corresponding to parameter `(l + 1) / k`. -/
noncomputable def edgeNode (K : Tri2) (k : ℕ) (i : Fin 3) (l : Fin (k - 1)) : Vec2 :=
  edgeParam K i (((l.1 + 1 : ℕ) : ℝ) / k)

theorem edgeNode_eq_convexCombo (K : Tri2) {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) (l : Fin (k - 1)) :
    edgeNode K k i l = (((k - (l.1 + 1) : ℕ) : ℝ) / k) • K.points (i + 1) +
      (((l.1 + 1 : ℕ) : ℝ) / k) • K.points (i + 2) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  dsimp only [edgeNode]
  rw [edgeParam_def, Nat.cast_sub (by omega : l.1 + 1 ≤ k), sub_div, div_self hkpos.ne']

theorem edgeNode_mem_frontier (K : Tri2) {k : ℕ} (hk : 1 ≤ k) (i : Fin 3) (l : Fin (k - 1)) :
    edgeNode K k i l ∈ frontier K.closedInterior :=
  edgeParam_mem_frontier K i ⟨by positivity,
    (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast (by omega : l.1 + 1 ≤ k))⟩

private lemma edgeParam_nodes_inj {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun j : Fin (k + 1) ↦ (j.1 : ℝ) / k) := fun a b h ↦ by
  have hk0 : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((a.1 : ℝ) / k) * k = ((b.1 : ℝ) / k) * k := congrArg (· * (k : ℝ)) h
  rw [div_mul_cancel₀ _ hk0, div_mul_cancel₀ _ hk0] at hmul
  exact Fin.ext (Nat.cast_injective hmul)

/-- Evaluation map on vertex and interior-edge nodes of $\mathbb{B}_k(\partial K)$ (`k ≥ 1`). -/
noncomputable def boundaryPolyToNodes (K : Tri2) (k : ℕ) (hk : 1 ≤ k) :
    boundaryPolySpace K k →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 × Fin (k - 1) → ℝ) where
  toFun g := (fun m ↦ g.1 ⟨K.points m, vertex_mem_frontier K m⟩,
    fun p ↦ g.1 ⟨edgeNode K k p.1 p.2, edgeNode_mem_frontier K hk p.1 p.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boundaryPolyToNodes_fst (K : Tri2) {k : ℕ} (hk : 1 ≤ k) (g : boundaryPolySpace K k)
    (m : Fin 3) :
    (boundaryPolyToNodes K k hk g).1 m = g.1 ⟨K.points m, vertex_mem_frontier K m⟩ := by
  rfl

theorem boundaryPolyToNodes_snd (K : Tri2) {k : ℕ} (hk : 1 ≤ k) (g : boundaryPolySpace K k)
    (i : Fin 3) (l : Fin (k - 1)) :
    (boundaryPolyToNodes K k hk g).2 (i, l) =
      g.1 ⟨edgeNode K k i l, edgeNode_mem_frontier K hk i l⟩ := by
  rfl

private lemma boundaryPolyToNodes_inj (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (boundaryPolyToNodes K k hk) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  have hv0 := fun m ↦ congrFun (congrArg Prod.fst hg) m
  have he0 := fun i l ↦ congrFun (congrArg Prod.snd hg) (i, l)
  have hP0 : ∀ i : Fin 3, edgeUnivariatePoly K k i g = 0 := fun i ↦ by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (edgeUnivariatePoly K k i g)
      (edgeParam_nodes_inj hk) (fun j ↦ ?_)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (natDegree_edgeUnivariatePoly_le K k i g))
    have ht : (j.1 : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.2)⟩
    rw [eval_edgeUnivariatePoly K k i g ht]
    by_cases hj0 : j.1 = 0
    · have hp : edgeParam K i ((j.1 : ℝ) / k) = K.points (i + 1) := by
        rw [hj0, Nat.cast_zero, zero_div, edgeParam_zero]
      exact (congrArg g.1 (Subtype.ext hp)).trans (hv0 (i + 1))
    · by_cases hjk : j.1 = k
      · have hp : edgeParam K i ((j.1 : ℝ) / k) = K.points (i + 2) := by
          rw [hjk, div_self (Nat.cast_ne_zero.mpr (by omega)), edgeParam_one]
        exact (congrArg g.1 (Subtype.ext hp)).trans (hv0 (i + 2))
      · have hp : edgeParam K i ((j.1 : ℝ) / k) = edgeNode K k i ⟨j.1 - 1, by omega⟩ := by
          simp [edgeNode, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
        exact (congrArg g.1 (Subtype.ext hp)).trans (he0 i ⟨j.1 - 1, by omega⟩)
  ext ⟨x, hx⟩; rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨t, ht, rfl⟩ := (mem_simplexFace_iff_exists_edgeParam K i x).mp hxi
  change g.1 ⟨edgeParam K i t, _⟩ = 0
  rw [← eval_edgeUnivariatePoly K k i g ht, hP0 i, Polynomial.eval_zero]

private lemma simplexFace_inter_pt (K : Tri2) {a b m : Fin 3} (hab : a ≠ b) (hma : m ≠ a)
    (hmb : m ≠ b) {x : Vec2} (hxa : x ∈ simplexFace K a) (hxb : x ∈ simplexFace K b) :
    x = K.points m := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, m} := by
    ext n; fin_cases a <;> fin_cases b <;> fin_cases m <;> fin_cases n <;> simp_all
  have hsum := sum_barycentricCoord K x
  rw [huniv, Finset.sum_insert (by simp [hab, hma.symm]), Finset.sum_insert (by simp [hmb.symm]),
    Finset.sum_singleton, hxa.2, hxb.2, zero_add, zero_add] at hsum
  have hc := (simplexAffineBasis K).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
      ((simplexAffineBasis K).sum_coord_apply_eq_one x), huniv,
    Finset.sum_insert (by simp [hab, hma.symm]), Finset.sum_insert (by simp [hmb.symm]),
    Finset.sum_singleton] at hc
  simp only [simplexAffineBasis_apply, ← barycentricCoord_def] at hc
  rw [hxa.2, hxb.2, zero_smul, zero_smul, zero_add, zero_add, hsum, one_smul] at hc
  exact hc.symm

private lemma boundaryPolyToNodes_surj (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (boundaryPolyToNodes K k hk) := fun ⟨vVals, eVals⟩ ↦ by
  classical
  let S := Affine.Simplex.intervalSimplex (0 : ℝ) 1 zero_ne_one
  have hU := Submodule.isUnisolvent_iff_existsUnique.mp
    (Polynomial.isUnisolvent_degreeLE_principalNode S k)
  let yEdge : Fin 3 → MvPolynomial.PrincipalLattice 1 k → ℝ := fun i α ↦
    let j := MvPolynomial.barycentricSlack α
    if hj0 : j = 0 then vVals (i + 1) else if hjk : j = k then vVals (i + 2)
    else eVals (i, ⟨j - 1, by have := MvPolynomial.barycentricSlack_le α; omega⟩)
  let P : Fin 3 → ℝ[X] := fun i ↦ (hU (yEdge i)).choose.1
  have hP_eval := fun i α ↦ (hU (yEdge i)).choose_spec.1 α
  have hnode : ∀ j (hj : j ≤ k), S.principalNode
      (⟨fun _ ↦ k - j, by simp⟩ : MvPolynomial.PrincipalLattice 1 k) = (j : ℝ) / k := fun j hj ↦ by
    rw [Affine.Simplex.principalNode_intervalSimplex_of_pos (0 : ℝ) 1 zero_ne_one hk hj]; ring
  have hP0 : ∀ i, (P i).eval 0 = vVals (i + 1) := fun i ↦ by
    let α₀ : MvPolynomial.PrincipalLattice 1 k := ⟨fun _ ↦ k - 0, by simp⟩
    have hn : S.principalNode α₀ = 0 := by simpa [α₀] using hnode 0 (Nat.zero_le k)
    have hp := hP_eval i α₀
    change Polynomial.eval (S.principalNode α₀) (P i) = yEdge i α₀ at hp
    rw [hn] at hp
    have hs : MvPolynomial.barycentricSlack α₀ = 0 := by
      simp [α₀, MvPolynomial.barycentricSlack_def]
    simpa [yEdge, hs] using hp
  have hP1 : ∀ i, (P i).eval 1 = vVals (i + 2) := fun i ↦ by
    let α₁ : MvPolynomial.PrincipalLattice 1 k := ⟨fun _ ↦ k - k, by simp⟩
    have hn : S.principalNode α₁ = 1 :=
      (hnode k le_rfl).trans (div_self (Nat.cast_ne_zero.mpr (by omega)))
    have hp := hP_eval i α₁
    change Polynomial.eval (S.principalNode α₁) (P i) = yEdge i α₁ at hp
    rw [hn] at hp
    have hs : MvPolynomial.barycentricSlack α₁ = k := by
      simp [α₁, MvPolynomial.barycentricSlack_def]
    simpa [yEdge, hs, show k ≠ 0 by omega] using hp
  have hPl : ∀ i (l : Fin (k - 1)), (P i).eval (((l.1 + 1 : ℕ) : ℝ) / k) = eVals (i, l) :=
    fun i l ↦ by
      let α : MvPolynomial.PrincipalLattice 1 k := ⟨fun _ ↦ k - (l.1 + 1), by simp⟩
      have hn := hnode (l.1 + 1) (by omega)
      have hs : MvPolynomial.barycentricSlack α = l.1 + 1 := by
        simp [α, MvPolynomial.barycentricSlack_def]; omega
      have hp := hP_eval i α
      change Polynomial.eval (S.principalNode α) (P i) = yEdge i α at hp
      rw [hn] at hp
      simpa [yEdge, hs, show l.1 + 1 ≠ 0 by omega, show l.1 + 1 ≠ k by omega] using hp
  let g : Fin 3 → Vec2 → ℝ := fun i x ↦ (P i).eval (barycentricCoord K (i + 2) x)
  let gFun : Vec2 → ℝ := fun x ↦
    if x ∈ simplexFace K 0 then g 0 x else if x ∈ simplexFace K 1 then g 1 x else g 2 x
  have hg_v0 : ∀ a : Fin 3, g a (K.points (a + 1)) = vVals (a + 1) := fun a ↦ by
    have hne : a + 2 ≠ a + 1 := by fin_cases a <;> decide
    dsimp only [g]; rw [barycentricCoord_apply_vertex, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact hP0 a
  have hg_v1 : ∀ a : Fin 3, g a (K.points (a + 2)) = vVals (a + 2) := fun a ↦ by
    dsimp only [g]; rw [barycentricCoord_apply_vertex, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact hP1 a
  have hg_agree : ∀ {a b : Fin 3}, a ≠ b → ∀ x, x ∈ simplexFace K a → x ∈ simplexFace K b →
      g a x = g b x := by
    intro a b hab x hxa hxb
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rw [simplexFace_inter_pt K (m := 2) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v1 0).trans (hg_v0 1).symm
    · rw [simplexFace_inter_pt K (m := 1) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v0 0).trans (hg_v1 2).symm
    · rw [simplexFace_inter_pt K (m := 2) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v0 1).trans (hg_v1 0).symm
    · exact absurd rfl hab
    · rw [simplexFace_inter_pt K (m := 0) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v1 1).trans (hg_v0 2).symm
    · rw [simplexFace_inter_pt K (m := 1) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v1 2).trans (hg_v0 0).symm
    · rw [simplexFace_inter_pt K (m := 0) (by decide) (by decide) (by decide) hxa hxb]
      exact (hg_v0 2).trans (hg_v1 1).symm
    · exact absurd rfl hab
  have hg_eq0 : EqOn gFun (g 0) (simplexFace K 0) := fun x hx ↦ by simp only [gFun, hx, ↓reduceIte]
  have hg_eq1 : EqOn gFun (g 1) (simplexFace K 1) := fun x hx ↦ by
    dsimp only [gFun]; split_ifs with h0
    · exact hg_agree (by decide) x h0 hx
    · rfl
  have hg_eq2 : EqOn gFun (g 2) (simplexFace K 2) := fun x hx ↦ by
    dsimp only [gFun]; split_ifs with h0 h1
    · exact hg_agree (by decide) x h0 hx
    · exact hg_agree (by decide) x h1 hx
    · rfl
  have hc : ∀ i, ContinuousOn (g i) (simplexFace K i) := fun i ↦
    ((P i).continuous.comp
      (barycentricCoord K (i + 2)).continuous_of_finiteDimensional).continuousOn
  have hfr : ContinuousOn gFun (frontier K.closedInterior) := by
    rw [frontier_closedInterior_eq_iUnion_simplexFace, show (⋃ i : Fin 3, simplexFace K i) =
      (simplexFace K 0 ∪ simplexFace K 1) ∪ simplexFace K 2 by
        ext x; simp only [mem_iUnion, mem_union]
        exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto,
          fun h ↦ by
            rcases h with (h0 | h1) | h2 <;> [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩]⟩]
    exact (((hc 0).congr hg_eq0).union_of_isClosed ((hc 1).congr hg_eq1)
      (isClosed_simplexFace K 0) (isClosed_simplexFace K 1)).union_of_isClosed
      ((hc 2).congr hg_eq2) ((isClosed_simplexFace K 0).union (isClosed_simplexFace K 1))
      (isClosed_simplexFace K 2)
  have hg_eval : ∀ i t (ht : t ∈ Icc (0 : ℝ) 1), gFun (edgeParam K i t) = (P i).eval t :=
    fun i t ht ↦ by
      have hf := edgeParam_mem_simplexFace K i ht
      fin_cases i
      · rw [hg_eq0 hf]; exact congrArg (P 0).eval (barycentricCoord_edgeParam_add_two K 0 t)
      · rw [hg_eq1 hf]; exact congrArg (P 1).eval (barycentricCoord_edgeParam_add_two K 1 t)
      · rw [hg_eq2 hf]; exact congrArg (P 2).eval (barycentricCoord_edgeParam_add_two K 2 t)
  let gCont : C(frontier K.closedInterior, ℝ) :=
    ⟨fun x ↦ gFun x.1, continuousOn_iff_continuous_domRestrict.mp hfr⟩
  refine ⟨⟨gCont, mem_boundaryPolySpace_iff_univPoly.mpr fun i ↦ ⟨P i,
      Polynomial.natDegree_le_iff_degree_le.mpr
        (Polynomial.mem_degreeLE.mp (hU (yEdge i)).choose.2),
      fun t ht ↦ hg_eval i t ht⟩⟩,
    Prod.ext (funext fun m ↦ ?_) (funext fun ⟨i, l⟩ ↦ ?_)⟩
  · change gFun (K.points m) = vVals m
    fin_cases m
    · simpa [edgeParam_one, hP1 1] using hg_eval 1 1 ⟨zero_le_one, le_rfl⟩
    · simpa [edgeParam_one, hP1 2] using hg_eval 2 1 ⟨zero_le_one, le_rfl⟩
    · simpa [edgeParam_one, hP1 0] using hg_eval 0 1 ⟨zero_le_one, le_rfl⟩
  · exact (hg_eval i _ ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hk)).mpr
      (by exact_mod_cast (by omega : l.1 + 1 ≤ k))⟩).trans (hPl i l)

/-- Canonical nodal isomorphism $\mathbb{B}_k(\partial K) \simeq \mathbb{R}^3 \times
\mathbb{R}^{3(k-1)}$ for $k \ge 1$. -/
noncomputable def boundaryPolyEquivNodes (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    boundaryPolySpace K k ≃ₗ[ℝ] (Fin 3 → ℝ) × (Fin 3 × Fin (k - 1) → ℝ) :=
  LinearEquiv.ofBijective (boundaryPolyToNodes K k hk)
    ⟨boundaryPolyToNodes_inj K hk, boundaryPolyToNodes_surj K hk⟩

theorem boundaryPolyEquivNodes_apply (K : Tri2) {k : ℕ} (hk : 1 ≤ k) (g : boundaryPolySpace K k) :
    boundaryPolyEquivNodes K hk g = boundaryPolyToNodes K k hk g := by
  rfl

theorem finrank_boundaryPolySpace (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (boundaryPolySpace K k) = 3 * k := by
  rw [(boundaryPolyEquivNodes K hk).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

theorem surjective_boundaryPolyOfPolyFun (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Function.Surjective (boundaryPolyOfPolyFun K k) := fun g ↦ by
  classical
  let y : MvPolynomial.PrincipalLattice 2 k → ℝ := fun α ↦
    if h : K.principalNode α ∈ frontier K.closedInterior then g.1 ⟨K.principalNode α, h⟩ else 0
  obtain ⟨p, ⟨hp, hpy⟩, _⟩ :=
    Affine.Simplex.existsUnique_polyFunSubmodule_euclidean_eq_on_principalNode K k y
  refine ⟨⟨p, hp⟩, ?_⟩; ext ⟨x, hx⟩
  rw [frontier_closedInterior_eq_iUnion_simplexFace] at hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨t, ht, rfl⟩ := (mem_simplexFace_iff_exists_edgeParam K i x).mp hxi
  have hPe : edgeUnivariatePoly K k i (boundaryPolyOfPolyFun K k ⟨p, hp⟩) =
      edgeUnivariatePoly K k i g := by
    rw [← sub_eq_zero]
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (edgeParam_nodes_inj hk) (fun j ↦ ?_)
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (natDegree_edgeUnivariatePoly_le K k i _)
          (natDegree_edgeUnivariatePoly_le K k i g))))
    have hjt : (j.1 : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity,
        (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp j.2)⟩
    rw [Polynomial.eval_sub, eval_edgeUnivariatePoly K k i _ hjt,
      eval_edgeUnivariatePoly K k i g hjt, boundaryPolyOfPolyFun_apply]
    let idx : Fin (k + 1) := if i = 1 then ⟨k - j.1, by omega⟩ else j
    let α := facePrincipalLattice i k idx
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hnode : K.principalNode α = edgeParam K i ((j.1 : ℝ) / k) := by
      dsimp only [α]
      rw [principalNode_facePrincipalLattice K i hk idx, edgeParam_def]
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp [idx, show Fin.succAbove (0 : Fin 3) 0 = 1 by decide,
          show Fin.succAbove (0 : Fin 3) 1 = 2 by decide]
      · have hjle : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
        have hidx : (idx : Fin (k + 1)) = ⟨k - j.1, by omega⟩ := by
          dsimp only [idx]; split_ifs <;> [rfl; contradiction]
        rw [hidx, Fin.val_mk, Nat.cast_sub hjle, sub_div, div_self hkpos.ne']
        rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
          show Fin.succAbove (1 : Fin 3) 0 = 0 by decide,
          show Fin.succAbove (1 : Fin 3) 1 = 2 by decide]
        module
      · simp [idx, show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide,
          show Fin.succAbove (2 : Fin 3) 0 = 0 by decide,
          show Fin.succAbove (2 : Fin 3) 1 = 1 by decide]
    have hfr : K.principalNode α ∈ frontier K.closedInterior :=
      hnode ▸ edgeParam_mem_frontier K i hjt
    have hpt : (⟨edgeParam K i ((j.1 : ℝ) / k), edgeParam_mem_frontier K i hjt⟩ :
        frontier K.closedInterior) = ⟨K.principalNode α, hfr⟩ := Subtype.ext hnode.symm
    change p (edgeParam K i ((j.1 : ℝ) / k)) - g.1 ⟨edgeParam K i ((j.1 : ℝ) / k), _⟩ = 0
    have hy_eq : g.1 ⟨K.principalNode α, hfr⟩ = y α := by simp [y, hfr]
    rw [hpt, hy_eq, ← hpy α, hnode, sub_self]
  change (boundaryPolyOfPolyFun K k ⟨p, hp⟩).1 ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩ =
    g.1 ⟨edgeParam K i t, edgeParam_mem_frontier K i ht⟩
  rw [← eval_edgeUnivariatePoly K k i _ ht, hPe, eval_edgeUnivariatePoly K k i g ht]

theorem finrank_laplacianPolySubmodule (k : ℕ) :
    Module.finrank ℝ (laplacianPolySubmodule k) = k * (k - 1) / 2 := by
  by_cases hk : 2 ≤ k
  · rw [laplacianPolySubmodule_of_two_le hk, Module.finrank_polyFunSubmodule,
      finrank_euclideanSpace_fin, show 2 + (k - 2) = k by omega,
      Nat.choose_symm hk, Nat.choose_two_right]
  · have hbot : laplacianPolySubmodule k = ⊥ := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
    rw [hbot, finrank_bot]; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl

theorem finrank_localVemSpace (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (localVemSpace K k) = 3 * k + k * (k - 1) / 2 := by
  rw [(localVemSpaceEquiv K k).finrank_eq, Module.finrank_prod,
    finrank_boundaryPolySpace K hk, finrank_laplacianPolySubmodule k]

private lemma choose_two_add_eq (k : ℕ) (hk : 1 ≤ k) :
    (2 + k).choose k + (k - 1) = 3 * k + k * (k - 1) / 2 := by
  rw [add_comm 2 k, ← Nat.choose_symm (by omega : k ≤ k + 2),
    show k + 2 - k = 2 by omega, Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [show n + n = 2 * n by ring,
      show (2 * n + 1 + 2) * (2 * n + 1 + 1) = 2 * ((2 * n + 3) * (n + 1)) by ring,
      show (2 * n + 1) * (2 * n) = 2 * ((2 * n + 1) * n) by ring,
      Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    ring
  · rw [show (2 * n + 1 + 1 + 2) * (2 * n + 1 + 1 + 1) = 2 * ((n + 2) * (2 * n + 3)) by ring,
      show (2 * n + 1 + 1) * (2 * n + 1) = 2 * ((n + 1) * (2 * n + 1)) by ring,
      Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    ring

theorem finrank_localVemSpace_eq_poly_add (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (localVemSpace K k) =
      Module.finrank ℝ (Module.polyFunSubmodule Vec2 k) + (k - 1) := by
  rw [finrank_localVemSpace K hk, Module.finrank_polyFunSubmodule, finrank_euclideanSpace_fin,
    choose_two_add_eq k hk]

theorem finrank_polyFunSubmodule_lt_localVemSpace (K : Tri2) {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℝ (Module.polyFunSubmodule Vec2 k) <
      Module.finrank ℝ (localVemSpace K k) := by
  rw [finrank_localVemSpace_eq_poly_add K (by omega : 1 ≤ k)]; omega

/-- **Local $k = 1$ coincidence**: $\tilde{V}_1(K) = P_1(K)$. -/
theorem localVemSpace_one_eq_poly (K : Tri2) (u : localVemSpace K 1) :
    ∃ p : Module.polyFunSubmodule Vec2 1, u = polyToLocalVem K 1 p := by
  let e := LinearEquiv.ofInjective (polyToLocalVem K 1) (polyToLocalVem_injective K 1)
  have heq : Module.finrank ℝ (LinearMap.range (polyToLocalVem K 1)) =
      Module.finrank ℝ (localVemSpace K 1) :=
    e.finrank_eq.symm.trans (finrank_localVemSpace_eq_poly_add K le_rfl).symm
  obtain ⟨p, hp⟩ := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq) u
  exact ⟨p, hp.symm⟩

/-- Canonical linear equivalence $P_1(K) \simeq \tilde{V}_1(K)$. -/
noncomputable def localVemSpaceOneEquiv (K : Tri2) :
    Module.polyFunSubmodule Vec2 1 ≃ₗ[ℝ] localVemSpace K 1 :=
  LinearEquiv.ofBijective (polyToLocalVem K 1)
    ⟨polyToLocalVem_injective K 1,
      fun u ↦ let ⟨p, hp⟩ := localVemSpace_one_eq_poly K u; ⟨p, hp.symm⟩⟩

theorem lagrangeZeroToVem_injective {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (lagrangeZeroToVem hmesh k) := fun p₁ p₂ h ↦ by
  have h2 := globalHctZeroToW1p0_injective hmesh k ((coe_lagrangeZeroToVem hmesh k p₁).symm.trans
    ((congrArg Subtype.val h).trans (coe_lagrangeZeroToVem hmesh k p₂)))
  exact Subtype.ext (ConformingFE.ext_iff_eqOn_closure.mpr fun x _ ↦ by
    simpa only [lagrangeZeroToGlobalHctZero_apply] using
      congrArg (fun q : globalHctZeroSpace hmesh k ↦ q.1 x) h2)

private theorem exists_lagrangeZero_eq_vem_one {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (u : globalVemSpace hmesh 1) :
    ∃ p : lagrangeZeroSpace hmesh 1, lagrangeZeroToVem hmesh 1 p = u := by
  let v := globalHctGradInterp hmesh 1 u
  have hv_mem : (v.1 : Vec2 → ℝ) ∈ lagrangeSimplexSubmodule Ω mesh 1 := by
    refine ⟨v.1.continuousOn_closure, fun K hK ↦ ?_⟩
    obtain ⟨pK, hpK⟩ := localVemSpace_one_eq_poly K (vemRestrictLocal hmesh 1 K hK u)
    refine ⟨pK.1, pK.2, fun x hx ↦ ?_⟩
    have hr := globalHctZeroRestrict_globalHctGradInterp_of_polyFun hmesh 1 hK u pK
      ((congrArg Subtype.val hpK).trans (coe_polyToLocalVem K 1 pK))
    exact (globalHctZeroRestrict_apply hmesh 1 K hK v hx).symm.trans
      ((congrArg (fun q : hctLocalSpace K 1 ↦ q x) hr).trans (polyToHctLocal_apply K 1 pK hx))
  let p : lagrangeZeroSpace hmesh 1 :=
    ⟨⟨v.1, hv_mem, fun x hx ↦ v.1.apply_eq_zero_of_notMem_closure hx⟩, fun _ hb x hx ↦
      globalHctZeroSpace_eq_zero_on_frontier hmesh v ((mem_boundaryMeshFacets_iff.mp hb).2 hx)⟩
  have hgl : lagrangeZeroToGlobalHctZero hmesh 1 p = v := Subtype.ext
    (ConformingFE.ext_iff_eqOn_closure.mpr fun x _ ↦ lagrangeZeroToGlobalHctZero_apply hmesh 1 p x)
  exact ⟨p, globalHctGradInterp_injective hmesh 1
    ((globalHctGradInterp_lagrangeZero hmesh 1 p).trans hgl)⟩

/-- **Global $k = 1$ surjectivity**: for $k = 1$, every $\tilde{u} \in \tilde{V}_h$ comes from
$S_h^1(\mathcal{T}_h) \cap H^1_0(\Omega)$. -/
theorem surjective_lagrangeZeroToVem_one {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) : Function.Surjective (lagrangeZeroToVem hmesh 1) :=
  exists_lagrangeZero_eq_vem_one hmesh

/-- Global $k = 1$ isomorphism $S_h^1(\mathcal{T}_h) \cap H^1_0(\Omega) \simeq \tilde{V}_h$. -/
noncomputable def lagrangeZeroToVemOneEquiv {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    lagrangeZeroSpace hmesh 1 ≃ₗ[ℝ] globalVemSpace hmesh 1 :=
  LinearEquiv.ofBijective (lagrangeZeroToVem hmesh 1)
    ⟨lagrangeZeroToVem_injective hmesh 1, surjective_lagrangeZeroToVem_one hmesh⟩

/-- **$k = 1$ space coincidence (`\label{V-h}`)**: $V_h = S_h^1(\mathcal{T}_h) \cap H^1_0(\Omega)$.
-/
theorem vemInterpSpace_one_eq_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    vemInterpSpace hmesh 1 = LinearMap.range (lagrangeZeroToGlobalHctZero hmesh 1) := by
  refine le_antisymm (fun v hv ↦ ?_) (fun v ⟨p, hp⟩ ↦ ?_)
  · obtain ⟨u, hu⟩ := (mem_vemInterpSpace_iff (hmesh := hmesh) (k := 1)).mp hv
    obtain ⟨p, hp⟩ := exists_lagrangeZero_eq_vem_one hmesh u
    exact ⟨p, (globalHctGradInterp_lagrangeZero hmesh 1 p).symm.trans
      ((congrArg (globalHctGradInterp hmesh 1) hp).trans hu)⟩
  · exact (mem_vemInterpSpace_iff (hmesh := hmesh) (k := 1)).mpr
      ⟨lagrangeZeroToVem hmesh 1 p, (globalHctGradInterp_lagrangeZero hmesh 1 p).trans hp⟩

theorem finrank_globalVemSpace_one_eq_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    Module.finrank ℝ (globalVemSpace hmesh 1) = Module.finrank ℝ (lagrangeZeroSpace hmesh 1) :=
  (lagrangeZeroToVemOneEquiv hmesh).symm.finrank_eq

private lemma restrictL_extendByZeroL_eq_zero_of_ne {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {T K : Tri2} (hT : T ∈ mesh) (hK : K ∈ mesh)
    (hTK : T ≠ K) (u0 : TauCeti.W1p0 volume (hctOpen K) 2) :
    TauCeti.W1p.restrictL (U := hctOpen T) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hT) (TauCeti.W1p0.extendByZeroL (Omega' := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK) u0 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 := by
  refine TauCeti.W1p.ext_value ((Lp.ext ?_).trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
  have h1 := TauCeti.W1p.value_restrictL_ae (U := hctOpen T) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hT) (TauCeti.W1p0.extendByZeroL (Omega' := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK) u0 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
  have h2 := TauCeti.W1p0.value_extendByZeroL (Omega' := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hK) u0
  have h3 := ae_mono (Measure.restrict_mono (hmesh.interior_subset hT) le_rfl)
    (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
      (hctOpen K).isOpen.measurableSet.nullMeasurableSet (hmesh.interior_subset hK)
      (TauCeti.W1p.value u0.1))
  filter_upwards [h1, h3, ae_restrict_mem (hctOpen T).isOpen.measurableSet,
    Lp.coeFn_zero ℝ 2 (volume.restrict (hctOpen T : Set Vec2))] with x hx1 hx3 hxT hx0
  rw [hx1, h2, hx3 (Set.disjoint_left.mp (hmesh.disjoint_interior hT hK hTK) hxT), hx0]
  rfl

/-- Extension by zero of an interior-vanishing local VEM function $u \in \tilde{V}_k(K) \cap
H^1_0(K)$ into `globalVemSpace hmesh k`. -/
noncomputable def extendLocalVemByZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) {K : Tri2} (hK : K ∈ mesh)
    (u : localVemSpace K k) (hu : vemLocalTrace K k u = 0) : globalVemSpace hmesh k :=
  let u0 : TauCeti.W1p0 volume (hctOpen K) 2 :=
    ⟨u.1, (vemLocalTrace_eq_zero_iff_mem_w1p0Submodule K k u).mp hu⟩
  ⟨TauCeti.W1p0.extendByZeroL (Omega' := ⟨Ω, hmesh.isOpen⟩) (hmesh.interior_subset hK) u0,
    mem_globalVemSpace_iff.mpr fun T hT ↦ by
      by_cases hTK : T = K
      · subst T
        have hres := TauCeti.W1p0.restrictL_extendByZeroL
          (Omega := hctOpen K) (Omega' := ⟨Ω, hmesh.isOpen⟩) (hmesh.interior_subset hK) u0
        rw [hres]; exact u.2
      · rw [restrictL_extendByZeroL_eq_zero_of_ne hmesh hT hK hTK u0]
        exact (localVemSpace T k).zero_mem⟩

theorem coe_vemRestrictLocal_extendLocalVemByZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) {K : Tri2} (hK : K ∈ mesh)
    (u : localVemSpace K k) (hu : vemLocalTrace K k u = 0) :
    vemRestrictLocal hmesh k K hK (extendLocalVemByZero hmesh k hK u hu) = u := by
  apply Subtype.ext; rw [coe_vemRestrictLocal]
  exact TauCeti.W1p0.restrictL_extendByZeroL (Omega := hctOpen K) (Omega' := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hK) ⟨u.1, (vemLocalTrace_eq_zero_iff_mem_w1p0Submodule K k u).mp hu⟩

attribute [local irreducible] extendLocalVemByZero hctFrontierTrace boundaryPolyToL2

private theorem exists_local_bubble_not_poly (K : Tri2) {k : ℕ} (hk : 2 ≤ k) :
    ∃ u : localVemSpace K k, vemLocalTrace K k u = 0 ∧
      ∀ q : Module.polyFunSubmodule Vec2 k, polyToLocalVem K k q ≠ u := by
  by_contra hnone
  have hle : Module.finrank ℝ (localVemSpace K k) ≤
      Module.finrank ℝ (Module.polyFunSubmodule Vec2 k) := by
    have hsurj : Function.Surjective (polyToLocalVem K k) := fun v ↦ by
      obtain ⟨p, hp⟩ := surjective_boundaryPolyOfPolyFun K (by omega) (vemLocalTrace K k v)
      let w : localVemSpace K k := v - polyToLocalVem K k p
      have htr0 : vemLocalTrace K k w = 0 := by
        apply boundaryPolyToL2_injective K k
        have htr_p := congrArg (boundaryPolyToL2 K k)
          ((vemLocalTrace_polyToLocalVem K k p).trans hp)
        have hsub : hctFrontierTrace K v.1 - hctFrontierTrace K (polyToLocalVem K k p).1 = 0 :=
          sub_eq_zero.mpr ((boundaryPolyToL2_vemLocalTrace K k v).symm.trans
            (htr_p.symm.trans (boundaryPolyToL2_vemLocalTrace K k (polyToLocalVem K k p))))
        exact (boundaryPolyToL2_vemLocalTrace K k w).trans
          (((hctFrontierTrace K).map_sub v.1 (polyToLocalVem K k p).1).trans
            (hsub.trans (map_zero (boundaryPolyToL2 K k)).symm))
      have hex : ∃ q, polyToLocalVem K k q = w := by
        by_contra hall; exact hnone ⟨w, htr0, fun q hq ↦ hall ⟨q, hq⟩⟩
      obtain ⟨q, hq⟩ := hex
      exact ⟨q + p, ((polyToLocalVem K k).map_add q p).trans
        ((congrArg (· + polyToLocalVem K k p) hq).trans (sub_add_cancel v _))⟩
    let e := LinearEquiv.ofBijective (polyToLocalVem K k)
      ⟨polyToLocalVem_injective K k, hsurj⟩
    exact e.finrank_eq.symm.le
  exact (finrank_polyFunSubmodule_lt_localVemSpace K hk).not_ge hle

/-- **Strict global gap for $k \ge 2$**: for every conforming mesh and every $k \ge 2$,
`lagrangeZeroToVem hmesh k` is not surjective onto `globalVemSpace hmesh k`. -/
theorem not_surjective_lagrangeZeroToVem_of_two_le {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 2 ≤ k) :
    ¬ Function.Surjective (lagrangeZeroToVem hmesh k) := fun hsurj ↦ by
  let K : Tri2 := hmesh.nonempty.choose
  have hK : K ∈ mesh := hmesh.nonempty.choose_spec
  obtain ⟨uBub, hu0, hu_not⟩ := exists_local_bubble_not_poly K hk
  obtain ⟨q, hq⟩ := hsurj (extendLocalVemByZero hmesh k hK uBub hu0)
  have hrest := (congrArg (vemRestrictLocal hmesh k K hK) hq).trans
    (coe_vemRestrictLocal_extendLocalVemByZero hmesh k hK uBub hu0)
  have hlhs : vemRestrictLocal hmesh k K hK (lagrangeZeroToVem hmesh k q) =
      polyToLocalVem K k (localPolyRep hK (ConformingFE.toSubmoduleLM q.1)) := by
    apply Subtype.ext; refine (coe_vemRestrictLocal hmesh k K hK _).trans ?_
    have h1 := (congrArg Subtype.val (coe_lagrangeZeroToVem hmesh k q)).trans
      (coe_globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k q))
    exact (congrArg (TauCeti.W1p.restrictL (hmesh.interior_subset hK)) h1).trans <|
      (hctLocalToW1p_globalHctZeroRestrict hmesh k K hK _).symm.trans <|
        (congrArg (hctLocalToW1p K k) (globalHctZeroRestrict_lagrangeZero hmesh k K hK q)).trans
          (coe_polyToLocalVem K k _).symm
  exact hu_not _ (hlhs.symm.trans hrest)

theorem finrank_lagrangeZeroSpace_lt_globalVemSpace_of_two_le {Ω : Set Vec2}
    {mesh : Finset Tri2} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℝ (lagrangeZeroSpace hmesh k) < Module.finrank ℝ (globalVemSpace hmesh k) := by
  by_contra hge
  let e := LinearEquiv.ofInjective (lagrangeZeroToVem hmesh k) (lagrangeZeroToVem_injective hmesh k)
  have heq := le_antisymm (Submodule.finrank_le (LinearMap.range (lagrangeZeroToVem hmesh k)))
    ((Nat.le_of_not_lt hge).trans e.finrank_eq.le)
  exact not_surjective_lagrangeZeroToVem_of_two_le hmesh hk
    (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq))

end DimensionAndDegreeOneCoincidence

/-! ### 2. Standard VEM $H^1$ Projection $\Pi_h^1$ (`\label{s-i}`) and Rank Deficiency -/

section StandardH1Projection

attribute [local irreducible] polyToLocalVem hctLocalToW1p polyToHctLocal boundaryPolyOfPolyFun

/-- Local $L^2$-gradient linear map on `localVemSpace K k`. -/
noncomputable def localVemGrad (K : Tri2) (k : ℕ) :
    localVemSpace K k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (hctOpen K : Set Vec2)) :=
  (TauCeti.W1p.gradientL (mu := volume) (Omega := hctOpen K) (p := 2)).toLinearMap.comp
    (localVemSpace K k).subtype

theorem localVemGrad_apply (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    localVemGrad K k u = TauCeti.W1p.gradient u.1 := TauCeti.W1p.gradientL_apply u.1

private theorem gradient_polyToLocalVem_ae (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k) :
    (TauCeti.W1p.gradient (polyToLocalVem K k p).1 : Vec2 → Vec2) =ᵐ[volume.restrict (hctOpen K)]
      gradient p.1 := by
  have h1 : (TauCeti.W1p.gradient (polyToLocalVem K k p).1 : Vec2 → Vec2) =ᵐ[
      volume.restrict (hctOpen K)] (polyToHctLocal K k p).grad := by
    rw [coe_polyToLocalVem]; exact gradient_hctLocalToW1p_ae K k (polyToHctLocal K k p)
  have hunion : ((polyToHctLocal K k p).grad : Vec2 → Vec2) =ᵐ[
      volume.restrict K.closedInterior] gradient p.1 := by
    have hU := congrArg volume.restrict (iUnion_hctSubTriangle_closedInterior K).symm
    change ((polyToHctLocal K k p).grad : Vec2 → Vec2) =ᵐ[volume.restrict K.closedInterior] _
    rw [hU, EventuallyEq, ae_restrict_iUnion_iff]
    intro i
    have hTi : hctSubTriangle K i ∈ hctMesh K := mem_hctMesh_iff.mpr ⟨i, rfl⟩
    have hrep := localPolyRep_eq_of_eqOn hTi
      (q := ConformingFE.toSubmoduleLM (polyToHctLocal K k p))
      (p := p) fun x hx ↦ polyToHctLocal_apply K k p (hctSubTriangle_closedInterior_subset K i hx)
    filter_upwards [(isConformingMesh_hctMesh K).piecewiseGrad_ae_eq_on_closedInterior hTi _]
      with x hx
    exact hx.trans (by rw [hrep])
  exact h1.trans (ae_restrict_of_ae_restrict_of_subset interior_subset hunion)

theorem localVemGrad_polyToLocalVem_const (K : Tri2) (k : ℕ) (c : ℝ) :
    localVemGrad K k (polyToLocalVem K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩) = 0 := by
  rw [localVemGrad_apply]; apply Lp.ext
  filter_upwards [gradient_polyToLocalVem_ae K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩,
    Lp.coeFn_zero Vec2 2 (volume.restrict (hctOpen K : Set Vec2))] with x hx h0
  have hgc : gradient (fun _ : Vec2 ↦ c) x = 0 := by simp [gradient]
  rw [hx, hgc, h0, Pi.zero_apply]

private lemma basisFun_eq_single (j : Fin 2) :
    EuclideanSpace.basisFun (Fin 2) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
  ext c; fin_cases j <;> fin_cases c <;> simp

private lemma inner_basisFun_eq (j : Fin 2) (v : Vec2) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, v⟫ = v.ofLp j := by
  rw [basisFun_eq_single j, EuclideanSpace.inner_single_left]; simp

private lemma contDiff_gradient_coord (p : Vec2 → ℝ) (hp : ContDiff ℝ 2 p) (j : Fin 2) :
    ContDiff ℝ 1 (fun x : Vec2 ↦ (gradient p x).ofLp j) := by
  have heq : (fun x : Vec2 ↦ (gradient p x).ofLp j) =
      fun x : Vec2 ↦ fderiv ℝ p x (EuclideanSpace.single j 1) := by
    ext x
    have hi := inner_gradient_left (f := p) (x := x) (y := EuclideanSpace.single j (1 : ℝ))
    rw [EuclideanSpace.inner_single_right] at hi; simpa [RCLike.conj_to_real] using hi
  rw [heq]; exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hp.fderiv_right (by norm_num)))

private lemma fderiv_gradient_coord_basis_sum (p : Vec2 → ℝ) (hp : ContDiff ℝ 2 p) (x : Vec2) :
    ∑ j : Fin 2, fderiv ℝ (fun y : Vec2 ↦ (gradient p y).ofLp j) x
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = Δ p x := by
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply basis
    ((hp.fderiv_right (by norm_num)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun y : Vec2 ↦ (gradient p y).ofLp j) = fun y : Vec2 ↦ fderiv ℝ p y (basis j) := by
    ext y; rw [← inner_basisFun_eq j (gradient p y), real_inner_comm, inner_gradient_left]
  rw [heq]

private lemma integrableOn_frontierExtFun (K : Tri2) (g : C(frontier K.closedInterior, ℝ)) :
    IntegrableOn (frontierExtFun K g) (frontier K.closedInterior) (μHE[1] : Measure Vec2) := by
  let _ : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)) :=
    ⟨by simp [euclideanHausdorffMeasure_frontier_lt_top K]⟩
  exact (memLp_frontierExtFun K g).integrable (by norm_num)

theorem hausdorffMeasure_frontier_pos (K : Tri2) :
    0 < (μHE[1] : Measure Vec2).real (frontier K.closedInterior) := by
  have hsub : simplexFace K 0 ⊆ frontier K.closedInterior :=
    frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) 0
  exact ENNReal.toReal_pos ((euclideanHausdorffMeasure_simplexFace_pos K 0).trans_le
    (measure_mono hsub)).ne' (euclideanHausdorffMeasure_frontier_lt_top K).ne

/-- Boundary integral linear functional $\tilde{u} \mapsto \int_{\partial K} \tilde{u}\,
d\mathcal{H}^1$ on `localVemSpace K k`. -/
noncomputable def vemFrontierInt (K : Tri2) (k : ℕ) : localVemSpace K k →ₗ[ℝ] ℝ where
  toFun u := ∫ x in frontier K.closedInterior,
    frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1]
  map_add' u₁ u₂ := by
    simp only [map_add, Submodule.coe_add, frontierExtFun_add]
    exact integral_add (integrableOn_frontierExtFun K _) (integrableOn_frontierExtFun K _)
  map_smul' c u := by
    simp only [map_smul, SetLike.val_smul, frontierExtFun_smul, RingHom.id_apply]
    exact integral_smul c _

private lemma vemFrontierInt_apply (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    vemFrontierInt K k u =
      ∫ x in frontier K.closedInterior, frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] := rfl

private lemma vemFrontierInt_const_trace (K : Tri2) (k : ℕ) (u : localVemSpace K k) (c : ℝ)
    (htr : vemLocalTrace K k u = boundaryPolyOfPolyFun K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩) :
    vemFrontierInt K k u = (μHE[1] : Measure Vec2).real (frontier K.closedInterior) * c := by
  rw [vemFrontierInt_apply, htr]
  have heq : ∫ x in frontier K.closedInterior, frontierExtFun K
      (boundaryPolyOfPolyFun K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩).1 x ∂μHE[1] =
      ∫ _x in frontier K.closedInterior, c ∂μHE[1] :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
      rw [frontierExtFun_apply_of_mem K _ hx, boundaryPolyOfPolyFun_apply]
  rw [heq, setIntegral_const, Measure.real, smul_eq_mul]

theorem vemFrontierInt_polyToLocalVem_const (K : Tri2) (k : ℕ) (c : ℝ) :
    vemFrontierInt K k (polyToLocalVem K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩) =
      (μHE[1] : Measure Vec2).real (frontier K.closedInterior) * c :=
  vemFrontierInt_const_trace K k _ c (vemLocalTrace_polyToLocalVem K k _)

theorem polyFun_eq_const_of_gradient_polyToLocalVem_eq_zero (K : Tri2) (k : ℕ)
    (p : Module.polyFunSubmodule Vec2 k)
    (hgrad : localVemGrad K k (polyToLocalVem K k p) = 0) :
    p = ⟨fun _ ↦ p.1 0, polyFun_const_mem k (p.1 0)⟩ := by
  have hnorm0 : pressureGradNormSq (isConformingMesh_hctMesh K) k (polyToHctLocal K k p) = 0 := by
    rw [pressureGradNormSq_def, ← inner_gradient_hctLocalToW1p, ← coe_polyToLocalVem,
      ← localVemGrad_apply K k, hgrad, inner_zero_left]
  obtain ⟨c, hc⟩ := (pressureGradNormSq_eq_zero_iff_const (isConformingMesh_hctMesh K)
    (isPreconnected_hctOpen K) (polyToHctLocal K k p)).mp hnorm0
  rw [closure_interior_closedInterior K] at hc
  have hpc : p.1 = fun _ ↦ c := sub_eq_zero.mp (polyFunSubmodule_eq_zero_of_eqOn_zero
    (nonempty_interior_closedInterior K) (Submodule.sub_mem _ p.2 (polyFun_const_mem k c))
    fun x hx ↦ sub_eq_zero.mpr ((polyToHctLocal_apply K k p hx).symm.trans (hc x hx)))
  exact Subtype.ext (hpc.trans (by rw [hpc]))

private lemma polyFun_zero_const_eq (p : Module.polyFunSubmodule Vec2 0) :
    ∀ x : Vec2, p.1 x = p.1 0 := fun x ↦ by
  obtain ⟨r, hr, hpr⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp p.2
  rw [MvPolynomial.mem_restrictTotalDegree] at hr
  rw [hpr x, hpr 0]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d 0 + d 1 ≤ 0 := by
    have := (MvPolynomial.le_totalDegree hd).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
  rw [show d = 0 from Finsupp.ext fun c ↦ by fin_cases c <;> simp <;> omega]; simp

private lemma green_coord_identity (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (p : Module.polyFunSubmodule Vec2 k) (hp_c2 : ContDiff ℝ 2 p.1) (j : Fin 2) :
    ∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ (fun y ↦ (gradient p.1 y).ofLp j) x (EuclideanSpace.basisFun (Fin 2) ℝ j) *
          TauCeti.W1p.value u.1 x +
        (gradient p.1 x).ofLp j *
          ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, TauCeti.W1p.gradient u.1 x⟫) =
      ∑ i : Fin 3, ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i,
          (gradient p.1 x).ofLp j * frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] := by
  let χ : Vec2 → ℝ := fun y ↦ (gradient p.1 y).ofLp j
  have hχ : ContDiff ℝ 1 χ := contDiff_gradient_coord p.1 hp_c2 j
  let v := EuclideanSpace.basisFun (Fin 2) ℝ j
  have hraw := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top (norm_simplexOutwardNormal K)
    (pairwise_ne_simplexOutwardNormal K) (hctPolyOpen_isBounded K) (hctToPolyW1p K u.1) hχ v
  have hlhs : ∫ x in TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K),
        (fderiv ℝ χ x v * TauCeti.W1p.value (hctToPolyW1p K u.1) x +
          χ x * ⟪v, TauCeti.W1p.gradient (hctToPolyW1p K u.1) x⟫) =
      ∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ χ x v * TauCeti.W1p.value u.1 x + χ x * ⟪v, TauCeti.W1p.gradient u.1 x⟫) := by
    have hset : TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K) =
        (hctOpen K : Set Vec2) := (coe_hctPolyOpen K).trans (coe_hctOpen K).symm
    rw [hset]; refine integral_congr_ae ?_
    have hv := ae_restrict_of_ae_restrict_of_subset (hctOpen_le_hctPolyOpen K)
      (TauCeti.W1p.value_restrictL_ae (hctPolyOpen_le_hctOpen K) u.1)
    have hg := ae_restrict_of_ae_restrict_of_subset (hctOpen_le_hctPolyOpen K)
      (TauCeti.W1p.gradient_restrictL_ae (hctPolyOpen_le_hctOpen K) u.1)
    filter_upwards [hv, hg] with x hxv hxg
    have hval_eq : TauCeti.W1p.value (hctToPolyW1p K u.1) x = TauCeti.W1p.value u.1 x := hxv
    have hgrad_eq : TauCeti.W1p.gradient (hctToPolyW1p K u.1) x = TauCeti.W1p.gradient u.1 x := hxg
    rw [hval_eq, hgrad_eq]
  have hrhs : (∑ i : Fin 3, ⟪v, simplexOutwardNormal K i⟫ *
        ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) i,
          χ x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (hctPolyOpen_isBounded K) i (hctToPolyW1p K u.1) x
            ∂μHE[Module.finrank ℝ Vec2 - 1]) =
      ∑ i : Fin 3, ⟪v, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i, χ x * frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (⟪v, simplexOutwardNormal K i⟫ * ·) ?_
    let tr : Vec2 → ℝ := ⇑(TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (hctPolyOpen_isBounded K) i (hctToPolyW1p K u.1))
    have hmeas : (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) i) =
        (μHE[1] : Measure Vec2).restrict (simplexFace K i) := by
      rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, simplexFace_eq_polyhedronFacet]
    have hsetInt : (∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal K)
          (simplexFacetThreshold K) i, χ x * tr x ∂μHE[Module.finrank ℝ Vec2 - 1]) =
        ∫ x in simplexFace K i, χ x * tr x ∂μHE[1] :=
      congrArg (fun ν ↦ ∫ x, χ x * tr x ∂ν) hmeas
    have hae1 : (hctFacetTrace K i u.1 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict
        (simplexFace K i)] tr := hctFacetTrace_ae_eq_polyhedronFacetTrace K i u.1
    have hae2 : (hctFacetTrace K i u.1 : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict
        (simplexFace K i)] hctFrontierTrace K u.1 := hctFacetTrace_ae_eq_hctFrontierTrace K i u.1
    have hae3 : frontierExtFun K (vemLocalTrace K k u).1 =ᵐ[(μHE[1] : Measure Vec2).restrict
        (simplexFace K i)] hctFrontierTrace K u.1 :=
      ae_restrict_of_ae_restrict_of_subset
        (frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) i)
        (vemLocalTrace_ae_eq_hctFrontierTrace K k u)
    have hae : tr =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K i)]
        frontierExtFun K (vemLocalTrace K k u).1 := (hae1.symm.trans hae2).trans hae3.symm
    refine hsetInt.trans (integral_congr_ae ?_)
    filter_upwards [hae] with x hx
    exact congrArg (χ x * ·) hx
  exact hlhs.symm.trans (hraw.trans hrhs)

private lemma inner_gradient_localVem_poly_lhs (K : Tri2) (k : ℕ)
    (u : localVemSpace K k) (p : Module.polyFunSubmodule Vec2 k) (hp_c2 : ContDiff ℝ 2 p.1) :
    (∑ j : Fin 2, ∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ (fun y ↦ (gradient p.1 y).ofLp j) x (EuclideanSpace.basisFun (Fin 2) ℝ j) *
          TauCeti.W1p.value u.1 x +
        (gradient p.1 x).ofLp j *
          ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, TauCeti.W1p.gradient u.1 x⟫)) =
      (∫ x in (hctOpen K : Set Vec2), TauCeti.W1p.value u.1 x * Δ p.1 x) +
        ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ := by
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  let χ : Fin 2 → Vec2 → ℝ := fun j x ↦ (gradient p.1 x).ofLp j
  have hχ : ∀ j : Fin 2, ContDiff ℝ 1 (χ j) := fun j ↦ contDiff_gradient_coord p.1 hp_c2 j
  let _ : IsFiniteMeasure (volume.restrict (hctOpen K : Set Vec2)) :=
    ⟨by simp [(isBounded_interior_closedInterior K).measure_lt_top]⟩
  have hint_fd : ∀ j : Fin 2, IntegrableOn
      (fun x ↦ fderiv ℝ (χ j) x (basis j) * TauCeti.W1p.value u.1 x) (hctOpen K) volume := fun j ↦
    ((TauCeti.memLp_top_of_continuousOn_closure (Ω := hctOpen K) volume
      (isBounded_interior_closedInterior K) (closure_hctOpen K ▸
        ((ContinuousLinearMap.apply ℝ ℝ (basis j)).continuous.comp
          ((hχ j).continuous_fderiv one_ne_zero)).continuousOn)).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul (Lp.memLp (TauCeti.W1p.value u.1))
  have hint_gr : ∀ j : Fin 2, IntegrableOn
      (fun x ↦ χ j x * ⟪basis j, TauCeti.W1p.gradient u.1 x⟫) (hctOpen K) volume := fun j ↦
    ((TauCeti.memLp_top_of_continuousOn_closure (Ω := hctOpen K) volume
      (isBounded_interior_closedInterior K)
      (closure_hctOpen K ▸ (hχ j).continuous.continuousOn)).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      ((innerSL ℝ (basis j)).lipschitzWith.comp_memLp (by simp)
        (Lp.memLp (TauCeti.W1p.gradient u.1)))
  have hlhs1 : (∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ (χ 0) x (basis 0) * TauCeti.W1p.value u.1 x +
          fderiv ℝ (χ 1) x (basis 1) * TauCeti.W1p.value u.1 x)) =
      ∫ x in (hctOpen K : Set Vec2), TauCeti.W1p.value u.1 x * Δ p.1 x := by
    refine setIntegral_congr_fun (hctOpen K).isOpen.measurableSet fun x _ ↦ ?_
    have hlap := fderiv_gradient_coord_basis_sum p.1 hp_c2 x
    rw [Fin.sum_univ_two] at hlap; rw [← hlap]; ring
  have hlhs2 : (∫ x in (hctOpen K : Set Vec2),
        (χ 0 x * ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫ +
          χ 1 x * ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫)) =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [gradient_polyToLocalVem_ae K k p] with x hgp
    have h0g : ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫ = (TauCeti.W1p.gradient u.1 x).ofLp 0 :=
      inner_basisFun_eq 0 (TauCeti.W1p.gradient u.1 x)
    have h1g : ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫ = (TauCeti.W1p.gradient u.1 x).ofLp 1 :=
      inner_basisFun_eq 1 (TauCeti.W1p.gradient u.1 x)
    have hin : (TauCeti.W1p.gradient u.1 x).ofLp 0 * (gradient p.1 x).ofLp 0 +
        (TauCeti.W1p.gradient u.1 x).ofLp 1 * (gradient p.1 x).ofLp 1 =
        ⟪TauCeti.W1p.gradient u.1 x, gradient p.1 x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial]; ring
    have hpt : ⟪TauCeti.W1p.gradient u.1 x,
          TauCeti.W1p.gradient (polyToLocalVem K k p).1 x⟫ =
        ⟪TauCeti.W1p.gradient u.1 x, gradient p.1 x⟫ :=
      congrArg (⟪TauCeti.W1p.gradient u.1 x, ·⟫) hgp
    have hswap : χ 0 x * (TauCeti.W1p.gradient u.1 x).ofLp 0 +
        χ 1 x * (TauCeti.W1p.gradient u.1 x).ofLp 1 =
        (TauCeti.W1p.gradient u.1 x).ofLp 0 * (gradient p.1 x).ofLp 0 +
        (TauCeti.W1p.gradient u.1 x).ofLp 1 * (gradient p.1 x).ofLp 1 := by
      dsimp only [χ]; ring
    exact (congrArg₂ (fun a b ↦ χ 0 x * a + χ 1 x * b) h0g h1g).trans
      (hswap.trans (hin.trans hpt.symm))
  calc (∑ j : Fin 2, ∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ (χ j) x (basis j) * TauCeti.W1p.value u.1 x +
          χ j x * ⟪basis j, TauCeti.W1p.gradient u.1 x⟫))
      = (∫ x in (hctOpen K : Set Vec2),
          fderiv ℝ (χ 0) x (basis 0) * TauCeti.W1p.value u.1 x +
          χ 0 x * ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫) +
        (∫ x in (hctOpen K : Set Vec2),
          fderiv ℝ (χ 1) x (basis 1) * TauCeti.W1p.value u.1 x +
          χ 1 x * ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫) := Fin.sum_univ_two _
    _ = ((∫ x in (hctOpen K : Set Vec2),
            fderiv ℝ (χ 0) x (basis 0) * TauCeti.W1p.value u.1 x) +
          (∫ x in (hctOpen K : Set Vec2),
            χ 0 x * ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫)) +
        ((∫ x in (hctOpen K : Set Vec2),
            fderiv ℝ (χ 1) x (basis 1) * TauCeti.W1p.value u.1 x) +
          (∫ x in (hctOpen K : Set Vec2),
            χ 1 x * ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫)) :=
        congrArg₂ (· + ·) (integral_add (hint_fd 0) (hint_gr 0))
          (integral_add (hint_fd 1) (hint_gr 1))
    _ = ((∫ x in (hctOpen K : Set Vec2),
            fderiv ℝ (χ 0) x (basis 0) * TauCeti.W1p.value u.1 x) +
          (∫ x in (hctOpen K : Set Vec2),
            fderiv ℝ (χ 1) x (basis 1) * TauCeti.W1p.value u.1 x)) +
        ((∫ x in (hctOpen K : Set Vec2),
            χ 0 x * ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫) +
          (∫ x in (hctOpen K : Set Vec2),
            χ 1 x * ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫)) := by ring
    _ = (∫ x in (hctOpen K : Set Vec2),
          (fderiv ℝ (χ 0) x (basis 0) * TauCeti.W1p.value u.1 x +
           fderiv ℝ (χ 1) x (basis 1) * TauCeti.W1p.value u.1 x)) +
        (∫ x in (hctOpen K : Set Vec2),
          (χ 0 x * ⟪basis 0, TauCeti.W1p.gradient u.1 x⟫ +
           χ 1 x * ⟪basis 1, TauCeti.W1p.gradient u.1 x⟫)) :=
        congrArg₂ (· + ·) (integral_add (hint_fd 0) (hint_fd 1)).symm
          (integral_add (hint_gr 0) (hint_gr 1)).symm
    _ = (∫ x in (hctOpen K : Set Vec2), TauCeti.W1p.value u.1 x * Δ p.1 x) +
          ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ :=
        congrArg₂ (· + ·) hlhs1 hlhs2

private lemma green_rhs_face_integrable (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (p : Module.polyFunSubmodule Vec2 k) (hp_c2 : ContDiff ℝ 2 p.1) (i : Fin 3) (j : Fin 2) :
    IntegrableOn
      (fun x ↦ ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
        ((gradient p.1 x).ofLp j * frontierExtFun K (vemLocalTrace K k u).1 x))
      (simplexFace K i) (μHE[1] : Measure Vec2) := by
  let _ : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) :=
    ⟨by simp [euclideanHausdorffMeasure_simplexFace_lt_top K i]⟩
  have hm_tr : MemLp (frontierExtFun K (vemLocalTrace K k u).1) 2
      ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) :=
    (memLp_frontierExtFun K (vemLocalTrace K k u).1).mono_measure
      (Measure.restrict_mono
        (frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion _ i) le_rfl)
  have hχ := contDiff_gradient_coord p.1 hp_c2 j
  obtain ⟨M, hM⟩ := (isCompact_simplexFace K i).exists_bound_of_continuousOn
    hχ.continuous.continuousOn
  have hlp : MemLp (fun x ↦ (gradient p.1 x).ofLp j) 2
      ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) :=
    (MemLp.of_bound hχ.continuous.aestronglyMeasurable M
      ((ae_restrict_iff' (measurableSet_simplexFace K i)).mpr (.of_forall hM))).mono_exponent
      le_top
  exact (hlp.integrable_mul hm_tr).const_mul _

private lemma basisFun_dot_mul_eq (g n : Vec2) (c : ℝ) :
    ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, n⟫ * (g.ofLp 0 * c) +
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, n⟫ * (g.ofLp 1 * c) = c * ⟪g, n⟫ := by
  rw [inner_basisFun_eq 0 n, inner_basisFun_eq 1 n, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]
  ring

private lemma inner_gradient_localVem_poly_rhs (K : Tri2) (k : ℕ)
    (u : localVemSpace K k) (p : Module.polyFunSubmodule Vec2 k) (hp_c2 : ContDiff ℝ 2 p.1) :
    (∑ j : Fin 2, ∑ i : Fin 3,
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
          ∫ x in simplexFace K i, (gradient p.1 x).ofLp j *
            frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1]) =
      ∑ i : Fin 3, ∫ x in simplexFace K i,
        frontierExtFun K (vemLocalTrace K k u).1 x *
          ⟪gradient p.1 x, simplexOutwardNormal K i⟫ ∂μHE[1] := by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hc0 : (∫ x in simplexFace K i,
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
          ((gradient p.1 x).ofLp 0 * frontierExtFun K (vemLocalTrace K k u).1 x) ∂μHE[1]) =
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i, (gradient p.1 x).ofLp 0 *
          frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] :=
    integral_const_mul _ _
  have hc1 : (∫ x in simplexFace K i,
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
          ((gradient p.1 x).ofLp 1 * frontierExtFun K (vemLocalTrace K k u).1 x) ∂μHE[1]) =
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i, (gradient p.1 x).ofLp 1 *
          frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] :=
    integral_const_mul _ _
  have hsum : (∑ j : Fin 2,
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
          ∫ x in simplexFace K i, (gradient p.1 x).ofLp j *
            frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1]) =
      ∫ x in simplexFace K i,
        (⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
            ((gradient p.1 x).ofLp 0 * frontierExtFun K (vemLocalTrace K k u).1 x) +
          ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
            ((gradient p.1 x).ofLp 1 * frontierExtFun K (vemLocalTrace K k u).1 x)) ∂μHE[1] := by
    calc (∑ j : Fin 2,
          ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
            ∫ x in simplexFace K i, (gradient p.1 x).ofLp j *
              frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1])
        = (⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
            ∫ x in simplexFace K i, (gradient p.1 x).ofLp 0 *
              frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1]) +
          (⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
            ∫ x in simplexFace K i, (gradient p.1 x).ofLp 1 *
              frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1]) := Fin.sum_univ_two _
      _ = (∫ x in simplexFace K i,
            ⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
              ((gradient p.1 x).ofLp 0 *
                frontierExtFun K (vemLocalTrace K k u).1 x) ∂μHE[1]) +
          (∫ x in simplexFace K i,
            ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
              ((gradient p.1 x).ofLp 1 *
                frontierExtFun K (vemLocalTrace K k u).1 x) ∂μHE[1]) :=
          congrArg₂ (· + ·) hc0.symm hc1.symm
      _ = ∫ x in simplexFace K i,
            (⟪EuclideanSpace.basisFun (Fin 2) ℝ 0, simplexOutwardNormal K i⟫ *
                ((gradient p.1 x).ofLp 0 * frontierExtFun K (vemLocalTrace K k u).1 x) +
              ⟪EuclideanSpace.basisFun (Fin 2) ℝ 1, simplexOutwardNormal K i⟫ *
                ((gradient p.1 x).ofLp 1 *
                  frontierExtFun K (vemLocalTrace K k u).1 x)) ∂μHE[1] :=
          (integral_add (green_rhs_face_integrable K k u p hp_c2 i 0)
            (green_rhs_face_integrable K k u p hp_c2 i 1)).symm
  exact hsum.trans (setIntegral_congr_fun (measurableSet_simplexFace K i) fun x _ ↦
    basisFun_dot_mul_eq (gradient p.1 x) (simplexOutwardNormal K i) _)

/-- **Green's identity for local VEM functions** matching the right-hand side of `\eqref{s-i}`:
for every $\tilde{u} \in \tilde{V}_k(K)$ and $p \in P_k(K)$,
$(\nabla \tilde{u}, \nabla p)_K = -(\tilde{u}, \Delta p)_K +
\sum_{i=1}^3 \int_{e_i} \tilde{u} (\nabla p \cdot \mathbf{n}_i)\, d\mathcal{H}^1$. -/
theorem inner_gradient_localVem_poly_eq_green (K : Tri2) (k : ℕ)
    (u : localVemSpace K k) (p : Module.polyFunSubmodule Vec2 k) :
    ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ =
      -(∫ x in (hctOpen K : Set Vec2), TauCeti.W1p.value u.1 x * Δ p.1 x) +
        ∑ i : Fin 3, ∫ x in simplexFace K i,
          frontierExtFun K (vemLocalTrace K k u).1 x *
            ⟪gradient p.1 x, simplexOutwardNormal K i⟫ ∂μHE[1] := by
  have hp_c2 : ContDiff ℝ 2 p.1 := (analyticOnNhd_of_mem_polyFunSubmodule p.2).contDiff.of_le le_top
  have hsum : (∑ j : Fin 2, ∫ x in (hctOpen K : Set Vec2),
        (fderiv ℝ (fun y ↦ (gradient p.1 y).ofLp j) x (EuclideanSpace.basisFun (Fin 2) ℝ j) *
          TauCeti.W1p.value u.1 x +
          (gradient p.1 x).ofLp j *
            ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, TauCeti.W1p.gradient u.1 x⟫)) =
      ∑ j : Fin 2, ∑ i : Fin 3,
        ⟪EuclideanSpace.basisFun (Fin 2) ℝ j, simplexOutwardNormal K i⟫ *
          ∫ x in simplexFace K i, (gradient p.1 x).ofLp j *
            frontierExtFun K (vemLocalTrace K k u).1 x ∂μHE[1] :=
    Finset.sum_congr rfl fun j _ ↦ green_coord_identity K k u p hp_c2 j
  have heq := (inner_gradient_localVem_poly_lhs K k u p hp_c2).symm.trans
    (hsum.trans (inner_gradient_localVem_poly_rhs K k u p hp_c2))
  linarith

section StdH1ProjBuild

attribute [local irreducible] vemFrontierInt localVemGrad

private lemma localVemGrad_poly_add (K : Tri2) (k : ℕ) (p₁ p₂ : Module.polyFunSubmodule Vec2 k) :
    localVemGrad K k (polyToLocalVem K k (p₁ + p₂)) =
      localVemGrad K k (polyToLocalVem K k p₁) + localVemGrad K k (polyToLocalVem K k p₂) :=
  (congrArg (localVemGrad K k) ((polyToLocalVem K k).map_add p₁ p₂)).trans
    ((localVemGrad K k).map_add _ _)

private lemma localVemGrad_poly_smul (K : Tri2) (k : ℕ) (c : ℝ)
    (p : Module.polyFunSubmodule Vec2 k) :
    localVemGrad K k (polyToLocalVem K k (c • p)) =
      c • localVemGrad K k (polyToLocalVem K k p) :=
  (congrArg (localVemGrad K k) ((polyToLocalVem K k).map_smul c p)).trans
    ((localVemGrad K k).map_smul c _)

private lemma vemFrontierInt_poly_add (K : Tri2) (k : ℕ)
    (p₁ p₂ : Module.polyFunSubmodule Vec2 k) :
    vemFrontierInt K k (polyToLocalVem K k (p₁ + p₂)) =
      vemFrontierInt K k (polyToLocalVem K k p₁) + vemFrontierInt K k (polyToLocalVem K k p₂) :=
  (congrArg (vemFrontierInt K k) ((polyToLocalVem K k).map_add p₁ p₂)).trans
    ((vemFrontierInt K k).map_add _ _)

private lemma vemFrontierInt_poly_smul (K : Tri2) (k : ℕ) (c : ℝ)
    (p : Module.polyFunSubmodule Vec2 k) :
    vemFrontierInt K k (polyToLocalVem K k (c • p)) =
      c * vemFrontierInt K k (polyToLocalVem K k p) :=
  (congrArg (vemFrontierInt K k) ((polyToLocalVem K k).map_smul c p)).trans
    (((vemFrontierInt K k).map_smul c _).trans (smul_eq_mul c _))

private noncomputable def stdH1ProjForm (K : Tri2) (k : ℕ)
    (p q : Module.polyFunSubmodule Vec2 k) : ℝ :=
  ⟪localVemGrad K k (polyToLocalVem K k p), localVemGrad K k (polyToLocalVem K k q)⟫ +
    vemFrontierInt K k (polyToLocalVem K k p) * vemFrontierInt K k (polyToLocalVem K k q)

private lemma stdH1ProjForm_add_right (K : Tri2) (k : ℕ)
    (p q₁ q₂ : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjForm K k p (q₁ + q₂) = stdH1ProjForm K k p q₁ + stdH1ProjForm K k p q₂ := by
  dsimp only [stdH1ProjForm]
  have h1 := (congrArg (⟪localVemGrad K k (polyToLocalVem K k p), ·⟫)
    (localVemGrad_poly_add K k q₁ q₂)).trans (inner_add_right _ _ _)
  have h2 := (congrArg (vemFrontierInt K k (polyToLocalVem K k p) * ·)
    (vemFrontierInt_poly_add K k q₁ q₂)).trans (mul_add _ _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (by ring)

private lemma stdH1ProjForm_smul_right (K : Tri2) (k : ℕ) (c : ℝ)
    (p q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjForm K k p (c • q) = c * stdH1ProjForm K k p q := by
  dsimp only [stdH1ProjForm]
  have h1 := (congrArg (⟪localVemGrad K k (polyToLocalVem K k p), ·⟫)
    (localVemGrad_poly_smul K k c q)).trans (real_inner_smul_right _ _ _)
  have h2 := (congrArg (vemFrontierInt K k (polyToLocalVem K k p) * ·)
    (vemFrontierInt_poly_smul K k c q)).trans (mul_left_comm _ c _)
  exact (congrArg₂ (· + ·) h1 h2).trans (mul_add c _ _).symm

private lemma stdH1ProjForm_add_left (K : Tri2) (k : ℕ)
    (p₁ p₂ q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjForm K k (p₁ + p₂) q = stdH1ProjForm K k p₁ q + stdH1ProjForm K k p₂ q := by
  dsimp only [stdH1ProjForm]
  have h1 := (congrArg (⟪·, localVemGrad K k (polyToLocalVem K k q)⟫)
    (localVemGrad_poly_add K k p₁ p₂)).trans (inner_add_left _ _ _)
  have h2 := (congrArg (· * vemFrontierInt K k (polyToLocalVem K k q))
    (vemFrontierInt_poly_add K k p₁ p₂)).trans (add_mul _ _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (by ring)

private lemma stdH1ProjForm_smul_left (K : Tri2) (k : ℕ) (c : ℝ)
    (p q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjForm K k (c • p) q = c * stdH1ProjForm K k p q := by
  dsimp only [stdH1ProjForm]
  have h1 := (congrArg (⟪·, localVemGrad K k (polyToLocalVem K k q)⟫)
    (localVemGrad_poly_smul K k c p)).trans (real_inner_smul_left _ _ _)
  have h2 := (congrArg (· * vemFrontierInt K k (polyToLocalVem K k q))
    (vemFrontierInt_poly_smul K k c p)).trans (mul_assoc c _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (mul_add c _ _).symm

private noncomputable def stdH1ProjBilinear (K : Tri2) (k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ stdH1ProjForm K k p q
      map_add' := fun q₁ q₂ ↦ stdH1ProjForm_add_right K k p q₁ q₂
      map_smul' := fun c q ↦ (stdH1ProjForm_smul_right K k c p q).trans (smul_eq_mul c _).symm }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ stdH1ProjForm_add_left K k p₁ p₂ q
  map_smul' c p := LinearMap.ext fun q ↦
    (stdH1ProjForm_smul_left K k c p q).trans (smul_eq_mul c _).symm

private noncomputable def stdH1ProjRhsForm (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) : ℝ :=
  ⟪localVemGrad K k u, localVemGrad K k (polyToLocalVem K k q)⟫ +
    vemFrontierInt K k u * vemFrontierInt K k (polyToLocalVem K k q)

private lemma stdH1ProjRhsForm_add_right (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (q₁ q₂ : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhsForm K k u (q₁ + q₂) =
      stdH1ProjRhsForm K k u q₁ + stdH1ProjRhsForm K k u q₂ := by
  dsimp only [stdH1ProjRhsForm]
  have h1 := (congrArg (⟪localVemGrad K k u, ·⟫)
    (localVemGrad_poly_add K k q₁ q₂)).trans (inner_add_right _ _ _)
  have h2 := (congrArg (vemFrontierInt K k u * ·)
    (vemFrontierInt_poly_add K k q₁ q₂)).trans (mul_add _ _ _)
  exact (congrArg₂ (· + ·) h1 h2).trans (by ring)

private lemma stdH1ProjRhsForm_smul_right (K : Tri2) (k : ℕ) (c : ℝ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhsForm K k u (c • q) = c * stdH1ProjRhsForm K k u q := by
  dsimp only [stdH1ProjRhsForm]
  have h1 := (congrArg (⟪localVemGrad K k u, ·⟫)
    (localVemGrad_poly_smul K k c q)).trans (real_inner_smul_right _ _ _)
  have h2 := (congrArg (vemFrontierInt K k u * ·)
    (vemFrontierInt_poly_smul K k c q)).trans (mul_left_comm _ c _)
  exact (congrArg₂ (· + ·) h1 h2).trans (mul_add c _ _).symm

private lemma stdH1ProjRhsForm_add_left (K : Tri2) (k : ℕ) (u₁ u₂ : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhsForm K k (u₁ + u₂) q =
      stdH1ProjRhsForm K k u₁ q + stdH1ProjRhsForm K k u₂ q := by
  dsimp only [stdH1ProjRhsForm]
  have h1 := congrArg (⟪·, localVemGrad K k (polyToLocalVem K k q)⟫)
    ((localVemGrad K k).map_add u₁ u₂)
  have h2 := congrArg (· * vemFrontierInt K k (polyToLocalVem K k q))
    ((vemFrontierInt K k).map_add u₁ u₂)
  exact (congrArg₂ (· + ·) h1 h2).trans ((congrArg₂ (· + ·) (inner_add_left _ _ _)
    (add_mul _ _ _)).trans (by ring))

private lemma stdH1ProjRhsForm_smul_left (K : Tri2) (k : ℕ) (c : ℝ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhsForm K k (c • u) q = c * stdH1ProjRhsForm K k u q := by
  dsimp only [stdH1ProjRhsForm]
  have h1 := congrArg (⟪·, localVemGrad K k (polyToLocalVem K k q)⟫)
    ((localVemGrad K k).map_smul c u)
  have h2 := congrArg (· * vemFrontierInt K k (polyToLocalVem K k q))
    (((vemFrontierInt K k).map_smul c u).trans (smul_eq_mul c _))
  exact (congrArg₂ (· + ·) h1 h2).trans ((congrArg₂ (· + ·) (real_inner_smul_left _ _ _)
    (mul_assoc c _ _)).trans (mul_add c _ _).symm)

private noncomputable def stdH1ProjRhs (K : Tri2) (k : ℕ) :
    localVemSpace K k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun q ↦ stdH1ProjRhsForm K k u q
      map_add' := fun q₁ q₂ ↦ stdH1ProjRhsForm_add_right K k u q₁ q₂
      map_smul' := fun c q ↦ (stdH1ProjRhsForm_smul_right K k c u q).trans (smul_eq_mul c _).symm }
  map_add' u₁ u₂ := LinearMap.ext fun q ↦ stdH1ProjRhsForm_add_left K k u₁ u₂ q
  map_smul' c u := LinearMap.ext fun q ↦
    (stdH1ProjRhsForm_smul_left K k c u q).trans (smul_eq_mul c _).symm

private lemma stdH1ProjBilinear_apply (K : Tri2) (k : ℕ)
    (p q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjBilinear K k p q = stdH1ProjForm K k p q := rfl

private lemma stdH1ProjRhs_apply (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhs K k u q = stdH1ProjRhsForm K k u q := rfl

private lemma stdH1ProjBilinear_add_left (K : Tri2) (k : ℕ)
    (p₁ p₂ q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjBilinear K k (p₁ + p₂) q =
      stdH1ProjBilinear K k p₁ q + stdH1ProjBilinear K k p₂ q :=
  stdH1ProjForm_add_left K k p₁ p₂ q

private lemma stdH1ProjBilinear_smul_left (K : Tri2) (k : ℕ) (c : ℝ)
    (p q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjBilinear K k (c • p) q = c * stdH1ProjBilinear K k p q :=
  stdH1ProjForm_smul_left K k c p q

private lemma stdH1ProjRhs_add (K : Tri2) (k : ℕ) (u₁ u₂ : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhs K k (u₁ + u₂) q = stdH1ProjRhs K k u₁ q + stdH1ProjRhs K k u₂ q :=
  stdH1ProjRhsForm_add_left K k u₁ u₂ q

private lemma stdH1ProjRhs_smul (K : Tri2) (k : ℕ) (c : ℝ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjRhs K k (c • u) q = c * stdH1ProjRhs K k u q :=
  stdH1ProjRhsForm_smul_left K k c u q

private lemma stdH1ProjBilinear_definite (K : Tri2) (k : ℕ) :
    ∀ p : Module.polyFunSubmodule Vec2 k, p ≠ 0 → stdH1ProjBilinear K k p p ≠ 0 := by
  intro p hp h0
  rw [stdH1ProjBilinear_apply] at h0; dsimp only [stdH1ProjForm] at h0
  have h1 : 0 ≤ ⟪localVemGrad K k (polyToLocalVem K k p),
      localVemGrad K k (polyToLocalVem K k p)⟫ := real_inner_self_nonneg
  have h2 : 0 ≤ vemFrontierInt K k (polyToLocalVem K k p) *
      vemFrontierInt K k (polyToLocalVem K k p) := mul_self_nonneg _
  have hgrad : localVemGrad K k (polyToLocalVem K k p) = 0 :=
    inner_self_eq_zero.mp (le_antisymm (by linarith) h1)
  have hint : vemFrontierInt K k (polyToLocalVem K k p) = 0 :=
    mul_self_eq_zero.mp (le_antisymm (by linarith) h2)
  have hp_eq := polyFun_eq_const_of_gradient_polyToLocalVem_eq_zero K k p hgrad
  rw [hp_eq, vemFrontierInt_polyToLocalVem_const] at hint
  have hc0 := (mul_eq_zero.mp hint).resolve_left (hausdorffMeasure_frontier_pos K).ne'
  exact hp (hp_eq.trans (Subtype.ext (funext fun _ ↦ hc0)))

private lemma stdH1Proj_exU (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    ∃! p : Module.polyFunSubmodule Vec2 k,
      ∀ q : Module.polyFunSubmodule Vec2 k, stdH1ProjBilinear K k p q = stdH1ProjRhs K k u q :=
  existsUnique_bilinear_eq_of_definite (stdH1ProjBilinear K k)
    (stdH1ProjBilinear_definite K k) (stdH1ProjRhs K k u)

/-- **Standard VEM $H^1$-projection** $\Pi_h^1 : \tilde{V}_k(K) \to P_k(K)$ (`\label{s-i}`). -/
noncomputable def stdH1Proj (K : Tri2) (k : ℕ) :
    localVemSpace K k →ₗ[ℝ] Module.polyFunSubmodule Vec2 k where
  toFun u := (stdH1Proj_exU K k u).choose
  map_add' u₁ u₂ := ((stdH1Proj_exU K k (u₁ + u₂)).choose_spec.2
    ((stdH1Proj_exU K k u₁).choose + (stdH1Proj_exU K k u₂).choose) fun q ↦
      (stdH1ProjBilinear_add_left K k _ _ q).trans <|
        (congrArg₂ (· + ·) ((stdH1Proj_exU K k u₁).choose_spec.1 q)
          ((stdH1Proj_exU K k u₂).choose_spec.1 q)).trans (stdH1ProjRhs_add K k u₁ u₂ q).symm).symm
  map_smul' c u := ((stdH1Proj_exU K k (c • u)).choose_spec.2
    (c • (stdH1Proj_exU K k u).choose) fun q ↦
      (stdH1ProjBilinear_smul_left K k c _ q).trans <|
        (congrArg (c * ·) ((stdH1Proj_exU K k u).choose_spec.1 q)).trans
          (stdH1ProjRhs_smul K k c u q).symm).symm

private lemma stdH1Proj_bilinear_eq (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (q : Module.polyFunSubmodule Vec2 k) :
    stdH1ProjBilinear K k (stdH1Proj K k u) q = stdH1ProjRhs K k u q :=
  (stdH1Proj_exU K k u).choose_spec.1 q

attribute [local irreducible] stdH1Proj

theorem stdH1Proj_frontier_integral_eq (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    vemFrontierInt K k (polyToLocalVem K k (stdH1Proj K k u)) = vemFrontierInt K k u := by
  let q₀ : Module.polyFunSubmodule Vec2 k := ⟨fun _ ↦ 1, polyFun_const_mem k 1⟩
  have h := (stdH1ProjBilinear_apply K k (stdH1Proj K k u) q₀).symm.trans
    ((stdH1Proj_bilinear_eq K k u q₀).trans (stdH1ProjRhs_apply K k u q₀))
  dsimp only [stdH1ProjForm, stdH1ProjRhsForm] at h
  have hg0 : localVemGrad K k (polyToLocalVem K k q₀) = 0 := localVemGrad_polyToLocalVem_const K k 1
  have hf1 : vemFrontierInt K k (polyToLocalVem K k q₀) =
      (μHE[1] : Measure Vec2).real (frontier K.closedInterior) := by
    simpa only [mul_one] using vemFrontierInt_polyToLocalVem_const K k 1
  have hzero1 : ⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)),
      localVemGrad K k (polyToLocalVem K k q₀)⟫ = 0 :=
    (congrArg (⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)), ·⟫) hg0).trans
      (inner_zero_right _)
  have hzero2 : ⟪localVemGrad K k u, localVemGrad K k (polyToLocalVem K k q₀)⟫ = 0 :=
    (congrArg (⟪localVemGrad K k u, ·⟫) hg0).trans (inner_zero_right _)
  have hscaled : vemFrontierInt K k (polyToLocalVem K k (stdH1Proj K k u)) *
      (μHE[1] : Measure Vec2).real (frontier K.closedInterior) =
      vemFrontierInt K k u * (μHE[1] : Measure Vec2).real (frontier K.closedInterior) := by
    have hl : ⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)),
          localVemGrad K k (polyToLocalVem K k q₀)⟫ +
        vemFrontierInt K k (polyToLocalVem K k (stdH1Proj K k u)) *
          vemFrontierInt K k (polyToLocalVem K k q₀) =
        vemFrontierInt K k (polyToLocalVem K k (stdH1Proj K k u)) *
          (μHE[1] : Measure Vec2).real (frontier K.closedInterior) :=
      (congrArg₂ (· + ·) hzero1 (congrArg _ hf1)).trans (zero_add _)
    have hr : ⟪localVemGrad K k u, localVemGrad K k (polyToLocalVem K k q₀)⟫ +
          vemFrontierInt K k u * vemFrontierInt K k (polyToLocalVem K k q₀) =
        vemFrontierInt K k u * (μHE[1] : Measure Vec2).real (frontier K.closedInterior) :=
      (congrArg₂ (· + ·) hzero2 (congrArg _ hf1)).trans (zero_add _)
    exact hl.symm.trans (h.trans hr)
  exact mul_right_cancel₀ (hausdorffMeasure_frontier_pos K).ne' hscaled

/-- Boundary constant-moment condition in `\eqref{s-i}`:
$\langle \Pi_h^1 \tilde{u}, p \rangle_{\partial K} = \langle \tilde{u}, p \rangle_{\partial K}$
for all $p \in P_0(K)$. -/
theorem stdH1Proj_boundary_integral_eq (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (p : Module.polyFunSubmodule Vec2 0) :
    ∫ x in frontier K.closedInterior,
        frontierExtFun K (vemLocalTrace K k (polyToLocalVem K k (stdH1Proj K k u))).1 x *
          p.1 x ∂μHE[1] =
      ∫ x in frontier K.closedInterior,
        frontierExtFun K (vemLocalTrace K k u).1 x * p.1 x ∂μHE[1] := by
  simp_rw [polyFun_zero_const_eq p, integral_mul_const]
  exact congrArg (· * p.1 0)
    ((vemFrontierInt_apply K k _).symm.trans
      ((stdH1Proj_frontier_integral_eq K k u).trans (vemFrontierInt_apply K k u)))

/-- Interior gradient orthogonality of $\Pi_h^1$ (`\eqref{s-i}`):
$(\nabla \Pi_h^1 \tilde{u}, \nabla p)_K = (\nabla \tilde{u}, \nabla p)_K$ for all $p \in P_k(K)$.
-/
theorem stdH1Proj_grad_eq (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (p : Module.polyFunSubmodule Vec2 k) :
    ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
      TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ =
      ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ := by
  have h := (stdH1ProjBilinear_apply K k (stdH1Proj K k u) p).symm.trans
    ((stdH1Proj_bilinear_eq K k u p).trans (stdH1ProjRhs_apply K k u p))
  dsimp only [stdH1ProjForm, stdH1ProjRhsForm] at h
  have hf := congrArg (· * vemFrontierInt K k (polyToLocalVem K k p))
    (stdH1Proj_frontier_integral_eq K k u)
  have hgrad : ⟪localVemGrad K k (polyToLocalVem K k (stdH1Proj K k u)),
        localVemGrad K k (polyToLocalVem K k p)⟫ =
      ⟪localVemGrad K k u, localVemGrad K k (polyToLocalVem K k p)⟫ := by linarith
  exact ((congrArg₂ (⟪·, ·⟫) (localVemGrad_apply K k _).symm
    (localVemGrad_apply K k _).symm).trans hgrad).trans
    (congrArg₂ (⟪·, ·⟫) (localVemGrad_apply K k u) (localVemGrad_apply K k _))

/-- **Green's identity defining $\Pi_h^1$ (`\eqref{s-i}`)**:
$(\nabla \Pi_h^1 \tilde{u}, \nabla p)_K = -(\tilde{u}, \Delta p)_K +
\sum_{i=1}^3 \int_{e_i} \tilde{u} (\nabla p \cdot \mathbf{n}_i)\, d\mathcal{H}^1$. -/
theorem stdH1Proj_green_identity (K : Tri2) (k : ℕ) (u : localVemSpace K k)
    (p : Module.polyFunSubmodule Vec2 k) :
    ⟪TauCeti.W1p.gradient (polyToLocalVem K k (stdH1Proj K k u)).1,
      TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ =
      -(∫ x in (hctOpen K : Set Vec2), TauCeti.W1p.value u.1 x * Δ p.1 x) +
        ∑ i : Fin 3, ∫ x in simplexFace K i,
          frontierExtFun K (vemLocalTrace K k u).1 x *
            ⟪gradient p.1 x, simplexOutwardNormal K i⟫ ∂μHE[1] :=
  (stdH1Proj_grad_eq K k u p).trans (inner_gradient_localVem_poly_eq_green K k u p)

/-- Uniqueness characterization of $\Pi_h^1 \tilde{u} \in P_k(K)$ (`\eqref{s-i}`). -/
theorem existsUnique_stdH1Proj (K : Tri2) (k : ℕ) (u : localVemSpace K k) :
    ∃! q : Module.polyFunSubmodule Vec2 k,
      (∀ p : Module.polyFunSubmodule Vec2 k,
        ⟪TauCeti.W1p.gradient (polyToLocalVem K k q).1,
          TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫ =
        ⟪TauCeti.W1p.gradient u.1, TauCeti.W1p.gradient (polyToLocalVem K k p).1⟫) ∧
      (∀ p : Module.polyFunSubmodule Vec2 0,
        ∫ x in frontier K.closedInterior,
          frontierExtFun K (vemLocalTrace K k (polyToLocalVem K k q)).1 x * p.1 x ∂μHE[1] =
        ∫ x in frontier K.closedInterior,
          frontierExtFun K (vemLocalTrace K k u).1 x * p.1 x ∂μHE[1]) := by
  refine ⟨stdH1Proj K k u, ⟨stdH1Proj_grad_eq K k u, stdH1Proj_boundary_integral_eq K k u⟩, ?_⟩
  rintro q ⟨hq_grad, hq_bdry⟩
  refine (stdH1Proj_exU K k u).unique (fun p ↦ ?_) (fun p ↦ stdH1Proj_bilinear_eq K k u p)
  have h1 := hq_bdry ⟨fun _ ↦ 1, polyFun_const_mem 0 1⟩
  simp only [mul_one] at h1
  refine (stdH1ProjBilinear_apply K k q p).trans (Eq.trans ?_ (stdH1ProjRhs_apply K k u p).symm)
  dsimp only [stdH1ProjForm, stdH1ProjRhsForm]
  have h1' : vemFrontierInt K k (polyToLocalVem K k q) = vemFrontierInt K k u :=
    (vemFrontierInt_apply K k _).trans (h1.trans (vemFrontierInt_apply K k u).symm)
  have hg : ⟪localVemGrad K k (polyToLocalVem K k q),
        localVemGrad K k (polyToLocalVem K k p)⟫ =
      ⟪localVemGrad K k u, localVemGrad K k (polyToLocalVem K k p)⟫ :=
    ((congrArg₂ (⟪·, ·⟫) (localVemGrad_apply K k _) (localVemGrad_apply K k _)).trans
      (hq_grad p)).trans
      (congrArg₂ (⟪·, ·⟫) (localVemGrad_apply K k u).symm (localVemGrad_apply K k _).symm)
  exact congrArg₂ (· + ·) hg (congrArg (· * vemFrontierInt K k (polyToLocalVem K k p)) h1')

theorem stdH1Proj_polyToLocalVem (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    stdH1Proj K k (polyToLocalVem K k p) = p :=
  (existsUnique_stdH1Proj K k (polyToLocalVem K k p)).unique
    ⟨stdH1Proj_grad_eq K k _, stdH1Proj_boundary_integral_eq K k _⟩ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem stdH1Proj_polyToHctLocal (K : Tri2) (k : ℕ) (p : Module.polyFunSubmodule Vec2 k) :
    stdH1Proj K k ⟨hctLocalToW1p K k (polyToHctLocal K k p),
      polyToHctLocal_mem_localVemSpace K k p⟩ = p :=
  (congrArg (stdH1Proj K k) (Subtype.ext (coe_polyToLocalVem K k p).symm)).trans
    (stdH1Proj_polyToLocalVem K k p)

theorem surjective_stdH1Proj (K : Tri2) (k : ℕ) : Function.Surjective (stdH1Proj K k) :=
  fun p ↦ ⟨polyToLocalVem K k p, stdH1Proj_polyToLocalVem K k p⟩

/-- For $k = 1$, $\Pi_h^1 : \tilde{V}_1(K) \to P_1(K)$ is a linear isomorphism. -/
noncomputable def stdH1ProjOneEquiv (K : Tri2) :
    localVemSpace K 1 ≃ₗ[ℝ] Module.polyFunSubmodule Vec2 1 :=
  (localVemSpaceOneEquiv K).symm

theorem stdH1ProjOneEquiv_apply (K : Tri2) (u : localVemSpace K 1) :
    stdH1ProjOneEquiv K u = stdH1Proj K 1 u := by
  obtain ⟨p, hp⟩ := localVemSpace_one_eq_poly K u; rw [hp]
  exact ((localVemSpaceOneEquiv K).symm_apply_apply p).trans (stdH1Proj_polyToLocalVem K 1 p).symm

end StdH1ProjBuild

attribute [local irreducible] stdH1Proj vemFrontierInt localVemGrad

/-- Exact local kernel dimension $\dim \ker \Pi_h^1 = k - 1$ on $\tilde{V}_k(K)$ (`k ≥ 1`). -/
theorem finrank_ker_stdH1Proj (K : Tri2) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.ker (stdH1Proj K k)) = k - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (V := localVemSpace K k) (V₂ := Module.polyFunSubmodule Vec2 k) (stdH1Proj K k)
  have hrange : Module.finrank ℝ (LinearMap.range (stdH1Proj K k)) =
      Module.finrank ℝ (Module.polyFunSubmodule Vec2 k) :=
    (congrArg (fun S : Submodule ℝ (Module.polyFunSubmodule Vec2 k) ↦ Module.finrank ℝ S)
      (LinearMap.range_eq_top.mpr (surjective_stdH1Proj K k))).trans
      (finrank_top ℝ (Module.polyFunSubmodule Vec2 k))
  have hsum := ((congrArg (· + Module.finrank ℝ (LinearMap.ker (stdH1Proj K k)))
    hrange).symm.trans h).trans (finrank_localVemSpace_eq_poly_add K hk)
  omega

/-- For every $k \ge 2$, $\Pi_h^1 : \tilde{V}_k(K) \to P_k(K)$ is not injective. -/
theorem not_injective_stdH1Proj_of_two_le (K : Tri2) {k : ℕ} (hk : 2 ≤ k) :
    ¬ Function.Injective (stdH1Proj K k) := by
  rw [← LinearMap.ker_eq_bot (M := localVemSpace K k) (M₂ := Module.polyFunSubmodule Vec2 k)]
  intro hbot
  have h0 := finrank_ker_stdH1Proj K (by omega : 1 ≤ k)
  rw [hbot, finrank_bot] at h0; omega

private lemma eq_zero_of_gradient_eq_zero_of_vemFrontierInt_eq_zero (K : Tri2) (k : ℕ)
    (u : localVemSpace K k) (hgrad : localVemGrad K k u = 0)
    (hint : vemFrontierInt K k u = 0) : u = 0 := by
  have hgrad' : TauCeti.W1p.gradient u.1 = 0 := by rwa [← localVemGrad_apply K k]
  obtain ⟨c, hae⟩ := TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (isPreconnected_hctOpen K) hgrad'
  have htr : hctFrontierTrace K u.1 =
      boundaryPolyToL2 K k (boundaryPolyOfPolyFun K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩) := by
    apply Lp.ext
    refine (hctFrontierTrace_ae_eq_of_continuousOn K continuousOn_const hae).trans
      (EventuallyEq.trans ?_ (coeFn_boundaryPolyToL2_ae K k _).symm)
    rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact .of_forall fun x hx ↦ by
      rw [frontierExtFun_apply_of_mem K _ hx, boundaryPolyOfPolyFun_apply]
  have htrace_eq : vemLocalTrace K k u =
      boundaryPolyOfPolyFun K k ⟨fun _ ↦ c, polyFun_const_mem k c⟩ :=
    boundaryPolyToL2_injective K k ((boundaryPolyToL2_vemLocalTrace K k u).trans htr)
  have hint_c := vemFrontierInt_const_trace K k u c htrace_eq
  have hc0 := (mul_eq_zero.mp (hint_c.symm.trans hint)).resolve_left
    (hausdorffMeasure_frontier_pos K).ne'
  have hval0 : TauCeti.W1p.value u.1 = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr (by
    filter_upwards [hae] with x hx; rw [hx, hc0]; rfl)
  exact Subtype.ext (TauCeti.W1p.ext_value
    (hval0.trans ((TauCeti.W1p.valueL_apply 0).symm.trans (map_zero TauCeti.W1p.valueL)).symm))

/-- Zero-energy nonconstant local VEM mode for every $k \ge 2$:
$\exists \tilde{u} \in \tilde{V}_k(K)$ nonconstant such that $\Pi_h^1 \tilde{u} = 0$. -/
theorem exists_nonconst_localVemSpace_stdH1Proj_eq_zero (K : Tri2) {k : ℕ} (hk : 2 ≤ k) :
    ∃ u : localVemSpace K k, u ≠ 0 ∧ TauCeti.W1p.gradient u.1 ≠ 0 ∧ stdH1Proj K k u = 0 := by
  have hker : LinearMap.ker (stdH1Proj K k) ≠ ⊥ := fun hbot ↦
    not_injective_stdH1Proj_of_two_le K hk
      ((LinearMap.ker_eq_bot
        (M := localVemSpace K k) (M₂ := Module.polyFunSubmodule Vec2 k)).mp hbot)
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hu_ker
  refine ⟨u, hu_ne, fun hgrad ↦ hu_ne ?_, hu_ker⟩
  have h1 := stdH1Proj_frontier_integral_eq K k u
  have h0 : vemFrontierInt K k (polyToLocalVem K k (stdH1Proj K k u)) = 0 :=
    (congrArg (fun p ↦ vemFrontierInt K k (polyToLocalVem K k p)) hu_ker).trans
      ((congrArg (vemFrontierInt K k) (map_zero (polyToLocalVem K k))).trans
        (map_zero (vemFrontierInt K k)))
  exact eq_zero_of_gradient_eq_zero_of_vemFrontierInt_eq_zero K k u
    ((localVemGrad_apply K k u).trans hgrad) (h1.symm.trans h0)

/-- Global dimension deficit (`\eqref{V-h}`): for every conforming mesh and every $k \ge 2$, any
linear projection from $\tilde{V}_h$ into $S_h^k(\mathcal{T}_h) \cap H^1_0(\Omega)$ has a
nontrivial kernel. -/
theorem exists_ne_zero_ker_conforming_proj_of_two_le {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ} (hk : 2 ≤ k)
    (P : globalVemSpace hmesh k →ₗ[ℝ] lagrangeZeroSpace hmesh k) :
    ∃ u : globalVemSpace hmesh k, u ≠ 0 ∧ P u = 0 := by
  have hnot : ¬ Function.Injective P := fun hinj ↦
    (finrank_lagrangeZeroSpace_lt_globalVemSpace_of_two_le hmesh hk).not_ge
      (LinearMap.finrank_le_finrank_of_injective hinj)
  by_contra hnone; apply hnot; rw [injective_iff_map_eq_zero]; intro u hu
  by_contra hne; exact hnone ⟨u, hne, hu⟩

end StandardH1Projection

end Papers.arxiv_2309_09660

end
