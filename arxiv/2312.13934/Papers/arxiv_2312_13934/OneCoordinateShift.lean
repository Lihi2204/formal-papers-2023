module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v2,
   https://arxiv.org/abs/2312.13934v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.GeneralizedShifts
public import Papers.arxiv_2312_13934.SalasShift

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# One-Coordinate Lattice Shifts and Diagonal Fiber Decompositions

This module formalizes Section 5 of `arXiv:2312.13934v2`: Theorem `\label{onecoord}` establishing
topological mixing (and hence weak mixing and hypercyclicity) for bounded backward shifts on
$G_\infty$ ($\mathbb{N} \times \mathbb{N}$) and $\tilde{G}_\infty$ ($\mathbb{N} \times \mathbb{Z}$)
whose weights depend on one coordinate only, all proved under standard Lean axioms. (The
Section 5 Remark on general-weight fibers and bilateral $\mathbb{Z} \times \mathbb{Z}$ shifts is
formalized in `Papers/arxiv_2312_13934/OneCoordinateRemarks.lean`.)

## Main declarations

- **Diagonal fiber decomposition engines**:
  `weightedLpFiberDecompEquiv`, `weightedC0FiberDecompEquiv`, `halfDiagEquiv`.
- **One-coordinate diagonal fiber equivalences & conjugation**:
  `unrootedHalfDiagEquivLp`, `unrootedHalfDiagEquivC0`,
  `unrootedHalfDiagEquivLp_conj`, `unrootedHalfDiagEquivC0_conj`.
- **Boundedness equivalences (`main.tex`, lines 905–910)**:
  `oneCoord_exists_backwardShift_rootedQuarter_lp_iff`,
  `oneCoord_exists_backwardShift_unrootedHalf_lp_iff`,
  `oneCoord_exists_backwardShift_rootedQuarter_c0_iff`,
  `oneCoord_exists_backwardShift_unrootedHalf_c0_iff`.
- **Theorem `\label{onecoord}` and dynamical corollaries**:
  `unrootedHalf_isTopologicallyMixing_of_fstCoord_lp`,
  `unrootedHalf_isTopologicallyMixing_of_fstCoord_c0`,
  `rootedQuarter_isTopologicallyMixing_of_fstCoord_lp`,
  `rootedQuarter_isTopologicallyMixing_of_sndCoord_lp`,
  `rootedQuarter_isTopologicallyMixing_of_oneCoord_lp`,
  `rootedQuarter_isTopologicallyMixing_of_fstCoord_c0`,
  `rootedQuarter_isTopologicallyMixing_of_sndCoord_c0`,
  `rootedQuarter_isTopologicallyMixing_of_oneCoord_c0`,
  plus weak-mixing and hypercyclicity corollaries and `3^i` concrete witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v2`, Section 2 Theorem
`\label{onecoord}` and Section 5 Proof of Theorem `\label{onecoord}`, lines 488–496 and 901–946).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Generic fiber and reindexing isometric equivalences -/

section FiberEngines

private lemma memℓp_comp_equiv {V W : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : V ≃ W)
    (g : lp (fun _ : W ↦ ℂ) p) : Memℓp (fun v : V ↦ g (e v)) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memℓp_infty ⟨‖g‖, ?_⟩
    rintro _ ⟨v, rfl⟩; exact lp.norm_apply_le_norm hp0 g (e v)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine memℓp_gen' (C := ‖g‖ ^ p.toReal) fun s ↦ ?_
    have hmap : ∑ v ∈ s, ‖g (e v)‖ ^ p.toReal =
        ∑ w ∈ s.map e.toEmbedding, ‖g w‖ ^ p.toReal := by rw [Finset.sum_map]; rfl
    rw [hmap]; exact lp.sum_rpow_le_norm_rpow hp_pos g _

private lemma norm_comp_equiv_le {V W : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : V ≃ W)
    (g : lp (fun _ : W ↦ ℂ) p) :
    ‖(⟨fun v : V ↦ g (e v), memℓp_comp_equiv e g⟩ : lp (fun _ : V ↦ ℂ) p)‖ ≤ ‖g‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact lp.norm_le_of_forall_le (norm_nonneg g) fun v ↦ lp.norm_apply_le_norm hp0 g (e v)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg g) fun s ↦ ?_
    have hmap : ∑ v ∈ s, ‖g (e v)‖ ^ p.toReal =
        ∑ w ∈ s.map e.toEmbedding, ‖g w‖ ^ p.toReal := by rw [Finset.sum_map]; rfl
    change ∑ v ∈ s, ‖g (e v)‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal
    rw [hmap]; exact lp.sum_rpow_le_norm_rpow hp_pos g _

private noncomputable def lpCongr {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V) :
    lp (fun _ : W ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : V ↦ ℂ) p where
  toFun g := ⟨fun v ↦ g (e.symm v), memℓp_comp_equiv e.symm g⟩
  invFun f := ⟨fun w ↦ f (e w), memℓp_comp_equiv e f⟩
  left_inv g := lp.ext (funext fun w ↦ congrArg g (e.symm_apply_apply w))
  right_inv f := lp.ext (funext fun v ↦ congrArg f (e.apply_symm_apply v))
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' g := le_antisymm (norm_comp_equiv_le e.symm g) <| by
    have h := norm_comp_equiv_le e ⟨fun v ↦ g (e.symm v), memℓp_comp_equiv e.symm g⟩
    have heq : (⟨fun w ↦ g (e.symm (e w)),
        memℓp_comp_equiv e ⟨fun v ↦ g (e.symm v), memℓp_comp_equiv e.symm g⟩⟩ :
        lp (fun _ : W ↦ ℂ) p) = g :=
      lp.ext (funext fun w ↦ congrArg g (e.symm_apply_apply w))
    rwa [heq] at h

private noncomputable def lpSlice {ι₁ ι₂ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : ι₁ × ι₂ ↦ ℂ) p) (k : ι₁) : lp (fun _ : ι₂ ↦ ℂ) p :=
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  ⟨fun i ↦ g (k, i), memℓp_gen' (C := ‖g‖ ^ p.toReal) fun t ↦ by
    have hmap : ∑ i ∈ t, ‖g (k, i)‖ ^ p.toReal =
        ∑ q ∈ t.map ⟨fun i ↦ (k, i), fun _ _ h ↦ (Prod.mk.inj h).2⟩, ‖g q‖ ^ p.toReal := by
      rw [Finset.sum_map]; rfl
    rw [hmap]; exact lp.sum_rpow_le_norm_rpow hp_pos g _⟩

private lemma sum_lpSlice_rpow_le {ι₁ ι₂ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : ι₁ × ι₂ ↦ ℂ) p) (s₁ : Finset ι₁) :
    ∑ k ∈ s₁, ‖lpSlice hp g k‖ ^ p.toReal ≤ ‖g‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hlim : Filter.Tendsto
      (fun t : Finset ι₂ ↦ ∑ k ∈ s₁, ∑ i ∈ t, ‖g (k, i)‖ ^ p.toReal)
      Filter.atTop (nhds (∑ k ∈ s₁, ‖lpSlice hp g k‖ ^ p.toReal)) :=
    tendsto_finsetSum s₁ fun k _ ↦ lp.hasSum_norm hp_pos (lpSlice hp g k)
  refine le_of_tendsto' hlim fun t ↦ ?_
  rw [← Finset.sum_product']
  exact lp.sum_rpow_le_norm_rpow hp_pos g (s₁ ×ˢ t)

private lemma sum_uncurry_rpow_le {ι₁ ι₂ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (G : lp (fun _ : ι₁ ↦ lp (fun _ : ι₂ ↦ ℂ) p) p) (s : Finset (ι₁ × ι₂)) :
    ∑ q ∈ s, ‖G q.1 q.2‖ ^ p.toReal ≤ ‖G‖ ^ p.toReal := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let s₁ : Finset ι₁ := s.image Prod.fst
  let s₂ : Finset ι₂ := s.image Prod.snd
  have hsub : s ⊆ s₁ ×ˢ s₂ := fun q hq ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
  calc ∑ q ∈ s, ‖G q.1 q.2‖ ^ p.toReal
      ≤ ∑ q ∈ s₁ ×ˢ s₂, ‖G q.1 q.2‖ ^ p.toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ s₁, ∑ i ∈ s₂, ‖G k i‖ ^ p.toReal :=
        Finset.sum_product s₁ s₂ (fun q : ι₁ × ι₂ ↦ ‖G q.1 q.2‖ ^ p.toReal)
    _ ≤ ∑ k ∈ s₁, ‖G k‖ ^ p.toReal :=
        Finset.sum_le_sum fun k _ ↦ lp.sum_rpow_le_norm_rpow hp_pos (G k) s₂
    _ ≤ ‖G‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp_pos G s₁

private noncomputable def lpCurryEquiv {ι₁ ι₂ : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    lp (fun _ : ι₁ × ι₂ ↦ ℂ) p ≃ₗᵢ[ℂ] lp (fun _ : ι₁ ↦ lp (fun _ : ι₂ ↦ ℂ) p) p :=
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  { toFun := fun g ↦ ⟨fun k ↦ lpSlice hp g k, memℓp_gen' (sum_lpSlice_rpow_le hp g)⟩
    invFun := fun G ↦ ⟨fun q ↦ G q.1 q.2, memℓp_gen' (sum_uncurry_rpow_le hp G)⟩
    left_inv := fun _ ↦ lp.ext rfl
    right_inv := fun _ ↦ lp.ext (funext fun _ ↦ lp.ext rfl)
    map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ lp.ext rfl)
    map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ lp.ext rfl)
    norm_map' := fun g ↦ le_antisymm
      (lp.norm_le_of_forall_sum_le hp_pos (norm_nonneg g) (sum_lpSlice_rpow_le hp g))
      (lp.norm_le_of_forall_sum_le hp_pos
        (norm_nonneg (⟨fun k ↦ lpSlice hp g k, memℓp_gen' (sum_lpSlice_rpow_le hp g)⟩ :
          lp (fun _ : ι₁ ↦ lp (fun _ : ι₂ ↦ ℂ) p) p))
        (sum_uncurry_rpow_le hp ⟨fun k ↦ lpSlice hp g k, memℓp_gen' (sum_lpSlice_rpow_le hp g)⟩)) }

private lemma lpCongr_apply {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V)
    (g : lp (fun _ : W ↦ ℂ) p) (v : V) : lpCongr p e g v = g (e.symm v) := rfl

private lemma lpCongr_symm_apply {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V)
    (f : lp (fun _ : V ↦ ℂ) p) (w : W) : (lpCongr p e).symm f w = f (e w) := rfl

private lemma lpCurryEquiv_apply {ι₁ ι₂ : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (g : lp (fun _ : ι₁ × ι₂ ↦ ℂ) p) (k : ι₁) (i : ι₂) :
    lpCurryEquiv p hp g k i = g (k, i) := rfl

private lemma lpCurryEquiv_symm_apply {ι₁ ι₂ : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (G : lp (fun _ : ι₁ ↦ lp (fun _ : ι₂ ↦ ℂ) p) p) (q : ι₁ × ι₂) :
    (lpCurryEquiv p hp).symm G q = G q.1 q.2 := rfl

private lemma memℓp_mapFiber {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    {p : ℝ≥0∞} (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) (F : lp Y₁ p) : Memℓp (fun k ↦ e k (F k)) p :=
  (lp.memℓp F).mono' fun k ↦ ((e k).norm_map (F k)).le

private noncomputable def lpMapFiberEquiv {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) :
    lp Y₁ p ≃ₗᵢ[ℂ] lp Y₂ p where
  toFun F := ⟨fun k ↦ e k (F k), memℓp_mapFiber e F⟩
  invFun G := ⟨fun k ↦ (e k).symm (G k), memℓp_mapFiber (fun k ↦ (e k).symm) G⟩
  left_inv F := lp.ext (funext fun k ↦ (e k).symm_apply_apply (F k))
  right_inv G := lp.ext (funext fun k ↦ (e k).apply_symm_apply (G k))
  map_add' F₁ F₂ := lp.ext (funext fun k ↦ map_add (e k) (F₁ k) (F₂ k))
  map_smul' c F := lp.ext (funext fun k ↦ map_smul (e k) c (F k))
  norm_map' F := by
    let G : lp Y₂ p := ⟨fun k ↦ e k (F k), memℓp_mapFiber e F⟩
    change ‖G‖ = ‖F‖
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · refine le_antisymm
        (lp.norm_le_of_forall_le (norm_nonneg F) fun k ↦ by
          change ‖e k (F k)‖ ≤ ‖F‖; rw [(e k).norm_map]; exact lp.norm_apply_le_norm hp0 F k)
        (lp.norm_le_of_forall_le (norm_nonneg G) fun k ↦ by
          rw [← (e k).norm_map]; exact lp.norm_apply_le_norm hp0 G k)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      refine (Real.rpow_left_inj (norm_nonneg G) (norm_nonneg F) hp_pos.ne').mp ?_
      rw [lp.norm_rpow_eq_tsum hp_pos G, lp.norm_rpow_eq_tsum hp_pos F]
      refine tsum_congr fun k ↦ ?_
      change ‖e k (F k)‖ ^ p.toReal = ‖F k‖ ^ p.toReal; rw [(e k).norm_map]

private lemma lpMapFiberEquiv_apply {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) (F : lp Y₁ p) (k : ι) :
    lpMapFiberEquiv p e F k = e k (F k) := rfl

private lemma lpMapFiberEquiv_symm_apply {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) (G : lp Y₂ p) (k : ι) :
    (lpMapFiberEquiv p e).symm G k = (e k).symm (G k) := rfl

private noncomputable def c0MapFiberEquiv {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) :
    C0DirectSum ℂ Y₁ ≃ₗᵢ[ℂ] C0DirectSum ℂ Y₂ where
  toFun F := C0DirectSum.mk (fun k ↦ e k (F k)) <| by
    simpa only [(e _).norm_map] using F.tendsto_norm_cofinite
  invFun G := C0DirectSum.mk (fun k ↦ (e k).symm (G k)) <| by
    simpa only [(e _).symm.norm_map] using G.tendsto_norm_cofinite
  left_inv F := by ext k; exact (e k).symm_apply_apply (F k)
  right_inv G := by ext k; exact (e k).apply_symm_apply (G k)
  map_add' F₁ F₂ := by ext k; exact map_add (e k) (F₁ k) (F₂ k)
  map_smul' c F := by ext k; exact map_smul (e k) c (F k)
  norm_map' F := by
    let G : C0DirectSum ℂ Y₂ := C0DirectSum.mk (fun k ↦ e k (F k)) <| by
      simpa only [(e _).norm_map] using F.tendsto_norm_cofinite
    change ‖G‖ = ‖F‖
    simp only [G, C0DirectSum.norm_def, (e _).norm_map]

private lemma c0MapFiberEquiv_apply {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) (F : C0DirectSum ℂ Y₁) (k : ι) :
    c0MapFiberEquiv e F k = e k (F k) := rfl

private lemma c0MapFiberEquiv_symm_apply {ι : Type*} {Y₁ Y₂ : ι → Type*}
    [∀ k, NormedAddCommGroup (Y₁ k)] [∀ k, NormedSpace ℂ (Y₁ k)]
    [∀ k, NormedAddCommGroup (Y₂ k)] [∀ k, NormedSpace ℂ (Y₂ k)]
    (e : ∀ k, Y₁ k ≃ₗᵢ[ℂ] Y₂ k) (G : C0DirectSum ℂ Y₂) (k : ι) :
    (c0MapFiberEquiv e).symm G k = (e k).symm (G k) := rfl

/-- Fiber decomposition isometric linear equivalence
`WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun k ↦ WeightedLp (μF k) (hμF k) p) p` along a bijection
`φ : ℤ × I ≃ V` with `μ (φ (k, i)) = μF k i`. -/
noncomputable def weightedLpFiberDecompEquiv {I V : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (_hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i) :
    WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun k : ℤ ↦ WeightedLp (μF k) (hμF k) p) p :=
  (toUnweightedLpEquiv (μ := μ) (hμ := hμ) (p := p)).trans <|
    (lpCongr p φ).symm.trans <|
      (lpCurryEquiv p hp).trans <|
        lpMapFiberEquiv p fun k ↦
          (toUnweightedLpEquiv (μ := μF k) (hμ := hμF k) (p := p)).symm

/-- Pointwise forward evaluation of `weightedLpFiberDecompEquiv`. -/
lemma weightedLpFiberDecompEquiv_apply {I V : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i) (f : WeightedLp μ hμ p) (k : ℤ) (i : I) :
    weightedLpFiberDecompEquiv p hp φ μ hμ μF hμF hμ_eq f k i = f (φ (k, i)) := by
  simp only [weightedLpFiberDecompEquiv, LinearIsometryEquiv.trans_apply,
    lpMapFiberEquiv_apply, toUnweightedLpEquiv_symm_apply, lpCurryEquiv_apply,
    lpCongr_symm_apply, toUnweightedLpEquiv_apply, hμ_eq k i, inv_mul_cancel_left₀ (hμF k i)]

/-- Pointwise inverse evaluation of `weightedLpFiberDecompEquiv`. -/
lemma weightedLpFiberDecompEquiv_symm_apply {I V : Type*}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i)
    (F : lp (fun k : ℤ ↦ WeightedLp (μF k) (hμF k) p) p) (v : V) :
    (weightedLpFiberDecompEquiv p hp φ μ hμ μF hμF hμ_eq).symm F v =
      F (φ.symm v).1 (φ.symm v).2 := by
  simp only [weightedLpFiberDecompEquiv, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
    toUnweightedLpEquiv_symm_apply, lpCongr_apply, lpCurryEquiv_symm_apply,
    lpMapFiberEquiv_symm_apply, toUnweightedLpEquiv_apply,
    ← hμ_eq (φ.symm v).1 (φ.symm v).2, Prod.mk.eta, φ.apply_symm_apply,
    inv_mul_cancel_left₀ (hμ v)]

/-- Fiber decomposition isometric linear equivalence
`WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun k ↦ WeightedC0 (μF k) (hμF k))`
along a bijection `φ : ℤ × I ≃ V` with `μ (φ (k, i)) = μF k i`. -/
noncomputable def weightedC0FiberDecompEquiv {I V : Type*} (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (_hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i) :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun k : ℤ ↦ WeightedC0 (μF k) (hμF k)) :=
  (WeightedC0.toC0DirectSumEquiv (μ := μ) (hμ := hμ)).trans <|
    (C0DirectSum.congr (𝕜 := ℂ) (X := fun _ : V ↦ ℂ) φ).symm.trans <|
      (C0DirectSum.curryEquiv (𝕜 := ℂ) (fun _ : ℤ × I ↦ ℂ)).trans <|
        c0MapFiberEquiv fun k ↦
          (WeightedC0.toC0DirectSumEquiv (μ := μF k) (hμ := hμF k)).symm

/-- Pointwise forward evaluation of `weightedC0FiberDecompEquiv`. -/
lemma weightedC0FiberDecompEquiv_apply {I V : Type*} (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i) (f : WeightedC0 μ hμ) (k : ℤ) (i : I) :
    weightedC0FiberDecompEquiv φ μ hμ μF hμF hμ_eq f k i = f (φ (k, i)) := by
  simp only [weightedC0FiberDecompEquiv, LinearIsometryEquiv.trans_apply,
    c0MapFiberEquiv_apply, WeightedC0.toC0DirectSumEquiv_symm_apply,
    C0DirectSum.curryEquiv_apply_apply, C0DirectSum.congr_symm_apply,
    WeightedC0.toC0DirectSumEquiv_apply, hμ_eq k i, inv_mul_cancel_left₀ (hμF k i)]

/-- Pointwise inverse evaluation of `weightedC0FiberDecompEquiv`. -/
lemma weightedC0FiberDecompEquiv_symm_apply {I V : Type*} (φ : ℤ × I ≃ V)
    (μ : V → ℂ) (hμ : ∀ v, μ v ≠ 0) (μF : ℤ → I → ℂ) (hμF : ∀ k i, μF k i ≠ 0)
    (hμ_eq : ∀ k i, μ (φ (k, i)) = μF k i)
    (F : C0DirectSum ℂ (fun k : ℤ ↦ WeightedC0 (μF k) (hμF k))) (v : V) :
    (weightedC0FiberDecompEquiv φ μ hμ μF hμF hμ_eq).symm F v =
      F (φ.symm v).1 (φ.symm v).2 := by
  simp only [weightedC0FiberDecompEquiv, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
    WeightedC0.toC0DirectSumEquiv_symm_apply]
  have hval : C0DirectSum.congr (𝕜 := ℂ) (X := fun _ : V ↦ ℂ) φ
      ((C0DirectSum.curryEquiv (𝕜 := ℂ) (fun _ : ℤ × I ↦ ℂ)).symm
        ((c0MapFiberEquiv fun k ↦
          (WeightedC0.toC0DirectSumEquiv (μ := μF k) (hμ := hμF k)).symm).symm F)) v =
      μF (φ.symm v).1 (φ.symm v).2 * F (φ.symm v).1 (φ.symm v).2 := by
    have hv : v = φ (φ.symm v) := (φ.apply_symm_apply v).symm
    conv_lhs => rw [hv]
    rw [C0DirectSum.congr_apply_self, C0DirectSum.curryEquiv_symm_apply,
      c0MapFiberEquiv_symm_apply, LinearIsometryEquiv.symm_symm,
      WeightedC0.toC0DirectSumEquiv_apply]
  rw [hval, ← hμ_eq (φ.symm v).1 (φ.symm v).2, Prod.mk.eta, φ.apply_symm_apply,
    inv_mul_cancel_left₀ (hμ v)]

private noncomputable def weightedLpReindex {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (_hμ_eq : ∀ w, μV (e w) = μW w) :
    WeightedLp μW hμW p ≃ₗᵢ[ℂ] WeightedLp μV hμV p :=
  (toUnweightedLpEquiv (μ := μW) (hμ := hμW) (p := p)).trans <|
    (lpCongr p e).trans (toUnweightedLpEquiv (μ := μV) (hμ := hμV) (p := p)).symm

private lemma weightedLpReindex_apply {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (hμ_eq : ∀ w, μV (e w) = μW w) (g : WeightedLp μW hμW p) (v : V) :
    weightedLpReindex p e μV hμV μW hμW hμ_eq g v = g (e.symm v) := by
  simp only [weightedLpReindex, LinearIsometryEquiv.trans_apply,
    toUnweightedLpEquiv_symm_apply, lpCongr_apply, toUnweightedLpEquiv_apply,
    ← hμ_eq (e.symm v), e.apply_symm_apply, inv_mul_cancel_left₀ (hμV v)]

private lemma weightedLpReindex_symm_apply {V W : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (hμ_eq : ∀ w, μV (e w) = μW w) (f : WeightedLp μV hμV p) (w : W) :
    (weightedLpReindex p e μV hμV μW hμW hμ_eq).symm f w = f (e w) := by
  simp only [weightedLpReindex, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, toUnweightedLpEquiv_symm_apply, lpCongr_symm_apply,
    toUnweightedLpEquiv_apply, hμ_eq w, inv_mul_cancel_left₀ (hμW w)]

private noncomputable def weightedC0Reindex {V W : Type*} (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (_hμ_eq : ∀ w, μV (e w) = μW w) :
    WeightedC0 μW hμW ≃ₗᵢ[ℂ] WeightedC0 μV hμV :=
  (WeightedC0.toC0DirectSumEquiv (μ := μW) (hμ := hμW)).trans <|
    (C0DirectSum.congr (𝕜 := ℂ) (X := fun _ : V ↦ ℂ) e).trans
      (WeightedC0.toC0DirectSumEquiv (μ := μV) (hμ := hμV)).symm

private lemma weightedC0Reindex_apply {V W : Type*} (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (hμ_eq : ∀ w, μV (e w) = μW w) (g : WeightedC0 μW hμW) (v : V) :
    weightedC0Reindex e μV hμV μW hμW hμ_eq g v = g (e.symm v) := by
  simp only [weightedC0Reindex, LinearIsometryEquiv.trans_apply,
    WeightedC0.toC0DirectSumEquiv_symm_apply]
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  have hval : C0DirectSum.congr (𝕜 := ℂ) (X := fun _ : V ↦ ℂ) e
      (WeightedC0.toC0DirectSumEquiv g) v = μW (e.symm v) * g (e.symm v) := by
    conv_lhs => rw [hv]
    rw [C0DirectSum.congr_apply_self, WeightedC0.toC0DirectSumEquiv_apply]
  rw [hval, ← hμ_eq (e.symm v), e.apply_symm_apply, inv_mul_cancel_left₀ (hμV v)]

private lemma weightedC0Reindex_symm_apply {V W : Type*} (e : W ≃ V)
    (μV : V → ℂ) (hμV : ∀ v, μV v ≠ 0) (μW : W → ℂ) (hμW : ∀ w, μW w ≠ 0)
    (hμ_eq : ∀ w, μV (e w) = μW w) (f : WeightedC0 μV hμV) (w : W) :
    (weightedC0Reindex e μV hμV μW hμW hμ_eq).symm f w = f (e w) := by
  simp only [weightedC0Reindex, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, WeightedC0.toC0DirectSumEquiv_symm_apply,
    C0DirectSum.congr_symm_apply, WeightedC0.toC0DirectSumEquiv_apply, hμ_eq w,
    inv_mul_cancel_left₀ (hμW w)]

/-- Diagonal bijection `ℤ × ℕ ≃ ℕ × ℤ` sending `(k, i)` to `(i, k - i)` along the $k$-th
diagonal $D_k$ of $\tilde{G}_\infty$. -/
def halfDiagEquiv : ℤ × ℕ ≃ ℕ × ℤ where
  toFun q := (q.2, q.1 - (q.2 : ℤ))
  invFun v := ((v.1 : ℤ) + v.2, v.1)
  left_inv q := Prod.ext (by dsimp only; ring) rfl
  right_inv v := Prod.ext rfl (by dsimp only; ring)

@[simp] theorem halfDiagEquiv_apply (q : ℤ × ℕ) :
    halfDiagEquiv q = (q.2, q.1 - (q.2 : ℤ)) := by rfl

@[simp] theorem halfDiagEquiv_symm_apply (v : ℕ × ℤ) :
    halfDiagEquiv.symm v = ((v.1 : ℤ) + v.2, v.1) := by rfl

end FiberEngines

/-! ### 2. One-coordinate diagonal fiber equivalences & generalized-shift conjugation -/

section OneCoordDiagEquiv

/-- Diagonal fiber isometric linear equivalence
$\ell^p(\mathbb{N} \times \mathbb{Z}, \mu) \simeq_{\ell_i} \ell^p(\mathbb{Z},
\ell^p(\mathbb{N}, \mu_0))$ (`1 ≤ p < ∞`) when $\mu(i, j) = \mu_0(i)$ depends only on the first
coordinate, identifying $D_k = \{(i, k - i) \mid i \in \mathbb{N}\}$ with $\mathbb{N}$. -/
noncomputable def unrootedHalfDiagEquivLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ WeightedLp μ₀ hμ₀ p) p :=
  weightedLpFiberDecompEquiv p hp halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    fun k i ↦ hcoord i (k - (i : ℤ))

@[simp, grind =] lemma unrootedHalfDiagEquivLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (f : WeightedLp μ hμ p) (k : ℤ) (i : ℕ) :
    unrootedHalfDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord f k i = f (i, k - (i : ℤ)) :=
  weightedLpFiberDecompEquiv_apply p hp halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - (i : ℤ))) f k i

@[simp, grind =] lemma unrootedHalfDiagEquivLp_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (F : lp (fun _ : ℤ ↦ WeightedLp μ₀ hμ₀ p) p)
    (v : ℕ × ℤ) :
    (unrootedHalfDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord).symm F v = F ((v.1 : ℤ) + v.2) v.1 :=
  weightedLpFiberDecompEquiv_symm_apply p hp halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - (i : ℤ))) F v

/-- Diagonal fiber isometric linear equivalence
$c_0(\mathbb{N} \times \mathbb{Z}, \mu) \simeq_{\ell_i} c_0(\mathbb{Z}, c_0(\mathbb{N}, \mu_0))$
when $\mu(i, j) = \mu_0(i)$ depends only on the first coordinate. -/
noncomputable def unrootedHalfDiagEquivC0
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun _ : ℤ ↦ WeightedC0 μ₀ hμ₀) :=
  weightedC0FiberDecompEquiv halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    fun k i ↦ hcoord i (k - (i : ℤ))

@[simp, grind =] lemma unrootedHalfDiagEquivC0_apply
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (f : WeightedC0 μ hμ) (k : ℤ) (i : ℕ) :
    unrootedHalfDiagEquivC0 μ hμ μ₀ hμ₀ hcoord f k i = f (i, k - (i : ℤ)) :=
  weightedC0FiberDecompEquiv_apply halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - (i : ℤ))) f k i

@[simp, grind =] lemma unrootedHalfDiagEquivC0_symm_apply
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℕ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (F : C0DirectSum ℂ (fun _ : ℤ ↦ WeightedC0 μ₀ hμ₀))
    (v : ℕ × ℤ) :
    (unrootedHalfDiagEquivC0 μ hμ μ₀ hμ₀ hcoord).symm F v = F ((v.1 : ℤ) + v.2) v.1 :=
  weightedC0FiberDecompEquiv_symm_apply halfDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - (i : ℤ))) F v

/-- Isometric conjugation of the backward shift $\tilde{B}$ on $\tilde{G}_\infty$ over
$\ell^p(\tilde{V}_\infty, \mu)$ (`1 ≤ p < ∞`) with the bilateral generalized shift
`generalizedShiftLp p (1 + B₀)` (`main.tex`, lines 928–939). -/
theorem unrootedHalfDiagEquivLp_conj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {μ₀ : ℕ → ℂ} {hμ₀ : ∀ i, μ₀ i ≠ 0} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    {B₀ : WeightedLp μ₀ hμ₀ p →L[ℂ] WeightedLp μ₀ hμ₀ p}
    (hB₀ : ∀ g i, B₀ g i = g (i + 1)) :
    (unrootedHalfDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord).toContinuousLinearEquiv.toContinuousLinearMap
        ∘L Btilde =
      (generalizedShiftLp p (1 + B₀)) ∘L
        (unrootedHalfDiagEquivLp p hp μ hμ μ₀ hμ₀
          hcoord).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext f : 1
  refine lp.ext (funext fun k ↦ SequenceSpace.WeightedLp.ext fun i ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, unrootedHalfDiagEquivLp_apply,
    generalizedShiftLp_apply, add_apply, one_apply_eq_self, SequenceSpace.WeightedLp.coe_add,
    Pi.add_apply, hB₀, hBtilde, backwardShiftFun_unrootedHalf]
  rw [show k - (i : ℤ) + 1 = k + 1 - (i : ℤ) by omega,
    show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; omega]

/-- Isometric conjugation of the backward shift $\tilde{B}$ on $\tilde{G}_\infty$ over
$c_0(\tilde{V}_\infty, \mu)$ with the bilateral generalized shift
`generalizedShiftC0 (1 + B₀)` (`main.tex`, lines 928–939). -/
theorem unrootedHalfDiagEquivC0_conj
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {μ₀ : ℕ → ℂ} {hμ₀ : ∀ i, μ₀ i ≠ 0} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    {B₀ : WeightedC0 μ₀ hμ₀ →L[ℂ] WeightedC0 μ₀ hμ₀}
    (hB₀ : ∀ g i, B₀ g i = g (i + 1)) :
    (unrootedHalfDiagEquivC0 μ hμ μ₀ hμ₀ hcoord).toContinuousLinearEquiv.toContinuousLinearMap
        ∘L Btilde =
      (generalizedShiftC0 (1 + B₀)) ∘L
        (unrootedHalfDiagEquivC0 μ hμ μ₀ hμ₀
          hcoord).toContinuousLinearEquiv.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f ↦
    C0DirectSum.ext (funext fun k ↦ WeightedC0.ext fun i ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, unrootedHalfDiagEquivC0_apply,
    generalizedShiftC0_apply, add_apply, one_apply_eq_self, WeightedC0.coe_add, Pi.add_apply,
    hB₀, hBtilde, backwardShiftFun_unrootedHalf]
  rw [show k - (i : ℤ) + 1 = k + 1 - (i : ℤ) by omega,
    show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; omega]

end OneCoordDiagEquiv

/-! ### 3. Boundedness equivalences and Theorem `\label{onecoord}` -/

section OneCoordMainTheorem

private lemma oneCoord_bdd_rootedQuarter_iff {μ : ℕ × ℕ → ℂ} {μ₀ : ℕ → ℂ}
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ C : ℝ, 0 < C ∧ ∀ v u, rootedQuarterDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  constructor
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨C, hC, fun i ↦ ?_⟩
    simpa only [hcoord] using hbdd (i, 0) (i + 1, 0)
      ((rootedQuarterDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨max C 1, lt_of_lt_of_le hC (le_max_left C 1), fun ⟨i, j⟩ ⟨a, b⟩ hadj ↦ ?_⟩
    rw [rootedQuarterDigraph_adj] at hadj
    rcases hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> dsimp only at ha hb
    · rw [ha, hb, hcoord, hcoord]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right C 1)
    · rw [ha, hb, hcoord, hcoord]
      exact (hbdd i).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))

private lemma oneCoord_bdd_unrootedHalf_iff {μ : ℕ × ℤ → ℂ} {μ₀ : ℕ → ℂ}
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ C : ℝ, 0 < C ∧ ∀ v u, unrootedHalfDigraph.Adj v u → ‖μ v‖ ≤ C * ‖μ u‖) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  constructor
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨C, hC, fun i ↦ ?_⟩
    simpa only [hcoord] using hbdd (i, 0) (i + 1, 0)
      ((unrootedHalfDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  · rintro ⟨C, hC, hbdd⟩
    refine ⟨max C 1, lt_of_lt_of_le hC (le_max_left C 1), fun ⟨i, j⟩ ⟨a, b⟩ hadj ↦ ?_⟩
    rw [unrootedHalfDigraph_adj] at hadj
    rcases hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> dsimp only at ha hb
    · rw [ha, hb, hcoord, hcoord]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right C 1)
    · rw [ha, hb, hcoord, hcoord]
      exact (hbdd i).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))

/-- For a first-coordinate weight $\mu(i, j) = \mu_0(i)$ on $G_\infty$, the backward shift on
$\ell^p(V_\infty, \mu)$ (`1 ≤ p < ∞`) is bounded iff $\sup_i |\mu_0(i)| / |\mu_0(i+1)| < \infty$
(`main.tex`, lines 905–910). -/
theorem oneCoord_exists_backwardShift_rootedQuarter_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  rw [exists_backwardShiftCLM_rootedQuarter_lp_iff hp, oneCoord_bdd_rootedQuarter_iff hcoord]

/-- For a first-coordinate weight $\mu(i, j) = \mu_0(i)$ on $\tilde{G}_\infty$, the backward shift
on $\ell^p(\tilde{V}_\infty, \mu)$ (`1 ≤ p < ∞`) is bounded iff
$\sup_i |\mu_0(i)| / |\mu_0(i+1)| < \infty$ (`main.tex`, lines 905–910). -/
theorem oneCoord_exists_backwardShift_unrootedHalf_lp_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p,
      ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  rw [exists_backwardShiftCLM_unrootedHalf_lp_iff hp, oneCoord_bdd_unrootedHalf_iff hcoord]

/-- For a first-coordinate weight $\mu(i, j) = \mu_0(i)$ on $G_\infty$, the backward shift on
$c_0(V_\infty, \mu)$ is bounded iff $\sup_i |\mu_0(i)| / |\mu_0(i+1)| < \infty$
(`main.tex`, lines 905–910). -/
theorem oneCoord_exists_backwardShift_rootedQuarter_c0_iff
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  rw [exists_backwardShiftCLM_rootedQuarter_c0_iff, oneCoord_bdd_rootedQuarter_iff hcoord]

/-- For a first-coordinate weight $\mu(i, j) = \mu_0(i)$ on $\tilde{G}_\infty$, the backward shift
on $c_0(\tilde{V}_\infty, \mu)$ is bounded iff $\sup_i |\mu_0(i)| / |\mu_0(i+1)| < \infty$
(`main.tex`, lines 905–910). -/
theorem oneCoord_exists_backwardShift_unrootedHalf_c0_iff
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    (∃ B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ,
      ∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ‖μ₀ i‖ ≤ C * ‖μ₀ (i + 1)‖ := by
  rw [exists_backwardShiftCLM_unrootedHalf_c0_iff, oneCoord_bdd_unrootedHalf_iff hcoord]

/-- **Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $\ell^p$ (`1 ≤ p < ∞`)**: if $\mu$ on
$\tilde{G}_\infty$ depends only on the first coordinate ($\mu(i, j) = \mu_0(i)$) and $\tilde{B}$ is
bounded on `WeightedLp μ hμ p`, then $\tilde{B}$ is topologically mixing. -/
theorem unrootedHalf_isTopologicallyMixing_of_fstCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑Btilde := by
  have hμ₀ : ∀ i, μ₀ i ≠ 0 := fun i ↦ hcoord i 0 ▸ hμ (i, 0)
  have hbdd₀ : ∀ i, ‖μ₀ i‖ ≤ ‖Btilde‖ * ‖μ₀ (i + 1)‖ := fun i ↦ by
    simpa only [hcoord] using norm_mul_le_opNorm_mul_adj_unrootedHalf_lp hBtilde
      (v := (i, 0)) (u := (i + 1, 0)) ((unrootedHalfDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  let B₀ := unilateralShiftLp (p := p) μ₀ hμ₀ ‖Btilde‖ hbdd₀
  have hmix₀ : Dynamics.IsTopologicallyMixing ⇑(1 + B₀) :=
    salas_one_add_shift_isTopologicallyMixing_lp hp (unilateralShiftLp_apply μ₀ hμ₀ ‖Btilde‖ hbdd₀)
  have hmixG : Dynamics.IsTopologicallyMixing ⇑(generalizedShiftLp p (1 + B₀)) :=
    isTopologicallyMixing_generalizedShiftLp p hp hmix₀
  let e := unrootedHalfDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord
  have hconj := unrootedHalfDiagEquivLp_conj hp hcoord hBtilde
    (unilateralShiftLp_apply μ₀ hμ₀ ‖Btilde‖ hbdd₀)
  have hsemi : e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        generalizedShiftLp p (1 + B₀) =
      Btilde ∘L e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext F : 1
    have h1 := congrArg (fun L ↦ e.symm (L (e.symm F))) hconj
    simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply] using h1.symm
  exact isTopologicallyMixing_of_semiconj_surjective hmixG e.symm.surjective hsemi

/-- Weak-mixing corollary of Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $\ell^p$
(`1 ≤ p < ∞`). -/
theorem unrootedHalf_isTopologicallyWeaklyMixing_of_fstCoord_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑Btilde :=
  (unrootedHalf_isTopologicallyMixing_of_fstCoord_lp hp hcoord hBtilde).isTopologicallyWeaklyMixing

/-- Hypercyclicity corollary of Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $\ell^p$
(`1 ≤ p < ∞`). -/
theorem unrootedHalf_isHypercyclic_of_fstCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsHypercyclic Btilde := by
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  exact isHypercyclic_of_prodMap <| isHypercyclic_prodMap_of_isTopologicallyMixing <|
    unrootedHalf_isTopologicallyMixing_of_fstCoord_lp hp hcoord hBtilde

/-- **Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $c_0$**: if $\mu$ on $\tilde{G}_\infty$
depends only on the first coordinate ($\mu(i, j) = \mu_0(i)$) and $\tilde{B}$ is bounded on
`WeightedC0 μ hμ`, then $\tilde{B}$ is topologically mixing. -/
theorem unrootedHalf_isTopologicallyMixing_of_fstCoord_c0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑Btilde := by
  have hμ₀ : ∀ i, μ₀ i ≠ 0 := fun i ↦ hcoord i 0 ▸ hμ (i, 0)
  have hbdd₀ : ∀ i, ‖μ₀ i‖ ≤ ‖Btilde‖ * ‖μ₀ (i + 1)‖ := fun i ↦ by
    simpa only [hcoord] using norm_mul_le_opNorm_mul_adj_unrootedHalf_c0 hBtilde
      (v := (i, 0)) (u := (i + 1, 0)) ((unrootedHalfDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  let B₀ := unilateralShiftC0 μ₀ hμ₀ ‖Btilde‖ hbdd₀
  have hmix₀ : Dynamics.IsTopologicallyMixing ⇑(1 + B₀) :=
    salas_one_add_shift_isTopologicallyMixing_c0 (unilateralShiftC0_apply μ₀ hμ₀ ‖Btilde‖ hbdd₀)
  have hmixG : Dynamics.IsTopologicallyMixing ⇑(generalizedShiftC0 (1 + B₀)) :=
    isTopologicallyMixing_generalizedShiftC0 hmix₀
  let e := unrootedHalfDiagEquivC0 μ hμ μ₀ hμ₀ hcoord
  have hconj := unrootedHalfDiagEquivC0_conj hcoord hBtilde
    (unilateralShiftC0_apply μ₀ hμ₀ ‖Btilde‖ hbdd₀)
  have hsemi : e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        generalizedShiftC0 (1 + B₀) =
      Btilde ∘L e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext F : 1
    have h1 := congrArg (fun L ↦ e.symm (L (e.symm F))) hconj
    simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.apply_symm_apply] using h1.symm
  exact isTopologicallyMixing_of_semiconj_surjective hmixG e.symm.surjective hsemi

/-- Weak-mixing corollary of Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $c_0$. -/
theorem unrootedHalf_isTopologicallyWeaklyMixing_of_fstCoord_c0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑Btilde :=
  (unrootedHalf_isTopologicallyMixing_of_fstCoord_c0 hcoord hBtilde).isTopologicallyWeaklyMixing

/-- Hypercyclicity corollary of Theorem `\label{onecoord}` on $\tilde{G}_\infty$, $c_0$. -/
theorem unrootedHalf_isHypercyclic_of_fstCoord_c0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite}
    {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) :
    Dynamics.IsHypercyclic Btilde :=
  isHypercyclic_of_prodMap <| isHypercyclic_prodMap_of_isTopologicallyMixing <|
    unrootedHalf_isTopologicallyMixing_of_fstCoord_c0 hcoord hBtilde

/-- **Theorem `\label{onecoord}` on $G_\infty$, $\ell^p$ (`1 ≤ p < ∞`), first coordinate**: if $\mu$
on $G_\infty$ satisfies $\mu(i, j) = \mu_0(i)$ and $B$ is bounded on `WeightedLp μ hμ p`, then $B$
is topologically mixing (via extension to $\tilde{G}_\infty$ and Proposition `\label{subg}`). -/
theorem rootedQuarter_isTopologicallyMixing_of_fstCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  have hμ₀ : ∀ i, μ₀ i ≠ 0 := fun i ↦ hcoord i 0 ▸ hμ (i, 0)
  let μtilde : ℕ × ℤ → ℂ := fun q ↦ μ₀ q.1
  have hμtilde : ∀ q, μtilde q ≠ 0 := fun q ↦ hμ₀ q.1
  have hbdd₀ : ∀ i, ‖μ₀ i‖ ≤ (‖B‖ + 1) * ‖μ₀ (i + 1)‖ := fun i ↦ by
    have h1 : ‖μ (i, 0)‖ ≤ ‖B‖ * ‖μ (i + 1, 0)‖ :=
      norm_mul_le_opNorm_mul_adj_rootedQuarter_lp hB
        ((rootedQuarterDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    rw [hcoord, hcoord] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨Btilde, hBtilde⟩ := (oneCoord_exists_backwardShift_unrootedHalf_lp_iff (p := p) hp
    (μ := μtilde) (hμ := hμtilde) (fun _ _ ↦ rfl)).mpr ⟨‖B‖ + 1, by positivity, hbdd₀⟩
  have hmix_tilde : Dynamics.IsTopologicallyMixing ⇑Btilde :=
    unrootedHalf_isTopologicallyMixing_of_fstCoord_lp hp (μ₀ := μ₀) (fun _ _ ↦ rfl) hBtilde
  obtain ⟨Bsub, hBsub, hmix_sub, _, _⟩ := subdigraph_backwardShift_inheritance_lp
    rootedQuarterSubDigraph_sub rootedQuarterSubDigraph_out chi_finite_unrootedHalf
    μtilde hμtilde Btilde hBtilde
  let E := weightedLpReindex p rootedQuarterEquivNonneg
    (fun v : nonnegHalfSet ↦ μtilde v) (fun v ↦ hμtilde v) μ hμ
    (fun w ↦ by rw [rootedQuarterEquivNonneg_coe]; exact (hcoord w.1 w.2).symm)
  have hsemi : E.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Bsub =
      B ∘L E.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext g : 1
    refine SequenceSpace.WeightedLp.ext fun u ↦ ?_
    simp only [E, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, weightedLpReindex_symm_apply]
    rw [hBsub, backwardShiftFun_rootedQuarterSubDigraph, hB,
      backwardShiftFun_congr_finite rootedQuarterDigraph chi_finite_rootedQuarter hfin]
    congr 1; ext w
    simp [weightedLpReindex_symm_apply]
  exact isTopologicallyMixing_of_semiconj_surjective (hmix_sub hmix_tilde) E.symm.surjective hsemi

/-- **Theorem `\label{onecoord}` on $G_\infty$, $\ell^p$ (`1 ≤ p < ∞`), second coordinate**: if
$\mu$ on $G_\infty$ satisfies $\mu(i, j) = \mu_0(j)$ and $B$ is bounded on `WeightedLp μ hμ p`, then
$B$ is topologically mixing (by coordinate-swap symmetry on $\mathbb{N} \times \mathbb{N}$). -/
theorem rootedQuarter_isTopologicallyMixing_of_sndCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ j)
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  let μ' : ℕ × ℕ → ℂ := fun q ↦ μ (Equiv.prodComm ℕ ℕ q)
  have hμ' : ∀ q, μ' q ≠ 0 := fun q ↦ hμ (Equiv.prodComm ℕ ℕ q)
  let S := weightedLpReindex p (Equiv.prodComm ℕ ℕ) μ hμ μ' hμ' (fun _ ↦ rfl)
  let B' : WeightedLp μ' hμ' p →L[ℂ] WeightedLp μ' hμ' p :=
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
      S.toContinuousLinearEquiv.toContinuousLinearMap
  have hB' : ∀ g v, B' g v =
      backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter g v := fun g ⟨i, j⟩ ↦ by
    simp only [B', S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, weightedLpReindex_symm_apply,
      weightedLpReindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, hB,
      backwardShiftFun_rootedQuarter, add_comm]
  have hmix' : Dynamics.IsTopologicallyMixing ⇑B' :=
    rootedQuarter_isTopologicallyMixing_of_fstCoord_lp hp
      (μ₀ := μ₀) (fun i j ↦ hcoord j i) hB'
  have hsemi : S.toContinuousLinearEquiv.toContinuousLinearMap ∘L B' =
      B ∘L S.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext g : 1; simp [B', LinearIsometryEquiv.apply_symm_apply]
  exact isTopologicallyMixing_of_semiconj_surjective hmix' S.surjective hsemi

/-- **Theorem `\label{onecoord}` on $G_\infty$, $\ell^p$ (`1 ≤ p < ∞`)**: if $\mu$ depends only on
either coordinate and $B$ is bounded on `WeightedLp μ hμ p`, then $B$ is topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_of_oneCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  rcases hcoord with ⟨μ₀, h₁⟩ | ⟨μ₀, h₂⟩
  · exact rootedQuarter_isTopologicallyMixing_of_fstCoord_lp hp h₁ hB
  · exact rootedQuarter_isTopologicallyMixing_of_sndCoord_lp hp h₂ hB

/-- Weak-mixing corollary of Theorem `\label{onecoord}` on $G_\infty$, $\ell^p$ (`1 ≤ p < ∞`). -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_of_oneCoord_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_of_oneCoord_lp hp hcoord hB).isTopologicallyWeaklyMixing

/-- Hypercyclicity corollary of Theorem `\label{onecoord}` on $G_\infty$, $\ell^p$ (`1 ≤ p < ∞`). -/
theorem rootedQuarter_isHypercyclic_of_oneCoord_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsHypercyclic B := by
  have : TopologicalSpace.SeparableSpace (WeightedLp μ hμ p) := separableSpace_weightedLp hp
  exact isHypercyclic_of_prodMap <| isHypercyclic_prodMap_of_isTopologicallyMixing <|
    rootedQuarter_isTopologicallyMixing_of_oneCoord_lp hp hcoord hB

/-- **Theorem `\label{onecoord}` on $G_\infty$, $c_0$, first coordinate**: if $\mu$ on $G_\infty$
satisfies $\mu(i, j) = \mu_0(i)$ and $B$ is bounded on `WeightedC0 μ hμ`, then $B$ is topologically
mixing (via extension to $\tilde{G}_\infty$ and Proposition `\label{subg}`). -/
theorem rootedQuarter_isTopologicallyMixing_of_fstCoord_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  have hμ₀ : ∀ i, μ₀ i ≠ 0 := fun i ↦ hcoord i 0 ▸ hμ (i, 0)
  let μtilde : ℕ × ℤ → ℂ := fun q ↦ μ₀ q.1
  have hμtilde : ∀ q, μtilde q ≠ 0 := fun q ↦ hμ₀ q.1
  have hbdd₀ : ∀ i, ‖μ₀ i‖ ≤ (‖B‖ + 1) * ‖μ₀ (i + 1)‖ := fun i ↦ by
    have h1 : ‖μ (i, 0)‖ ≤ ‖B‖ * ‖μ (i + 1, 0)‖ :=
      norm_mul_le_opNorm_mul_adj_rootedQuarter_c0 hB
        ((rootedQuarterDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
    rw [hcoord, hcoord] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨Btilde, hBtilde⟩ := (oneCoord_exists_backwardShift_unrootedHalf_c0_iff
    (μ := μtilde) (hμ := hμtilde) (fun _ _ ↦ rfl)).mpr ⟨‖B‖ + 1, by positivity, hbdd₀⟩
  have hmix_tilde : Dynamics.IsTopologicallyMixing ⇑Btilde :=
    unrootedHalf_isTopologicallyMixing_of_fstCoord_c0 (μ₀ := μ₀) (fun _ _ ↦ rfl) hBtilde
  obtain ⟨Bsub, hBsub, hmix_sub, _, _⟩ := subdigraph_backwardShift_inheritance_c0
    rootedQuarterSubDigraph_sub rootedQuarterSubDigraph_out chi_finite_unrootedHalf
    μtilde hμtilde Btilde hBtilde
  let E := weightedC0Reindex rootedQuarterEquivNonneg
    (fun v : nonnegHalfSet ↦ μtilde v) (fun v ↦ hμtilde v) μ hμ
    (fun w ↦ by rw [rootedQuarterEquivNonneg_coe]; exact (hcoord w.1 w.2).symm)
  have hsemi : E.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L Bsub =
      B ∘L E.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext g : 1
    refine WeightedC0.ext fun u ↦ ?_
    simp only [E, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, weightedC0Reindex_symm_apply]
    rw [hBsub, backwardShiftFun_rootedQuarterSubDigraph, hB,
      backwardShiftFun_congr_finite rootedQuarterDigraph chi_finite_rootedQuarter hfin]
    congr 1; ext w
    simp [weightedC0Reindex_symm_apply]
  exact isTopologicallyMixing_of_semiconj_surjective (hmix_sub hmix_tilde) E.symm.surjective hsemi

/-- **Theorem `\label{onecoord}` on $G_\infty$, $c_0$, second coordinate**: if $\mu$ on $G_\infty$
satisfies $\mu(i, j) = \mu_0(j)$ and $B$ is bounded on `WeightedC0 μ hμ`, then $B$ is topologically
mixing (by coordinate-swap symmetry on $\mathbb{N} \times \mathbb{N}$). -/
theorem rootedQuarter_isTopologicallyMixing_of_sndCoord_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0} {μ₀ : ℕ → ℂ} (hcoord : ∀ i j, μ (i, j) = μ₀ j)
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  let μ' : ℕ × ℕ → ℂ := fun q ↦ μ (Equiv.prodComm ℕ ℕ q)
  have hμ' : ∀ q, μ' q ≠ 0 := fun q ↦ hμ (Equiv.prodComm ℕ ℕ q)
  let S := weightedC0Reindex (Equiv.prodComm ℕ ℕ) μ hμ μ' hμ' (fun _ ↦ rfl)
  let B' : WeightedC0 μ' hμ' →L[ℂ] WeightedC0 μ' hμ' :=
    S.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
      S.toContinuousLinearEquiv.toContinuousLinearMap
  have hB' : ∀ g v, B' g v =
      backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter g v := fun g ⟨i, j⟩ ↦ by
    simp only [B', S, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, weightedC0Reindex_symm_apply,
      weightedC0Reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, hB,
      backwardShiftFun_rootedQuarter, add_comm]
  have hmix' : Dynamics.IsTopologicallyMixing ⇑B' :=
    rootedQuarter_isTopologicallyMixing_of_fstCoord_c0
      (μ₀ := μ₀) (fun i j ↦ hcoord j i) hB'
  have hsemi : S.toContinuousLinearEquiv.toContinuousLinearMap ∘L B' =
      B ∘L S.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext g : 1; simp [B', LinearIsometryEquiv.apply_symm_apply]
  exact isTopologicallyMixing_of_semiconj_surjective hmix' S.surjective hsemi

/-- **Theorem `\label{onecoord}` on $G_\infty$, $c_0$**: if $\mu$ depends only on either coordinate
and $B$ is bounded on `WeightedC0 μ hμ`, then $B$ is topologically mixing. -/
theorem rootedQuarter_isTopologicallyMixing_of_oneCoord_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyMixing ⇑B := by
  rcases hcoord with ⟨μ₀, h₁⟩ | ⟨μ₀, h₂⟩
  · exact rootedQuarter_isTopologicallyMixing_of_fstCoord_c0 h₁ hB
  · exact rootedQuarter_isTopologicallyMixing_of_sndCoord_c0 h₂ hB

/-- Weak-mixing corollary of Theorem `\label{onecoord}` on $G_\infty$, $c_0$. -/
theorem rootedQuarter_isTopologicallyWeaklyMixing_of_oneCoord_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsTopologicallyWeaklyMixing ⇑B :=
  (rootedQuarter_isTopologicallyMixing_of_oneCoord_c0 hcoord hB).isTopologicallyWeaklyMixing

/-- Hypercyclicity corollary of Theorem `\label{onecoord}` on $G_\infty$, $c_0$. -/
theorem rootedQuarter_isHypercyclic_of_oneCoord_c0
    {hfin : ∀ v, (chi rootedQuarterDigraph v).Finite}
    {μ : ℕ × ℕ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (hcoord : (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ i) ∨ (∃ μ₀ : ℕ → ℂ, ∀ i j, μ (i, j) = μ₀ j))
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun rootedQuarterDigraph hfin f v) :
    Dynamics.IsHypercyclic B :=
  isHypercyclic_of_prodMap <| isHypercyclic_prodMap_of_isTopologicallyMixing <|
    rootedQuarter_isTopologicallyMixing_of_oneCoord_c0 hcoord hB

/-- Concrete one-coordinate exponential weight $\mu(i, j) = 3^i$ on $G_\infty$ (lying outside
Theorem `\ref{nxn}` Part 1 since $|\mu(i, 0)|^{1/i} = 3 > 2$). -/
def threePowQuarterWeight (p : ℕ × ℕ) : ℂ := (3 : ℂ) ^ p.1

@[simp, grind =] lemma threePowQuarterWeight_apply (p : ℕ × ℕ) :
    threePowQuarterWeight p = (3 : ℂ) ^ p.1 := by rfl

theorem threePowQuarterWeight_ne_zero (p : ℕ × ℕ) : threePowQuarterWeight p ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- Concrete one-coordinate exponential weight $\mu(i, j) = 3^i$ on $\tilde{G}_\infty$. -/
def threePowHalfWeight (p : ℕ × ℤ) : ℂ := (3 : ℂ) ^ p.1

@[simp, grind =] lemma threePowHalfWeight_apply (p : ℕ × ℤ) :
    threePowHalfWeight p = (3 : ℂ) ^ p.1 := by rfl

theorem threePowHalfWeight_ne_zero (p : ℕ × ℤ) : threePowHalfWeight p ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private lemma threePow_bdd (i : ℕ) : ‖(3 : ℂ) ^ i‖ ≤ 1 * ‖(3 : ℂ) ^ (i + 1)‖ := by
  rw [one_mul, norm_pow, norm_pow, pow_succ]
  exact le_mul_of_one_le_right (pow_nonneg (norm_nonneg _) _) (by norm_num)

/-- Intended-domain witness on $G_\infty$, $\ell^2$: the backward shift with weight $\mu(i,j)=3^i$
is bounded, topologically mixing, and hypercyclic. -/
theorem exists_backwardShift_threePowQuarter_lp2 :
    ∃ B : WeightedLp threePowQuarterWeight threePowQuarterWeight_ne_zero (2 : ℝ≥0∞) →L[ℂ]
        WeightedLp threePowQuarterWeight threePowQuarterWeight_ne_zero (2 : ℝ≥0∞),
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcoord : ∀ i j : ℕ, threePowQuarterWeight (i, j) = (3 : ℂ) ^ i := fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := (oneCoord_exists_backwardShift_rootedQuarter_lp_iff hp hcoord).mpr
    ⟨1, one_pos, threePow_bdd⟩
  exact ⟨B, hB, rootedQuarter_isTopologicallyMixing_of_fstCoord_lp hp hcoord hB,
    rootedQuarter_isHypercyclic_of_oneCoord_lp hp (Or.inl ⟨fun i ↦ (3 : ℂ) ^ i, hcoord⟩) hB⟩

/-- Intended-domain witness on $G_\infty$, $c_0$: the backward shift with weight $\mu(i,j)=3^i$
is bounded, topologically mixing, and hypercyclic. -/
theorem exists_backwardShift_threePowQuarter_c0 :
    ∃ B : WeightedC0 threePowQuarterWeight threePowQuarterWeight_ne_zero →L[ℂ]
        WeightedC0 threePowQuarterWeight threePowQuarterWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun rootedQuarterDigraph chi_finite_rootedQuarter f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have hcoord : ∀ i j : ℕ, threePowQuarterWeight (i, j) = (3 : ℂ) ^ i := fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := (oneCoord_exists_backwardShift_rootedQuarter_c0_iff hcoord).mpr
    ⟨1, one_pos, threePow_bdd⟩
  exact ⟨B, hB, rootedQuarter_isTopologicallyMixing_of_fstCoord_c0 hcoord hB,
    rootedQuarter_isHypercyclic_of_oneCoord_c0 (Or.inl ⟨fun i ↦ (3 : ℂ) ^ i, hcoord⟩) hB⟩

/-- Intended-domain witness on $\tilde{G}_\infty$, $\ell^2$: the backward shift with weight
$\mu(i,j)=3^i$ is bounded, topologically mixing, and hypercyclic. -/
theorem exists_backwardShift_threePowHalf_lp2 :
    ∃ B : WeightedLp threePowHalfWeight threePowHalfWeight_ne_zero (2 : ℝ≥0∞) →L[ℂ]
        WeightedLp threePowHalfWeight threePowHalfWeight_ne_zero (2 : ℝ≥0∞),
      (∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcoord : ∀ (i : ℕ) (_j : ℤ), threePowHalfWeight (i, _j) = (3 : ℂ) ^ i := fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := (oneCoord_exists_backwardShift_unrootedHalf_lp_iff hp hcoord).mpr
    ⟨1, one_pos, threePow_bdd⟩
  exact ⟨B, hB, unrootedHalf_isTopologicallyMixing_of_fstCoord_lp hp hcoord hB,
    unrootedHalf_isHypercyclic_of_fstCoord_lp hp hcoord hB⟩

/-- Intended-domain witness on $\tilde{G}_\infty$, $c_0$: the backward shift with weight
$\mu(i,j)=3^i$ is bounded, topologically mixing, and hypercyclic. -/
theorem exists_backwardShift_threePowHalf_c0 :
    ∃ B : WeightedC0 threePowHalfWeight threePowHalfWeight_ne_zero →L[ℂ]
        WeightedC0 threePowHalfWeight threePowHalfWeight_ne_zero,
      (∀ f v, B f v = backwardShiftFun unrootedHalfDigraph chi_finite_unrootedHalf f v) ∧
        Dynamics.IsTopologicallyMixing ⇑B ∧ Dynamics.IsHypercyclic B := by
  have hcoord : ∀ (i : ℕ) (_j : ℤ), threePowHalfWeight (i, _j) = (3 : ℂ) ^ i := fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := (oneCoord_exists_backwardShift_unrootedHalf_c0_iff hcoord).mpr
    ⟨1, one_pos, threePow_bdd⟩
  exact ⟨B, hB, unrootedHalf_isTopologicallyMixing_of_fstCoord_c0 hcoord hB,
    unrootedHalf_isHypercyclic_of_fstCoord_c0 hcoord hB⟩

end OneCoordMainTheorem

end Papers.arxiv_2312_13934
