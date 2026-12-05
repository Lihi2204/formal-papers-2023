module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Ruiyang Hong, Haitz
   Sáez de Ocáriz Borde, "Capacity Bounds for Hyperbolic Neural Network Representations of
   Latent Tree Structures", arXiv:2308.09250 (v1), https://arxiv.org/abs/2308.09250. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09250.HyperbolicSpace
public import Papers.arxiv_2308_09250.LatentTree
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean MLP Distortion Lower Bounds for Latent Trees and Source Discrepancies

Formalization of the Euclidean multi-layer perceptron (MLP) bi-Lipschitz distortion lower bounds
and associated source counterexamples from Kratsios, Hong, and Sáez de Ocáriz Borde
(`arXiv:2308.09250v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09250.mlp_distortion_lower_bound_of_radius`:
  volume-packing lower bound `((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R ≤ β / α` and
  `ENNReal.ofReal (((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R) ≤ T.distortion (fun v : V ↦ f.eval v.1)`
  for any combinatorial latent tree `T` with `L > 2 ^ d` leaves all at tree distance at most
  `R ≥ 1` from a vertex `r : V`.
- `Papers.arxiv_2308_09250.exists_tree_mlp_distortion_lower_bound`:
  existential lower bound `(1 / 2 : ℝ) * (L : ℝ) ^ (1 / (d : ℝ)) ≤ β / α` and
  `ENNReal.ofReal ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / (d : ℝ))) ≤ T.distortion (fun v : V ↦ f.eval v.1)`
  witnessed by the combinatorial star tree `K_{1,L}` (`R = 1`).
- `Papers.arxiv_2308_09250.caterpillar_counterexample_thm_lowerBound`:
  explicit caterpillar-tree and depth-2 ReLU MLP counterexample showing that without a bounded
  leaf-radius (or existential tree) hypothesis, combinatorial trees with `L ≥ 3` leaves admit
  `(1, 3)` bi-Lipschitz ReLU MLP embeddings with distortion at most `3` in any positive dimension
  `d`.
- `Papers.arxiv_2308_09250.not_distortion_le_inv_pow_of_two_le_card`:
  counterexample to the literal `dist(f) ≤ 1 / L^r` bound for `L > 2 ^ d` (`d ≥ 2`), `r > 0`,
  and `2 ≤ V.card`, since `1 ≤ T.distortion f`.
- `Papers.arxiv_2308_09250.not_strict_bilipschitz_on_diag`:
  counterexample showing that strict bi-Lipschitz inequalities
  `d_κ(f*(u), f*(v)) < λ d_T(u, v)` fail on the diagonal `u = v`.

## Source correspondence

Read against `main.tex` (`arXiv:2308.09250v1`):
- Section 4.1 and Section 5.1:
  `mlp_distortion_lower_bound_of_radius`, `exists_tree_mlp_distortion_lower_bound`, and
  `caterpillar_counterexample_thm_lowerBound`.
- Section 4.2:
  `not_distortion_le_inv_pow_of_two_le_card`.
- Section 5.2 (`\label{lem:ConstructionEmbeddingAtInfinity}`, Display
  `\label{eq:lem:ConstructionEmbeddingAtInfinity_Bound}`):
  `not_strict_bilipschitz_on_diag`.

## Formalization Notes

Three discrepancies in `arXiv:2308.09250v1` are documented and witnessed by formal counterexamples:
1. In Theorem 4.1, the lower bound `dist(f) ≥ Ω(L^{1/d})` is stated
   universally over all combinatorial trees with `L > 2^d` leaves. For a caterpillar tree on `2L`
   vertices (a path of `L` spine vertices with one pendant leaf per spine vertex), a depth-2 ReLU
   MLP embeds the tree into `ℝ^d` (`d ≥ 1`) with distortion at most `3`; see
   `caterpillar_counterexample_thm_lowerBound`. The `Ω(L^{1/d})` bound holds universally when
   leaves lie within bounded tree radius `R` of a root (`mlp_distortion_lower_bound_of_radius`)
   and existentially over trees with `L` leaves (`exists_tree_mlp_distortion_lower_bound`).
2. In Corollary 4.1, the conclusion states
   `dist(f) ≤ 1 / L^r` for `r > 0` and `L > 2^d` (`d ≥ 2`), and its proof takes `λ = L^{-r/2}`
   in Theorem 4.2 (which requires `λ > 1`, whereas `L^{-r/2} < 1`). By definition of distortion,
   `1 ≤ dist(f)` whenever `V` has at least two vertices; see
   `not_distortion_le_inv_pow_of_two_le_card`.
3. In Lemma 5.2, Equation
   `\eqref{eq:lem:ConstructionEmbeddingAtInfinity_Bound}` writes strict inequalities
   `(1 / λ) d_T(u, v) < d_κ(f*(u), f*(v)) < λ d_T(u, v)` for all `u, v ∈ V`, which fails at
   `u = v` where both sides equal `0`; see `not_strict_bilipschitz_on_diag`.
-/

@[expose] public section

namespace Papers.arxiv_2308_09250

section VolumeLowerBound

private lemma isLeaf_iff_existsUnique_adj {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (v : V) :
    T.IsLeaf v ↔ ∃! w : V, T.adj.Adj v w := by
  classical
  rw [T.isLeaf_iff, T.vertexDegree_def]
  have heq : @SimpleGraph.degree V T.adj v (Fintype.ofFinite _) =
      @SimpleGraph.degree V T.adj v inferInstance :=
    congrArg (@SimpleGraph.degree V T.adj v) (Subsingleton.elim _ _)
  rw [heq, SimpleGraph.degree_eq_one_iff_existsUnique_adj]

private lemma card_neighborFinset_eq_one_of_isLeaf {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) [DecidableRel T.adj.Adj] {v : V} (hv : T.IsLeaf v) :
    (T.adj.neighborFinset v).card = 1 := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : T.vertexDegree v = 1 := (T.isLeaf_iff v).mp hv
  rw [T.vertexDegree_def] at h1
  exact (congrArg (@SimpleGraph.degree V T.adj v) (Subsingleton.elim _ _)).trans h1

private lemma not_adj_of_isLeaf_of_ne {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (hV : 3 ≤ V.card) {u v : V}
    (hu : T.IsLeaf u) (hv : T.IsLeaf v) (huv : u ≠ v) :
    ¬ T.adj.Adj u v := by
  classical
  intro hadj
  have hcard : 3 ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact hV
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hpos : 0 < (((Finset.univ : Finset V).erase u).erase v).card := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem, Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hpp : (T.uniquePath u w).IsPath := T.uniquePath_isPath u w
  cases hp : T.uniquePath u w with
  | nil => exact False.elim (hwu.symm rfl)
  | @cons _ x _ hux q =>
    have hxv : x = v := by
      have hx_mem : x ∈ T.adj.neighborFinset u := (T.adj.mem_neighborFinset u x).mpr hux
      have hv_mem' : v ∈ T.adj.neighborFinset u := (T.adj.mem_neighborFinset u v).mpr hadj
      have hdeg : (T.adj.neighborFinset u).card = 1 :=
        card_neighborFinset_eq_one_of_isLeaf T hu
      exact Finset.card_le_one.mp hdeg.le x hx_mem v hv_mem'
    subst hxv
    cases q with
    | nil => exact False.elim (hwv.symm rfl)
    | @cons _ y _ hxy q2 =>
      rw [hp] at hpp
      have hu_notMem : u ∉ (SimpleGraph.Walk.cons hxy q2).support :=
        (SimpleGraph.Walk.cons_isPath_iff hux (SimpleGraph.Walk.cons hxy q2)).mp hpp |>.2
      have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy q2).support :=
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q2)
      have huy : u ≠ y := fun h ↦ hu_notMem (h ▸ hy_mem)
      have hmem_u : u ∈ T.adj.neighborFinset x := (T.adj.mem_neighborFinset x u).mpr hadj.symm
      have hmem_y : y ∈ T.adj.neighborFinset x := (T.adj.mem_neighborFinset x y).mpr hxy
      have hsub : ({u, y} : Finset V) ⊆ T.adj.neighborFinset x := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hmem_u
        · rw [Finset.mem_singleton.mp hz]
          exact hmem_y
      have h2le : 2 ≤ (T.adj.neighborFinset x).card := by
        calc
          2 = ({u, y} : Finset V).card := (Finset.card_pair huy).symm
          _ ≤ (T.adj.neighborFinset x).card := Finset.card_le_card hsub
      have hdeg : (T.adj.neighborFinset x).card = 1 :=
        card_neighborFinset_eq_one_of_isLeaf T hv
      omega

private lemma two_le_treeDist_of_isLeaf_of_ne {n : ℕ} {V : Finset (EuclideanVec n)}
    (T : LatentTree V) (hcomb : T.IsCombinatorial) (hV : 3 ≤ V.card)
    {u v : V} (hu : T.IsLeaf u) (hv : T.IsLeaf v) (huv : u ≠ v) :
    2 ≤ T.treeDist u v := by
  have hnadj : ¬ T.adj.Adj u v := not_adj_of_isLeaf_of_ne T hV hu hv huv
  rw [T.treeDist_def, T.walkWeight_eq_length_of_isCombinatorial hcomb]
  cases hp : T.uniquePath u v with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj q =>
    cases q with
    | nil => exact False.elim (hnadj hadj)
    | cons _ q2 =>
      simp only [SimpleGraph.Walk.length_cons]
      exact_mod_cast (by omega : 2 ≤ q2.length + 1 + 1)

private lemma radius_ratio_lower_bound
    (L d : ℕ) (hL_pos : 0 < L) (hd : 0 < d)
    {n : ℕ} (V : Finset (EuclideanVec n)) (T : LatentTree V)
    (hcomb : T.IsCombinatorial) (hL : T.leafCount = L) (hV : 3 ≤ V.card)
    (r : V) (R : ℝ) (hR : 1 ≤ R) (hr : ∀ v : V, T.IsLeaf v → T.treeDist r v ≤ R)
    (g : V → EuclideanVec d) (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hbounds : ∀ u v : V,
      α * T.treeDist u v ≤ dist (g u) (g v) ∧ dist (g u) (g v) ≤ β * T.treeDist u v) :
    ((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R ≤ β / α := by
  classical
  let leaves : Finset V := Finset.univ.filter T.IsLeaf
  have hcard : leaves.card = L := by
    rw [← hL, T.leafCount_def]
  have hdisj : (leaves : Set V).PairwiseDisjoint (fun u : V ↦ Metric.ball (g u) α) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    have h2 : 2 ≤ T.treeDist u v :=
      two_le_treeDist_of_isLeaf_of_ne T hcomb hV hu.2 hv.2 huv
    have hdist : 2 * α ≤ dist (g u) (g v) := by
      calc
        2 * α = α * 2 := mul_comm 2 α
        _ ≤ α * T.treeDist u v := mul_le_mul_of_nonneg_left h2 hα.le
        _ ≤ dist (g u) (g v) := (hbounds u v).1
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzu hzv
    rw [Metric.mem_ball] at hzu hzv
    have htri : dist (g u) (g v) ≤ dist (g u) z + dist z (g v) := dist_triangle _ _ _
    rw [dist_comm (g u) z] at htri
    linarith
  have hsub : (⋃ u ∈ leaves, Metric.ball (g u) α) ⊆ Metric.ball (g r) (R * β + α) := by
    intro z hz
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hz ⊢
    obtain ⟨u, hu, hzu⟩ := hz
    rw [Finset.mem_filter] at hu
    have hru : T.treeDist r u ≤ R := hr u hu.2
    have hgru : dist (g r) (g u) ≤ β * T.treeDist r u := (hbounds r u).2
    have htri : dist z (g r) ≤ dist z (g u) + dist (g u) (g r) := dist_triangle _ _ _
    rw [dist_comm (g u) (g r)] at htri
    have hβR : β * T.treeDist r u ≤ R * β := by
      rw [mul_comm R β]
      exact mul_le_mul_of_nonneg_left hru hβ
    linarith
  let instNE : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hc_pos : 0 < c :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  have hvol_sum :
      MeasureTheory.volume (⋃ u ∈ leaves, Metric.ball (g u) α) =
        (L : ENNReal) * ((ENNReal.ofReal α) ^ d * ENNReal.ofReal c) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    have hterm :
        ∀ u ∈ leaves, MeasureTheory.volume (Metric.ball (g u) α) =
          (ENNReal.ofReal α) ^ d * ENNReal.ofReal c := by
      intro u _
      simpa [c] using @EuclideanSpace.volume_ball (Fin d) instNE _ (g u) α
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  have hvol_big :
      MeasureTheory.volume (Metric.ball (g r) (R * β + α)) =
        (ENNReal.ofReal (R * β + α)) ^ d * ENNReal.ofReal c := by
    simpa [c] using @EuclideanSpace.volume_ball (Fin d) instNE _ (g r) (R * β + α)
  have hle_vol :
      (L : ENNReal) * (ENNReal.ofReal α) ^ d * ENNReal.ofReal c ≤
        (ENNReal.ofReal (R * β + α)) ^ d * ENNReal.ofReal c := by
    rw [mul_assoc, ← hvol_sum, ← hvol_big]
    exact MeasureTheory.measure_mono hsub
  have hc_ne_zero : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hle_enn :
      (L : ENNReal) * (ENNReal.ofReal α) ^ d ≤ (ENNReal.ofReal (R * β + α)) ^ d :=
    (ENNReal.mul_le_mul_iff_left hc_ne_zero hc_ne_top).mp hle_vol
  have hRβ_nonneg : 0 ≤ R * β + α := by positivity
  have hle_real : (L : ℝ) * α ^ d ≤ (R * β + α) ^ d := by
    rw [← ENNReal.ofReal_le_ofReal_iff (pow_nonneg hRβ_nonneg d),
      ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hα.le d, ENNReal.ofReal_pow hRβ_nonneg d]
    exact hle_enn
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hL_nonneg : (0 : ℝ) ≤ L := (Nat.cast_pos.mpr hL_pos).le
  have hL_pow : (L : ℝ) ≤ (R * (β / α) + 1) ^ d := by
    have hdiv : (L : ℝ) ≤ (R * β + α) ^ d / α ^ d :=
      (le_div_iff₀ (pow_pos hα d)).mpr hle_real
    have heq : (R * β + α) ^ d / α ^ d = (R * (β / α) + 1) ^ d := by
      rw [← div_pow]
      congr 1
      field_simp [hα.ne']
    rwa [heq] at hdiv
  have hrpow :
      (L : ℝ) ^ (1 / (d : ℝ)) ≤ ((R * (β / α) + 1) ^ d) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow hL_nonneg hL_pow (by positivity)
  have hrpow_eq :
      ((R * (β / α) + 1) ^ d) ^ (1 / (d : ℝ)) = R * (β / α) + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  rw [hrpow_eq] at hrpow
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  exact (div_le_iff₀' hR_pos).mpr (by linarith)

/-- Volume-packing lower bound on the stretch-to-shrink ratio and total bi-Lipschitz distortion
for any MLP embedding of a combinatorial latent tree whose leaves lie within tree distance `R ≥ 1`
of a base vertex `r`. -/
theorem mlp_distortion_lower_bound_of_radius
    (L n d : ℕ) (hL_pos : 0 < L) (hd : 0 < d)
    (σ : ℝ → ℝ) (V : Finset (EuclideanVec n)) (T : LatentTree V)
    (hcomb : T.IsCombinatorial) (hL : T.leafCount = L) (hL_gt : 2 ^ d < L)
    (r : V) (R : ℝ) (hR : 1 ≤ R) (hr : ∀ v : V, T.IsLeaf v → T.treeDist r v ≤ R)
    (f : MLP n d σ) (α β : ℝ) (hα : 0 < α) (hαβ : α ≤ β)
    (hbounds : ∀ u v : V,
      α * T.treeDist u v ≤ dist (f.eval u.1) (f.eval v.1) ∧
        dist (f.eval u.1) (f.eval v.1) ≤ β * T.treeDist u v) :
    ((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R ≤ β / α ∧
      ENNReal.ofReal (((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R) ≤
        T.distortion (fun v : V ↦ f.eval v.1) := by
  have h2le : 2 ≤ 2 ^ d := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h3L : 3 ≤ L := by omega
  have hV : 3 ≤ V.card := T.three_le_card_of_three_le_leafCount (hL ▸ h3L)
  let g : V → EuclideanVec d := fun v ↦ f.eval v.1
  have hratio : ((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R ≤ β / α :=
    radius_ratio_lower_bound L d hL_pos hd V T hcomb hL hV r R hR hr g α β hα
      (hα.le.trans hαβ) hbounds
  refine ⟨hratio, ?_⟩
  by_cases hinj : Function.Injective g
  · have hshrink_pos : 0 < T.shrinkConst g := T.shrinkConst_pos_of_injective hinj
    have hstretch_nonneg : 0 ≤ T.stretchConst g :=
      hshrink_pos.le.trans (T.shrinkConst_le_stretchConst g)
    have hself : T.HasBiLipschitzBounds g (T.shrinkConst g) (T.stretchConst g) :=
      T.hasBiLipschitzBounds_self hshrink_pos
    have hratio_self :
        ((L : ℝ) ^ (1 / (d : ℝ)) - 1) / R ≤ T.stretchConst g / T.shrinkConst g :=
      radius_ratio_lower_bound L d hL_pos hd V T hcomb hL hV r R hR hr g
        (T.shrinkConst g) (T.stretchConst g) hshrink_pos hstretch_nonneg
        ((T.hasBiLipschitzBounds_iff (f := g)).mp hself).2
    rw [T.distortion_eq_of_injective hinj]
    exact ENNReal.ofReal_le_ofReal hratio_self
  · rw [T.distortion_eq_top_of_not_injective hinj]
    exact le_top

end VolumeLowerBound

section StarTreeLowerBound

private noncomputable def starPoint (L n : ℕ) (hn : 0 < n) (k : Fin (L + 1)) : EuclideanVec n :=
  (k.val : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

private lemma starPoint_injective (L n : ℕ) (hn : 0 < n) :
    Function.Injective (starPoint L n hn) := by
  intro j k hjk
  have hcoord := congrArg (fun v : EuclideanVec n ↦ v ⟨0, hn⟩) hjk
  simp only [starPoint, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Nat.cast_inj] at hcoord
  exact Fin.ext hcoord

/-- Existential lower bound: for any `L > 2 ^ d` and any activation function `σ`, there exists a
combinatorial latent tree on `L + 1` points in `ℝ^n` with `L` leaves such that every MLP
embedding `f : ℝ^n → ℝ^d` with `(α, β)` bi-Lipschitz bounds satisfies
`(1 / 2) * L ^ (1 / d) ≤ β / α` and `ENNReal.ofReal ((1 / 2) * L ^ (1 / d)) ≤ T.distortion f`. -/
theorem exists_tree_mlp_distortion_lower_bound
    (L n d : ℕ) (hL_pos : 0 < L) (hn : 0 < n) (hd : 0 < d)
    (hL_gt : 2 ^ d < L) (σ : ℝ → ℝ) :
    ∃ (V : Finset (EuclideanVec n)) (T : LatentTree V),
      T.IsCombinatorial ∧ T.leafCount = L ∧
      ∀ (f : MLP n d σ) (α β : ℝ), 0 < α → α ≤ β →
        (∀ u v : V, α * T.treeDist u v ≤ dist (f.eval u.1) (f.eval v.1) ∧
          dist (f.eval u.1) (f.eval v.1) ≤ β * T.treeDist u v) →
        (1 / 2 : ℝ) * (L : ℝ) ^ (1 / (d : ℝ)) ≤ β / α ∧
        ENNReal.ofReal ((1 / 2 : ℝ) * (L : ℝ) ^ (1 / (d : ℝ))) ≤
          T.distortion (fun v : V ↦ f.eval v.1) := by
  classical
  let V : Finset (EuclideanVec n) := Finset.univ.image (starPoint L n hn)
  let r : V := ⟨starPoint L n hn 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let T : LatentTree V :=
    { adj := SimpleGraph.starGraph r
      isTree := SimpleGraph.isTree_starGraph r
      weight := fun _ _ ↦ 1
      weight_symm := fun _ _ ↦ rfl
      weight_pos := fun _ ↦ zero_lt_one }
  have hcomb : T.IsCombinatorial := (T.isCombinatorial_iff).mpr fun _ _ _ ↦ rfl
  have hV_card : V.card = L + 1 := by
    rw [Finset.card_image_of_injective _ (starPoint_injective L n hn), Finset.card_univ,
      Fintype.card_fin]
  have h2le : 2 ≤ 2 ^ d := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h2L : 2 ≤ L := by omega
  have hisLeaf : ∀ v : V, T.IsLeaf v ↔ v ≠ r := by
    intro v
    rw [isLeaf_iff_existsUnique_adj]
    constructor
    · rintro ⟨w, _, hw_uniq⟩ rfl
      let v1 : V := ⟨starPoint L n hn ⟨1, by omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (L + 1)))⟩
      let v2 : V := ⟨starPoint L n hn ⟨2, by omega⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ (⟨2, by omega⟩ : Fin (L + 1)))⟩
      have hv1_ne : r ≠ v1 := by
        intro h
        have hinj := starPoint_injective L n hn (congrArg Subtype.val h)
        have hval : (0 : ℕ) = 1 := congrArg Fin.val hinj
        exact absurd hval (by decide)
      have hv2_ne : r ≠ v2 := by
        intro h
        have hinj := starPoint_injective L n hn (congrArg Subtype.val h)
        have hval : (0 : ℕ) = 2 := congrArg Fin.val hinj
        exact absurd hval (by decide)
      have hv12_ne : v1 ≠ v2 := by
        intro h
        have hinj := starPoint_injective L n hn (congrArg Subtype.val h)
        have hval : (1 : ℕ) = 2 := congrArg Fin.val hinj
        exact absurd hval (by decide)
      have hadj1 : T.adj.Adj r v1 := SimpleGraph.starGraph_center_adj hv1_ne
      have hadj2 : T.adj.Adj r v2 := SimpleGraph.starGraph_center_adj hv2_ne
      exact hv12_ne ((hw_uniq v1 hadj1).trans (hw_uniq v2 hadj2).symm)
    · intro hne
      refine ⟨r, SimpleGraph.starGraph_center_adj' hne.symm, fun w hw ↦ ?_⟩
      change (SimpleGraph.starGraph r).Adj v w at hw
      rw [SimpleGraph.starGraph_adj] at hw
      rcases hw with ⟨_, hvr | hwr⟩
      · exact False.elim (hne hvr)
      · exact hwr
  have hleaf : T.leafCount = L := by
    rw [T.leafCount_def]
    have hfilt :
        (@Finset.filter V T.IsLeaf (Classical.decPred _) Finset.univ) = Finset.univ.erase r := by
      ext v
      rw [@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v, Finset.mem_erase,
        and_comm, hisLeaf]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_coe,
      hV_card, Nat.add_sub_cancel]
  have hr : ∀ v : V, T.IsLeaf v → T.treeDist r v ≤ 1 := by
    intro v hv
    have hne : v ≠ r := (hisLeaf v).mp hv
    have hadj : T.adj.Adj r v := SimpleGraph.starGraph_center_adj hne.symm
    rw [T.treeDist_adj hadj]
  refine ⟨V, T, hcomb, hleaf, ?_⟩
  intro f α β hα hαβ hbounds
  obtain ⟨h1, h2⟩ :=
    mlp_distortion_lower_bound_of_radius L n d hL_pos hd σ V T hcomb hleaf hL_gt r 1 le_rfl
      hr f α β hα hαβ hbounds
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2pow_le : (2 : ℝ) ^ d ≤ (L : ℝ) := by
    exact_mod_cast hL_gt.le
  have h2_le_rpow : (2 : ℝ) ≤ (L : ℝ) ^ (1 / (d : ℝ)) := by
    have hrp := Real.rpow_le_rpow (by positivity) h2pow_le (by positivity : 0 ≤ 1 / (d : ℝ))
    have heq : ((2 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rwa [heq] at hrp
  have hhalf_le :
      (1 / 2 : ℝ) * (L : ℝ) ^ (1 / (d : ℝ)) ≤ ((L : ℝ) ^ (1 / (d : ℝ)) - 1) / 1 := by
    linarith
  exact ⟨hhalf_le.trans h1, (ENNReal.ofReal_le_ofReal hhalf_le).trans h2⟩

end StarTreeLowerBound

section Counterexamples

private abbrev caterpillarAdj (L : ℕ) (p q : Fin L × Bool) : Prop :=
  (p.2 = false ∧ q.2 = false ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
    (p.1 = q.1 ∧ p.2 ≠ q.2)

private abbrev caterpillarGraph (L : ℕ) : SimpleGraph (Fin L × Bool) where
  Adj := caterpillarAdj L
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨hp, hq, hstep⟩ | ⟨hi, hb⟩
    · exact Or.inl ⟨hq, hp, hstep.symm⟩
    · exact Or.inr ⟨hi.symm, hb.symm⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, _, hstep⟩ | ⟨_, hb⟩
    · omega
    · exact hb rfl⟩

private def spineWalkUp (L : ℕ) :
    ∀ (d a : ℕ) (ha : a + d < L),
      (caterpillarGraph L).Walk (⟨a, by omega⟩, false) (⟨a + d, ha⟩, false)
  | 0, a, ha => .nil
  | d + 1, a, ha =>
    have hadj : (caterpillarGraph L).Adj (⟨a, by omega⟩, false) (⟨a + 1, by omega⟩, false) :=
      Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    have hfin : (⟨a + 1 + d, by omega⟩ : Fin L) = ⟨a + (d + 1), ha⟩ :=
      Fin.ext (by dsimp only; omega)
    have h1 : ((⟨a + 1 + d, by omega⟩ : Fin L), false) = ((⟨a + (d + 1), ha⟩ : Fin L), false) :=
      congrArg (fun x ↦ (x, false)) hfin
    .cons hadj ((spineWalkUp L d (a + 1) (by omega)).copy rfl h1)

private lemma spineWalkUp_length (L : ℕ) :
    ∀ (d a : ℕ) (ha : a + d < L), (spineWalkUp L d a ha).length = d
  | 0, _, _ => rfl
  | d + 1, a, ha => by
    change (SimpleGraph.Walk.cons _ ((spineWalkUp L d (a + 1) (by omega)).copy _ _)).length =
      d + 1
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
    exact congrArg (· + 1) (spineWalkUp_length L d (a + 1) (by omega))

private def spineWalk (L : ℕ) (i j : Fin L) :
    (caterpillarGraph L).Walk (i, false) (j, false) :=
  if h : i.val ≤ j.val then
    have h1 : ((⟨i.val, i.isLt⟩ : Fin L), false) = (i, false) := rfl
    have hfin2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin L) = j :=
      Fin.ext (by dsimp only; omega)
    have h2 : ((⟨i.val + (j.val - i.val), by omega⟩ : Fin L), false) = (j, false) :=
      congrArg (fun x ↦ (x, false)) hfin2
    (spineWalkUp L (j.val - i.val) i.val (by omega)).copy h1 h2
  else
    have h1 : ((⟨j.val, j.isLt⟩ : Fin L), false) = (j, false) := rfl
    have hfin2 : (⟨j.val + (i.val - j.val), by omega⟩ : Fin L) = i :=
      Fin.ext (by dsimp only; omega)
    have h2 : ((⟨j.val + (i.val - j.val), by omega⟩ : Fin L), false) = (i, false) :=
      congrArg (fun x ↦ (x, false)) hfin2
    ((spineWalkUp L (i.val - j.val) j.val (by omega)).copy h1 h2).reverse

private lemma spineWalk_length (L : ℕ) (i j : Fin L) :
    (spineWalk L i j).length = (i.val - j.val) + (j.val - i.val) := by
  rw [spineWalk]
  split_ifs
  · rw [SimpleGraph.Walk.length_copy, spineWalkUp_length]
    omega
  · rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, spineWalkUp_length]
    omega

private def toSpineWalk (L : ℕ) (p : Fin L × Bool) :
    (caterpillarGraph L).Walk p (p.1, false) :=
  if h : p.2 = true then
    have hadj : (caterpillarGraph L).Adj p (p.1, false) :=
      Or.inr ⟨rfl, fun h2 ↦ Bool.false_ne_true (h2.symm.trans h)⟩
    .cons hadj .nil
  else
    .copy .nil rfl (Prod.ext rfl (Bool.eq_false_of_not_eq_true h))

private lemma toSpineWalk_length (L : ℕ) (p : Fin L × Bool) :
    (toSpineWalk L p).length = if p.2 then 1 else 0 := by
  rw [toSpineWalk]
  split_ifs <;> simp

private def caterpillarWalk (L : ℕ) (p q : Fin L × Bool) :
    (caterpillarGraph L).Walk p q :=
  if h : p = q then
    .copy .nil rfl h
  else
    (toSpineWalk L p).append ((spineWalk L p.1 q.1).append (toSpineWalk L q).reverse)

private def boolNat (b : Bool) : ℕ :=
  if b then 1 else 0

private def natDist (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

private def rawCatDist (a b : ℕ) (ba bb : Bool) : ℕ :=
  if a = b ∧ ba = bb then 0
  else boolNat ba + natDist a b + boolNat bb

private lemma rawCatDist_false (a b : ℕ) :
    rawCatDist a b false false = natDist a b := by
  by_cases h : a = b
  · subst h
    simp [rawCatDist, natDist]
  · simp [rawCatDist, boolNat, h]

private lemma rawCatDist_diff (a b : ℕ) {ba bb : Bool} (h : ba ≠ bb) :
    rawCatDist a b ba bb = boolNat ba + natDist a b + boolNat bb := by
  simp [rawCatDist, h]

private lemma rawCatDist_true (a b : ℕ) :
    rawCatDist a b true true = if a = b then 0 else 1 + natDist a b + 1 := by
  simp [rawCatDist, boolNat]

private def caterpillarDist {L : ℕ} (p q : Fin L × Bool) : ℕ :=
  rawCatDist p.1.val q.1.val p.2 q.2

private lemma caterpillarWalk_length (L : ℕ) (p q : Fin L × Bool) :
    (caterpillarWalk L p q).length = caterpillarDist p q := by
  by_cases h : p = q
  · subst h
    simp [caterpillarWalk, caterpillarDist, rawCatDist]
  · have hne : ¬ (p.1.val = q.1.val ∧ p.2 = q.2) := by
      rintro ⟨h1, h2⟩
      exact h (Prod.ext (Fin.ext h1) h2)
    simp only [caterpillarWalk, caterpillarDist, rawCatDist, natDist, boolNat, h, hne,
      ↓reduceDIte, ↓reduceIte, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      toSpineWalk_length, spineWalk_length]
    omega

private lemma rawCatDist_le_of_spine_step {a b c : ℕ} (bc : Bool)
    (h : a + 1 = b ∨ b + 1 = a) :
    rawCatDist a c false bc ≤ 1 + rawCatDist b c false bc := by
  cases bc
  · simp only [rawCatDist_false, natDist]
    rcases le_total a c with _ | _ <;> rcases le_total b c with _ | _ <;> omega
  · simp only [rawCatDist_diff _ _ Bool.false_ne_true, boolNat, natDist, ↓reduceIte,
      Bool.false_eq_true]
    rcases le_total a c with _ | _ <;> rcases le_total b c with _ | _ <;> omega

private lemma rawCatDist_le_of_leaf_step (a c : ℕ) (ba bb bc : Bool) (h : ba ≠ bb) :
    rawCatDist a c ba bc ≤ 1 + rawCatDist a c bb bc := by
  cases ba <;> cases bb <;> cases bc
  · exact absurd rfl h
  · exact absurd rfl h
  · simp only [rawCatDist_false, rawCatDist_diff _ _ Bool.false_ne_true.symm, boolNat, natDist,
      ↓reduceIte, Bool.false_eq_true]
    rcases le_total a c with _ | _ <;> omega
  · simp only [rawCatDist_diff _ _ Bool.false_ne_true, rawCatDist_true, boolNat, natDist,
      ↓reduceIte, Bool.false_eq_true]
    rcases le_total a c with _ | _ <;> split_ifs <;> omega
  · simp only [rawCatDist_diff _ _ Bool.false_ne_true.symm, rawCatDist_false, boolNat, natDist,
      ↓reduceIte, Bool.false_eq_true]
    rcases le_total a c with _ | _ <;> omega
  · simp only [rawCatDist_true, rawCatDist_diff _ _ Bool.false_ne_true, boolNat, natDist,
      ↓reduceIte, Bool.false_eq_true]
    rcases le_total a c with _ | _ <;> split_ifs <;> omega
  · exact absurd rfl h
  · exact absurd rfl h

private lemma caterpillarDist_le_of_adj {L : ℕ} {x y : Fin L × Bool} (z : Fin L × Bool)
    (h : (caterpillarGraph L).Adj x y) :
    caterpillarDist x z ≤ 1 + caterpillarDist y z := by
  rcases x with ⟨ix, bx⟩
  rcases y with ⟨iy, by_⟩
  rcases z with ⟨iz, bz⟩
  rcases h with ⟨hbx, hby, hstep⟩ | ⟨hi, hb⟩
  · subst hbx hby
    exact rawCatDist_le_of_spine_step bz hstep
  · simp only at hi hb
    subst hi
    exact rawCatDist_le_of_leaf_step ix.val iz.val bx by_ bz hb

private lemma caterpillarDist_le_walk_length {L : ℕ} {p q : Fin L × Bool}
    (w : (caterpillarGraph L).Walk p q) :
    caterpillarDist p q ≤ w.length := by
  induction w with
  | nil => simp [caterpillarDist, rawCatDist]
  | @cons u v w' hadj _ ih =>
    rw [SimpleGraph.Walk.length_cons]
    exact (caterpillarDist_le_of_adj w' hadj).trans (by omega)

private lemma connected_caterpillarGraph (L : ℕ) (hL : 0 < L) :
    (caterpillarGraph L).Connected := by
  let _ : Nonempty (Fin L × Bool) := ⟨(⟨0, hL⟩, false)⟩
  exact SimpleGraph.Connected.mk fun x y ↦ ⟨caterpillarWalk L x y⟩

private lemma caterpillarGraph_dist_eq (L : ℕ) (hL : 0 < L) (p q : Fin L × Bool) :
    (caterpillarGraph L).dist p q = caterpillarDist p q := by
  obtain ⟨w, hw⟩ := (connected_caterpillarGraph L hL).exists_walk_length_eq_dist p q
  exact le_antisymm
    ((caterpillarGraph L).dist_le (caterpillarWalk L p q) |>.trans_eq
      (caterpillarWalk_length L p q))
    (hw ▸ caterpillarDist_le_walk_length w)

private lemma not_reachable_spine_step (L : ℕ) (u v : Fin L × Bool)
    (hu2 : u.2 = false) (hv2 : v.2 = false) (hlt : u.1.val + 1 = v.1.val) :
    ¬ ((caterpillarGraph L).deleteEdges {s(u, v)}).Reachable u v := by
  rintro ⟨w⟩
  let S : Set (Fin L × Bool) := {p | p.1.val ≤ u.1.val}
  have huS : u ∈ S := show u.1.val ≤ u.1.val from le_rfl
  have hvS : v ∉ S := show ¬ (v.1.val ≤ u.1.val) from by omega
  obtain ⟨d, _, hd_fst, hd_snd⟩ := w.exists_boundary_dart S huS hvS
  have hd_adj := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hd_adj
  rcases hd_adj with ⟨hadj, hne⟩
  have hfst_le : d.toProd.1.1.val ≤ u.1.val := hd_fst
  have hsnd_gt : ¬ d.toProd.2.1.val ≤ u.1.val := hd_snd
  rcases hadj with ⟨hfst2, hsnd2, hstep'⟩ | ⟨hi', _⟩
  · have hfst_eq : d.toProd.1 = u :=
      Prod.ext (Fin.ext (by omega)) (hfst2.trans hu2.symm)
    have hsnd_eq : d.toProd.2 = v :=
      Prod.ext (Fin.ext (by omega)) (hsnd2.trans hv2.symm)
    exact hne (by rw [hfst_eq, hsnd_eq]; exact Set.mem_singleton _)
  · exact hsnd_gt (hi' ▸ hfst_le)

private lemma not_reachable_leaf_step (L : ℕ) (u v : Fin L × Bool)
    (hu2 : u.2 = false) (hv2 : v.2 = true) (hi : u.1 = v.1) :
    ¬ ((caterpillarGraph L).deleteEdges {s(u, v)}).Reachable u v := by
  rintro ⟨w⟩
  let S : Set (Fin L × Bool) := {p | p ≠ v}
  have huS : u ∈ S := fun h ↦ by
    have : u.2 = v.2 := congrArg Prod.snd h
    rw [hu2, hv2] at this
    exact Bool.false_ne_true this
  have hvS : v ∉ S := fun h ↦ h rfl
  obtain ⟨d, _, hd_fst, hd_snd⟩ := w.exists_boundary_dart S huS hvS
  have hd_adj := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hd_adj
  rcases hd_adj with ⟨hadj, hne⟩
  have hsnd_eq : d.toProd.2 = v := by
    by_contra h
    exact hd_snd h
  rw [hsnd_eq] at hadj hne
  rcases hadj with ⟨_, hv2', _⟩ | ⟨hi', hb'⟩
  · rw [hv2] at hv2'
    exact Bool.false_ne_true.symm hv2'
  · have hfst2 : d.toProd.1.2 = false := by
      cases h2 : d.toProd.1.2
      · rfl
      · exact False.elim (hb' (h2.trans hv2.symm))
    have hfst_eq : d.toProd.1 = u :=
      Prod.ext (hi'.trans hi.symm) (hfst2.trans hu2.symm)
    exact hne (by rw [hfst_eq]; exact Set.mem_singleton _)

private lemma isAcyclic_caterpillarGraph (L : ℕ) : (caterpillarGraph L).IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_
  rw [SimpleGraph.isBridge_iff]
  rcases huv with ⟨hu2, hv2, hstep⟩ | ⟨hi, hb⟩
  · rcases hstep with hlt | hgt
    · exact not_reachable_spine_step L u v hu2 hv2 hlt
    · intro hreach
      rw [Sym2.eq_swap] at hreach
      exact not_reachable_spine_step L v u hv2 hu2 hgt hreach.symm
  · cases hu2 : u.2 <;> cases hv2 : v.2
    · exact False.elim (hb (hu2.trans hv2.symm))
    · exact not_reachable_leaf_step L u v hu2 hv2 hi
    · intro hreach
      rw [Sym2.eq_swap] at hreach
      exact not_reachable_leaf_step L v u hv2 hu2 hi.symm hreach.symm
    · exact False.elim (hb (hu2.trans hv2.symm))

private lemma isTree_caterpillarGraph (L : ℕ) (hL : 0 < L) : (caterpillarGraph L).IsTree :=
  ⟨connected_caterpillarGraph L hL, isAcyclic_caterpillarGraph L⟩

private def caterpillarCoord {L : ℕ} (p : Fin L × Bool) : ℕ :=
  3 * p.1.val + boolNat p.2

private noncomputable def caterpillarPt (L n : ℕ) (hn : 0 < n) (p : Fin L × Bool) :
    EuclideanVec n :=
  (caterpillarCoord p : ℝ) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

private lemma caterpillarPt_injective (L n : ℕ) (hn : 0 < n) :
    Function.Injective (caterpillarPt L n hn) := by
  intro p q hpq
  have h0 := congrArg (fun v : EuclideanVec n ↦ v ⟨0, hn⟩) hpq
  simp only [caterpillarPt, caterpillarCoord, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Nat.cast_inj] at h0
  rcases p with ⟨ip, bp⟩
  rcases q with ⟨iq, bq⟩
  cases bp <;> cases bq <;> simp only [boolNat, ↓reduceIte, Bool.false_eq_true] at h0
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

private abbrev caterpillarSpec (n d : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width i := match i.val with
    | 0 => n
    | 1 => 2
    | _ => d
  activation _ := relu

private noncomputable def caterpillarParams (n d : ℕ) :
    (caterpillarSpec n d).Parameters
  | ⟨0, _⟩ =>
    (Matrix.of fun r c : Fin _ ↦
      if c.val = 0 then (if r.val = 0 then (1 : ℝ) else -1) else 0, 0)
  | ⟨1, _⟩ =>
    (Matrix.of fun r c : Fin _ ↦
      if r.val = 0 then (if c.val = 0 then (1 : ℝ) else -1) else 0, 0)

private noncomputable def caterpillarMLP (n d : ℕ) : MLP n d relu where
  depth := 2
  spec := caterpillarSpec n d
  activation_eq _ := rfl
  width_zero := rfl
  width_last := rfl
  params := caterpillarParams n d

private lemma relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  rw [relu_def, relu_def]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), sub_zero]
  · rw [max_eq_left ht, max_eq_right (neg_nonneg.mpr ht), zero_sub, neg_neg]

private lemma caterpillarSpec_realize (n d : ℕ) (hn : 0 < n) (xIn : Fin n → ℝ) (j : Fin d) :
    (caterpillarSpec n d).realize (caterpillarParams n d) xIn j =
      if j.val = 0 then xIn ⟨0, hn⟩ else 0 := by
  have hpre0 :
      (caterpillarSpec n d).evalPrefix (caterpillarParams n d) xIn (Fin.castSucc (0 : Fin 2)) =
        xIn :=
    (caterpillarSpec n d).evalPrefix_zero (caterpillarParams n d) xIn
  have hact0 : (caterpillarSpec n d).layerActivation (0 : Fin 2) = relu :=
    (caterpillarSpec n d).layerActivation_castSucc (0 : Fin 1)
  have hpre1_0 :
      (caterpillarSpec n d).evalPrefix (caterpillarParams n d) xIn (Fin.succ (0 : Fin 2))
          (0 : Fin 2) =
        relu (xIn ⟨0, hn⟩) := by
    rw [(caterpillarSpec n d).evalPrefix_succ, hact0, hpre0]
    have hmul :
        Matrix.mulVec ((caterpillarParams n d) (0 : Fin 2)).1 xIn (0 : Fin 2) +
            ((caterpillarParams n d) (0 : Fin 2)).2 (0 : Fin 2) =
          xIn ⟨0, hn⟩ := by
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, caterpillarParams,
        Matrix.of_apply, Pi.zero_apply, add_zero, Fin.val_zero, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro c _ hc
        have hc0 : c.val ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [hc0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    dsimp only
    rw [hmul]
  have hpre1_1 :
      (caterpillarSpec n d).evalPrefix (caterpillarParams n d) xIn (Fin.succ (0 : Fin 2))
          (1 : Fin 2) =
        relu (-xIn ⟨0, hn⟩) := by
    rw [(caterpillarSpec n d).evalPrefix_succ, hact0, hpre0]
    have hmul :
        Matrix.mulVec ((caterpillarParams n d) (0 : Fin 2)).1 xIn (1 : Fin 2) +
            ((caterpillarParams n d) (0 : Fin 2)).2 (1 : Fin 2) =
          -xIn ⟨0, hn⟩ := by
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, caterpillarParams,
        Matrix.of_apply, Pi.zero_apply, add_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro c _ hc
        have hc0 : c.val ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [hc0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    dsimp only
    rw [hmul]
  rw [(caterpillarSpec n d).realize_succ]
  have hparams1 :
      caterpillarParams n d (Fin.last 1) =
        (Matrix.of fun r c : Fin _ ↦
          if r.val = 0 then (if c.val = 0 then (1 : ℝ) else -1) else 0, 0) :=
    rfl
  rw [hparams1, Pi.add_apply]
  dsimp only
  rw [Pi.zero_apply, add_zero, Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply, Matrix.of_apply]
  have hsum :
      (∑ c : Fin ((caterpillarSpec n d).width (Fin.last 1).castSucc),
          (if j.val = 0 then (if c.val = 0 then (1 : ℝ) else -1) else 0) *
            (caterpillarSpec n d).evalPrefix (caterpillarParams n d) xIn
              (Fin.last 1).castSucc c) =
        (∑ c : Fin 2, (if j.val = 0 then (if c.val = 0 then (1 : ℝ) else -1) else 0) *
            (caterpillarSpec n d).evalPrefix (caterpillarParams n d) xIn
              (Fin.succ (0 : Fin 2)) c) :=
    rfl
  rw [hsum, Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  rw [hpre1_0, hpre1_1]
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte, one_mul, neg_mul, ← sub_eq_add_neg]
    exact relu_sub_relu_neg (xIn ⟨0, hn⟩)
  · simp [hj]

private lemma caterpillarMLP_eval_apply (n d : ℕ) (x : EuclideanVec n) (j : Fin d) :
    (caterpillarMLP n d).eval x j =
      (caterpillarSpec n d).realize (caterpillarParams n d) (fun i ↦ x.ofLp i) j :=
  rfl

private lemma caterpillarMLP_eval (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (x : EuclideanVec n) :
    (caterpillarMLP n d).eval x =
      (x ⟨0, hn⟩) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
  ext j
  rw [caterpillarMLP_eval_apply, caterpillarSpec_realize n d hn]
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    simp
  · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj, hj0]

private lemma rawCatDist_natDist_bounds (a b : ℕ) (ba bb : Bool) :
    rawCatDist a b ba bb ≤ natDist (3 * a + boolNat ba) (3 * b + boolNat bb) ∧
      natDist (3 * a + boolNat ba) (3 * b + boolNat bb) ≤ 3 * rawCatDist a b ba bb := by
  cases ba <;> cases bb
  · simp only [rawCatDist_false, boolNat, natDist, ↓reduceIte, Bool.false_eq_true]
    rcases le_total a b with _ | _ <;> omega
  · simp only [rawCatDist_diff _ _ Bool.false_ne_true, boolNat, natDist, ↓reduceIte,
      Bool.false_eq_true]
    rcases le_total a b with _ | _ <;> omega
  · simp only [rawCatDist_diff _ _ Bool.false_ne_true.symm, boolNat, natDist, ↓reduceIte,
      Bool.false_eq_true]
    rcases le_total a b with _ | _ <;> omega
  · simp only [rawCatDist_true, boolNat, natDist, ↓reduceIte]
    rcases le_total a b with _ | _ <;> split_ifs <;> omega

private lemma caterpillar_natDist_bounds (L : ℕ) (p q : Fin L × Bool) :
    caterpillarDist p q ≤ natDist (caterpillarCoord p) (caterpillarCoord q) ∧
      natDist (caterpillarCoord p) (caterpillarCoord q) ≤ 3 * caterpillarDist p q :=
  rawCatDist_natDist_bounds p.1.val q.1.val p.2 q.2

/-- Counterexample showing that the lower bound `dist(f) ≥ Ω(L^{1/d})` fails for general
combinatorial trees without a leaf-radius bound: for any `n ≥ 1`, `d ≥ 1`, and `L ≥ 3`, the
combinatorial caterpillar tree on `2 * L` vertices (with `L` leaves) embeds into `ℝ^d` via a
depth-2 ReLU MLP with `(1, 3)` bi-Lipschitz bounds and distortion at most `3`. -/
theorem caterpillar_counterexample_thm_lowerBound
    (L n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hL : 3 ≤ L) :
    ∃ (V : Finset (EuclideanVec n)) (T : LatentTree V) (f : MLP n d relu),
      T.IsCombinatorial ∧ T.leafCount = L ∧
      (∀ u v : V, 1 * T.treeDist u v ≤ dist (f.eval u.1) (f.eval v.1) ∧
        dist (f.eval u.1) (f.eval v.1) ≤ 3 * T.treeDist u v) ∧
      T.distortion (fun v : V ↦ f.eval v.1) ≤ 3 := by
  classical
  have hL_pos : 0 < L := by omega
  let V : Finset (EuclideanVec n) := Finset.univ.image (caterpillarPt L n hn)
  let e : (Fin L × Bool) ≃ V :=
    { toFun := fun p ↦ ⟨caterpillarPt L n hn p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
      invFun := fun v ↦ Classical.choose (Finset.mem_image.mp v.2)
      left_inv := fun p ↦ caterpillarPt_injective L n hn
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (caterpillarPt L n hn) (Finset.mem_univ p)))).2
      right_inv := fun v ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
  have he_val : ∀ p : Fin L × Bool, (e p).1 = caterpillarPt L n hn p := fun _ ↦ rfl
  let G : SimpleGraph V := (caterpillarGraph L).comap e.symm
  let iso : caterpillarGraph L ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [G] }
  let T : LatentTree V :=
    { adj := G
      isTree := iso.isTree_iff.mp (isTree_caterpillarGraph L hL_pos)
      weight := fun _ _ ↦ 1
      weight_symm := fun _ _ ↦ rfl
      weight_pos := fun _ ↦ zero_lt_one }
  have hcomb : T.IsCombinatorial := (T.isCombinatorial_iff).mpr fun _ _ _ ↦ rfl
  have hisLeaf : ∀ v : V, T.IsLeaf v ↔ (e.symm v).2 = true := by
    intro v
    rw [isLeaf_iff_existsUnique_adj]
    obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply]
    cases b
    · constructor
      · rintro ⟨w, _, hw_uniq⟩
        have hadj1 : T.adj.Adj (e (i, false)) (e (i, true)) := by
          change (caterpillarGraph L).Adj (e.symm (e (i, false))) (e.symm (e (i, true)))
          rw [e.symm_apply_apply, e.symm_apply_apply]
          exact Or.inr ⟨rfl, Bool.false_ne_true⟩
        let j : Fin L := if h : i.val + 1 < L then ⟨i.val + 1, h⟩ else ⟨i.val - 1, by omega⟩
        have hadj2 : T.adj.Adj (e (i, false)) (e (j, false)) := by
          change (caterpillarGraph L).Adj (e.symm (e (i, false))) (e.symm (e (j, false)))
          rw [e.symm_apply_apply, e.symm_apply_apply]
          dsimp only [j]
          by_cases h : i.val + 1 < L
          · refine Or.inl ⟨rfl, rfl, Or.inl ?_⟩
            simp [h]
          · refine Or.inl ⟨rfl, rfl, Or.inr ?_⟩
            simp [h]
            omega
        have heq := (hw_uniq _ hadj1).trans (hw_uniq _ hadj2).symm
        have hpair := e.injective heq
        exact False.elim (Bool.false_ne_true.symm (congrArg Prod.snd hpair))
      · intro h
        exact False.elim (Bool.false_ne_true h)
    · simp only [iff_true]
      refine ⟨e (i, false), ?_, fun w hw ↦ ?_⟩
      · change (caterpillarGraph L).Adj (e.symm (e (i, true))) (e.symm (e (i, false)))
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact Or.inr ⟨rfl, Bool.false_ne_true.symm⟩
      · obtain ⟨q, rfl⟩ := e.surjective w
        change (caterpillarGraph L).Adj (e.symm (e (i, true))) (e.symm (e q)) at hw
        rw [e.symm_apply_apply, e.symm_apply_apply] at hw
        rcases hw with ⟨htf, _, _⟩ | ⟨hi, hne⟩
        · exact False.elim (Bool.false_ne_true.symm htf)
        · rcases q with ⟨iq, bq⟩
          simp only at hi hne
          subst hi
          cases bq
          · rfl
          · exact False.elim (hne rfl)
  have hleaf : T.leafCount = L := by
    rw [T.leafCount_def]
    have hcard :
        (@Finset.filter V T.IsLeaf (Classical.decPred _) Finset.univ).card =
          (Finset.univ : Finset (Fin L)).card := by
      refine Finset.card_bij (fun v _ ↦ (e.symm v).1) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro u hu v hv huv
        rw [Finset.mem_filter] at hu hv
        have hu2 : (e.symm u).2 = true := (hisLeaf u).mp hu.2
        have hv2 : (e.symm v).2 = true := (hisLeaf v).mp hv.2
        apply e.symm.injective
        exact Prod.ext huv (hu2.trans hv2.symm)
      · intro i _
        refine ⟨e (i, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hisLeaf, e.symm_apply_apply]
        · rw [e.symm_apply_apply]
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  let f : MLP n d relu := caterpillarMLP n d
  have hbounds :
      ∀ u v : V, 1 * T.treeDist u v ≤ dist (f.eval u.1) (f.eval v.1) ∧
        dist (f.eval u.1) (f.eval v.1) ≤ 3 * T.treeDist u v := by
    intro u v
    obtain ⟨p, rfl⟩ := e.surjective u
    obtain ⟨q, rfl⟩ := e.surjective v
    have htree : T.treeDist (e p) (e q) = (caterpillarDist p q : ℝ) := by
      rw [T.treeDist_eq_simpleGraph_dist hcomb]
      dsimp only [T]
      have hiso : G.dist (e p) (e q) = (caterpillarGraph L).dist p q := iso.dist_eq p q
      rw [hiso, caterpillarGraph_dist_eq L hL_pos]
    have hdist :
        dist (f.eval (e p).1) (f.eval (e q).1) =
          (natDist (caterpillarCoord p) (caterpillarCoord q) : ℝ) := by
      rw [he_val p, he_val q, caterpillarMLP_eval n d hn hd, caterpillarMLP_eval n d hn hd]
      simp only [caterpillarPt, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one]
      have hnorm1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 :=
        EuclideanSpace.orthonormal_single.norm_eq_one (⟨0, hd⟩ : Fin d)
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
      rcases le_total (caterpillarCoord q) (caterpillarCoord p) with hle | hle
      · have hle' : (caterpillarCoord q : ℝ) ≤ (caterpillarCoord p : ℝ) := Nat.cast_le.mpr hle
        simp only [natDist]
        rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle,
          abs_of_nonneg (sub_nonneg.mpr hle')]
      · have hle' : (caterpillarCoord p : ℝ) ≤ (caterpillarCoord q : ℝ) := Nat.cast_le.mpr hle
        simp only [natDist]
        rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hle')]
    rw [htree, hdist]
    obtain ⟨h1, h3⟩ := caterpillar_natDist_bounds L p q
    have h1' :
        (caterpillarDist p q : ℝ) ≤ (natDist (caterpillarCoord p) (caterpillarCoord q) : ℝ) :=
      Nat.cast_le.mpr h1
    have h3' :
        (natDist (caterpillarCoord p) (caterpillarCoord q) : ℝ) ≤
          3 * (caterpillarDist p q : ℝ) := by
      exact_mod_cast h3
    exact ⟨by linarith, h3'⟩
  have hbi : T.HasBiLipschitzBounds (fun v : V ↦ f.eval v.1) 1 3 :=
    (T.hasBiLipschitzBounds_iff (f := fun v : V ↦ f.eval v.1)).mpr ⟨zero_lt_one, hbounds⟩
  have hdist_le : T.distortion (fun v : V ↦ f.eval v.1) ≤ 3 := by
    have hle := T.distortion_le_of_bounds hbi (by norm_num)
    simpa using hle
  exact ⟨V, T, f, hcomb, hleaf, hbounds, hdist_le⟩

/-- Counterexample showing that no map `f : V → R` on a latent tree can have distortion at most
`1 / L ^ r` when `2 ≤ d`, `2 ^ d < L`, and `0 < r`, since every map has distortion at least `1`. -/
theorem not_distortion_le_inv_pow_of_two_le_card
    {n : ℕ} (V : Finset (EuclideanVec n)) (T : LatentTree V)
    (d L : ℕ) (hd : 2 ≤ d) (hL : 2 ^ d < L) (r : ℝ) (hr : 0 < r)
    (R : Type*) [PseudoMetricSpace R] (f : V → R) :
    ¬ (T.distortion f ≤ ENNReal.ofReal (1 / (L : ℝ) ^ r)) := by
  intro hle
  have h1_le : (1 : ENNReal) ≤ T.distortion f := T.one_le_distortion f
  have h1_le_enn : (1 : ENNReal) ≤ ENNReal.ofReal (1 / (L : ℝ) ^ r) := h1_le.trans hle
  have h4le : 4 ≤ 2 ^ d := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h1L : (1 : ℝ) < (L : ℝ) := by
    exact_mod_cast (by omega : 1 < L)
  have hpow_gt : (1 : ℝ) < (L : ℝ) ^ r := Real.one_lt_rpow h1L hr
  have hdiv_nonneg : 0 ≤ 1 / (L : ℝ) ^ r := by positivity
  have h1_le_real : (1 : ℝ) ≤ 1 / (L : ℝ) ^ r := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hdiv_nonneg] at h1_le_enn
    exact h1_le_enn
  have hdiv_lt : 1 / (L : ℝ) ^ r < 1 :=
    (div_lt_one (zero_lt_one.trans hpow_gt)).mpr hpow_gt
  linarith

/-- Counterexample showing that strict bi-Lipschitz inequalities
`hyperbolicDist κ (fStar u.1) (fStar v.1) < lam * T.treeDist u v` cannot hold on the diagonal
`v = u`, where both sides vanish. -/
theorem not_strict_bilipschitz_on_diag
    (n d : ℕ) (V : Finset (EuclideanVec n)) (T : LatentTree V)
    (u : V) (κ lam : ℝ) (fStar : EuclideanVec n → Hyperboloid d) :
    ¬ (hyperbolicDist κ (fStar u.1) (fStar u.1) < lam * T.treeDist u u) := by
  rw [hyperbolicDist_self, T.treeDist_self, mul_zero]
  exact lt_irrefl 0

end Counterexamples

end Papers.arxiv_2308_09250
