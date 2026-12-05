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
public import Papers.arxiv_2308_09250.Memorization
public import Papers.arxiv_2308_09250.TreeEmbedding
public import Papers.arxiv_2308_09250.LowerBound
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Main HNN Latent Tree Representation Theorems and Quantitative Comparison

Formalization of the main hyperbolic neural network (HNN) latent tree representation theorem,
its `λ`-independent complexity bounds, the repaired quantitative leaf-count corollary, and an
end-to-end concrete witness from Kratsios, Hong, and Sáez de Ocáriz Borde (`arXiv:2308.09250v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09250.thm_main`:
  any `N`-point subset `V ⊂ ℝ^n` carrying a latent tree `T` of maximum degree at least `2` admits,
  for every `λ > 1`, a negative curvature `κ < 0` and a ReLU HNN `f : HNN n d` (`d ≥ 2`) achieving
  `(1 / λ, λ)` bi-Lipschitz distortion in `d_κ` while satisfying the Table 1 depth, width, and
  trainable-parameter bounds.
- `Papers.arxiv_2308_09250.thm_main_uniform`:
  explicit `λ`-independence of the depth, width, and parameter upper bounds `D, W, P` alongside
  asymptotic convergence of the induced distortion `≤ λ ^ 2` to `1` as `λ → 1⁺`.
- `Papers.arxiv_2308_09250.cor_lowerBound_comparable`:
  repaired leaf-count corollary showing that any combinatorial latent tree with `L > 2 ^ d` leaves
  (`d ≥ 2`) and any `r > 0` admit `κ < 0` and a ReLU HNN `f : HNN n d` whose induced map into
  `CurvedHyperbolicSpace d κ hκ` satisfies `T.distortion g ≤ ENNReal.ofReal (1 + 1 / L ^ r)` (and
  `T.distortion g - 1 ≤ ENNReal.ofReal (1 / L ^ r)`) with Table 1 complexity bounds.
- `Papers.arxiv_2308_09250.cor_lowerBound_comparable_literal_false`:
  disproof of the literal `dist(f) ≤ 1 / L ^ r` bound for any `κ < 0` and any `f : HNN n d`.
- `Papers.arxiv_2308_09250.exists_tree_hnn_main_witness`:
  concrete non-degenerate witness on a degree-5 star tree `K_{1,5}` in `ℝ^2` (`n = 2, d = 2,
  N = 6, L = 5 > 2 ^ 2`) jointly satisfying all hypotheses of `thm_main` and
  `cor_lowerBound_comparable`.

## Source correspondence

Read against `main.tex` (`arXiv:2308.09250v1`):
- Section 4.2, `\label{thm:Main}` and Section 5.2: `thm_main`, `thm_main_uniform`.
- Section 4.2, `\label{cor:LowerBound__Comparable}`:
  `cor_lowerBound_comparable`, `cor_lowerBound_comparable_literal_false`.

## Formalization Notes

In `\label{cor:LowerBound__Comparable}` (`main.tex` lines 540–548, proof lines 767–769), the
conclusion is stated as `dist(f) ≤ 1 / L^r` by setting `λ = L^{-r/2}`. Since `L > 2^d ≥ 4` and
`r > 0`, `L^{-r/2} < 1` violates `λ > 1` and `1 / L^r < 1 ≤ dist(f)`
(`not_distortion_le_inv_pow_of_two_le_card`, `cor_lowerBound_comparable_literal_false`).
Setting `λ = √(1 + 1 / L^r) > 1` yields `dist(f) ≤ 1 + 1 / L^r` (`cor_lowerBound_comparable`).
-/

@[expose] public section

namespace Papers.arxiv_2308_09250

section MainUpperBounds

/-- Main HNN latent tree representation theorem: for any positive integers `n, d, N` with `d ≥ 2`,
any `λ > 1`, any `N`-point subset `V ⊂ ℝ^n`, and any latent tree `T` on `V` of maximum degree at
least `2`, there exist a curvature `κ < 0` and a ReLU HNN `f : ℝ^n → ℍ^d` satisfying
`(1 / λ) d_T(u, v) ≤ d_κ(f(u), f(v)) ≤ λ d_T(u, v)` for all `u, v ∈ V`, while meeting the
`λ`-independent complexity-table depth, width, and parameter upper bounds. -/
theorem thm_main
    {n d N : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hN : 0 < N)
    {lam : ℝ} (hlam : 1 < lam)
    (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (T : LatentTree V) (hdeg : 2 ≤ T.maxDegree) :
    ∃ (κ : ℝ) (f : HNN n d),
      κ < 0 ∧
      (∀ u v : V,
        (1 / lam) * T.treeDist u v ≤ hyperbolicDist κ (f.eval u.1) (f.eval v.1) ∧
        hyperbolicDist κ (f.eval u.1) (f.eval v.1) ≤ lam * T.treeDist u v) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound n N V ∧
      f.width ≤ tableWidthBound n d N ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound n d N V := by
  obtain ⟨fStar, κ, hκ, _, hnonstrict⟩ :=
    construction_embedding_at_infinity hd hN hlam V hV T hdeg
  obtain ⟨f, heval, hdepth, _, hwidth2, hparam⟩ :=
    memorization_interpolation hN hn (by omega : 0 < d) V hV fStar
  have hV3 : 3 ≤ V.card := T.three_le_card_of_two_le_maxDegree hdeg
  have hN2 : 2 ≤ N := by omega
  refine ⟨κ, f, hκ, fun u v ↦ ?_, hdepth, hwidth2 hN2, hparam⟩
  rw [heval u.1 u.2, heval v.1 v.2]
  exact hnonstrict u v

/-- Uniform `λ`-independent complexity and asymptotic distortion formulation of the main HNN
latent tree representation theorem: for fixed `V` and `T` of maximum degree at least `2`, the
depth, width, and parameter bounds `D, W, P` are independent of `λ > 1`, every `λ > 1` admits
`κ < 0` and `f : HNN n d` with `(1 / λ, λ)` bi-Lipschitz bounds and distortion at most `λ ^ 2`,
and sequential distortion converges to `1`. -/
theorem thm_main_uniform
    {n d N : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hN : 0 < N)
    (V : Finset (EuclideanVec n)) (hV : V.card = N)
    (T : LatentTree V) (hdeg : 2 ≤ T.maxDegree) :
    ∃ (D : ℝ) (W : ℕ) (P : ℝ),
      (∀ {lam : ℝ}, 1 < lam →
        ∃ (κ : ℝ) (hκ : κ < 0) (f : HNN n d),
          T.HasBiLipschitzBounds
            (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) (1 / lam) lam ∧
          T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) ≤
            ENNReal.ofReal (lam ^ 2) ∧
          (f.depth : ℝ) ≤ D ∧
          f.width ≤ W ∧
          (f.paramCount : ℝ) ≤ P) ∧
      Filter.Tendsto (fun lam : ℝ ↦ ENNReal.ofReal (lam ^ 2))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) ∧
      ∃ (κ : ℕ → ℝ) (hκ : ∀ k, κ k < 0) (f : ℕ → HNN n d),
        (∀ k, (f k).depth ≤ D ∧ (f k).width ≤ W ∧ (f k).paramCount ≤ P) ∧
        Filter.Tendsto
          (fun k ↦ T.distortion
            (fun v : V ↦ (⟨(f k).eval v.1⟩ : CurvedHyperbolicSpace d (κ k) (hκ k))))
          Filter.atTop (nhds 1) := by
  refine ⟨2 * tableDepthBound n N V, tableWidthBound n d N, 2 * tableParamBound n d N V,
    ?_, ?_, ?_⟩
  · intro lam hlam
    obtain ⟨κ, f, hκ, hbounds, hdepth, hwidth, hparam⟩ :=
      thm_main hn hd hN hlam V hV T hdeg
    let g : V → CurvedHyperbolicSpace d κ hκ := fun v ↦ ⟨f.eval v.1⟩
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam
    have hbi : T.HasBiLipschitzBounds g (1 / lam) lam := by
      refine (T.hasBiLipschitzBounds_iff (f := g)).mpr ⟨div_pos zero_lt_one hlam_pos, fun u v ↦ ?_⟩
      simpa [g, CurvedHyperbolicSpace.dist_eq, hyperbolicDist_def] using hbounds u v
    have hV3 : 3 ≤ V.card := T.three_le_card_of_two_le_maxDegree hdeg
    have hdist : T.distortion g ≤ ENNReal.ofReal (lam ^ 2) := by
      have hle := T.distortion_le_of_bounds_of_two_le_card (by omega) hbi
      have hdiv : lam / (1 / lam) = lam ^ 2 := by
        field_simp [hlam_pos.ne']
      rwa [hdiv] at hle
    exact ⟨κ, hκ, f, hbi, hdist, hdepth, hwidth, hparam⟩
  · have hreal :
        Filter.Tendsto (fun lam : ℝ ↦ lam ^ 2) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
      have hcont : Continuous (fun lam : ℝ ↦ lam ^ 2) := (continuous_id (X := ℝ)).pow 2
      simpa using (hcont.continuousWithinAt (x := (1 : ℝ)) (s := Set.Ioi (1 : ℝ))).tendsto
    simpa using ENNReal.tendsto_ofReal hreal
  · classical
    let lam : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
    have hlam_gt : ∀ k : ℕ, 1 < lam k := fun k ↦ by
      dsimp only [lam]
      exact lt_add_of_pos_right 1 (by positivity)
    have hspec :
        ∀ k : ℕ, ∃ (κ : ℝ) (hκ : κ < 0) (f : HNN n d),
          T.HasBiLipschitzBounds
            (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ))
            (1 / lam k) (lam k) ∧
          T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) ≤
            ENNReal.ofReal (lam k ^ 2) ∧
          (f.depth : ℝ) ≤ 2 * tableDepthBound n N V ∧
          f.width ≤ tableWidthBound n d N ∧
          (f.paramCount : ℝ) ≤ 2 * tableParamBound n d N V := by
      intro k
      obtain ⟨κ, f, hκ, hbounds, hdepth, hwidth, hparam⟩ :=
        thm_main hn hd hN (hlam_gt k) V hV T hdeg
      let g : V → CurvedHyperbolicSpace d κ hκ := fun v ↦ ⟨f.eval v.1⟩
      have hlam_pos : 0 < lam k := zero_lt_one.trans (hlam_gt k)
      have hbi : T.HasBiLipschitzBounds g (1 / lam k) (lam k) := by
        refine (T.hasBiLipschitzBounds_iff (f := g)).mpr
          ⟨div_pos zero_lt_one hlam_pos, fun u v ↦ ?_⟩
        simpa [g, CurvedHyperbolicSpace.dist_eq, hyperbolicDist_def] using hbounds u v
      have hV3 : 3 ≤ V.card := T.three_le_card_of_two_le_maxDegree hdeg
      have hdist : T.distortion g ≤ ENNReal.ofReal (lam k ^ 2) := by
        have hle := T.distortion_le_of_bounds_of_two_le_card (by omega) hbi
        have hdiv : lam k / (1 / lam k) = lam k ^ 2 := by
          field_simp [hlam_pos.ne']
        rwa [hdiv] at hle
      exact ⟨κ, hκ, f, hbi, hdist, hdepth, hwidth, hparam⟩
    choose κ hκ f _ hdist hdepth hwidth hparam using hspec
    refine ⟨κ, hκ, f, fun k ↦ ⟨hdepth k, hwidth k, hparam k⟩, ?_⟩
    have htend_lam : Filter.Tendsto lam Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [lam] using tendsto_const_nhds.add h0
    have htend_up :
        Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (lam k ^ 2)) Filter.atTop (nhds 1) := by
      have hsq : Filter.Tendsto (fun k : ℕ ↦ lam k ^ 2) Filter.atTop (nhds 1) := by
        simpa using htend_lam.pow 2
      simpa using ENNReal.tendsto_ofReal hsq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up
      (fun k ↦ T.one_le_distortion _) hdist

/-- Repaired quantitative leaf-count corollary: for any `L, n, d` with `d ≥ 2` and `L > 2 ^ d`,
any finite latent tree `(V, T)` in `ℝ^n` with `L` leaves, and any `r > 0`, taking
`λ = √(1 + 1 / L ^ r) > 1` yields a negative curvature `κ < 0` and a ReLU HNN `f : HNN n d` whose
induced map into `CurvedHyperbolicSpace d κ hκ` has distortion at most `1 + 1 / L ^ r` (excess
distortion at most `1 / L ^ r`), while meeting the complexity-table depth, width, and parameter
upper bounds. -/
theorem cor_lowerBound_comparable
    {L n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hL : 2 ^ d < L)
    (V : Finset (EuclideanVec n)) (T : LatentTree V) (hleaf : T.leafCount = L)
    {r : ℝ} (hr : 0 < r) :
    ∃ (κ : ℝ) (hκ : κ < 0) (f : HNN n d),
      T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) ≤
        ENNReal.ofReal (1 + 1 / (L : ℝ) ^ r) ∧
      T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) - 1 ≤
        ENNReal.ofReal (1 / (L : ℝ) ^ r) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound n V.card V ∧
      f.width ≤ tableWidthBound n d V.card ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound n d V.card V := by
  have h4le : 4 ≤ 2 ^ d := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h3L : 3 ≤ L := by omega
  have hV3 : 3 ≤ V.card := T.three_le_card_of_three_le_leafCount (hleaf ▸ h3L)
  have hdeg : 2 ≤ T.maxDegree := T.two_le_maxDegree_of_three_le_card hV3
  have hN : 0 < V.card := by omega
  have h1L : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hpow_gt : (1 : ℝ) < (L : ℝ) ^ r := Real.one_lt_rpow h1L hr
  have hpow_pos : 0 < (L : ℝ) ^ r := zero_lt_one.trans hpow_gt
  have hinv_pos : 0 < 1 / (L : ℝ) ^ r := div_pos zero_lt_one hpow_pos
  let lam : ℝ := Real.sqrt (1 + 1 / (L : ℝ) ^ r)
  have hlam : 1 < lam := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  obtain ⟨κ, f, hκ, hbounds, hdepth, hwidth, hparam⟩ :=
    thm_main hn hd hN hlam V rfl T hdeg
  let g : V → CurvedHyperbolicSpace d κ hκ := fun v ↦ ⟨f.eval v.1⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hbi : T.HasBiLipschitzBounds g (1 / lam) lam := by
    refine (T.hasBiLipschitzBounds_iff (f := g)).mpr ⟨div_pos zero_lt_one hlam_pos, fun u v ↦ ?_⟩
    simpa [g, CurvedHyperbolicSpace.dist_eq, hyperbolicDist_def] using hbounds u v
  have hdist : T.distortion g ≤ ENNReal.ofReal (1 + 1 / (L : ℝ) ^ r) := by
    have hle := T.distortion_le_of_bounds_of_two_le_card (by omega) hbi
    have hdiv : lam / (1 / lam) = lam ^ 2 := by
      field_simp [hlam_pos.ne']
    have hsq : lam ^ 2 = 1 + 1 / (L : ℝ) ^ r := Real.sq_sqrt (by positivity)
    rwa [hdiv, hsq] at hle
  have hexcess : T.distortion g - 1 ≤ ENNReal.ofReal (1 / (L : ℝ) ^ r) := by
    refine tsub_le_iff_left.mpr ?_
    have hadd : ENNReal.ofReal (1 + 1 / (L : ℝ) ^ r) = 1 + ENNReal.ofReal (1 / (L : ℝ) ^ r) := by
      rw [ENNReal.ofReal_add zero_le_one hinv_pos.le, ENNReal.ofReal_one]
    exact hdist.trans_eq hadd
  exact ⟨κ, hκ, f, hdist, hexcess, hdepth, hwidth, hparam⟩

/-- Disproof of the literal `dist(f) ≤ 1 / L ^ r` bound for any curvature `κ < 0` and any
`f : HNN n d` on a latent tree with `L > 2 ^ d` leaves (`d ≥ 2`) and `r > 0`. -/
theorem cor_lowerBound_comparable_literal_false
    {L n d : ℕ} (hd : 2 ≤ d) (hL : 2 ^ d < L)
    (V : Finset (EuclideanVec n)) (T : LatentTree V)
    {r : ℝ} (hr : 0 < r) (κ : ℝ) (hκ : κ < 0) (f : HNN n d) :
    ¬ (T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace d κ hκ)) ≤
      ENNReal.ofReal (1 / (L : ℝ) ^ r)) :=
  not_distortion_le_inv_pow_of_two_le_card V T d L hd hL r hr
    (CurvedHyperbolicSpace d κ hκ) (fun v : V ↦ ⟨f.eval v.1⟩)

private noncomputable def starWitnessPt (k : Fin 6) : EuclideanVec 2 :=
  WithLp.toLp 2 ![(k.val : ℝ), ((k.val * k.val : ℕ) : ℝ)]

private lemma starWitnessPt_injective : Function.Injective starWitnessPt := by
  intro j k hjk
  have h0 : starWitnessPt j 0 = starWitnessPt k 0 := congrArg (fun v : EuclideanVec 2 ↦ v 0) hjk
  simp only [starWitnessPt, Matrix.cons_val_zero, Nat.cast_inj] at h0
  exact Fin.ext h0

/-- Concrete non-degenerate witness on a degree-5 star tree `K_{1,5}` in `ℝ^2` (`n = 2, d = 2,
N = 6, L = 5 > 2 ^ 2`) jointly satisfying all hypotheses of `thm_main` and
`cor_lowerBound_comparable` (`r = 1`), and producing a concrete HNN embedding into
`CurvedHyperbolicSpace 2 κ hκ`. -/
theorem exists_tree_hnn_main_witness :
    ∃ (V : Finset (EuclideanVec 2)) (T : LatentTree V) (κ : ℝ) (hκ : κ < 0) (f : HNN 2 2),
      V.card = 6 ∧
      T.IsCombinatorial ∧
      2 ≤ T.maxDegree ∧
      2 ^ 2 < T.leafCount ∧
      T.leafCount = 5 ∧
      T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace 2 κ hκ)) ≤
        ENNReal.ofReal (1 + 1 / (5 : ℝ) ^ (1 : ℝ)) ∧
      T.distortion (fun v : V ↦ (⟨f.eval v.1⟩ : CurvedHyperbolicSpace 2 κ hκ)) - 1 ≤
        ENNReal.ofReal (1 / (5 : ℝ) ^ (1 : ℝ)) ∧
      (f.depth : ℝ) ≤ 2 * tableDepthBound 2 6 V ∧
      f.width ≤ tableWidthBound 2 2 6 ∧
      (f.paramCount : ℝ) ≤ 2 * tableParamBound 2 2 6 V := by
  classical
  let V : Finset (EuclideanVec 2) := Finset.univ.image starWitnessPt
  have hV_card : V.card = 6 := by
    rw [Finset.card_image_of_injective _ starWitnessPt_injective, Finset.card_univ,
      Fintype.card_fin]
  let r : V := ⟨starWitnessPt 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let T : LatentTree V :=
    { adj := SimpleGraph.starGraph r
      isTree := SimpleGraph.isTree_starGraph r
      weight := fun _ _ ↦ 1
      weight_symm := fun _ _ ↦ rfl
      weight_pos := fun _ ↦ zero_lt_one }
  have hcomb : T.IsCombinatorial := (T.isCombinatorial_iff).mpr fun _ _ _ ↦ rfl
  have hV3 : 3 ≤ V.card := by omega
  have hdeg : 2 ≤ T.maxDegree := T.two_le_maxDegree_of_three_le_card hV3
  have hleaf : T.leafCount = 5 := by
    rw [T.leafCount_def]
    have hisLeaf : ∀ v : V, T.IsLeaf v ↔ v ≠ r := by
      intro v
      rw [T.isLeaf_iff, T.vertexDegree_def]
      have heq : @SimpleGraph.degree V T.adj v (Fintype.ofFinite _) =
          @SimpleGraph.degree V T.adj v inferInstance :=
        congrArg (@SimpleGraph.degree V T.adj v) (Subsingleton.elim _ _)
      rw [heq, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      constructor
      · rintro ⟨w, _, hw_uniq⟩ rfl
        let v1 : V := ⟨starWitnessPt 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
        let v2 : V := ⟨starWitnessPt 2, Finset.mem_image_of_mem _ (Finset.mem_univ 2)⟩
        have hv1_ne : r ≠ v1 := by
          intro h
          have hval : (0 : ℕ) = 1 := congrArg Fin.val
            (starWitnessPt_injective (congrArg Subtype.val h))
          exact absurd hval (by decide)
        have hv2_ne : r ≠ v2 := by
          intro h
          have hval : (0 : ℕ) = 2 := congrArg Fin.val
            (starWitnessPt_injective (congrArg Subtype.val h))
          exact absurd hval (by decide)
        have hv12_ne : v1 ≠ v2 := by
          intro h
          have hval : (1 : ℕ) = 2 := congrArg Fin.val
            (starWitnessPt_injective (congrArg Subtype.val h))
          exact absurd hval (by decide)
        exact hv12_ne ((hw_uniq v1 (SimpleGraph.starGraph_center_adj hv1_ne)).trans
          (hw_uniq v2 (SimpleGraph.starGraph_center_adj hv2_ne)).symm)
      · intro hne
        refine ⟨r, SimpleGraph.starGraph_center_adj' hne.symm, fun w hw ↦ ?_⟩
        change (SimpleGraph.starGraph r).Adj v w at hw
        rw [SimpleGraph.starGraph_adj] at hw
        rcases hw with ⟨_, hvr | hwr⟩
        · exact False.elim (hne hvr)
        · exact hwr
    have hfilt :
        (@Finset.filter V T.IsLeaf (Classical.decPred _) Finset.univ) = Finset.univ.erase r := by
      ext v
      rw [@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v, Finset.mem_erase,
        and_comm, hisLeaf]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_coe,
      hV_card]
  have hL_gt : 2 ^ 2 < T.leafCount := by omega
  obtain ⟨κ, hκ, f, hdist, hexcess, hdepth, hwidth, hparam⟩ :=
    cor_lowerBound_comparable (by decide : 0 < 2) (by decide : 2 ≤ 2) (by omega : 2 ^ 2 < 5)
      V T hleaf (by norm_num : (0 : ℝ) < 1)
  rw [hV_card] at hdepth hwidth hparam
  exact ⟨V, T, κ, hκ, f, hV_card, hcomb, hdeg, hL_gt, hleaf, hdist, hexcess, hdepth, hwidth,
    hparam⟩

end MainUpperBounds

end Papers.arxiv_2308_09250
