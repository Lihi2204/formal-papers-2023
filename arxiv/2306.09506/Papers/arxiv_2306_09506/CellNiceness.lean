module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Tobias Friedrich,
   Maximilian Katzmann, Janosch Ruff, Ziena Zeif, "On the Giant Component of Geometric
   Inhomogeneous Random Graphs", arXiv:2306.09506, https://arxiv.org/abs/2306.09506. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09506.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2306_09506.ConnectedCore
import Papers.arxiv_2306_09506.LayerPaths
import Papers.arxiv_2306_09506.PoissonThinning

/-!
# Cell Niceness in Threshold GIRGs (Lemma 3, `arXiv:2306.09506`)

This module formalizes **Lemma 3** (, `main.tex:665-766`) of
Bläsius, Friedrich, Katzmann, Ruff, and Zeif, *On the Giant Component of Geometric Inhomogeneous
Random Graphs* (`arXiv:2306.09506`).

## Main definitions

* `Papers.arxiv_2306_09506.IsNicePointList`: predicate that the threshold GIRG on a vertex list
  contains a vertex of weight at least $\hat{w}$ whose connected component has size in
  $[\mathrm{lo}, \mathrm{hi}]$.
* `Papers.arxiv_2306_09506.IsNiceCell`: specialization of `IsNicePointList` to the induced
  subgraph on vertices inside a spatial region $S \subseteq \mathbb{R}^d$.

## Main results

* `Papers.arxiv_2306_09506.lemma_coinflip_for_each_cell`: **Lemma 3**
  (`lem:coinflip-for-each-cell`) — under $\mu = \Delta^d n \ge \hat{w}^{\tau - 1}$,
  $\mu \in \omega((\log n)^{2 / (3 - \tau)} (\log \log n)^d)$, and
  $\hat{w} \in \omega((\log n)^{1 / (3 - \tau)})$, uniformly over all cells $C$ of side length
  $\Delta$, with non-vanishing probability $p_0 > 0$ the induced subgraph on $C$ contains a vertex
  of weight at least $\hat{w}$ whose connected component has size in $[c_1 \mu, c_2 \mu]$.
* `Papers.arxiv_2306_09506.lemma_coinflip_for_each_cell_halfOpen`: identical lower bound for
  half-open cells `C.toHalfOpenSet` (used for disjoint grid partitions in Theorem 4).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_09506

/-! ### Nice-cell predicate and measurability -/

/-- The threshold GIRG on `pts` has a vertex of weight at least `wHat` whose connected component
has size in `[lo, hi]`. -/
def IsNicePointList (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ)
    (pts : PointList (VertexState d)) : Prop :=
  ∃ v : Fin pts.1,
    wHat ≤ (pts.2 v).2 ∧
    lo ≤ ((mkThresholdGraph n d lam pts).componentSize v : ℝ) ∧
    ((mkThresholdGraph n d lam pts).componentSize v : ℝ) ≤ hi

/-- Characterization of `IsNicePointList`. -/
theorem isNicePointList_iff (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ)
    (pts : PointList (VertexState d)) :
    IsNicePointList n d lam wHat lo hi pts ↔
      ∃ v : Fin pts.1,
        wHat ≤ (pts.2 v).2 ∧
        lo ≤ ((mkThresholdGraph n d lam pts).componentSize v : ℝ) ∧
        ((mkThresholdGraph n d lam pts).componentSize v : ℝ) ≤ hi := by
  rfl

/-- A spatial region `S ⊆ ℝ^d` is *nice* in the threshold GIRG on `pts` if the induced subgraph on
vertices in `S` satisfies `IsNicePointList`. -/
def IsNiceCell (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ) (S : Set (Fin d → ℝ))
    (pts : PointList (VertexState d)) : Prop :=
  IsNicePointList n d lam wHat lo hi (filterPointList (fun v : VertexState d ↦ v.1 ∈ S) pts)

/-- Characterization of `IsNiceCell`. -/
theorem isNiceCell_iff (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ) (S : Set (Fin d → ℝ))
    (pts : PointList (VertexState d)) :
    IsNiceCell n d lam wHat lo hi S pts ↔
      IsNicePointList n d lam wHat lo hi
        (filterPointList (fun v : VertexState d ↦ v.1 ∈ S) pts) := by
  rfl

/-- Measurability of `IsNicePointList` on `PointList (VertexState d)`. -/
@[measurability]
theorem measurableSet_isNicePointList (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ) :
    MeasurableSet {pts : PointList (VertexState d) | IsNicePointList n d lam wHat lo hi pts} := by
  rw [measurableSet_pointList_iff]
  intro m
  change MeasurableSet {x : Fin m → VertexState d | IsNicePointList n d lam wHat lo hi ⟨m, x⟩}
  have heq :
      {x : Fin m → VertexState d | IsNicePointList n d lam wHat lo hi ⟨m, x⟩} =
        ⋃ v : Fin m,
          {x : Fin m → VertexState d | wHat ≤ (x v).2} ∩
          ((fun x : Fin m → VertexState d ↦ mkThresholdGraph n d lam ⟨m, x⟩) ⁻¹'
            {G : FiniteGraph | ∃ hv : v.1 < G.numVertices,
              lo ≤ (G.componentSize ⟨v.1, hv⟩ : ℝ) ∧ (G.componentSize ⟨v.1, hv⟩ : ℝ) ≤ hi}) := by
    ext x
    simp only [Set.mem_ofPred_eq, IsNicePointList, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage]
    refine exists_congr fun v ↦ and_congr Iff.rfl ⟨fun h ↦ ⟨v.2, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [heq]
  refine MeasurableSet.iUnion fun v ↦ MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply v))
  · exact ((measurable_mkThresholdGraph n d lam).comp (measurable_sigmaMk_pointList m))
      .of_discrete

/-- Measurability of `IsNiceCell` for any measurable spatial region `S`. -/
@[measurability]
theorem measurableSet_isNiceCell (n : ℝ) (d : ℕ) (lam wHat lo hi : ℝ) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    MeasurableSet {pts : PointList (VertexState d) | IsNiceCell n d lam wHat lo hi S pts} :=
  (measurable_filterPointList (measurable_fst hS))
    (measurableSet_isNicePointList n d lam wHat lo hi)

/-! ### Helper lemmas: shrunk cells, embeddings, projections, and asymptotics -/

/-- Measurability of `pts ↦ (pts.1 : ℝ)` on `PointList X`. -/
private theorem measurable_pointList_len_real {X : Type*} [MeasurableSpace X] :
    Measurable (fun pts : PointList X ↦ (pts.1 : ℝ)) :=
  measurable_from_pointList fun m ↦ by
    change Measurable fun _ : Fin m → X ↦ (m : ℝ)
    exact measurable_const

/-- Measurability of `pts ↦ pts.1` on `PointList X`. -/
private theorem measurable_pointList_len_nat {X : Type*} [MeasurableSpace X] :
    Measurable (fun pts : PointList X ↦ pts.1) :=
  measurable_from_pointList fun _ ↦ measurable_const

/-- Concentric sub-cell `C'` of side length `C.width / 2` centered inside `C`, with margin
`C.width / 4` on every side. -/
private noncomputable def shrinkCell {d : ℕ} (C : Cell d) : Cell d where
  corner i := C.corner i + C.width / 4
  width := C.width / 2
  width_pos := by linarith [C.width_pos]
  corner_nonneg i := by linarith [C.corner_nonneg i, C.width_pos]
  corner_add_le_one i := by linarith [C.corner_add_le_one i, C.width_pos]

/-- `shrinkCell C` is contained in `C`. -/
private theorem shrinkCell_subset {d : ℕ} (C : Cell d) :
    (shrinkCell C).toSet ⊆ C.toSet := by
  intro x hx
  rw [C.mem_toSet_iff]
  intro i
  have hxi := (shrinkCell C).mem_toSet_iff.mp hx i
  dsimp [shrinkCell] at hxi
  constructor <;> linarith [C.width_pos]

/-- Any point within distance `C.width / 4` of a point in `shrinkCell C` lies inside `C`. -/
private theorem mem_cell_of_dist_le_quarter {d : ℕ} (C : Cell d) {x y : Fin d → ℝ}
    (hx : x ∈ (shrinkCell C).toSet) (hdist : dist x y ≤ C.width / 4) :
    y ∈ C.toSet := by
  rw [C.mem_toSet_iff]
  intro i
  have hxi := (shrinkCell C).mem_toSet_iff.mp hx i
  dsimp [shrinkCell] at hxi
  have hdi : |x i - y i| ≤ C.width / 4 := by
    have := dist_le_pi_dist x y i
    rw [Real.dist_eq] at this
    exact this.trans hdist
  rw [abs_le] at hdi
  constructor <;> linarith [hxi.1, hxi.2, hdi.1, hdi.2]

/-- Projecting `Measure.pi (μ : Fin 4 → Measure α)` onto `(0, (1, 2))` yields
`(μ 0).prod ((μ 1).prod (μ 2))`. -/
private theorem measurePreserving_fin4_triple {α : Type*} [MeasurableSpace α]
    (μ : Fin 4 → Measure α) [∀ j, IsProbabilityMeasure (μ j)] :
    MeasurePreserving (fun f : Fin 4 → α ↦ (f 0, (f 1, f 2)))
      (Measure.pi μ) ((μ 0).prod ((μ 1).prod (μ 2))) := by
  have h0 : MeasurePreserving (fun f : Fin 4 → α ↦ (f 0, fun j : Fin 3 ↦ f j.succ))
      (Measure.pi μ) ((μ 0).prod (Measure.pi fun j : Fin 3 ↦ μ j.succ)) := by
    have h := measurePreserving_piFinSuccAbove μ (0 : Fin 4)
    have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ α) (0 : Fin 4)) =
        fun f : Fin 4 → α ↦ (f 0, fun j : Fin 3 ↦ f j.succ) := by funext f; rfl
    rwa [hfun] at h
  have h1 : MeasurePreserving (fun g : Fin 3 → α ↦ (g 0, fun j : Fin 2 ↦ g j.succ))
      (Measure.pi fun j : Fin 3 ↦ μ j.succ)
      ((μ 1).prod (Measure.pi fun j : Fin 2 ↦ μ j.succ.succ)) := by
    have h := measurePreserving_piFinSuccAbove (fun j : Fin 3 ↦ μ j.succ) (0 : Fin 3)
    have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ α) (0 : Fin 3)) =
        fun g : Fin 3 → α ↦ (g 0, fun j : Fin 2 ↦ g j.succ) := by funext g; rfl
    rwa [hfun] at h
  have h2 : MeasurePreserving (fun h : Fin 2 → α ↦ h 0)
      (Measure.pi fun j : Fin 2 ↦ μ j.succ.succ) (μ 2) :=
    measurePreserving_eval (fun j : Fin 2 ↦ μ j.succ.succ) (0 : Fin 2)
  exact ((MeasurePreserving.id (μ 0)).prod (((MeasurePreserving.id (μ 1)).prod h2).comp h1)).comp h0

/-- Pulling back a vertex index satisfying `P` from `pts` into `filterPointList P pts`. -/
private theorem exists_filterIndexEmb_eq {X : Type*} (P : X → Prop) (pts : PointList X)
    {i : Fin pts.1} (hi : P (pts.2 i)) :
    ∃ j : Fin (filterPointList P pts).1, filterIndexEmb P pts j = i := by
  classical
  let s : Finset (Fin pts.1) := Finset.univ.filter fun k ↦ P (pts.2 k)
  let j : Fin (filterPointList P pts).1 :=
    (s.orderIsoOfFin rfl).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨j, ?_⟩
  change ((s.orderIsoOfFin rfl) j).1 = i
  simp [j]

/-- Sub-filter embedding: if `∀ v, P v → Q v`, there is an injective graph homomorphism from the
threshold graph on `filterPointList P pts` into that on `filterPointList Q pts`, preserving vertex
indices. -/
private theorem exists_subfilter_hom {d : ℕ} {n lam : ℝ} {P Q : VertexState d → Prop}
    (hPQ : ∀ v, P v → Q v) (pts : PointList (VertexState d)) :
    ∃ φ : (mkThresholdGraph n d lam (filterPointList P pts)).graph →g
        (mkThresholdGraph n d lam (filterPointList Q pts)).graph,
      Function.Injective φ ∧
      ∀ a : Fin (filterPointList P pts).1,
        filterIndexEmb Q pts (φ a) = filterIndexEmb P pts a := by
  classical
  have hex (a : Fin (filterPointList P pts).1) :
      ∃ b : Fin (filterPointList Q pts).1, filterIndexEmb Q pts b = filterIndexEmb P pts a := by
    have hP : P (pts.2 (filterIndexEmb P pts a)) := by
      rw [← filterPointList_apply P pts a]
      exact filterPointList_mem P pts a
    exact exists_filterIndexEmb_eq Q pts (hPQ _ hP)
  choose f hf using hex
  have hinj : Function.Injective f := fun a₁ a₂ hfa ↦
    (filterIndexEmb P pts).injective (by rw [← hf a₁, ← hf a₂, hfa])
  refine ⟨⟨f, ?_⟩, hinj, hf⟩
  intro a b hab
  change f a ≠ f b ∧ dist ((filterPointList Q pts).2 (f a)).1 ((filterPointList Q pts).2 (f b)).1 ≤
    thresholdRadius n d lam ((filterPointList Q pts).2 (f a)).2 ((filterPointList Q pts).2 (f b)).2
  rw [filterPointList_apply, filterPointList_apply, hf a, hf b,
    ← filterPointList_apply P pts a, ← filterPointList_apply P pts b]
  exact ⟨hinj.ne hab.1, hab.2⟩

/-- Elementary bound `0 < 2 * log 2 - 1`. -/
private theorem two_mul_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have hexp13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have hmul : Real.exp (1 / 3 : ℝ) * Real.exp (-1 / 3 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 3 : ℝ)]
  have hexp : Real.exp 1 < 4 := by
    have hcube : Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    have hle : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp13 3
    linarith [show (3 / 2 : ℝ) ^ 3 < 4 by norm_num]
  have hlog : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- `log (log n) / log n → 0` as `n → ∞`. -/
private theorem tendsto_log_log_div_log :
    Tendsto (fun n : ℝ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact h1.comp Real.tendsto_log_atTop

/-- `log (log n) → ∞` as `n → ∞`. -/
private theorem tendsto_log_log_atTop :
    Tendsto (fun n : ℝ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- The denominator `log n ^ (2 / (3 - τ)) * (log (log n)) ^ d` in Lemma 3 tends to `+∞`. -/
private theorem tendsto_mu_denom_atTop {d : ℕ} {τ : ℝ} (hτ3 : τ < 3) :
    Tendsto (fun n : ℝ ↦ Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)
      atTop atTop := by
  have h1 : Tendsto (fun n : ℝ ↦ Real.log n ^ (2 / (3 - τ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 / (3 - τ))).comp Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [tendsto_log_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with n hn2 hn1
  have hpow : (1 : ℝ) ≤ (Real.log (Real.log n)) ^ d := one_le_pow₀ hn2
  have hpos : 0 ≤ Real.log n ^ (2 / (3 - τ)) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-! ### Conditional Markov step on layer 0 × intermediate layers -/

/-- For a fixed layer-0 point list `L₁` with `0 < L₁.1` and all points in `unitBox d`, at least a
`q / 2` fraction of its vertices have tight layer paths in `L₂` with probability at least
`q / (2 - q)`. -/
private theorem markov_layer_paths_fixed {n τ lam : ℝ} {d lBar : ℕ}
    (hd : 0 < d) (hτ : 1 < τ) (hτ3 : τ < 3) (hlam : 0 < lam) (hn : 0 < n)
    (hlBar : lBar ≤ coreTargetLayer n lam)
    (R₂ : Set (VertexState d)) (hR₂_meas : MeasurableSet R₂)
    (hR₂_cover : ∀ v : VertexState d, (∃ t : Fin lBar, v.2 ∈ layerInterval (t.1 + 1)) → v ∈ R₂)
    (L₁ : PointList (VertexState d)) (hL₁_pos : 0 < L₁.1)
    (hL₁_box : ∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d) :
    let q := layerPathProbLower τ lam
    let μ₂ := poissonListLaw (n.toNNReal * (vertexLaw d τ R₂).toNNReal)
      (condProbOr (vertexLaw d τ) R₂)
    ENNReal.ofReal (q / (2 - q)) ≤
      μ₂ {L₂ | (q / 2) * (L₁.1 : ℝ) ≤
        (Nat.card {i : Fin L₁.1 // HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂} : ℝ)} := by
  classical
  let _ := isProbabilityMeasure_weightMeasure hτ
  let _ := isProbabilityMeasure_vertexLaw d hτ
  intro q μ₂
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let _ : IsProbabilityMeasure μ₂ := inferInstance
  have hq_pos : 0 < q := layerPathProbLower_pos hτ hτ3 hlam
  have hq_lt_one : q < 1 := by
    have h1 := layerPathProbLower_le_prod hτ hτ3 hlam 0 1
    simp only [Finset.prod_range_one, add_zero, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero,
      mul_one] at h1
    linarith [Real.exp_pos (-layerRateConst τ lam)]
  let c : ℝ := 1 - q / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have h2mq_pos : 0 < 2 - q := by linarith
  let failSet (i : Fin L₁.1) : Set (PointList (VertexState d)) :=
    {L₂ | ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂}
  have hfail_meas (i : Fin L₁.1) : MeasurableSet (failSet i) :=
    (measurableSet_hasTightLayerPath n d lam (L₁.2 i).1 0 lBar).compl
  have hfail_le (i : Fin L₁.1) : μ₂ (failSet i) ≤ ENNReal.ofReal (1 - q) := by
    have hlaw : μ₂ = (poissonListLaw n.toNNReal (vertexLaw d τ)).map
        (filterPointList (fun v ↦ v ∈ R₂)) :=
      (map_filterPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hR₂_meas).symm
    have hmR₂ : Measurable (filterPointList (fun v : VertexState d ↦ v ∈ R₂)) :=
      measurable_filterPointList hR₂_meas
    have hgood_eq :
        μ₂ {L₂ | HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂} =
          poissonListLaw n.toNNReal (vertexLaw d τ)
            {pts | HasTightLayerPath n d lam (L₁.2 i).1 0 lBar pts} := by
      rw [hlaw, Measure.map_apply hmR₂
        (measurableSet_hasTightLayerPath n d lam (L₁.2 i).1 0 lBar)]
      congr 1
      ext pts
      exact hasTightLayerPath_filter_iff (ℓ₀ := 0) (k := lBar)
        (fun v hv ↦ hR₂_cover v (by simpa using hv)) pts
    have hgood_ge :
        ENNReal.ofReal q ≤ μ₂ {L₂ | HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂} := by
      rw [hgood_eq]
      have hreal := prob_hasTightLayerPath_ge hd hτ hτ3 hlam hn (hL₁_box i)
        (ℓ₀ := 0) (k := lBar) (by simpa using hlBar)
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hcompl : failSet i = {L₂ | HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂}ᶜ := rfl
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_hasTightLayerPath n d lam (L₁.2 i).1 0 lBar),
      ENNReal.ofReal_sub 1 hq_pos.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hgood_ge 1
  let S : PointList (VertexState d) → ℝ≥0∞ := fun L₂ ↦
    ∑ i : Fin L₁.1, (failSet i).indicator (1 : PointList (VertexState d) → ℝ≥0∞) L₂
  have hS_eq (L₂ : PointList (VertexState d)) :
      S L₂ = ((Finset.univ.filter fun i : Fin L₁.1 ↦
        ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ≥0∞) := by
    dsimp [S]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂
    · have hm : L₂ ∈ failSet i := h
      simp [hm, h]
    · have hm : L₂ ∉ failSet i := h
      simp [hm, h]
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hfail_meas i)
  have hint_le : ∫⁻ L₂, S L₂ ∂μ₂ ≤ ENNReal.ofReal ((1 - q) * (L₁.1 : ℝ)) := by
    calc ∫⁻ L₂, S L₂ ∂μ₂
        = ∑ i : Fin L₁.1,
            ∫⁻ L₂, (failSet i).indicator (1 : PointList (VertexState d) → ℝ≥0∞) L₂ ∂μ₂ :=
          lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.indicator (hfail_meas i)
      _ = ∑ i : Fin L₁.1, μ₂ (failSet i) := by
          refine Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hfail_meas i)
      _ ≤ ∑ _i : Fin L₁.1, ENNReal.ofReal (1 - q) :=
          Finset.sum_le_sum fun i _ ↦ hfail_le i
      _ = ENNReal.ofReal ((1 - q) * (L₁.1 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast, mul_comm]
  let BadFrac : Set (PointList (VertexState d)) :=
    {L₂ | ENNReal.ofReal (c * (L₁.1 : ℝ)) ≤ S L₂}
  have hBadFrac_meas : MeasurableSet BadFrac := measurableSet_le measurable_const hS_meas
  have hmarkov : μ₂ BadFrac * ENNReal.ofReal (c * (L₁.1 : ℝ)) ≤
      ENNReal.ofReal ((1 - q) * (L₁.1 : ℝ)) := by
    rw [mul_comm]
    exact (mul_meas_ge_le_lintegral₀ hS_meas.aemeasurable _).trans hint_le
  have hBadFrac_le : μ₂ BadFrac ≤ ENNReal.ofReal ((1 - q) / c) := by
    have hcL_pos : 0 < c * (L₁.1 : ℝ) := mul_pos hc_pos (Nat.cast_pos.mpr hL₁_pos)
    have hcL_ne0 : ENNReal.ofReal (c * (L₁.1 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr hcL_pos).ne'
    have hcL_top : ENNReal.ofReal (c * (L₁.1 : ℝ)) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [← ENNReal.le_div_iff_mul_le (Or.inl hcL_ne0) (Or.inl hcL_top)] at hmarkov
    refine hmarkov.trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hcL_pos]
    congr 1
    have hLne : (L₁.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL₁_pos).ne'
    field_simp [hLne, hc_pos.ne']
  have hgood_sub : BadFracᶜ ⊆
      {L₂ | (q / 2) * (L₁.1 : ℝ) ≤
        ((Finset.univ.filter fun i : Fin L₁.1 ↦
          HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ)} := by
    intro L₂ hL₂
    simp only [BadFrac, Set.mem_compl_iff, Set.mem_ofPred_eq, hS_eq, not_le] at hL₂
    have hlt_real :
        ((Finset.univ.filter fun i : Fin L₁.1 ↦
            ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ) < c * (L₁.1 : ℝ) := by
      have hcast :
          (((Finset.univ.filter fun i : Fin L₁.1 ↦
              ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℕ) : ℝ≥0∞) =
            ENNReal.ofReal
              ((Finset.univ.filter fun i : Fin L₁.1 ↦
                ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
      rw [hcast] at hL₂
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_pos (Nat.cast_pos.mpr hL₁_pos))).mp hL₂
    have hsum_card :
        (Finset.univ.filter fun i : Fin L₁.1 ↦
            HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card +
          (Finset.univ.filter fun i : Fin L₁.1 ↦
            ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card = L₁.1 := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hsum_real :
        ((Finset.univ.filter fun i : Fin L₁.1 ↦
            HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ) +
          ((Finset.univ.filter fun i : Fin L₁.1 ↦
            ¬HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ) = (L₁.1 : ℝ) := by
      exact_mod_cast hsum_card
    dsimp [c] at hlt_real
    change (q / 2) * (L₁.1 : ℝ) ≤
      ((Finset.univ.filter fun i : Fin L₁.1 ↦
        HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂).card : ℝ)
    linarith
  have hcompl_ge : ENNReal.ofReal (q / (2 - q)) ≤ μ₂ BadFracᶜ := by
    rw [prob_compl_eq_one_sub hBadFrac_meas]
    have hfrac_eq : q / (2 - q) = 1 - (1 - q) / c := by
      dsimp [c]; field_simp [hc_pos.ne', h2mq_pos.ne']; ring
    rw [hfrac_eq, ENNReal.ofReal_sub 1 (div_nonneg (by linarith) hc_pos.le), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hBadFrac_le 1
  exact hcompl_ge.trans (measure_mono hgood_sub)

/-! ### Deterministic component-size lower & upper bound in a cell -/

/-- Deterministic bridge for Lemma 3: if cell `C` contains a vertex of weight `≥ wHat ≥ wBar`,
its heavy subgraph at `wBar` is preconnected, its shrunk sub-cell `C'` has at least `lo` layer-0
vertices with tight layer paths of total deviation `≤ C.width / 4` to layer `lBar` (where
`wBar ≤ exp(lBar / 2)`), and `C` has at most `hi` total vertices, then `IsNiceCell` holds with
window `[lo, hi]`. -/
private theorem isNiceCell_of_events {n lam wHat wBar lo hi : ℝ} {d lBar : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hlam : 0 < lam) (C : Cell d)
    (hlBar_pos : 0 < lBar)
    (hwBar_le_layer : wBar ≤ Real.exp ((lBar : ℝ) / 2))
    (hwBar_le_wHat : wBar ≤ wHat)
    (hdev : ∑ j ∈ Finset.range lBar, layerRadius n d lam j ≤ C.width / 4)
    (pts : PointList (VertexState d))
    (hE₁ : ∃ i : Fin pts.1, (pts.2 i).1 ∈ C.toSet ∧ wHat ≤ (pts.2 i).2)
    (hB : (cellHeavySubgraph n d lam C wBar pts).graph.Preconnected)
    (hU : ((filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts).1 : ℝ) ≤ hi)
    (hgood :
      let L₁ := filterPointList (fun v : VertexState d ↦
        v.1 ∈ (shrinkCell C).toSet ∧ v.2 ∈ layerInterval 0) pts
      lo ≤ (Nat.card {i : Fin L₁.1 // HasTightLayerPath n d lam (L₁.2 i).1 0 lBar pts} : ℝ)) :
    IsNiceCell n d lam wHat lo hi C.toSet pts := by
  classical
  dsimp only at hgood
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hgood
  let PC : VertexState d → Prop := fun v ↦ v.1 ∈ C.toSet
  let PH : VertexState d → Prop := fun v ↦ v.1 ∈ C.toSet ∧ wBar ≤ v.2
  let P₁ : VertexState d → Prop := fun v ↦ v.1 ∈ (shrinkCell C).toSet ∧ v.2 ∈ layerInterval 0
  let ptsC := filterPointList PC pts
  let L₁ := filterPointList P₁ pts
  let GC := mkThresholdGraph n d lam ptsC
  rw [cellHeavySubgraph_eq] at hB
  obtain ⟨φH, _, hφH_idx⟩ := exists_subfilter_hom (n := n) (lam := lam) (P := PH) (Q := PC)
    (fun _ h ↦ h.1) pts
  obtain ⟨φ₁, hφ₁_inj, hφ₁_idx⟩ := exists_subfilter_hom (n := n) (lam := lam) (P := P₁) (Q := PC)
    (fun _ h ↦ shrinkCell_subset C h.1) pts
  obtain ⟨iStar, hiStarC, hiStarW⟩ := hE₁
  obtain ⟨vStarH, hvStarH⟩ := exists_filterIndexEmb_eq PH pts ⟨hiStarC, hwBar_le_wHat.trans hiStarW⟩
  let vStar : Fin ptsC.1 := φH vStarH
  have hvStar_pt : ptsC.2 vStar = pts.2 iStar := by
    rw [filterPointList_apply, hφH_idx vStarH, hvStarH]
  refine ⟨vStar, ?_, ?_, ?_⟩
  · rw [hvStar_pt]; exact hiStarW
  · let GoodL₁ : Finset (Fin L₁.1) :=
      Finset.univ.filter fun i : Fin L₁.1 ↦ HasTightLayerPath n d lam (L₁.2 i).1 0 lBar pts
    have hreach (i : Fin L₁.1) (hi : i ∈ GoodL₁) : GC.graph.Reachable vStar (φ₁ i) := by
      have htight : HasTightLayerPath n d lam (L₁.2 i).1 0 lBar pts := (Finset.mem_filter.mp hi).2
      obtain ⟨idx, hlayer, h0, hstep, hbound⟩ := htight.exists_bounded hn hlam
      simp only [zero_add] at hbound
      have hL₁_mem : (L₁.2 i).1 ∈ (shrinkCell C).toSet ∧ (L₁.2 i).2 ∈ layerInterval 0 :=
        filterPointList_mem P₁ pts i
      have hidx_in_C (t : Fin lBar) : (pts.2 (idx t)).1 ∈ C.toSet :=
        mem_cell_of_dist_le_quarter C hL₁_mem.1 ((hbound t).trans hdev)
      choose g hg using fun t : Fin lBar ↦ exists_filterIndexEmb_eq PC pts (hidx_in_C t)
      have hg_pt (t : Fin lBar) : ptsC.2 (g t) = pts.2 (idx t) := by
        rw [filterPointList_apply, hg t]
      have hφ₁_pt : ptsC.2 (φ₁ i) = L₁.2 i := by
        change (filterPointList PC pts).2 (φ₁ i) = (filterPointList P₁ pts).2 i
        rw [filterPointList_apply PC pts (φ₁ i), hφ₁_idx i, ← filterPointList_apply P₁ pts i]
      have hstep_reach : ∀ {a b : Fin ptsC.1} {ℓ : ℕ},
          Real.exp ((ℓ : ℝ) / 2) ≤ (ptsC.2 a).2 →
          Real.exp ((ℓ : ℝ) / 2) ≤ (ptsC.2 b).2 →
          dist (ptsC.2 a).1 (ptsC.2 b).1 ≤ layerRadius n d lam ℓ →
          GC.graph.Reachable a b := by
        intro a b ℓ ha hb hdist
        by_cases hab : a = b
        · subst hab; exact SimpleGraph.Reachable.refl a
        · exact SimpleGraph.Adj.reachable ⟨hab, hdist.trans
            (layerRadius_le_thresholdRadius hd hn hlam ha hb)⟩
      have h0_reach : GC.graph.Reachable (φ₁ i) (g ⟨0, hlBar_pos⟩) := by
        have hw0 : Real.exp ((0 : ℕ) / 2 : ℝ) ≤ (ptsC.2 (φ₁ i)).2 := by
          rw [hφ₁_pt]
          exact (mem_layerInterval_iff.mp hL₁_mem.2).1
        have hw1 : Real.exp ((0 : ℕ) / 2 : ℝ) ≤ (ptsC.2 (g ⟨0, hlBar_pos⟩)).2 := by
          rw [hg_pt]
          have hm := (mem_layerInterval_iff.mp (hlayer ⟨0, hlBar_pos⟩)).1
          exact (Real.exp_le_exp.mpr (by norm_num)).trans hm
        refine hstep_reach hw0 hw1 ?_
        rw [hφ₁_pt, hg_pt]
        exact h0 hlBar_pos
      have hwalk : ∀ (m : ℕ) (hm : m < lBar),
          GC.graph.Reachable (g ⟨0, hlBar_pos⟩) (g ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          intro hm
          have hm' : m < lBar := Nat.lt_of_succ_lt hm
          refine (ih hm').trans ?_
          have hwa : Real.exp (((m + 1 : ℕ) : ℝ) / 2) ≤ (ptsC.2 (g ⟨m, hm'⟩)).2 := by
            rw [hg_pt]; simpa using (mem_layerInterval_iff.mp (hlayer ⟨m, hm'⟩)).1
          have hwb : Real.exp (((m + 1 : ℕ) : ℝ) / 2) ≤ (ptsC.2 (g ⟨m + 1, hm⟩)).2 := by
            rw [hg_pt]
            have hm2 := (mem_layerInterval_iff.mp (hlayer ⟨m + 1, hm⟩)).1
            refine le_trans (Real.exp_le_exp.mpr ?_) hm2
            push_cast; linarith
          refine hstep_reach hwa hwb ?_
          rw [hg_pt, hg_pt]
          simpa using hstep m hm
      let tLast : Fin lBar := ⟨lBar - 1, by omega⟩
      have hlast_heavy : PH (pts.2 (idx tLast)) := by
        refine ⟨hidx_in_C tLast, ?_⟩
        have hm := (mem_layerInterval_iff.mp (hlayer tLast)).1
        have hnat : 0 + tLast.1 + 1 = lBar := by dsimp [tLast]; omega
        rw [hnat] at hm
        exact hwBar_le_layer.trans hm
      obtain ⟨vLastH, hvLastH⟩ := exists_filterIndexEmb_eq PH pts hlast_heavy
      have hlast_eq : φH vLastH = g tLast :=
        (filterIndexEmb PC pts).injective (by rw [hφH_idx vLastH, hvLastH, hg tLast])
      have hcore_reach : GC.graph.Reachable (g tLast) vStar := by
        rw [← hlast_eq]
        exact (hB vLastH vStarH).map φH
      exact ((h0_reach.trans (hwalk tLast.1 tLast.2)).trans hcore_reach).symm
    have hcard : GoodL₁.card ≤ GC.componentSize vStar := by
      calc GoodL₁.card
          = (GoodL₁.image φ₁).card := (Finset.card_image_of_injective GoodL₁ hφ₁_inj).symm
        _ ≤ GC.componentSize vStar := by
            refine GC.card_le_componentSize vStar (GoodL₁.image φ₁) fun u hu ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            exact hreach i hi
    exact hgood.trans (by exact_mod_cast hcard)
  · exact (show (GC.componentSize vStar : ℝ) ≤ (ptsC.1 : ℝ) from
      by exact_mod_cast GC.componentSize_le_numVertices vStar).trans hU

/-! ### Asymptotic threshold verification and fixed-`(n, C)` probability lower bound -/

/-- The 7 asymptotic parameter inequalities required for Lemma 3 hold eventually in `n` uniformly
(independent of the cell `C`). -/
private theorem cellNiceness_asymptotics {d : ℕ} {τ lam pA α₀ : ℝ}
    (hd : 0 < d) (hτ3 : τ < 3) (hlam : 0 < lam) (hpA : 0 < pA) (hα₀ : 0 < α₀)
    {Δ wHat : ℝ → ℝ}
    (hμ_omega : Tendsto
      (fun n : ℝ ↦ ((Δ n) ^ d * n) /
        (Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)) atTop atTop)
    (hwHat_omega : Tendsto (fun n : ℝ ↦ wHat n / Real.log n ^ (1 / (3 - τ))) atTop atTop) :
    let wBar : ℝ → ℝ := fun n ↦ ((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ))
    let lBar : ℝ → ℕ := fun n ↦ Nat.ceil (2 * Real.log (wBar n))
    let μfn : ℝ → ℝ := fun n ↦ (Δ n) ^ d * n
    ∀ᶠ n : ℝ in atTop,
      (1 < n ∧ 1 < Real.log n ∧ 1 < Real.log (Real.log n) ∧ 1 < wBar n) ∧
      Real.exp (((lBar n : ℝ) + 1) / 2) < wHat n ∧
      lBar n ≤ coreTargetLayer n lam ∧
      (∑ j ∈ Finset.range (lBar n), layerRadius n d lam j) ^ d * n ≤ μfn n / (4 : ℝ) ^ d ∧
      (2 : ℝ) ^ d / (lam * (wBar n) ^ 2) ≤ pA / 4 ∧
      Real.exp (-(2 * Real.log 2 - 1) * μfn n) ≤ pA / 4 ∧
      4 / ((α₀ / (2 : ℝ) ^ d) * μfn n) ≤ 1 / 2 := by
  intro wBar lBar μfn
  let denom : ℝ → ℝ := fun n ↦ Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d
  have hden_atTop : Tendsto denom atTop atTop := tendsto_mu_denom_atTop hτ3
  have hμ_atTop : Tendsto μfn atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hden_atTop
    filter_upwards [hμ_omega.eventually_ge_atTop 1, hden_atTop.eventually_gt_atTop 0] with n h1 h2
    simpa [μfn, denom] using (le_div_iff₀ h2).mp h1
  have hwBar_atTop : Tendsto wBar atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (3 - τ))).comp
      (Tendsto.const_mul_atTop (by positivity) Real.tendsto_log_atTop)
  have hev_basic : ∀ᶠ n : ℝ in atTop,
      1 < n ∧ 1 < Real.log n ∧ 1 < Real.log (Real.log n) ∧ 1 < wBar n := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 1,
      tendsto_log_log_atTop.eventually_gt_atTop 1,
      hwBar_atTop.eventually_gt_atTop 1] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hev_sep : ∀ᶠ n : ℝ in atTop, Real.exp (((lBar n : ℝ) + 1) / 2) < wHat n := by
    let Csep : ℝ := Real.exp 1 * ((2 : ℝ) ^ d / lam) ^ (1 / (3 - τ)) + 1
    filter_upwards [hev_basic, hwHat_omega.eventually_gt_atTop Csep] with
        n ⟨_, hlog1, _, hwB1⟩ hrat
    have hlog_pos : 0 < Real.log n := by linarith
    have hrpow_pos : 0 < Real.log n ^ (1 / (3 - τ)) := Real.rpow_pos_of_pos hlog_pos _
    have hceil_lt : (lBar n : ℝ) < 2 * Real.log (wBar n) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg zero_le_two (Real.log_nonneg hwB1.le))
    have hexp_lt : Real.exp (((lBar n : ℝ) + 1) / 2) < Real.exp 1 * wBar n := by
      calc Real.exp (((lBar n : ℝ) + 1) / 2)
          < Real.exp (Real.log (wBar n) + 1) := Real.exp_lt_exp.mpr (by linarith)
        _ = Real.exp (Real.log (wBar n)) * Real.exp 1 := Real.exp_add _ _
        _ = Real.exp 1 * wBar n := by rw [Real.exp_log (by linarith), mul_comm]
    have hwBar_fac : wBar n = ((2 : ℝ) ^ d / lam) ^ (1 / (3 - τ)) * Real.log n ^ (1 / (3 - τ)) :=
      Real.mul_rpow (by positivity) hlog_pos.le
    have hgt : Csep * Real.log n ^ (1 / (3 - τ)) < wHat n := (lt_div_iff₀ hrpow_pos).mp hrat
    have hle : Real.exp 1 * wBar n ≤ Csep * Real.log n ^ (1 / (3 - τ)) := by
      rw [hwBar_fac]; dsimp [Csep]; nlinarith
    exact hexp_lt.trans_le (hle.trans hgt.le)
  have hev_core : ∀ᶠ n : ℝ in atTop, lBar n ≤ coreTargetLayer n lam := by
    have h3t : 0 < 3 - τ := by linarith
    let ε : ℝ := (3 - τ) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    let B : ℝ := 4 * (|Real.log ((2 : ℝ) ^ d / lam)| / (3 - τ) + 1 + |Real.log lam| + 1)
    filter_upwards [hev_basic, tendsto_log_log_div_log.eventually (gt_mem_nhds hε),
      Real.tendsto_log_atTop.eventually_gt_atTop B] with n ⟨hn1, hlog1, _, hwB1⟩ hsm hbig
    have hlog_pos : 0 < Real.log n := by linarith
    have hll_lt : Real.log (Real.log n) < ε * Real.log n := (div_lt_iff₀ hlog_pos).mp hsm
    have hlog_wBar : Real.log (wBar n) =
        (1 / (3 - τ)) * (Real.log ((2 : ℝ) ^ d / lam) + Real.log (Real.log n)) := by
      dsimp [wBar]
      rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hlog_pos.ne']
    have hceil_le : (lBar n : ℝ) ≤ 2 * Real.log (wBar n) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg zero_le_two (Real.log_nonneg hwB1.le))).le
    have hbound : 2 * Real.log (wBar n) + 1 ≤ Real.log (n / lam) := by
      rw [hlog_wBar, Real.log_div (show n ≠ 0 by linarith) hlam.ne']
      have h1 : Real.log ((2 : ℝ) ^ d / lam) ≤ |Real.log ((2 : ℝ) ^ d / lam)| := le_abs_self _
      have h2 : -|Real.log lam| ≤ -Real.log lam := neg_le_neg (le_abs_self _)
      have h3 : (2 : ℝ) / (3 - τ) * Real.log (Real.log n) < (1 / 2) * Real.log n := by
        calc (2 : ℝ) / (3 - τ) * Real.log (Real.log n)
            < (2 : ℝ) / (3 - τ) * (ε * Real.log n) :=
              mul_lt_mul_of_pos_left hll_lt (by positivity)
          _ = (1 / 2) * Real.log n := by dsimp [ε]; field_simp [h3t.ne']; ring
      have h5 : 2 / (3 - τ) * Real.log ((2 : ℝ) ^ d / lam) ≤
          2 * (|Real.log ((2 : ℝ) ^ d / lam)| / (3 - τ)) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / (3 - τ))
        linarith [show 2 / (3 - τ) * |Real.log ((2 : ℝ) ^ d / lam)| =
          2 * (|Real.log ((2 : ℝ) ^ d / lam)| / (3 - τ)) by ring]
      have h4 : 2 * ((1 / (3 - τ)) * (Real.log ((2 : ℝ) ^ d / lam) + Real.log (Real.log n))) =
          2 / (3 - τ) * Real.log ((2 : ℝ) ^ d / lam) + 2 / (3 - τ) * Real.log (Real.log n) := by
        ring
      dsimp [B] at hbig
      linarith [abs_nonneg (Real.log lam),
        div_nonneg (abs_nonneg (Real.log ((2 : ℝ) ^ d / lam))) h3t.le]
    rw [coreTargetLayer_eq]
    exact_mod_cast (hceil_le.trans hbound).trans (Nat.le_ceil _)
  have hev_dev : ∀ᶠ n : ℝ in atTop,
      (∑ j ∈ Finset.range (lBar n), layerRadius n d lam j) ^ d * n ≤ μfn n / (4 : ℝ) ^ d := by
    let Kl : ℝ := (2 / (3 - τ)) * (|Real.log ((2 : ℝ) ^ d / lam)| + 1) + 1
    let Kdev : ℝ := (4 : ℝ) ^ d * Kl ^ d * lam * ((2 : ℝ) ^ d / lam) ^ (2 / (3 - τ))
    filter_upwards [hev_basic, hμ_omega.eventually_ge_atTop Kdev] with
        n ⟨hn1, hlog1, hll1, hwB1⟩ hrat
    have hn_pos : 0 < n := by linarith
    have hlog_pos : 0 < Real.log n := by linarith
    have hden_pos : 0 < denom n :=
      mul_pos (Real.rpow_pos_of_pos hlog_pos _) (pow_pos (by linarith) d)
    have hterm_le (j : ℕ) (hj : j ∈ Finset.range (lBar n)) :
        layerRadius n d lam j ≤ (lam * (wBar n) ^ 2 / n) ^ (1 / (d : ℝ)) := by
      have hj_lt : j < lBar n := Finset.mem_range.mp hj
      have hceil_lt : (lBar n : ℝ) < 2 * Real.log (wBar n) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg zero_le_two (Real.log_nonneg hwB1.le))
      have hj_le : (j : ℝ) ≤ 2 * Real.log (wBar n) := by
        have hr : (j : ℝ) + 1 ≤ (lBar n : ℝ) := by exact_mod_cast hj_lt
        linarith
      have hexp_le : Real.exp (j : ℝ) ≤ (wBar n) ^ 2 := by
        calc Real.exp (j : ℝ)
            ≤ Real.exp (2 * Real.log (wBar n)) := Real.exp_le_exp.mpr hj_le
          _ = Real.exp (Real.log ((wBar n) ^ 2)) := by rw [Real.log_pow]; norm_num
          _ = (wBar n) ^ 2 := Real.exp_log (pow_pos (by linarith) 2)
      rw [layerRadius_eq]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hlam.le) hn_pos.le)
        (by positivity)
    have hsum_le :
        ∑ j ∈ Finset.range (lBar n), layerRadius n d lam j ≤
          (lBar n : ℝ) * (lam * (wBar n) ^ 2 / n) ^ (1 / (d : ℝ)) :=
      (Finset.sum_le_sum hterm_le).trans_eq (by simp [Finset.sum_const])
    have hpow_le :
        (∑ j ∈ Finset.range (lBar n), layerRadius n d lam j) ^ d * n ≤
          (lBar n : ℝ) ^ d * lam * (wBar n) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (lBar n), layerRadius n d lam j :=
        Finset.sum_nonneg fun j _ ↦ (layerRadius_pos hn_pos hlam d j).le
      have h1 := pow_le_pow_left₀ hsum_nn hsum_le d
      have h2 : ((lBar n : ℝ) * (lam * (wBar n) ^ 2 / n) ^ (1 / (d : ℝ))) ^ d * n =
          (lBar n : ℝ) ^ d * lam * (wBar n) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((lam * (wBar n) ^ 2 / n) ^ (1 / (d : ℝ))) d,
          ← Real.rpow_mul (by positivity)]
        have hdne : (d : ℝ) ≠ 0 := by positivity
        rw [one_div_mul_cancel hdne, Real.rpow_one]
        field_simp [hn_pos.ne']
      exact (mul_le_mul_of_nonneg_right h1 hn_pos.le).trans_eq h2
    have hlBar_le : (lBar n : ℝ) ≤ Kl * Real.log (Real.log n) := by
      have hceil_le : (lBar n : ℝ) ≤ 2 * Real.log (wBar n) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg zero_le_two (Real.log_nonneg hwB1.le))).le
      have hlog_wBar : Real.log (wBar n) =
          (1 / (3 - τ)) * (Real.log ((2 : ℝ) ^ d / lam) + Real.log (Real.log n)) := by
        dsimp [wBar]
        rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) hlog_pos.ne']
      have h1 : Real.log ((2 : ℝ) ^ d / lam) ≤ |Real.log ((2 : ℝ) ^ d / lam)| := le_abs_self _
      have hstep : Real.log ((2 : ℝ) ^ d / lam) + Real.log (Real.log n) ≤
          (|Real.log ((2 : ℝ) ^ d / lam)| + 1) * Real.log (Real.log n) := by
        nlinarith [abs_nonneg (Real.log ((2 : ℝ) ^ d / lam))]
      have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 / (3 - τ))
      have hrew : 2 * Real.log (wBar n) =
          (2 / (3 - τ)) * (Real.log ((2 : ℝ) ^ d / lam) + Real.log (Real.log n)) := by
        rw [hlog_wBar]; ring
      have h2 : 2 * Real.log (wBar n) ≤
          (2 / (3 - τ)) * (|Real.log ((2 : ℝ) ^ d / lam)| + 1) * Real.log (Real.log n) := by
        rw [hrew]; linarith
      dsimp [Kl]; nlinarith
    have hwBar_sq : (wBar n) ^ 2 =
        ((2 : ℝ) ^ d / lam) ^ (2 / (3 - τ)) * Real.log n ^ (2 / (3 - τ)) := by
      dsimp [wBar]
      rw [← Real.rpow_natCast (((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ))) 2,
        ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) hlog_pos.le]
      have hexp : 1 / (3 - τ) * ((2 : ℕ) : ℝ) = 2 / (3 - τ) := by norm_num; ring
      rw [hexp]
    have hKdev_le : (4 : ℝ) ^ d * ((lBar n : ℝ) ^ d * lam * (wBar n) ^ 2) ≤ μfn n := by
      have hlpow : (lBar n : ℝ) ^ d ≤ Kl ^ d * (Real.log (Real.log n)) ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlBar_le d
      have hmu_ge' : Kdev * denom n ≤ μfn n := (le_div_iff₀ hden_pos).mp hrat
      calc (4 : ℝ) ^ d * ((lBar n : ℝ) ^ d * lam * (wBar n) ^ 2)
          ≤ (4 : ℝ) ^ d * ((Kl ^ d * (Real.log (Real.log n)) ^ d) * lam * (wBar n) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlpow hlam.le)
                (sq_nonneg _)) (by positivity)
        _ = Kdev * denom n := by rw [hwBar_sq]; dsimp [Kdev, denom]; ring
        _ ≤ μfn n := hmu_ge'
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ d)]
    calc (∑ j ∈ Finset.range (lBar n), layerRadius n d lam j) ^ d * n * (4 : ℝ) ^ d
        ≤ ((lBar n : ℝ) ^ d * lam * (wBar n) ^ 2) * (4 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (4 : ℝ) ^ d * ((lBar n : ℝ) ^ d * lam * (wBar n) ^ 2) := mul_comm _ _
      _ ≤ μfn n := hKdev_le
  have hev_core_prob : ∀ᶠ n : ℝ in atTop, (2 : ℝ) ^ d / (lam * (wBar n) ^ 2) ≤ pA / 4 := by
    have hsq : Tendsto (fun n : ℝ ↦ (wBar n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hwBar_atTop
    filter_upwards [hsq.eventually_ge_atTop ((2 : ℝ) ^ d / (lam * (pA / 4))), hev_basic] with
        n hge ⟨_, _, _, hwB1⟩
    rw [div_le_iff₀ (by positivity : 0 < lam * (wBar n) ^ 2)]
    have h1 := (div_le_iff₀ (by positivity : 0 < lam * (pA / 4))).mp hge
    linarith
  have hev_upper : ∀ᶠ n : ℝ in atTop, Real.exp (-(2 * Real.log 2 - 1) * μfn n) ≤ pA / 4 := by
    have hneg : Tendsto (fun n : ℝ ↦ -(2 * Real.log 2 - 1) * μfn n) atTop atBot := by
      have h := tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop two_mul_log_two_sub_one_pos hμ_atTop)
      simpa only [Function.comp_def, neg_mul] using h
    exact (Real.tendsto_exp_atBot.comp hneg).eventually
      (Iic_mem_nhds (div_pos hpA (by norm_num)))
  have hev_layer0 : ∀ᶠ n : ℝ in atTop, 4 / ((α₀ / (2 : ℝ) ^ d) * μfn n) ≤ 1 / 2 := by
    filter_upwards [hμ_atTop.eventually_ge_atTop (8 * (2 : ℝ) ^ d / α₀)] with n hge
    have hmu_pos : 0 < μfn n := lt_of_lt_of_le (by positivity) hge
    have hrate_pos : 0 < (α₀ / (2 : ℝ) ^ d) * μfn n := by positivity
    rw [div_le_iff₀ hrate_pos]
    have h1 := (div_le_iff₀ hα₀).mp hge
    have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have h3 : 8 ≤ (α₀ / (2 : ℝ) ^ d) * μfn n := by
      rw [show (α₀ / (2 : ℝ) ^ d) * μfn n = α₀ * μfn n / (2 : ℝ) ^ d by ring, le_div_iff₀ h2d]
      linarith
    linarith
  filter_upwards [hev_basic, hev_sep, hev_core, hev_dev, hev_core_prob, hev_upper,
    hev_layer0] with n h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Fixed-`(n, C)` probability lower bound for Lemma 3 once the 7 asymptotic inequalities hold. -/
private theorem cellNiceness_fixed_bound {d : ℕ} {n τ lam wHat : ℝ}
    (hd : 0 < d) (hτ1 : 1 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    (C : Cell d)
    (hn1 : 1 < n) (hlog1 : 1 < Real.log n)
    (hwB1 : 1 < ((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ)))
    (hμ_ge : wHat ^ (τ - 1) ≤ C.width ^ d * n)
    (hsep : Real.exp
      (((Nat.ceil (2 * Real.log (((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ)))) : ℝ) + 1) /
        2) < wHat)
    (hcore : Nat.ceil (2 * Real.log (((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ)))) ≤
      coreTargetLayer n lam)
    (hdev :
      (∑ j ∈ Finset.range
          (Nat.ceil (2 * Real.log (((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ))))),
        layerRadius n d lam j) ^ d * n ≤ (C.width ^ d * n) / (4 : ℝ) ^ d)
    (hB_n :
      (2 : ℝ) ^ d / (lam * (((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ))) ^ 2) ≤
        ((1 - Real.exp (-1)) * (1 / 2) *
          (layerPathProbLower τ lam / (2 - layerPathProbLower τ lam))) / 4)
    (hU_n :
      Real.exp (-(2 * Real.log 2 - 1) * (C.width ^ d * n)) ≤
        ((1 - Real.exp (-1)) * (1 / 2) *
          (layerPathProbLower τ lam / (2 - layerPathProbLower τ lam))) / 4)
    (hL0_n :
      4 / (((1 - Real.exp (-((τ - 1) / 2))) / (2 : ℝ) ^ d) * (C.width ^ d * n)) ≤ 1 / 2) :
    let q := layerPathProbLower τ lam
    let α₀ := 1 - Real.exp (-((τ - 1) / 2))
    let pA := (1 - Real.exp (-1)) * (1 / 2) * (q / (2 - q))
    let c₁ := (q / 2) * (α₀ / (2 * (2 : ℝ) ^ d))
    let μ := C.width ^ d * n
    pA / 2 ≤ (poissonListLaw n.toNNReal (vertexLaw d τ)).real
      {pts | IsNiceCell n d lam wHat (c₁ * μ) (2 * μ) C.toSet pts} := by
  classical
  let _ := isProbabilityMeasure_weightMeasure hτ1
  let _ := isProbabilityMeasure_vertexLaw d hτ1
  intro q α₀ pA c₁ μ
  let wBar : ℝ := ((2 : ℝ) ^ d / lam * Real.log n) ^ (1 / (3 - τ))
  let lBar : ℕ := Nat.ceil (2 * Real.log wBar)
  have hq_pos : 0 < q := layerPathProbLower_pos hτ1 hτ3 hlam
  have hq_lt_one : q < 1 := by
    have h1 := layerPathProbLower_le_prod hτ1 hτ3 hlam 0 1
    simp only [Finset.prod_range_one, add_zero, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero,
      mul_one] at h1
    linarith [Real.exp_pos (-layerRateConst τ lam)]
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]; have : Real.exp (-((τ - 1) / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hα₀_eq : (weightMeasure τ).real (layerInterval 0) = α₀ := by
    have h1 := weightMeasure_real_Ico hτ1 (w₁ := 1) (w₂ := Real.exp (1 / 2)) le_rfl
      (Real.one_le_exp (by norm_num))
    have hI : layerInterval 0 = Set.Ico (1 : ℝ) (Real.exp (1 / 2)) := by
      rw [layerInterval_eq 0]; norm_num
    rw [hI, h1, Real.one_rpow, ← Real.exp_mul]
    dsimp [α₀]
    congr 2
    ring
  have hpA_pos : 0 < pA := by
    have h1 : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      linarith
    have h2 : 0 < 2 - q := by linarith
    dsimp [pA]; positivity
  have hn_pos : 0 < n := by linarith
  have hμ_pos : 0 < μ := mul_pos (pow_pos C.width_pos d) hn_pos
  have hlBar_pos : 0 < lBar := Nat.ceil_pos.mpr (mul_pos zero_lt_two (Real.log_pos hwB1))
  have hwBar_le_layer : wBar ≤ Real.exp ((lBar : ℝ) / 2) := by
    have hceil : 2 * Real.log wBar ≤ (lBar : ℝ) := Nat.le_ceil _
    calc wBar = Real.exp (Real.log wBar) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((lBar : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
  have hwBar_le_wHat : wBar ≤ wHat :=
    (hwBar_le_layer.trans (Real.exp_le_exp.mpr (by linarith))).trans hsep.le
  have hwHat_ge_one : 1 ≤ wHat := hwB1.le.trans hwBar_le_wHat
  have hdev_C : ∑ j ∈ Finset.range lBar, layerRadius n d lam j ≤ C.width / 4 := by
    have hpow : (∑ j ∈ Finset.range lBar, layerRadius n d lam j) ^ d ≤ (C.width / 4) ^ d := by
      have h1 : (∑ j ∈ Finset.range lBar, layerRadius n d lam j) ^ d * n ≤
          (C.width / 4) ^ d * n := hdev.trans_eq (by rw [div_pow]; ring)
      exact le_of_mul_le_mul_right h1 hn_pos
    by_contra hlt
    push Not at hlt
    have hgt := pow_lt_pow_left₀ hlt (by positivity [C.width_pos.le]) hd.ne'
    linarith
  -- 4-way disjoint partition `cls : VertexState d → Fin 4`
  set C' : Cell d := shrinkCell C
  let R₀ : Set (VertexState d) := C.toSet ×ˢ Set.Ici wHat
  let R₁ : Set (VertexState d) := C'.toSet ×ˢ layerInterval 0
  let R₂ : Set (VertexState d) :=
    Set.univ ×ˢ Set.Ico (Real.exp (1 / 2)) (Real.exp (((lBar : ℝ) + 1) / 2))
  have hR₀_meas : MeasurableSet R₀ := C.measurableSet_toSet.prod measurableSet_Ici
  have hR₁_meas : MeasurableSet R₁ := C'.measurableSet_toSet.prod (measurableSet_layerInterval 0)
  have hR₂_meas : MeasurableSet R₂ := MeasurableSet.univ.prod measurableSet_Ico
  have hdisj01 : Disjoint R₀ R₁ := by
    rw [Set.disjoint_left]
    intro v h0 h1
    have hlt1 : Real.exp (1 / 2) ≤ Real.exp (((lBar : ℝ) + 1) / 2) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ (lBar : ℝ) := Nat.cast_nonneg _; linarith)
    have hv1 : v.2 < Real.exp (1 / 2) := by
      simpa using (mem_layerInterval_iff.mp h1.2).2
    have hv0 : wHat ≤ v.2 := h0.2
    linarith
  have hdisj02 : Disjoint R₀ R₂ := by
    rw [Set.disjoint_left]
    intro v h0 h2
    have hv0 : wHat ≤ v.2 := h0.2
    have hv2 : v.2 < Real.exp (((lBar : ℝ) + 1) / 2) := h2.2.2
    linarith
  have hdisj12 : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]
    intro v h1 h2
    have hv1 : v.2 < Real.exp (1 / 2) := by simpa using (mem_layerInterval_iff.mp h1.2).2
    have hv2 : Real.exp (1 / 2) ≤ v.2 := h2.2.1
    linarith
  let cls : VertexState d → Fin 4 := fun v ↦
    if v ∈ R₀ then 0 else if v ∈ R₁ then 1 else if v ∈ R₂ then 2 else 3
  have hpre0 : cls ⁻¹' {0} = R₀ := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, cls]
    by_cases h0 : v ∈ R₀
    · simp [h0]
    · by_cases h1 : v ∈ R₁
      · simp [h0, h1]
      · by_cases h2 : v ∈ R₂ <;> simp [h0, h1, h2]
  have hpre1 : cls ⁻¹' {1} = R₁ := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, cls]
    by_cases h1 : v ∈ R₁
    · simp [Set.disjoint_right.mp hdisj01 h1, h1]
    · by_cases h0 : v ∈ R₀
      · simp [h0, h1]
      · by_cases h2 : v ∈ R₂ <;> simp [h0, h1, h2]
  have hpre2 : cls ⁻¹' {2} = R₂ := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, cls]
    by_cases h2 : v ∈ R₂
    · simp [Set.disjoint_right.mp hdisj02 h2, Set.disjoint_right.mp hdisj12 h2, h2]
    · by_cases h0 : v ∈ R₀
      · simp [h0, h2]
      · by_cases h1 : v ∈ R₁ <;> simp [h0, h1, h2]
  have hcls_meas : Measurable cls := by
    refine measurable_to_countable' fun j ↦ ?_
    fin_cases j <;> dsimp only
    · change MeasurableSet (cls ⁻¹' {0}); rw [hpre0]; exact hR₀_meas
    · change MeasurableSet (cls ⁻¹' {1}); rw [hpre1]; exact hR₁_meas
    · change MeasurableSet (cls ⁻¹' {2}); rw [hpre2]; exact hR₂_meas
    · change MeasurableSet (cls ⁻¹' {3})
      have hpre3 : cls ⁻¹' {3} = (R₀ ∪ R₁ ∪ R₂)ᶜ := by
        ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_union, cls]
        by_cases h0 : v ∈ R₀
        · simp [h0]
        · by_cases h1 : v ∈ R₁
          · simp [h0, h1]
          · by_cases h2 : v ∈ R₂ <;> simp [h0, h1, h2]
      rw [hpre3]; exact ((hR₀_meas.union hR₁_meas).union hR₂_meas).compl
  let μAll := poissonListLaw n.toNNReal (vertexLaw d τ)
  let μComp (j : Fin 4) : Measure (PointList (VertexState d)) :=
    poissonListLaw (n.toNNReal * (vertexLaw d τ (cls ⁻¹' {j})).toNNReal)
      (condProbOr (vertexLaw d τ) (cls ⁻¹' {j}))
  have hprobComp (j : Fin 4) : IsProbabilityMeasure (μComp j) := by dsimp [μComp]; infer_instance
  let trip : PointList (VertexState d) →
      PointList (VertexState d) × (PointList (VertexState d) × PointList (VertexState d)) :=
    fun pts ↦ (splitPointList cls pts 0, (splitPointList cls pts 1, splitPointList cls pts 2))
  have htrip_meas : Measurable trip :=
    ((measurable_pi_apply (0 : Fin 4)).comp (measurable_splitPointList hcls_meas)).prodMk
      (((measurable_pi_apply (1 : Fin 4)).comp (measurable_splitPointList hcls_meas)).prodMk
        ((measurable_pi_apply (2 : Fin 4)).comp (measurable_splitPointList hcls_meas)))
  have htrip_law : μAll.map trip = (μComp 0).prod ((μComp 1).prod (μComp 2)) := by
    have hcomp : trip = (fun f : Fin 4 → PointList (VertexState d) ↦ (f 0, (f 1, f 2))) ∘
        splitPointList cls := rfl
    have hmp := measurePreserving_fin4_triple μComp
    rw [hcomp, ← Measure.map_map hmp.measurable (measurable_splitPointList hcls_meas),
      map_splitPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hcls_meas]
    exact hmp.map_eq
  -- Define events `E₁`, `E₂`, `E₂₃` and prove their measurability
  let r₁Rate : ℝ := (α₀ / (2 : ℝ) ^ d) * μ
  let E₁ : Set (PointList (VertexState d)) := {L₀ | 0 < L₀.1}
  let E₂ : Set (PointList (VertexState d)) :=
    {L₁ | r₁Rate / 2 < (L₁.1 : ℝ) ∧ ∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d}
  let E₂₃ : Set (PointList (VertexState d) × PointList (VertexState d)) :=
    {p | p.1 ∈ E₂ ∧ (q / 2) * (p.1.1 : ℝ) ≤
      ((Finset.univ.filter fun i : Fin p.1.1 ↦
        HasTightLayerPath n d lam (p.1.2 i).1 0 lBar p.2).card : ℝ)}
  have hbox_meas : MeasurableSet {L₁ : PointList (VertexState d) |
      ∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d} := by
    rw [measurableSet_pointList_iff]
    intro m
    change MeasurableSet {x : Fin m → VertexState d | ∀ i : Fin m, (x i).1 ∈ unitBox d}
    have heq : {x : Fin m → VertexState d | ∀ i : Fin m, (x i).1 ∈ unitBox d} =
        ⋂ i : Fin m, (fun x : Fin m → VertexState d ↦ (x i).1) ⁻¹' unitBox d := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_unitBox d)
  have hE₁_meas : MeasurableSet E₁ := measurableSet_lt measurable_const measurable_pointList_len_nat
  have hE₂_meas : MeasurableSet E₂ :=
    (measurableSet_lt measurable_const measurable_pointList_len_real).inter hbox_meas
  have hE₂₃_meas : MeasurableSet E₂₃ := by
    let nth (k : ℕ) (L : PointList (VertexState d)) : VertexState d :=
      if h : k < L.1 then L.2 ⟨k, h⟩ else (0, 0)
    have hnth_meas (k : ℕ) : Measurable (nth k) := by
      refine measurable_from_pointList fun m ↦ ?_
      by_cases hk : k < m
      · convert measurable_pi_apply (⟨k, hk⟩ : Fin m) using 1
        funext x; simp [nth, hk]
      · convert measurable_const (a := ((0, 0) : VertexState d)) using 1
        funext x; simp [nth, hk]
    let ind (k : ℕ) (p : PointList (VertexState d) × PointList (VertexState d)) : ℝ :=
      ({q' : (Fin d → ℝ) × PointList (VertexState d) |
          HasTightLayerPath n d lam q'.1 0 lBar q'.2}).indicator
        (fun _ ↦ (1 : ℝ)) ((nth k p.1).1, p.2)
    have hind_meas (k : ℕ) : Measurable (ind k) :=
      (measurable_const.indicator
        (measurableSet_hasTightLayerPath_uncurry n d lam 0 lBar)).comp
        ((measurable_fst.comp ((hnth_meas k).comp measurable_fst)).prodMk measurable_snd)
    have hslice_eq :
        {p : PointList (VertexState d) × PointList (VertexState d) |
          (q / 2) * (p.1.1 : ℝ) ≤
            ((Finset.univ.filter fun i : Fin p.1.1 ↦
              HasTightLayerPath n d lam (p.1.2 i).1 0 lBar p.2).card : ℝ)} =
          ⋃ m : ℕ, {p | p.1.1 = m} ∩
            {p | (q / 2) * (m : ℝ) ≤ ∑ k ∈ Finset.range m, ind k p} := by
      ext ⟨L₁, L₂⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨L₁.1, rfl, ?_⟩
        refine h.trans_eq ?_
        rw [Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ind, nth]
        by_cases hp : HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂
        · simp [hp, i.2]
        · simp [hp, i.2]
      · rintro ⟨m, rfl, h⟩
        refine h.trans_eq ?_
        rw [Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [ind, nth]
        by_cases hp : HasTightLayerPath n d lam (L₁.2 i).1 0 lBar L₂
        · simp [hp, i.2]
        · simp [hp, i.2]
    have hE₂₃_eq : E₂₃ = Prod.fst ⁻¹' E₂ ∩
        {p : PointList (VertexState d) × PointList (VertexState d) |
          (q / 2) * (p.1.1 : ℝ) ≤
            ((Finset.univ.filter fun i : Fin p.1.1 ↦
              HasTightLayerPath n d lam (p.1.2 i).1 0 lBar p.2).card : ℝ)} := rfl
    rw [hE₂₃_eq]
    refine (measurable_fst hE₂_meas).inter ?_
    rw [hslice_eq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.inter ?_ ?_
    · exact (measurable_pointList_len_nat.comp measurable_fst) (measurableSet_singleton m)
    · exact measurableSet_le measurable_const
        (Finset.measurable_sum (Finset.range m) fun k _ ↦ hind_meas k)
  -- Bound `μComp 0 E₁ ≥ 1 - exp (-1)`
  have hμ₀_ge : ENNReal.ofReal (1 - Real.exp (-1)) ≤ μComp 0 E₁ := by
    have hmap := map_fst_poissonListLaw (n.toNNReal * (vertexLaw d τ (cls ⁻¹' {0})).toNNReal)
      (condProbOr (vertexLaw d τ) (cls ⁻¹' {0}))
    have heq : μComp 0 E₁ = Po(n.toNNReal * (vertexLaw d τ (cls ⁻¹' {0})).toNNReal)
        {m : ℕ | 0 < m} := by
      have hpre : E₁ = (fun pts : PointList (VertexState d) ↦ pts.1) ⁻¹' {m : ℕ | 0 < m} := rfl
      rw [hpre, ← Measure.map_apply measurable_pointList_len_nat .of_discrete]
      exact congrArg (fun ν : Measure ℕ ↦ ν {m : ℕ | 0 < m}) hmap
    rw [heq]
    have hrate_ge : (1 : ℝ) ≤
        ((n.toNNReal * (vertexLaw d τ (cls ⁻¹' {0})).toNNReal : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hn_pos.le, ENNReal.coe_toNNReal_eq_toReal,
        hpre0, vertexLaw_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        boxUniform_cell_toSet, weightMeasure_Ici hτ1 hwHat_ge_one,
        ENNReal.toReal_ofReal (pow_nonneg C.width_pos.le d),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
      have hwpos : 0 < wHat := by linarith
      have hpow_mul : wHat ^ (τ - 1) * wHat ^ (-(τ - 1)) = 1 := by
        rw [← Real.rpow_add hwpos, add_neg_cancel, Real.rpow_zero]
      have h1 := mul_le_mul_of_nonneg_right hμ_ge (Real.rpow_nonneg hwpos.le (-(τ - 1)))
      linarith
    have hpo := poissonMeasure_real_pos (n.toNNReal * (vertexLaw d τ (cls ⁻¹' {0})).toNNReal)
    rw [measureReal_def] at hpo
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpo]
    linarith [Real.exp_le_exp.mpr (show -((n.toNNReal *
      (vertexLaw d τ (cls ⁻¹' {0})).toNNReal : ℝ≥0) : ℝ) ≤ -1 by linarith)]
  -- Bound `μComp 1 E₂ ≥ 1 / 2`
  have hμ₁_ge : ENNReal.ofReal (1 / 2) ≤ μComp 1 E₂ := by
    let r1nn : ℝ≥0 := n.toNNReal * (vertexLaw d τ (cls ⁻¹' {1})).toNNReal
    have hrate1 : (r1nn : ℝ) = r₁Rate := by
      change ((n.toNNReal * (vertexLaw d τ (cls ⁻¹' {1})).toNNReal : ℝ≥0) : ℝ) = r₁Rate
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hn_pos.le, ENNReal.coe_toNNReal_eq_toReal,
        hpre1, vertexLaw_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
        boxUniform_cell_toSet, ← measureReal_def, hα₀_eq]
      dsimp [C', shrinkCell, r₁Rate, μ]
      rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith [C.width_pos]) d), div_pow]
      ring
    have hlen_ge : ENNReal.ofReal (1 / 2) ≤
        μComp 1 {L₁ : PointList (VertexState d) | r₁Rate / 2 < (L₁.1 : ℝ)} := by
      have hmap := map_fst_poissonListLaw r1nn (condProbOr (vertexLaw d τ) (cls ⁻¹' {1}))
      have heq_compl :
          μComp 1 {L₁ : PointList (VertexState d) | (L₁.1 : ℝ) ≤ r₁Rate / 2} =
            Po(r1nn) {k : ℕ | (k : ℝ) ≤ (r1nn : ℝ) / 2} := by
        have hpre : {L₁ : PointList (VertexState d) | (L₁.1 : ℝ) ≤ r₁Rate / 2} =
            (fun pts : PointList (VertexState d) ↦ pts.1) ⁻¹'
              {k : ℕ | (k : ℝ) ≤ (r1nn : ℝ) / 2} := by ext L₁; simp [hrate1]
        rw [hpre, ← Measure.map_apply measurable_pointList_len_nat .of_discrete]
        exact congrArg (fun ν : Measure ℕ ↦ ν {k : ℕ | (k : ℝ) ≤ (r1nn : ℝ) / 2}) hmap
      have hle_half :
          (μComp 1).real {L₁ : PointList (VertexState d) | (L₁.1 : ℝ) ≤ r₁Rate / 2} ≤ 1 / 2 := by
        rw [measureReal_def, heq_compl, ← measureReal_def]
        have hr1_pos : 0 < (r1nn : ℝ) := by rw [hrate1]; dsimp [r₁Rate]; positivity
        refine (poissonMeasure_real_le_half (r := r1nn) hr1_pos).trans ?_
        rw [hrate1]
        exact hL0_n
      have hmeas_le : MeasurableSet {L₁ : PointList (VertexState d) | (L₁.1 : ℝ) ≤ r₁Rate / 2} :=
        measurableSet_le measurable_pointList_len_real measurable_const
      have hcompl_set : {L₁ : PointList (VertexState d) | r₁Rate / 2 < (L₁.1 : ℝ)} =
          {L₁ : PointList (VertexState d) | (L₁.1 : ℝ) ≤ r₁Rate / 2}ᶜ := by ext L₁; simp [not_le]
      rw [hcompl_set, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← measureReal_def, probReal_compl_eq_one_sub hmeas_le]
      linarith
    have hae_box : μComp 1 {L₁ : PointList (VertexState d) |
        ¬∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d} = 0 := by
      let Q₁ := condProbOr (vertexLaw d τ) (cls ⁻¹' {1})
      have hQ₁_zero : Q₁ {v : VertexState d | v.1 ∉ unitBox d} = 0 := by
        have hpos1 : vertexLaw d τ (cls ⁻¹' {1}) ≠ 0 := by
          rw [hpre1, vertexLaw_eq_prod, Measure.prod_prod, boxUniform_cell_toSet]
          have h1 : ENNReal.ofReal (C'.width ^ d) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (pow_pos C'.width_pos d)).ne'
          have h2 : weightMeasure τ (layerInterval 0) ≠ 0 := by
            intro hz
            have h0 : (weightMeasure τ).real (layerInterval 0) = 0 := by
              rw [measureReal_def, hz, ENNReal.toReal_zero]
            linarith [hα₀_eq, hα₀_pos]
          exact mul_ne_zero h1 h2
        have hsmul := congrArg (fun ν : Measure (VertexState d) ↦
            ν {v : VertexState d | v.1 ∉ unitBox d})
          (smul_condProbOr_eq_restrict (vertexLaw d τ) (cls ⁻¹' {1}))
        simp only [smul_apply, smul_eq_mul] at hsmul
        have hmeas_nb : MeasurableSet {v : VertexState d | v.1 ∉ unitBox d} :=
          (measurable_fst (measurableSet_unitBox d)).compl
        rw [Measure.restrict_apply hmeas_nb] at hsmul
        have hzero_inter :
            vertexLaw d τ ({v : VertexState d | v.1 ∉ unitBox d} ∩ cls ⁻¹' {1}) = 0 := by
          have hemp : {v : VertexState d | v.1 ∉ unitBox d} ∩ cls ⁻¹' {1} = ∅ := by
            ext v
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hpre1, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hnot h1
            exact hnot (C.toSet_subset_unitBox (shrinkCell_subset C h1.1))
          rw [hemp, measure_empty]
        rw [hzero_inter] at hsmul
        exact (mul_eq_zero.mp hsmul).resolve_left hpos1
      change (poissonListLaw r1nn Q₁) ({L₁ : PointList (VertexState d) |
        ∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d}ᶜ) = 0
      rw [poissonListLaw_apply _ _ hbox_meas.compl, tsum_eq_zero_iff]
      intro m
      have hpi0 : (Measure.pi fun _ : Fin m ↦ Q₁)
          {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} = 0 := by
        have hsub : {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} ⊆
            ⋃ i : Fin m, (fun x : Fin m → VertexState d ↦ x i) ⁻¹'
              {v : VertexState d | v.1 ∉ unitBox d} := by
          intro x hx; push Not at hx; obtain ⟨i, hi⟩ := hx; exact Set.mem_iUnion.mpr ⟨i, hi⟩
        refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
        rw [← Measure.map_apply (measurable_pi_apply i)
            ((measurable_fst (measurableSet_unitBox d)).compl),
          (measurePreserving_eval (fun _ : Fin m ↦ Q₁) i).map_eq]
        exact hQ₁_zero
      change Po(r1nn) {m} *
          (Measure.pi fun _ : Fin m ↦ Q₁)
            {x : Fin m → VertexState d | ¬∀ i : Fin m, (x i).1 ∈ unitBox d} = 0
      rw [hpi0, mul_zero]
    refine hlen_ge.trans ?_
    have hsub : {L₁ : PointList (VertexState d) | r₁Rate / 2 < (L₁.1 : ℝ)} ⊆
        E₂ ∪ {L₁ : PointList (VertexState d) | ¬∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d} := by
      intro L₁ hL₁
      by_cases hb : ∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d
      · exact Or.inl ⟨hL₁, hb⟩
      · exact Or.inr hb
    calc μComp 1 {L₁ | r₁Rate / 2 < (L₁.1 : ℝ)}
        ≤ μComp 1 (E₂ ∪ {L₁ | ¬∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d}) := measure_mono hsub
      _ ≤ μComp 1 E₂ + μComp 1 {L₁ | ¬∀ i : Fin L₁.1, (L₁.2 i).1 ∈ unitBox d} :=
          measure_union_le _ _
      _ = μComp 1 E₂ := by rw [hae_box, add_zero]
  -- Bound `(μComp 1).prod (μComp 2) E₂₃ ≥ (1 / 2) * (q / (2 - q))`
  have hR₂_cover : ∀ v : VertexState d,
      (∃ t : Fin lBar, v.2 ∈ layerInterval (t.1 + 1)) → v ∈ R₂ := by
    rintro v ⟨t, ht⟩
    have ht' := mem_layerInterval_iff.mp ht
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := Nat.cast_nonneg t.1
      exact (Real.exp_le_exp.mpr (by push_cast; linarith)).trans ht'.1
    · have htr : ((t.1 + 1 : ℕ) : ℝ) ≤ (lBar : ℝ) := by exact_mod_cast t.2
      exact ht'.2.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hμ₁₂_ge : ENNReal.ofReal ((1 / 2) * (q / (2 - q))) ≤
      ((μComp 1).prod (μComp 2)) E₂₃ := by
    rw [Measure.prod_apply hE₂₃_meas]
    have hpt : ∀ L₁ : PointList (VertexState d),
        E₂.indicator (fun _ ↦ ENNReal.ofReal (q / (2 - q))) L₁ ≤
          μComp 2 (Prod.mk L₁ ⁻¹' E₂₃) := by
      intro L₁
      by_cases hL₁ : L₁ ∈ E₂
      · rw [Set.indicator_of_mem hL₁]
        have hL₁_pos : 0 < L₁.1 := by
          have hr1 : 0 < r₁Rate / 2 := by dsimp [r₁Rate]; positivity
          exact_mod_cast lt_trans hr1 hL₁.1
        have hmark := markov_layer_paths_fixed hd hτ1 hτ3 hlam hn_pos hcore R₂ hR₂_meas
          hR₂_cover L₁ hL₁_pos hL₁.2
        simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hmark
        have hμ2_eq : μComp 2 = poissonListLaw (n.toNNReal * (vertexLaw d τ R₂).toNNReal)
            (condProbOr (vertexLaw d τ) R₂) := by dsimp [μComp]; rw [hpre2]
        rw [hμ2_eq]
        exact hmark.trans (measure_mono fun L₂ hL₂ ↦ ⟨hL₁, hL₂⟩)
      · rw [Set.indicator_of_notMem hL₁]; exact bot_le
    calc ENNReal.ofReal ((1 / 2) * (q / (2 - q)))
        = ENNReal.ofReal (q / (2 - q)) * ENNReal.ofReal (1 / 2) := by
          rw [mul_comm, ENNReal.ofReal_mul (div_nonneg hq_pos.le (by linarith))]
      _ ≤ ENNReal.ofReal (q / (2 - q)) * μComp 1 E₂ := mul_le_mul' le_rfl hμ₁_ge
      _ = ∫⁻ L₁, E₂.indicator (fun _ ↦ ENNReal.ofReal (q / (2 - q))) L₁ ∂μComp 1 := by
          rw [lintegral_indicator_const hE₂_meas]
      _ ≤ ∫⁻ L₁, μComp 2 (Prod.mk L₁ ⁻¹' E₂₃) ∂μComp 1 := lintegral_mono hpt
  -- Combine Event A, Event B, Event U
  let A : Set (PointList (VertexState d)) := trip ⁻¹' (E₁ ×ˢ E₂₃)
  have hA_ge : pA ≤ μAll.real A := by
    have henn : ENNReal.ofReal pA ≤ μAll A := by
      have h1 : μAll A = (μComp 0 E₁) * (((μComp 1).prod (μComp 2)) E₂₃) := by
        rw [← Measure.map_apply htrip_meas (hE₁_meas.prod hE₂₃_meas), htrip_law, Measure.prod_prod]
      rw [h1]
      have h1e : 0 ≤ 1 - Real.exp (-1) := by
        have : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
        linarith
      calc ENNReal.ofReal pA
          = ENNReal.ofReal (1 - Real.exp (-1)) * ENNReal.ofReal ((1 / 2) * (q / (2 - q))) := by
            dsimp [pA]; rw [mul_assoc, ENNReal.ofReal_mul h1e]
        _ ≤ μComp 0 E₁ * ((μComp 1).prod (μComp 2)) E₂₃ := mul_le_mul' hμ₀_ge hμ₁₂_ge
    rw [measureReal_def]
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
    rwa [ENNReal.toReal_ofReal hpA_pos.le] at hreal
  let B : Set (PointList (VertexState d)) :=
    {pts | (cellHeavySubgraph n d lam C wBar pts).graph.Preconnected}
  have hB_compl_le : μAll.real Bᶜ ≤ pA / 4 := by
    have hlem2 := lemma_connected_core hd hτ1 hlam hn_pos C hwB1.le
    have hexp_simp : Real.exp (-(lam * wBar ^ (3 - τ) / (2 : ℝ) ^ d)) * n = 1 := by
      have h3t : (3 - τ) ≠ 0 := by linarith
      have hrpow : wBar ^ (3 - τ) = (2 : ℝ) ^ d / lam * Real.log n := by
        dsimp [wBar]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h3t, Real.rpow_one]
      rw [hrpow]
      have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
      have harg : lam * ((2 : ℝ) ^ d / lam * Real.log n) / (2 : ℝ) ^ d = Real.log n := by
        field_simp [hlam.ne', h2d]
      rw [harg, Real.exp_neg, Real.exp_log hn_pos, inv_mul_cancel₀ hn_pos.ne']
    have hC_le_1 : (2 * C.width) ^ d ≤ (2 : ℝ) ^ d := by
      rw [mul_pow]
      have : C.width ^ d ≤ 1 := pow_le_one₀ C.width_pos.le (C.width_le_one hd)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have hRHS_le : ((2 * C.width) ^ d / (lam * wBar ^ 2)) *
        Real.exp (-(lam * wBar ^ (3 - τ) / (2 : ℝ) ^ d)) * n ≤ pA / 4 := by
      rw [mul_assoc, hexp_simp, mul_one]
      exact (div_le_div_of_nonneg_right hC_le_1 (by positivity)).trans hB_n
    rw [probReal_compl_eq_one_sub (measurableSet_cellHeavySubgraph_preconnected n d lam C wBar)]
    linarith
  let U : Set (PointList (VertexState d)) :=
    {pts | ((filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts).1 : ℝ) ≤ 2 * μ}
  have hU_compl_le : μAll.real Uᶜ ≤ pA / 4 := by
    let RC : Set (VertexState d) := C.toSet ×ˢ Set.univ
    have hRC_meas : MeasurableSet RC := C.measurableSet_toSet.prod MeasurableSet.univ
    let rCnn : ℝ≥0 := n.toNNReal * (vertexLaw d τ RC).toNNReal
    have hrateC : (rCnn : ℝ) = μ := by
      change ((n.toNNReal * (vertexLaw d τ RC).toNNReal : ℝ≥0) : ℝ) = C.width ^ d * n
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hn_pos.le, ENNReal.coe_toNNReal_eq_toReal,
        vertexLaw_eq_prod, Measure.prod_prod, measure_univ, mul_one,
        boxUniform_cell_toSet, ENNReal.toReal_ofReal (pow_nonneg C.width_pos.le d)]
      ring
    have hm_fC : Measurable (filterPointList (fun v : VertexState d ↦ v ∈ RC)) :=
      measurable_filterPointList hRC_meas
    have hmapC : μAll.map (fun pts ↦ (filterPointList (fun v ↦ v ∈ RC) pts).1) = Po(rCnn) := by
      have hcomp : (fun pts : PointList (VertexState d) ↦
            (filterPointList (fun v ↦ v ∈ RC) pts).1) =
          (fun p : PointList (VertexState d) ↦ p.1) ∘ filterPointList (fun v ↦ v ∈ RC) := rfl
      rw [hcomp, ← Measure.map_map measurable_pointList_len_nat hm_fC,
        map_filterPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hRC_meas,
        map_fst_poissonListLaw]
    have hsubU : Uᶜ ⊆ (fun pts ↦ (filterPointList (fun v ↦ v ∈ RC) pts).1) ⁻¹'
        {k : ℕ | 2 * (rCnn : ℝ) ≤ (k : ℝ)} := by
      intro pts hpts
      have hcongr : filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts =
          filterPointList (fun v : VertexState d ↦ v ∈ RC) pts :=
        filterPointList_congr fun i ↦ by simp [RC]
      simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hpts
      rw [hcongr] at hpts
      simpa [hrateC] using hpts.le
    have hm_compC : Measurable (fun pts : PointList (VertexState d) ↦
        (filterPointList (fun v ↦ v ∈ RC) pts).1) := measurable_pointList_len_nat.comp hm_fC
    calc μAll.real Uᶜ
        ≤ μAll.real ((fun pts ↦ (filterPointList (fun v ↦ v ∈ RC) pts).1) ⁻¹'
            {k : ℕ | 2 * (rCnn : ℝ) ≤ (k : ℝ)}) := measureReal_mono hsubU
      _ = Po(rCnn).real {k : ℕ | 2 * (rCnn : ℝ) ≤ (k : ℝ)} := by
          rw [measureReal_def, ← Measure.map_apply hm_compC .of_discrete, hmapC, ← measureReal_def]
      _ ≤ Real.exp (-(2 * Real.log 2 - 1) * (rCnn : ℝ)) := poissonMeasure_real_ge_two_mul rCnn
      _ ≤ pA / 4 := by rw [hrateC]; exact hU_n
  -- Deterministic inclusion `A ∩ B ∩ U ⊆ IsNiceCell`
  have hsub_nice : A ∩ B ∩ U ⊆
      {pts | IsNiceCell n d lam wHat (c₁ * μ) (2 * μ) C.toSet pts} := by
    rintro pts ⟨⟨⟨hE₁_p, hE₂_p, hE₃_p⟩, hB⟩, hU⟩
    have hL₀_eq : splitPointList cls pts 0 = filterPointList (fun v ↦ v ∈ R₀) pts := by
      rw [splitPointList_apply]; exact filterPointList_congr fun i ↦ by
        have : pts.2 i ∈ cls ⁻¹' {0} ↔ pts.2 i ∈ R₀ := by rw [hpre0]
        exact this
    have hL₁_eq : splitPointList cls pts 1 = filterPointList (fun v ↦ v ∈ R₁) pts := by
      rw [splitPointList_apply]; exact filterPointList_congr fun i ↦ by
        have : pts.2 i ∈ cls ⁻¹' {1} ↔ pts.2 i ∈ R₁ := by rw [hpre1]
        exact this
    have hL₂_eq : splitPointList cls pts 2 = filterPointList (fun v ↦ v ∈ R₂) pts := by
      rw [splitPointList_apply]; exact filterPointList_congr fun i ↦ by
        have : pts.2 i ∈ cls ⁻¹' {2} ↔ pts.2 i ∈ R₂ := by rw [hpre2]
        exact this
    have hE₁' : ∃ i : Fin pts.1, (pts.2 i).1 ∈ C.toSet ∧ wHat ≤ (pts.2 i).2 := by
      change 0 < (splitPointList cls pts 0).1 at hE₁_p
      rw [hL₀_eq] at hE₁_p
      let k₀ : Fin (filterPointList (fun v ↦ v ∈ R₀) pts).1 := ⟨0, hE₁_p⟩
      have hm : pts.2 (filterIndexEmb (fun v ↦ v ∈ R₀) pts k₀) ∈ R₀ := by
        rw [← filterPointList_apply]; exact filterPointList_mem _ pts k₀
      exact ⟨filterIndexEmb (fun v ↦ v ∈ R₀) pts k₀, hm.1, hm.2⟩
    have hgood' :
        let L₁ := filterPointList (fun v : VertexState d ↦
          v.1 ∈ (shrinkCell C).toSet ∧ v.2 ∈ layerInterval 0) pts
        c₁ * μ ≤
          (Nat.card {i : Fin L₁.1 // HasTightLayerPath n d lam (L₁.2 i).1 0 lBar pts} : ℝ) := by
      dsimp only
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← show splitPointList cls pts 1 = filterPointList (fun v : VertexState d ↦
        v.1 ∈ (shrinkCell C).toSet ∧ v.2 ∈ layerInterval 0) pts from hL₁_eq]
      have hcard_eq :
          (Finset.univ.filter fun i : Fin (splitPointList cls pts 1).1 ↦
              HasTightLayerPath n d lam ((splitPointList cls pts 1).2 i).1 0 lBar pts).card =
            (Finset.univ.filter fun i : Fin (splitPointList cls pts 1).1 ↦
              HasTightLayerPath n d lam ((splitPointList cls pts 1).2 i).1 0 lBar
                (splitPointList cls pts 2)).card := by
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL₂_eq]
        exact (hasTightLayerPath_filter_iff (fun v hv ↦ hR₂_cover v (by simpa using hv)) pts).symm
      rw [hcard_eq, show c₁ * μ = (q / 2) * (r₁Rate / 2) by dsimp [c₁, r₁Rate]; ring]
      exact (mul_le_mul_of_nonneg_left hE₂_p.1.le (by positivity)).trans hE₃_p
    exact isNiceCell_of_events hd hn_pos hlam C hlBar_pos hwBar_le_layer hwBar_le_wHat hdev_C
      pts hE₁' hB hU hgood'
  -- Union bound on complements
  have hABU_ge : pA / 2 ≤ μAll.real (A ∩ B ∩ U) := by
    have h1 : A ⊆ (A ∩ B ∩ U) ∪ (Bᶜ ∪ Uᶜ) := by
      intro pts hA
      by_cases hB : pts ∈ B
      · by_cases hU : pts ∈ U
        · exact Or.inl ⟨⟨hA, hB⟩, hU⟩
        · exact Or.inr (Or.inr hU)
      · exact Or.inr (Or.inl hB)
    have h2 := measureReal_mono (μ := μAll) h1
    have h3 := measureReal_union_le (μ := μAll) (A ∩ B ∩ U) (Bᶜ ∪ Uᶜ)
    have h4 := measureReal_union_le (μ := μAll) Bᶜ Uᶜ
    linarith
  exact hABU_ge.trans (measureReal_mono hsub_nice)

/-! ### Main Theorem: Lemma 3 (`lem:coinflip-for-each-cell`) -/

/-- **Lemma 3** (, `main.tex:665-766`):
Let $G \sim \mathcal{G}(n, \mathbb{B}^d, \tau, \lambda)$ be a threshold GIRG with $\tau \in (2, 3)$,
$\lambda > 0$, $d \ge 1$. Let $\Delta(n)$ and $\hat{w}(n)$ satisfy
$\mu = \Delta^d n \ge \hat{w}^{\tau - 1}$,
$\mu \in \omega((\log n)^{2/(3-\tau)} (\log\log n)^d)$, and
$\hat{w} \in \omega((\log n)^{1/(3-\tau)})$. Then there exist constants $p_0 > 0$ and
$0 < c_1 \le c_2$ such that, eventually for every cell $C$ of side length $\Delta(n)$, with
probability at least $p_0$ the induced subgraph on $C$ contains a vertex of weight at least
$\hat{w}(n)$ whose connected component has size in $[c_1 \mu, c_2 \mu]$. -/
theorem lemma_coinflip_for_each_cell {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    {Δ wHat : ℝ → ℝ}
    (hμ_ge : ∀ᶠ n : ℝ in atTop, (wHat n) ^ (τ - 1) ≤ (Δ n) ^ d * n)
    (hμ_omega : Tendsto
      (fun n : ℝ ↦ ((Δ n) ^ d * n) /
        (Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)) atTop atTop)
    (hwHat_omega : Tendsto (fun n : ℝ ↦ wHat n / Real.log n ^ (1 / (3 - τ))) atTop atTop) :
    ∃ p₀ > 0, ∃ c₁ > 0, ∃ c₂ ≥ c₁,
      ∀ᶠ n : ℝ in atTop, ∀ C : Cell d, C.width = Δ n →
        p₀ ≤ (poissonListLaw n.toNNReal (vertexLaw d τ)).real
          {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
            C.toSet pts} := by
  have hτ1 : 1 < τ := by linarith
  let q : ℝ := layerPathProbLower τ lam
  have hq_pos : 0 < q := layerPathProbLower_pos hτ1 hτ3 hlam
  have hq_lt_one : q < 1 := by
    have h1 := layerPathProbLower_le_prod hτ1 hτ3 hlam 0 1
    simp only [Finset.prod_range_one, add_zero, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero,
      mul_one] at h1
    linarith [Real.exp_pos (-layerRateConst τ lam)]
  let α₀ : ℝ := 1 - Real.exp (-((τ - 1) / 2))
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]; have : Real.exp (-((τ - 1) / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hα₀_lt_one : α₀ < 1 := by dsimp [α₀]; linarith [Real.exp_pos (-((τ - 1) / 2))]
  let pA : ℝ := (1 - Real.exp (-1)) * (1 / 2) * (q / (2 - q))
  have hpA_pos : 0 < pA := by
    have h1 : 0 < 1 - Real.exp (-1) := by
      have : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
      linarith
    have h2 : 0 < 2 - q := by linarith
    dsimp [pA]; positivity
  let c₁ : ℝ := (q / 2) * (α₀ / (2 * (2 : ℝ) ^ d))
  have hc₁_le_two : c₁ ≤ 2 := by
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hnum : α₀ / (2 * (2 : ℝ) ^ d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [c₁]; nlinarith
  refine ⟨pA / 2, by positivity, c₁, by dsimp [c₁]; positivity, 2, hc₁_le_two, ?_⟩
  have hasymp := cellNiceness_asymptotics hd hτ3 hlam hpA_pos hα₀_pos hμ_omega hwHat_omega
  filter_upwards [hμ_ge, hasymp] with n hμ_n
    ⟨⟨hn1, hlog1, _, hwB1⟩, hsep, hcore, hdev, hBn, hUn, hL0n⟩
  intro C hCwidth
  rw [← hCwidth] at hμ_n hdev hUn hL0n ⊢
  exact cellNiceness_fixed_bound hd hτ1 hτ3 hlam C hn1 hlog1 hwB1 hμ_n hsep hcore hdev hBn hUn
    hL0n

/-- Almost-surely identical version of Lemma 3 for half-open cells `C.toHalfOpenSet`, since
`C.toSet \ C.toHalfOpenSet` has `boxUniform`-measure zero. -/
theorem lemma_coinflip_for_each_cell_halfOpen {d : ℕ} {τ lam : ℝ}
    (hd : 0 < d) (hτ : 2 < τ) (hτ3 : τ < 3) (hlam : 0 < lam)
    {Δ wHat : ℝ → ℝ}
    (hμ_ge : ∀ᶠ n : ℝ in atTop, (wHat n) ^ (τ - 1) ≤ (Δ n) ^ d * n)
    (hμ_omega : Tendsto
      (fun n : ℝ ↦ ((Δ n) ^ d * n) /
        (Real.log n ^ (2 / (3 - τ)) * (Real.log (Real.log n)) ^ d)) atTop atTop)
    (hwHat_omega : Tendsto (fun n : ℝ ↦ wHat n / Real.log n ^ (1 / (3 - τ))) atTop atTop) :
    ∃ p₀ > 0, ∃ c₁ > 0, ∃ c₂ ≥ c₁,
      ∀ᶠ n : ℝ in atTop, ∀ C : Cell d, C.width = Δ n →
        p₀ ≤ (poissonListLaw n.toNNReal (vertexLaw d τ)).real
          {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
            C.toHalfOpenSet pts} := by
  classical
  have hτ1 : 1 < τ := by linarith
  let _ := isProbabilityMeasure_weightMeasure hτ1
  let _ := isProbabilityMeasure_vertexLaw d hτ1
  obtain ⟨p₀, hp₀, c₁, hc₁, c₂, hc₂, hev⟩ :=
    lemma_coinflip_for_each_cell hd hτ hτ3 hlam hμ_ge hμ_omega hwHat_omega
  refine ⟨p₀, hp₀, c₁, hc₁, c₂, hc₂, ?_⟩
  filter_upwards [hev] with n hn C hCwidth
  have hclosed := hn C hCwidth
  let μ := poissonListLaw n.toNNReal (vertexLaw d τ)
  let Bdy : Set (VertexState d) := (C.toSet \ C.toHalfOpenSet) ×ˢ Set.univ
  have hBdy_meas : MeasurableSet Bdy :=
    (C.measurableSet_toSet.diff C.measurableSet_toHalfOpenSet).prod MeasurableSet.univ
  have hBdy_zero : vertexLaw d τ Bdy = 0 := by
    rw [vertexLaw_eq_prod, Measure.prod_prod, boxUniform_cell_diff_zero, zero_mul]
  have hnull : μ {pts | 0 < (filterPointList (fun v ↦ v ∈ Bdy) pts).1} = 0 := by
    have hm_f : Measurable (filterPointList (fun v : VertexState d ↦ v ∈ Bdy)) :=
      measurable_filterPointList hBdy_meas
    have hm_comp : Measurable (fun pts : PointList (VertexState d) ↦
        (filterPointList (fun v ↦ v ∈ Bdy) pts).1) := measurable_pointList_len_nat.comp hm_f
    have hmap : μ.map (fun pts ↦ (filterPointList (fun v ↦ v ∈ Bdy) pts).1) = Po(0) := by
      have hcomp : (fun pts : PointList (VertexState d) ↦
            (filterPointList (fun v ↦ v ∈ Bdy) pts).1) =
          (fun p : PointList (VertexState d) ↦ p.1) ∘ filterPointList (fun v ↦ v ∈ Bdy) := rfl
      rw [hcomp, ← Measure.map_map measurable_pointList_len_nat hm_f,
        map_filterPointList_poissonListLaw n.toNNReal (vertexLaw d τ) hBdy_meas,
        map_fst_poissonListLaw, hBdy_zero]
      simp
    have hpre : {pts : PointList (VertexState d) | 0 < (filterPointList (fun v ↦ v ∈ Bdy) pts).1} =
        (fun pts ↦ (filterPointList (fun v ↦ v ∈ Bdy) pts).1) ⁻¹' {k : ℕ | 0 < k} := rfl
    rw [hpre, ← Measure.map_apply hm_comp .of_discrete, hmap]
    have hpo := poissonMeasure_real_pos 0
    rw [measureReal_def] at hpo
    simp only [NNReal.coe_zero, neg_zero, Real.exp_zero, sub_self] at hpo
    exact (ENNReal.toReal_eq_zero_iff _).mp hpo |>.resolve_right (measure_ne_top _ _)
  have hsub :
      {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
          C.toSet pts} ⊆
        {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
          C.toHalfOpenSet pts} ∪
        {pts | 0 < (filterPointList (fun v ↦ v ∈ Bdy) pts).1} := by
    intro pts hpts
    by_cases h0 : (filterPointList (fun v ↦ v ∈ Bdy) pts).1 = 0
    · refine Or.inl ?_
      have hcongr : filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toSet) pts =
          filterPointList (fun v : VertexState d ↦ v.1 ∈ C.toHalfOpenSet) pts := by
        refine filterPointList_congr fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ C.toHalfOpenSet_subset_toSet hi⟩
        by_contra hnot
        obtain ⟨j, _⟩ := exists_filterIndexEmb_eq (fun v ↦ v ∈ Bdy) pts ⟨⟨hi, hnot⟩, Set.mem_univ _⟩
        exact Nat.not_lt_zero j.1 (h0 ▸ j.2)
      change IsNicePointList n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
        (filterPointList (fun v ↦ v.1 ∈ C.toHalfOpenSet) pts)
      rwa [← hcongr]
    · exact Or.inr (Nat.pos_of_ne_zero h0)
  have hle :
      μ.real {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
          C.toSet pts} ≤
        μ.real {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
          C.toHalfOpenSet pts} := by
    have h1 := measureReal_mono (μ := μ) hsub
    have h2 := measureReal_union_le (μ := μ)
      {pts | IsNiceCell n d lam (wHat n) (c₁ * ((Δ n) ^ d * n)) (c₂ * ((Δ n) ^ d * n))
        C.toHalfOpenSet pts}
      {pts | 0 < (filterPointList (fun v ↦ v ∈ Bdy) pts).1}
    have h3 : μ.real {pts | 0 < (filterPointList (fun v ↦ v ∈ Bdy) pts).1} = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    linarith
  exact hclosed.trans hle

end Papers.arxiv_2306_09506
