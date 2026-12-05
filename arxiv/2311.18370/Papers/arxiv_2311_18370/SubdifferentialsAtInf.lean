module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18370.Defs
public import Papers.arxiv_2311_18370.FiniteDimNormalAndSec2
public import Papers.arxiv_2311_18370.FiniteDimSubdiffGraph
public import Papers.arxiv_2311_18370.CoderivativesAtInf

import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

/-!
# Subdifferentials at Infinity and Epigraphical / Graph Representations

Section 3.3 results from Kim, Pham, Tung, and Tuyen (`arXiv:2311.18370`) on limiting and singular
subdifferentials at `(∞, yBar)` and their relationships to normal cones to the epigraph and
coderivatives of `epiMap` and `funGraphMap`:

- Epigraphical mapping identities (`dom_epiMap_eq`,
  `limitingSubdiffAtInf_eq_coderivativeAtInf_epiMap`,
  `singularSubdiffAtInf_eq_coderivativeAtInf_epiMap`).
- Normal cone to the epigraph at infinity (Proposition 3.11): the unconditional inclusion
  `limsup_frechetNormalCone_epigraph_subset_normalConeAtInf` and the repaired equality
  `normalConeAtInf_epigraph_eq_of_continuous` for continuous real-valued functions.
- Limiting subdifferential formula at infinity
  (`mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff`) and singular subdifferential
  representations (`mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff` and
  `mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous`, Proposition 3.12).
- Function-graph coderivative representations (`funGraphMap`,
  `limitingSubdiffAtInf_eq_coderivativeAtInf_funGraph`,
  `singularSubdiffAtInf_subset_coderivativeAtInf_funGraph_of_continuous`, Proposition 3.14).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18370.dom_epiMap_eq`,
  `Papers.arxiv_2311_18370.limitingSubdiffAtInf_eq_coderivativeAtInf_epiMap`,
  `Papers.arxiv_2311_18370.singularSubdiffAtInf_eq_coderivativeAtInf_epiMap`.
- `Papers.arxiv_2311_18370.snd_le_zero_of_mem_prodFrechetNormalCone_epigraph`,
  `Papers.arxiv_2311_18370.eq_toReal_of_mem_prodFrechetNormalCone_epigraph_of_snd_lt_zero`,
  `Papers.arxiv_2311_18370.limsup_frechetNormalCone_epigraph_subset_normalConeAtInf`,
  `Papers.arxiv_2311_18370.normalConeAtInf_epigraph_eq_of_continuous`.
- `Papers.arxiv_2311_18370.mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff`,
  `Papers.arxiv_2311_18370.mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff`, and
  `Papers.arxiv_2311_18370.mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous`
- `Papers.arxiv_2311_18370.funGraphMap`,
  `Papers.arxiv_2311_18370.limitingSubdiffAtInf_eq_coderivativeAtInf_funGraph`,
  `Papers.arxiv_2311_18370.singularSubdiffAtInf_subset_coderivativeAtInf_funGraph_of_continuous`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 3.3 (lines 682–770): epigraphical map identities (lines 746–749), Proposition 3.11
  (lines 699–704), Proposition 3.12 (`\label{Prop312}`, lines 724–731), and Proposition 3.14
  (lines 753–759).

## Formalization Notes

Proposition 3.11, Proposition 3.12(ii), and Proposition 3.14(ii) do not hold unconditionally for
arbitrary lower semicontinuous `f : H → EReal` because `(x_k, r_k) ∈ epi f` with `r_k → yBar`
does not force `f (x_k) → yBar`. We prove the unconditional inclusions and Proposition 3.12(i)
and 3.14(i) for general `f : H → EReal`, and the repaired equalities/inclusions for continuous
real-valued `f : H → ℝ` with `yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-! ### Private Helpers -/

section Helpers

private lemma tendsto_of_dist_lt_inv_nat {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < 1 / ((k : ℝ) + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl)) ?_)
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h1.add (tendsto_iff_dist_tendsto_zero.1 hbc)

private lemma tendsto_norm_of_dist_lt_inv_nat {E : Type*} [SeminormedAddCommGroup E]
    {a b : ℕ → E} (hab : ∀ k, dist (a k) (b k) < 1 / ((k : ℝ) + 1))
    (hb : Tendsto (fun k ↦ ‖b k‖) atTop atTop) :
    Tendsto (fun k ↦ ‖a k‖) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_atTop_add_const_right atTop (-1 : ℝ) hb)
  have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hdist : ‖b k‖ - ‖a k‖ ≤ dist (a k) (b k) := by
    rw [dist_comm, dist_eq_norm]
    exact norm_sub_norm_le _ _
  linarith [hab k]

private lemma prodInnerCLM_eq_zero_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] {u : H₁} {v : H₂} :
    prodInnerCLM u v = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hu : ⟪u, u⟫_ℝ = 0 := by
      have h1 := DFunLike.congr_fun h (u, (0 : H₂))
      simpa [prodInnerCLM_apply] using h1
    have hv : ⟪v, v⟫_ℝ = 0 := by
      have h2 := DFunLike.congr_fun h ((0 : H₁), v)
      simpa [prodInnerCLM_apply] using h2
    exact ⟨inner_self_eq_zero.1 hu, inner_self_eq_zero.1 hv⟩
  · rintro ⟨rfl, rfl⟩
    exact ContinuousLinearMap.ext fun p ↦ by simp [prodInnerCLM_apply]

private lemma smul_prodInnerCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (t : ℝ) (u : H₁) (v : H₂) :
    t • prodInnerCLM u v = prodInnerCLM (t • u) (t • v) :=
  ContinuousLinearMap.ext fun p ↦ by
    simp [prodInnerCLM_apply, inner_smul_left, mul_add]

private lemma prodInnerCLM_neg_one_eq_epigraphLinear {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) :
    prodInnerCLM u (-1 : ℝ) = VariationalAnalysis.epigraphLinear (innerSL ℝ u) :=
  ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
    simp [prodInnerCLM_apply, VariationalAnalysis.epigraphLinear_apply, sub_eq_add_neg]

private lemma prodInnerCLM_zero_eq_comp_fst {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : H) :
    prodInnerCLM u (0 : ℝ) = (innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ H ℝ) :=
  ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by
    simp [prodInnerCLM_apply]

private lemma mem_prodFrechetNormalCone_epigraph_neg_one_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {x u : H} {r : ℝ} (hr : f x = (r : EReal)) :
    (u, (-1 : ℝ)) ∈ prodFrechetNormalCone (VariationalAnalysis.epigraph f) (x, r) ↔
      u ∈ VariationalAnalysis.innerFrechetSubdiff f x := by
  rw [mem_prodFrechetNormalCone_iff, prodInnerCLM_neg_one_eq_epigraphLinear,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr]
  rfl

private lemma lowerSemicontinuous_coe {H : Type*} [TopologicalSpace H]
    {f : H → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  intro x a ha
  cases a with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    have hr : r < f x := EReal.coe_lt_coe_iff.1 ha
    filter_upwards [(hf.continuousAt.eventually (Ioi_mem_nhds hr))] with y hy
    exact EReal.coe_lt_coe_iff.2 hy

end Helpers

/-! ### 1. Epigraphical Map Identities -/

section EpiMapIdentities

/-- The effective domain of `epiMap f` equals `{x | f x < ⊤}`. -/
theorem dom_epiMap_eq {H : Type*} (f : H → EReal) :
    {x : H | (epiMap f x).Nonempty} = {x : H | f x < ⊤} := by
  ext x
  simp only [mem_ofPred_eq, Set.Nonempty, mem_epiMap_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact lt_of_le_of_lt hr (EReal.coe_lt_top r)
  · intro hx
    cases hfx : f x with
    | bot => exact ⟨0, bot_le⟩
    | coe r => exact ⟨r, le_rfl⟩
    | top => exact absurd hfx hx.ne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coderivative representation of the limiting subdifferential at infinity via `epiMap`:
`∂f(∞, yBar) = D* E_f(∞, yBar)(1)`. -/
theorem limitingSubdiffAtInf_eq_coderivativeAtInf_epiMap (f : H → EReal) (yBar : ℝ) :
    limitingSubdiffAtInf f yBar = coderivativeAtInf (epiMap f) yBar 1 := by
  ext u
  rw [mem_limitingSubdiffAtInf_iff, mem_coderivativeAtInf_iff, graph_epiMap_eq_epigraph]

/-- Coderivative representation of the singular subdifferential at infinity via `epiMap`:
`∂^∞ f(∞, yBar) = D* E_f(∞, yBar)(0)`. -/
theorem singularSubdiffAtInf_eq_coderivativeAtInf_epiMap (f : H → EReal) (yBar : ℝ) :
    singularSubdiffAtInf f yBar = coderivativeAtInf (epiMap f) yBar 0 := by
  ext u
  rw [mem_singularSubdiffAtInf_iff, mem_coderivativeAtInf_iff, graph_epiMap_eq_epigraph, neg_zero]

end EpiMapIdentities

/-! ### 2. Normal Cones to the Epigraph at Infinity (Proposition 3.11) -/

section EpigraphNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any Fréchet normal `(u, s)` to `epigraph f` at `(x, r)` satisfies `s ≤ 0`. -/
theorem snd_le_zero_of_mem_prodFrechetNormalCone_epigraph
    {f : H → EReal} {x u : H} {r s : ℝ}
    (h : (u, s) ∈ prodFrechetNormalCone (VariationalAnalysis.epigraph f) (x, r)) :
    s ≤ 0 := by
  rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at h
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := h.2 ε hε
  let t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have hmem : (x, r + t) ∈ VariationalAnalysis.epigraph f := by
    rw [VariationalAnalysis.mem_epigraph_iff]
    exact (VariationalAnalysis.mem_epigraph_iff.1 h.1).trans
      (EReal.coe_le_coe_iff.2 (by linarith))
  have hsub : (x, r + t) - (x, r) = ((0 : H), t) := by ext <;> simp
  have hnorm : ‖(x, r + t) - (x, r)‖ = t := by
    rw [hsub, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos ht]
    exact max_eq_right ht.le
  have hineq := hball (x, r + t) hmem (hnorm.symm ▸ half_lt_self hδ)
  rw [hnorm, hsub, prodInnerCLM_apply, inner_zero_right, zero_add, Real.inner_apply] at hineq
  have hmul : s * t ≤ ε * t := by linarith
  exact (le_of_mul_le_mul_right hmul ht).trans (by linarith)

/-- If `(u, s)` belongs to `prodFrechetNormalCone (epigraph f) (x, r)` with `s < 0`, then
`f x = (r : EReal)` (in particular `f x ≠ ⊥` and `f x ≠ ⊤`). -/
theorem eq_toReal_of_mem_prodFrechetNormalCone_epigraph_of_snd_lt_zero
    {f : H → EReal} {x u : H} {r s : ℝ}
    (h : (u, s) ∈ prodFrechetNormalCone (VariationalAnalysis.epigraph f) (x, r))
    (hs : s < 0) :
    f x = (r : EReal) := by
  rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at h
  by_contra hne
  have hlt : f x < (r : EReal) :=
    lt_of_le_of_ne (VariationalAnalysis.mem_epigraph_iff.1 h.1) hne
  obtain ⟨y, hfy, hyr⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨δ, hδ, hball⟩ := h.2 (-s / 2) (half_pos (neg_pos.2 hs))
  let t : ℝ := min (δ / 2) (r - y)
  have ht : 0 < t := lt_min (half_pos hδ) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hyr))
  have hmem : (x, r - t) ∈ VariationalAnalysis.epigraph f := by
    rw [VariationalAnalysis.mem_epigraph_iff]
    exact hfy.le.trans (EReal.coe_le_coe_iff.2 (by linarith [min_le_right (δ / 2) (r - y)]))
  have hsub : (x, r - t) - (x, r) = ((0 : H), -t) := by ext <;> simp
  have hnorm : ‖(x, r - t) - (x, r)‖ = t := by
    rw [hsub, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    exact max_eq_right ht.le
  have hineq := hball (x, r - t) hmem (hnorm.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [hnorm, hsub, prodInnerCLM_apply, inner_zero_right, zero_add, Real.inner_apply] at hineq
  have hmul : (-s) * t ≤ (-s / 2) * t := by linarith
  have hle := le_of_mul_le_mul_right hmul ht
  linarith

/-- **Proposition 3.11 (unconditional inclusion `⊇`)**: Limits of Fréchet normals at points on
the graph `(x_k, f (x_k))` with `‖x_k‖ → ∞` and `(f (x_k)).toReal → yBar` lie in
`normalConeAtInf (epigraph f) yBar`. -/
theorem limsup_frechetNormalCone_epigraph_subset_normalConeAtInf
    {f : H → EReal} {yBar s : ℝ} {u : H}
    (h : ∃ (xk uk : ℕ → H) (sk : ℕ → ℝ),
      (∀ k, f (xk k) ≠ ⊥ ∧ f (xk k) ≠ ⊤) ∧
      (∀ k, (uk k, sk k) ∈ prodFrechetNormalCone (VariationalAnalysis.epigraph f)
        (xk k, (f (xk k)).toReal)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 yBar) ∧
      Tendsto uk atTop (𝓝 u) ∧ Tendsto sk atTop (𝓝 s)) :
    (u, s) ∈ normalConeAtInf (VariationalAnalysis.epigraph f) yBar := by
  rcases h with ⟨xk, uk, sk, _, hmem, hx, hf, hu, hs⟩
  exact mem_normalConeAtInf_iff.2 ⟨xk, fun k ↦ (f (xk k)).toReal, uk, sk, hmem, hx, hf, hu, hs⟩

/-- **Proposition 3.11 (repaired equality for continuous real functions)**: If `f : H → ℝ` is
continuous and `yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))`, then
`normalConeAtInf (epigraph f) yBar` is given by limits of `prodFrechetNormalCone` along sequences
`(x_k, f (x_k)) → (∞, yBar)`. -/
theorem normalConeAtInf_epigraph_eq_of_continuous
    {f : H → ℝ} (hf : Continuous f) {yBar : ℝ}
    (hy : yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))) {u : H} {s : ℝ} :
    (u, s) ∈ normalConeAtInf (VariationalAnalysis.epigraph (fun x ↦ (f x : EReal))) yBar ↔
      ∃ (xk uk : ℕ → H) (sk : ℕ → ℝ),
        (∀ k, (uk k, sk k) ∈ prodFrechetNormalCone
          (VariationalAnalysis.epigraph (fun x ↦ (f x : EReal))) (xk k, f (xk k))) ∧
        Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto (fun k ↦ f (xk k)) atTop (𝓝 yBar) ∧
        Tendsto uk atTop (𝓝 u) ∧ Tendsto sk atTop (𝓝 s) := by
  let F : H → EReal := fun x ↦ (f x : EReal)
  constructor
  · intro h
    rcases mem_normalConeAtInf_iff.1 h with ⟨xk, rk, uk, sk, hmem, hx, hr, hu, hs⟩
    by_cases hev : ∀ᶠ k in atTop, (uk k, sk k) ≠ (0, 0)
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hr_eq : ∀ m : ℕ, rk (m + N) = f (xk (m + N)) := fun m ↦ by
        set k := m + N
        have hk_mem : f (xk k) ≤ rk k := by
          have hk := hmem k
          rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff,
            VariationalAnalysis.mem_epigraph_iff, EReal.coe_le_coe_iff] at hk
          exact hk.1
        rcases lt_or_eq_of_le hk_mem with hlt | heq
        · exfalso
          have hW_open : IsOpen {p : H × ℝ | f p.1 < p.2} :=
            isOpen_lt (hf.comp continuous_fst) continuous_snd
          have hnhds : VariationalAnalysis.epigraph F ∈ 𝓝 (xk k, rk k) :=
            Filter.mem_of_superset (hW_open.mem_nhds hlt) fun p hp ↦
              VariationalAnalysis.mem_epigraph_iff.2 (EReal.coe_le_coe_iff.2 (le_of_lt hp))
          have hk := hmem k
          rw [mem_prodFrechetNormalCone_iff,
            VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds,
            mem_singleton_iff, prodInnerCLM_eq_zero_iff] at hk
          exact hN k (Nat.le_add_left N m) (Prod.ext hk.1 hk.2)
        · exact heq.symm
      refine ⟨fun m ↦ xk (m + N), fun m ↦ uk (m + N), fun m ↦ sk (m + N), fun m ↦ ?_,
        hx.comp (tendsto_add_atTop_nat N), ?_,
        hu.comp (tendsto_add_atTop_nat N), hs.comp (tendsto_add_atTop_nat N)⟩
      · rw [← hr_eq m]
        exact hmem (m + N)
      · exact (hr.comp (tendsto_add_atTop_nat N)).congr fun m ↦ hr_eq m
    · have hfreq : ∃ᶠ k in atTop, (uk k, sk k) = ((0 : H), (0 : ℝ)) := by
        simpa using Filter.not_eventually.1 hev
      have huv_lim : Tendsto (fun k ↦ (uk k, sk k)) atTop (𝓝 (u, s)) := hu.prodMk_nhds hs
      have hus : (u, s) = (0, 0) := by
        by_contra hne
        exact hfreq ((huv_lim.eventually
          (isClosed_singleton.isOpen_compl.mem_nhds hne)).mono fun _ hk ↦ hk)
      rcases Prod.mk.inj hus with ⟨rfl, rfl⟩
      rcases mem_funJelonekSet_iff.1 hy with ⟨xk', _, hx', hf'⟩
      have hf'' : Tendsto (fun k ↦ f (xk' k)) atTop (𝓝 yBar) := by
        simpa [F, EReal.toReal_coe] using hf'
      refine ⟨xk', fun _ ↦ 0, fun _ ↦ 0, fun k ↦ ?_, hx', hf'',
        tendsto_const_nhds, tendsto_const_nhds⟩
      rw [mem_prodFrechetNormalCone_iff, show prodInnerCLM (0 : H) (0 : ℝ) = 0 from
          prodInnerCLM_eq_zero_iff.2 ⟨rfl, rfl⟩,
        VariationalAnalysis.zero_mem_frechetNormalCone_iff, VariationalAnalysis.mem_epigraph_iff]
  · rintro ⟨xk, uk, sk, hmem, hx, hf_lim, hu, hs⟩
    exact mem_normalConeAtInf_iff.2 ⟨xk, fun k ↦ f (xk k), uk, sk, hmem, hx, hf_lim, hu, hs⟩

end EpigraphNormalCone

/-! ### 3. Subdifferential Formulas at Infinity (Proposition 3.12) -/

section SubdiffFormulas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Proposition 3.12(i)** (unconditional for all `f : H → EReal` in complete inner product
spaces): `u ∈ ∂f(∞, yBar)` if and only if there exist `x_k`, `u_k ∈ ∂f(x_k)` with `‖x_k‖ → ∞`,
`(f (x_k)).toReal → yBar`, and `u_k → u`. -/
theorem mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff [CompleteSpace H]
    {f : H → EReal} {yBar : ℝ} {u : H} :
    u ∈ limitingSubdiffAtInf f yBar ↔
      ∃ (xk uk : ℕ → H),
        (∀ k, uk k ∈ VariationalAnalysis.innerLimitingSubdiff f (xk k)) ∧
        Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 yBar) ∧
        Tendsto uk atTop (𝓝 u) := by
  constructor
  · intro hu
    rw [mem_limitingSubdiffAtInf_iff, mem_normalConeAtInf_iff] at hu
    rcases hu with ⟨xk, rk, uk, sk, hmem, hx, hr, hu, hs⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hs.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    have hfx : ∀ m : ℕ, f (xk (m + N)) = (rk (m + N) : EReal) := fun m ↦
      eq_toReal_of_mem_prodFrechetNormalCone_epigraph_of_snd_lt_zero
        (hmem (m + N)) (hN (m + N) (Nat.le_add_left N m))
    let u' : ℕ → H := fun m ↦ (-(sk (m + N)))⁻¹ • uk (m + N)
    refine ⟨fun m ↦ xk (m + N), u', fun m ↦ ?_, hx.comp (tendsto_add_atTop_nat N),
      (hr.comp (tendsto_add_atTop_nat N)).congr
        (fun m ↦ by dsimp; rw [hfx m, EReal.toReal_coe]), ?_⟩
    · refine VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ ?_
      rw [← mem_prodFrechetNormalCone_epigraph_neg_one_iff (hfx m), mem_prodFrechetNormalCone_iff]
      have hs_neg : sk (m + N) < 0 := hN (m + N) (Nat.le_add_left N m)
      have hc : 0 < (-(sk (m + N)))⁻¹ := inv_pos.2 (neg_pos.2 hs_neg)
      have hs_eq : (-(sk (m + N)))⁻¹ • sk (m + N) = (-1 : ℝ) := by
        rw [smul_eq_mul, inv_mul_eq_div, div_eq_iff (neg_pos.2 hs_neg).ne']
        ring
      rw [← hs_eq, ← smul_prodInnerCLM]
      exact VariationalAnalysis.smul_mem_frechetNormalCone hc.le
        (mem_prodFrechetNormalCone_iff.1 (hmem (m + N)))
    · have ht : Tendsto (fun m ↦ (-(sk (m + N)))⁻¹) atTop (𝓝 (1 : ℝ)) := by
        have hneg : Tendsto (fun m ↦ -(sk (m + N))) atTop (𝓝 (1 : ℝ)) := by
          simpa using (hs.comp (tendsto_add_atTop_nat N)).neg
        simpa using hneg.inv₀ one_ne_zero
      have hsm := ht.smul (hu.comp (tendsto_add_atTop_nat N))
      simpa [u'] using hsm
  · rintro ⟨xk, uk, huk, hx, hf, hu⟩
    rw [mem_limitingSubdiffAtInf_iff, mem_normalConeAtInf_iff]
    have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    choose x' u' hmem' hx' hf' hu' using fun k : ℕ ↦
      show ∃ (x' u' : H), u' ∈ VariationalAnalysis.innerFrechetSubdiff f x' ∧
          dist x' (xk k) < 1 / ((k : ℝ) + 1) ∧
          dist (f x').toReal (f (xk k)).toReal < 1 / ((k : ℝ) + 1) ∧
          dist u' (uk k) < 1 / ((k : ℝ) + 1) by
        rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 (huk k) with
          ⟨_, _, zn, dn, hdn, hzn, hfn, hd⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((hzn.eventually (Metric.ball_mem_nhds (xk k) (hinv k))).and
            ((hfn.eventually (Metric.ball_mem_nhds (f (xk k)).toReal (hinv k))).and
              (hd.eventually (Metric.ball_mem_nhds (uk k) (hinv k)))))
        have hNN := hN N le_rfl
        exact ⟨zn N, dn N, hdn N, hNN.1, hNN.2.1, hNN.2.2⟩
    refine ⟨x', fun k ↦ (f (x' k)).toReal, u', fun _ ↦ -1, fun k ↦ ?_,
      tendsto_norm_of_dist_lt_inv_nat hx' hx,
      tendsto_of_dist_lt_inv_nat hf' hf,
      tendsto_of_dist_lt_inv_nat hu' hu,
      tendsto_const_nhds⟩
    have hfin := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hmem' k)
    exact (mem_prodFrechetNormalCone_epigraph_neg_one_iff
      (EReal.coe_toReal hfin.2.1 hfin.1).symm).2 (hmem' k)

/-- **Proposition 3.12(ii) (unconditional inclusion `⊇`)**: For arbitrary `f : H → EReal` in a
complete inner product space, any limit of `t_k • u_k` with `0 < t_k → 0` and `u_k ∈ ∂f(x_k)`
along `‖x_k‖ → ∞`, `(f (x_k)).toReal → yBar` belongs to `singularSubdiffAtInf f yBar`. -/
theorem mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff [CompleteSpace H]
    {f : H → EReal} {yBar : ℝ} {u : H}
    (h : ∃ (xk uk : ℕ → H) (tk : ℕ → ℝ),
      (∀ k, 0 < tk k) ∧ Tendsto tk atTop (𝓝 0) ∧
      (∀ k, uk k ∈ VariationalAnalysis.innerLimitingSubdiff f (xk k)) ∧
      Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
      Tendsto (fun k ↦ (f (xk k)).toReal) atTop (𝓝 yBar) ∧
      Tendsto (fun k ↦ tk k • uk k) atTop (𝓝 u)) :
    u ∈ singularSubdiffAtInf f yBar := by
  rcases h with ⟨xk, uk, tk, htk_pos, htk_lim, huk, hx, hf, htu⟩
  rw [mem_singularSubdiffAtInf_iff, mem_normalConeAtInf_iff]
  have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
  choose x' d' hd' hx' hf' htd' using fun k : ℕ ↦
    show ∃ (x' d' : H), d' ∈ VariationalAnalysis.innerFrechetSubdiff f x' ∧
        dist x' (xk k) < 1 / ((k : ℝ) + 1) ∧
        dist (f x').toReal (f (xk k)).toReal < 1 / ((k : ℝ) + 1) ∧
        dist (tk k • d') (tk k • uk k) < 1 / ((k : ℝ) + 1) by
      rcases VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 (huk k) with
        ⟨_, _, zn, dn, hdn, hzn, hfn, hd⟩
      have htd : Tendsto (fun n ↦ tk k • dn n) atTop (𝓝 (tk k • uk k)) :=
        tendsto_const_nhds.smul hd
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hzn.eventually (Metric.ball_mem_nhds (xk k) (hinv k))).and
          ((hfn.eventually (Metric.ball_mem_nhds (f (xk k)).toReal (hinv k))).and
            (htd.eventually (Metric.ball_mem_nhds (tk k • uk k) (hinv k)))))
      have hNN := hN N le_rfl
      exact ⟨zn N, dn N, hdn N, hNN.1, hNN.2.1, hNN.2.2⟩
  refine ⟨x', fun k ↦ (f (x' k)).toReal, fun k ↦ tk k • d' k, fun k ↦ -(tk k), fun k ↦ ?_,
    tendsto_norm_of_dist_lt_inv_nat hx' hx,
    tendsto_of_dist_lt_inv_nat hf' hf,
    tendsto_of_dist_lt_inv_nat htd' htu,
    by simpa using htk_lim.neg⟩
  have hfin := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 (hd' k)
  have hfr : (d' k, (-1 : ℝ)) ∈
      prodFrechetNormalCone (VariationalAnalysis.epigraph f) (x' k, (f (x' k)).toReal) :=
    (mem_prodFrechetNormalCone_epigraph_neg_one_iff
      (EReal.coe_toReal hfin.2.1 hfin.1).symm).2 (hd' k)
  rw [mem_prodFrechetNormalCone_iff] at hfr ⊢
  dsimp only
  have hneg : tk k • (-1 : ℝ) = -(tk k) := by simp
  rw [← hneg, ← smul_prodInnerCLM]
  exact VariationalAnalysis.smul_mem_frechetNormalCone (htk_pos k).le hfr

/-- **Proposition 3.12(ii) (repaired equality for continuous real functions)**: In finite
dimensions, if `f : H → ℝ` is continuous and `yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))`,
then `u ∈ ∂^∞ f(∞, yBar)` if and only if there exist `t_k > 0` with `t_k → 0`, `x_k` with
`‖x_k‖ → ∞` and `f (x_k) → yBar`, and `u_k ∈ ∂f(x_k)` with `t_k • u_k → u`. -/
theorem mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous
    [FiniteDimensional ℝ H] {f : H → ℝ} (hf : Continuous f) {yBar : ℝ}
    (hy : yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))) {u : H} :
    u ∈ singularSubdiffAtInf (fun x ↦ (f x : EReal)) yBar ↔
      ∃ (xk uk : ℕ → H) (tk : ℕ → ℝ),
        (∀ k, 0 < tk k) ∧ Tendsto tk atTop (𝓝 0) ∧
        (∀ k, uk k ∈ VariationalAnalysis.innerLimitingSubdiff (fun x ↦ (f x : EReal)) (xk k)) ∧
        Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧
        Tendsto (fun k ↦ f (xk k)) atTop (𝓝 yBar) ∧
        Tendsto (fun k ↦ tk k • uk k) atTop (𝓝 u) := by
  let F : H → EReal := fun x ↦ (f x : EReal)
  constructor
  · intro hu
    rw [mem_singularSubdiffAtInf_iff, normalConeAtInf_epigraph_eq_of_continuous hf hy] at hu
    rcases hu with ⟨xk, uk, sk, hmem, hx, hf_lim, hu_lim, hs_lim⟩
    have hFlsc : LowerSemicontinuous F := lowerSemicontinuous_coe hf
    have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    have hstep : ∀ k : ℕ, ∃ (x' u' : H) (t' : ℝ),
        0 < t' ∧ t' ≤ -(sk k) + 1 / ((k : ℝ) + 1) ∧
        u' ∈ VariationalAnalysis.innerLimitingSubdiff F x' ∧
        dist x' (xk k) < 1 / ((k : ℝ) + 1) ∧
        dist (f x') (f (xk k)) < 1 / ((k : ℝ) + 1) ∧
        dist (t' • u') (uk k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hsk_le : sk k ≤ 0 := snd_le_zero_of_mem_prodFrechetNormalCone_epigraph (hmem k)
      rcases lt_or_eq_of_le hsk_le with hsk_neg | hsk_zero
      · let t' : ℝ := -(sk k)
        let u' : H := t'⁻¹ • uk k
        have ht'_pos : 0 < t' := neg_pos.2 hsk_neg
        have hu'_fr : u' ∈ VariationalAnalysis.innerFrechetSubdiff F (xk k) := by
          rw [← mem_prodFrechetNormalCone_epigraph_neg_one_iff (f := F) (r := f (xk k)) rfl,
            mem_prodFrechetNormalCone_iff]
          have hs_eq : t'⁻¹ • sk k = (-1 : ℝ) := by
            rw [smul_eq_mul, inv_mul_eq_div, div_eq_iff ht'_pos.ne']
            ring
          rw [← hs_eq, ← smul_prodInnerCLM]
          exact VariationalAnalysis.smul_mem_frechetNormalCone (inv_nonneg.2 ht'_pos.le)
            (mem_prodFrechetNormalCone_iff.1 (hmem k))
        refine ⟨xk k, u', t', ht'_pos, by linarith [hinv k],
          VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ hu'_fr,
          by simpa using hinv k, by simpa using hinv k, ?_⟩
        have htu : t' • u' = uk k := by
          dsimp [u']
          rw [smul_smul, mul_inv_cancel₀ ht'_pos.ne', one_smul]
        simpa [htu] using hinv k
      · have hfr0 : (uk k, (0 : ℝ)) ∈
            prodFrechetNormalCone (VariationalAnalysis.epigraph F) (xk k, f (xk k)) :=
          hsk_zero ▸ hmem k
        rw [mem_prodFrechetNormalCone_iff, prodInnerCLM_zero_eq_comp_fst] at hfr0
        have hlim0 : (innerSL ℝ (uk k)).comp (ContinuousLinearMap.fst ℝ H ℝ) ∈
            VariationalAnalysis.limitingNormalCone (VariationalAnalysis.epigraph F)
              (xk k, (F (xk k)).toReal) := by
          simpa [F, EReal.toReal_coe] using
            VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _ hfr0
        have hloc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt F (xk k) :=
          hFlsc.isLocallyLowerSemicontinuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
        have hhor : uk k ∈ VariationalAnalysis.innerHorizonSubdiff F (xk k) := by
          rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff]
          exact (VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone
            hloc).1 hlim0
        rcases VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq.1 hhor with
          ⟨_, _, zn, dn, tn, htn_pos, htn0, hdn, hzn, hfn, htd⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((htn0.eventually (Metric.ball_mem_nhds 0 (hinv k))).and
            ((hzn.eventually (Metric.ball_mem_nhds (xk k) (hinv k))).and
              ((hfn.eventually (Metric.ball_mem_nhds (F (xk k)).toReal (hinv k))).and
                (htd.eventually (Metric.ball_mem_nhds (uk k) (hinv k))))))
        have hNN := hN N le_rfl
        have htn_lt : tn N < 1 / ((k : ℝ) + 1) := by
          have hball := hNN.1
          rw [Real.dist_eq, sub_zero, abs_of_pos (htn_pos N)] at hball
          exact hball
        refine ⟨zn N, dn N, tn N, htn_pos N, by linarith [hsk_zero, htn_lt],
          VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ (hdn N),
          hNN.2.1, ?_, hNN.2.2.2⟩
        simpa [F, EReal.toReal_coe] using hNN.2.2.1
    choose x' u' t' ht'_pos ht'_le hu' hx' hf' htu' using hstep
    refine ⟨x', u', t', ht'_pos, ?_, hu',
      tendsto_norm_of_dist_lt_inv_nat hx' hx,
      tendsto_of_dist_lt_inv_nat hf' hf_lim,
      tendsto_of_dist_lt_inv_nat htu' hu_lim⟩
    have hupper : Tendsto (fun k : ℕ ↦ -(sk k) + 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hs_lim.neg.add h1
    exact squeeze_zero (fun k ↦ (ht'_pos k).le) ht'_le hupper
  · rintro ⟨xk, uk, tk, htk_pos, htk_lim, huk, hx, hf_lim, htu⟩
    refine mem_singularSubdiffAtInf_of_exists_smul_limitingSubdiff
      ⟨xk, uk, tk, htk_pos, htk_lim, huk, hx, ?_, htu⟩
    simpa [F, EReal.toReal_coe] using hf_lim

end SubdiffFormulas

/-! ### 4. Function-Graph Coderivative Representations (Proposition 3.14) -/

section FunGraphRep

/-- Set-valued graph mapping `x ↦ {r : ℝ | f x = (r : EReal)}` associated with `f : H → EReal`. -/
def funGraphMap {H : Type*} (f : H → EReal) : H → Set ℝ :=
  fun x ↦ {r : ℝ | f x = (r : EReal)}

theorem funGraphMap_def {H : Type*} (f : H → EReal) :
    funGraphMap f = fun x ↦ {r : ℝ | f x = (r : EReal)} := by rfl

theorem funGraphMap_apply {H : Type*} (f : H → EReal) (x : H) :
    funGraphMap f x = {r : ℝ | f x = (r : EReal)} := by rfl

@[simp]
theorem mem_funGraphMap_iff {H : Type*} {f : H → EReal} {x : H} {r : ℝ} :
    r ∈ funGraphMap f x ↔ f x = (r : EReal) := Iff.rfl

@[simp]
theorem graph_funGraphMap_coe {H : Type*} (g : H → ℝ) :
    SetValuedMap.graph (funGraphMap (fun x ↦ (g x : EReal))) =
      SetValuedMap.graph (fun x ↦ {g x}) := by
  ext ⟨x, r⟩
  simp [SetValuedMap.mem_graph_iff, mem_funGraphMap_iff, eq_comm]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Proposition 3.14(i)**: For any lower semicontinuous `f : H → EReal` in finite dimensions and
any `yBar : ℝ`, `∂f(∞, yBar) = D* f(∞, yBar)(1)`. -/
theorem limitingSubdiffAtInf_eq_coderivativeAtInf_funGraph
    {f : H → EReal} (hf : LowerSemicontinuous f) (yBar : ℝ) :
    limitingSubdiffAtInf f yBar = coderivativeAtInf (funGraphMap f) yBar 1 := by
  ext u
  constructor
  · intro hu
    rw [mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff] at hu
    rcases hu with ⟨xk, uk, huk, hx, hf_lim, hu_lim⟩
    refine mem_coderivativeAtInf_iff_exists_limiting.2
      ⟨xk, uk, fun k ↦ (f (xk k)).toReal, fun _ ↦ 1, fun k ↦ ?_, hx, hf_lim,
        tendsto_const_nhds, hu_lim⟩
    have hfin := VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 (huk k)
    rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, funGraphMap_def]
    exact (finiteDim_subdiff_iff_coderivative_graph hf hfin.1 hfin.2.1).2 (huk k)
  · intro hu
    rw [mem_coderivativeAtInf_iff, mem_normalConeAtInf_iff] at hu
    rcases hu with ⟨xk, yk, uk, wk, hmem, hx, hy, hu_lim, hw_lim⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hw_lim.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    have hgr : ∀ k : ℕ, f (xk k) = (yk k : EReal) := fun k ↦ by
      have hk := hmem k
      rw [mem_prodFrechetNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff] at hk
      exact mem_funGraphMap_iff.1 (SetValuedMap.mem_graph_iff.1 hk.1)
    let r : ℕ → ℝ := fun m ↦ -(wk (m + N))
    let u' : ℕ → H := fun m ↦ (r m)⁻¹ • uk (m + N)
    refine mem_limitingSubdiffAtInf_iff_exists_limitingSubdiff.2
      ⟨fun m ↦ xk (m + N), u', fun m ↦ ?_, hx.comp (tendsto_add_atTop_nat N), ?_, ?_⟩
    · have hr_pos : 0 < r m := neg_pos.2 (hN (m + N) (Nat.le_add_left N m))
      have hfx := hgr (m + N)
      have hbot : f (xk (m + N)) ≠ ⊥ := hfx ▸ EReal.coe_ne_bot (yk (m + N))
      have htop : f (xk (m + N)) ≠ ⊤ := hfx ▸ EReal.coe_ne_top (yk (m + N))
      have htoReal : (f (xk (m + N))).toReal = yk (m + N) := by
        rw [hfx, EReal.toReal_coe]
      rw [← finiteDim_subdiff_iff_coderivative_graph_smul hf hbot htop hr_pos, htoReal,
        ← funGraphMap_def]
      have heq : (r m • u' m, -r m) = (uk (m + N), wk (m + N)) := by
        refine Prod.ext ?_ ?_
        · dsimp [u']
          rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        · dsimp [r]
          ring
      rw [heq]
      exact prodFrechetNormalCone_subset_prodLimitingNormalCone _ _ (hmem (m + N))
    · exact (hy.comp (tendsto_add_atTop_nat N)).congr fun m ↦ by
        dsimp
        rw [hgr (m + N), EReal.toReal_coe]
    · have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
        simpa [r] using (hw_lim.comp (tendsto_add_atTop_nat N)).neg
      have hsm := (hr_lim.inv₀ one_ne_zero).smul (hu_lim.comp (tendsto_add_atTop_nat N))
      simpa [u'] using hsm

/-- **Proposition 3.14(ii) (repaired for continuous real functions)**: If `f : H → ℝ` is
continuous and `yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))`, then
`∂^∞ f(∞, yBar) ⊆ D* f(∞, yBar)(0)`. -/
theorem singularSubdiffAtInf_subset_coderivativeAtInf_funGraph_of_continuous
    {f : H → ℝ} (hf : Continuous f) {yBar : ℝ}
    (hy : yBar ∈ funJelonekSet (fun x ↦ (f x : EReal))) :
    singularSubdiffAtInf (fun x ↦ (f x : EReal)) yBar ⊆
      coderivativeAtInf (fun x ↦ {f x}) yBar 0 := by
  intro u hu
  rw [mem_singularSubdiffAtInf_iff_exists_smul_limitingSubdiff_of_continuous hf hy] at hu
  rcases hu with ⟨xk, uk, tk, htk_pos, htk_lim, huk, hx, hf_lim, htu⟩
  refine mem_coderivativeAtInf_iff_exists_limiting.2
    ⟨xk, fun k ↦ tk k • uk k, fun k ↦ f (xk k), tk, fun k ↦ ?_,
      hx, hf_lim, htk_lim, htu⟩
  rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, ← graph_funGraphMap_coe,
    funGraphMap_def]
  have hsub := (finiteDim_subdiff_iff_coderivative_graph_smul (lowerSemicontinuous_coe hf)
    (EReal.coe_ne_bot (f (xk k))) (EReal.coe_ne_top (f (xk k))) (htk_pos k)).2 (huk k)
  simpa [EReal.toReal_coe] using hsub

end FunGraphRep

end Papers.arxiv_2311_18370
