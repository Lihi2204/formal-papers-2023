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

import Papers.arxiv_2311_18370.FiniteDimCoderivativeCalculus

/-!
# Normal Cones and Coderivatives at Infinity

Main calculus and limiting characterizations from Sections 3.1 and 3.2 of Kim, Pham, Tung, and
Tuyen (`arXiv:2311.18370`):

- Limiting-normal characterization of `normalConeAtInf` (Proposition 3.3).
- Intersection of sets locally closed at infinity and normal cone intersection rule
  (Proposition 3.4).
- Limiting-coderivative characterization of `coderivativeAtInf` (Proposition 3.7).
- Sum rule and chain rule for coderivatives at infinity (Theorems 3.8 and 3.9).
- Example 3.6(iv) for the indicator set-valued mapping `indicatorMap Ω` and the limiting
  characterization of `normalConeSetAtInf` (`main.tex` lines 1183–1188).

## Main declarations

- `Papers.arxiv_2311_18370.mem_normalConeAtInf_iff_exists_limiting`,
  `Papers.arxiv_2311_18370.normalConeAtInf_eq_limsup_limitingNormalCone`.
- `Papers.arxiv_2311_18370.isLocallyClosedAtInf_inter`,
  `Papers.arxiv_2311_18370.normalConeAtInf_inter_subset`.
- `Papers.arxiv_2311_18370.mem_coderivativeAtInf_iff_exists_limiting`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_eq_limsup`.
- `Papers.arxiv_2311_18370.isLocallyClosedAtInf_graph_setValuedAdd`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_setValuedAdd_subset`.
- `Papers.arxiv_2311_18370.isLocallyClosedAtInf_graph_setValuedComp`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_setValuedComp_subset`.
- `Papers.arxiv_2311_18370.jelonekSet_indicatorMap_subset`,
  `Papers.arxiv_2311_18370.jelonekSet_indicatorMap`,
  `Papers.arxiv_2311_18370.normalConeAtInf_graph_indicatorMap`,
  `Papers.arxiv_2311_18370.coderivativeAtInf_indicatorMap_eq_normalConeSetAtInf`,
  `Papers.arxiv_2311_18370.mem_normalConeSetAtInf_iff_exists_limiting`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.18370`):
- Section 3.1 (`\label{Prop33}`, lines 369–420): Propositions 3.3 and 3.4.
- Section 3.2 (`\label{Prop37}`, lines 494–680): Example 3.6(iv),
  Proposition 3.7, Theorem 3.8, and Theorem 3.9.
- Section 5 (`lines 1183–1188`): `mem_normalConeSetAtInf_iff_exists_limiting`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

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

private lemma exists_subseq_tendsto_norm_atTop {E : Type*} [NormedAddCommGroup E]
    {s : ℕ → E} (hs : ¬ ∃ C : ℝ, ∀ k, ‖s k‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, 0 < ‖s (φ j)‖) ∧
      Tendsto (fun j ↦ ‖s (φ j)‖) atTop atTop := by
  classical
  have h_unbdd : ∀ (N : ℕ) (C : ℝ), ∃ m > N, C < ‖s m‖ := by
    intro N C
    by_contra h
    push Not at h
    refine hs ⟨max C (∑ i ∈ Finset.range (N + 1), ‖s i‖), fun k ↦ ?_⟩
    rcases le_or_gt k N with hk | hk
    · exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (s i))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (le_max_right _ _)
    · exact (h k hk).trans (le_max_left _ _)
  have hstep : ∀ (j : ℕ) (prev : ℕ), ∃ m > prev, (j : ℝ) + 1 < ‖s m‖ :=
    fun j prev ↦ h_unbdd prev ((j : ℝ) + 1)
  let φ : ℕ → ℕ := Nat.rec (h_unbdd 0 1).choose fun j prev ↦ (hstep (j + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ (hstep (j + 1) (φ j)).choose_spec.1
  have hφ_gt : ∀ j : ℕ, (j : ℝ) + 1 < ‖s (φ j)‖ := fun j ↦ by
    cases j with
    | zero => simpa [φ] using (h_unbdd 0 1).choose_spec.2
    | succ j => exact (hstep (j + 1) (φ j)).choose_spec.2
  refine ⟨φ, hφ_mono, fun j ↦ lt_trans (by positivity) (hφ_gt j), ?_⟩
  exact tendsto_atTop_mono (fun j ↦ (hφ_gt j).le)
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

private lemma exists_closedBall_subset_nhds {X : Type*} [PseudoMetricSpace X]
    {yBar : X} {V : Set X} (hV : V ∈ 𝓝 yBar) :
    ∃ r > (0 : ℝ), Metric.closedBall yBar r ⊆ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩

/-! ### 1. Proposition 3.3: Limiting Normal Characterization at Infinity -/

section Prop33

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Proposition 3.3 (`main.tex:369`)**: Membership in `normalConeAtInf Ω yBar`
is equivalently characterized by limits of primal limiting normals `prodLimitingNormalCone`. -/
theorem mem_normalConeAtInf_iff_exists_limiting [CompleteSpace H₁] [CompleteSpace H₂]
    {Ω : Set (H₁ × H₂)} {yBar : H₂} {u : H₁} {v : H₂} :
    (u, v) ∈ normalConeAtInf Ω yBar ↔
      ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (vk : ℕ → H₂),
        (∀ k, (uk k, vk k) ∈ prodLimitingNormalCone Ω (xk k, yk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto uk atTop (𝓝 u) ∧ Tendsto vk atTop (𝓝 v) := by
  rw [mem_normalConeAtInf_iff]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    exact ⟨xk, yk, uk, vk, fun k ↦ prodFrechetNormalCone_subset_prodLimitingNormalCone _ _ (hmem k),
      hx, hy, hu, hv⟩
  · rintro ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
    have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    choose x' y' u' v' hmem' hx' hy' hu' hv' using fun k : ℕ ↦
      show ∃ x y u' v',
          (u', v') ∈ prodFrechetNormalCone Ω (x, y) ∧
            dist x (xk k) < 1 / ((k : ℝ) + 1) ∧ dist y (yk k) < 1 / ((k : ℝ) + 1) ∧
            dist u' (uk k) < 1 / ((k : ℝ) + 1) ∧ dist v' (vk k) < 1 / ((k : ℝ) + 1) by
        rcases mem_prodLimitingNormalCone_iff_exists_seq.1 (hmem k) with
          ⟨pk, qk, _, hpk_lim, hqk_lim, hqk_mem⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1
          (((continuous_fst.tendsto (xk k, yk k) |>.comp hpk_lim).eventually
              (Metric.ball_mem_nhds (xk k) (hinv k))).and
            (((continuous_snd.tendsto (xk k, yk k) |>.comp hpk_lim).eventually
                (Metric.ball_mem_nhds (yk k) (hinv k))).and
              (((continuous_fst.tendsto (uk k, vk k) |>.comp hqk_lim).eventually
                  (Metric.ball_mem_nhds (uk k) (hinv k))).and
                ((continuous_snd.tendsto (uk k, vk k) |>.comp hqk_lim).eventually
                  (Metric.ball_mem_nhds (vk k) (hinv k))))))
        have hNN := hN N le_rfl
        refine ⟨(pk N).1, (pk N).2, (qk N).1, (qk N).2, ?_,
          hNN.1, hNN.2.1, hNN.2.2.1, hNN.2.2.2⟩
        simpa only [Prod.mk.eta] using hqk_mem N
    exact ⟨x', y', u', v', hmem',
      tendsto_norm_of_dist_lt_inv_nat hx' hx,
      tendsto_of_dist_lt_inv_nat hy' hy,
      tendsto_of_dist_lt_inv_nat hu' hu,
      tendsto_of_dist_lt_inv_nat hv' hv⟩

/-- Set equality form of **Proposition 3.3 (`main.tex:369`)**:
`N_Ω(∞, yBar) = Limsup_{(x, y) →_Ω (∞, yBar)} N_Ω(x, y)`. -/
theorem normalConeAtInf_eq_limsup_limitingNormalCone [CompleteSpace H₁] [CompleteSpace H₂]
    (Ω : Set (H₁ × H₂)) (yBar : H₂) :
    normalConeAtInf Ω yBar =
      {q | ∃ (xk : ℕ → H₁) (yk : ℕ → H₂) (uk : ℕ → H₁) (vk : ℕ → H₂),
        (∀ k, (uk k, vk k) ∈ prodLimitingNormalCone Ω (xk k, yk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto uk atTop (𝓝 q.1) ∧ Tendsto vk atTop (𝓝 q.2)} := by
  ext ⟨u, v⟩
  exact mem_normalConeAtInf_iff_exists_limiting

end Prop33

/-! ### 2. Proposition 3.4: Intersection Rule at Infinity -/

section Prop34

/-- **Proposition 3.4 (local closedness, `main.tex:389`)**: If `Ω₁` and `Ω₂` are locally closed
at `(∞, yBar)`, then so is `Ω₁ ∩ Ω₂`. -/
theorem isLocallyClosedAtInf_inter {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [TopologicalSpace H₂]
    {Ω₁ Ω₂ : Set (H₁ × H₂)} {yBar : H₂}
    (hΩ₁ : IsLocallyClosedAtInf Ω₁ yBar) (hΩ₂ : IsLocallyClosedAtInf Ω₂ yBar) :
    IsLocallyClosedAtInf (Ω₁ ∩ Ω₂) yBar := by
  rw [isLocallyClosedAtInf_iff] at hΩ₁ hΩ₂ ⊢
  rcases hΩ₁ with ⟨R₁, V₁, hR₁, hV₁, hcl₁⟩
  rcases hΩ₂ with ⟨R₂, V₂, _, hV₂, hcl₂⟩
  refine ⟨max R₁ R₂, V₁ ∩ V₂, lt_max_of_lt_left hR₁, inter_mem hV₁ hV₂, ?_⟩
  have heq : (Ω₁ ∩ Ω₂) ∩ ({x : H₁ | max R₁ R₂ ≤ ‖x‖} ×ˢ (V₁ ∩ V₂)) =
      (Ω₁ ∩ ({x : H₁ | R₁ ≤ ‖x‖} ×ˢ V₁)) ∩ (Ω₂ ∩ ({x : H₁ | R₂ ≤ ‖x‖} ×ˢ V₂)) := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, max_le_iff]
    tauto
  rw [heq]
  exact hcl₁.inter hcl₂

private lemma isLocallyClosedAt_withLp_of_isLocallyClosedAtInf {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Ω : Set (H₁ × H₂)} {R : ℝ} {V : Set H₂}
    (hcl : IsClosed (Ω ∩ ({x : H₁ | R ≤ ‖x‖} ×ˢ V)))
    {x : H₁} {y : H₂} (hxR : R < ‖x‖) (hyV : y ∈ interior V) :
    IsLocallyClosedAt (WithLp.ofLp ⁻¹' Ω) (WithLp.toLp 2 (x, y)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  have hnhds : ({x' : H₁ | R ≤ ‖x'‖} ×ˢ V) ∈ 𝓝 (x, y) :=
    mem_of_superset
      (((isOpen_lt continuous_const continuous_norm).prod isOpen_interior).mem_nhds ⟨hxR, hyV⟩)
      (prod_mono (fun _ (h : R < ‖_‖) ↦ le_of_lt h) interior_subset)
  refine isLocallyClosedAt_iff.2 ⟨e ⁻¹' ({x' : H₁ | R ≤ ‖x'‖} ×ˢ V),
    e.continuous.continuousAt.preimage_mem_nhds hnhds, ?_⟩
  have hpre : (WithLp.ofLp ⁻¹' Ω) ∩ (e ⁻¹' ({x' : H₁ | R ≤ ‖x'‖} ×ˢ V)) =
      e ⁻¹' (Ω ∩ ({x' : H₁ | R ≤ ‖x'‖} ×ˢ V)) := rfl
  rw [hpre]
  exact hcl.preimage e.continuous

section InterRule

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

private lemma normalCone_inter_cq_near_inf
    {Ω₁ Ω₂ : Set (H₁ × H₂)} {yBar : H₂}
    (hCQ : normalConeAtInf Ω₁ yBar ∩ (-normalConeAtInf Ω₂ yBar) = {0}) :
    ∃ (R : ℝ) (V : Set H₂), 0 < R ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, (x, y) ∈ Ω₁ ∩ Ω₂ →
        prodLimitingNormalCone Ω₁ (x, y) ∩ (-prodLimitingNormalCone Ω₂ (x, y)) = {0} := by
  by_contra hnot
  push Not at hnot
  choose xk hxR yk hyV hxy hne using fun k : ℕ ↦
    hnot ((k : ℝ) + 1) (Metric.ball yBar (((k : ℝ) + 1)⁻¹)) (by positivity)
      (Metric.ball_mem_nhds yBar (by positivity))
  have hq : ∀ k : ℕ, ∃ q : H₁ × H₂,
      q ∈ prodLimitingNormalCone Ω₁ (xk k, yk k) ∩
        (-prodLimitingNormalCone Ω₂ (xk k, yk k)) ∧ q ≠ 0 := fun k ↦ by
    by_contra hq0
    push Not at hq0
    apply hne k
    ext q
    simp only [mem_singleton_iff]
    refine ⟨fun h ↦ hq0 q h, fun h ↦ ?_⟩
    subst h
    exact ⟨zero_mem_prodLimitingNormalCone (hxy k).1,
      by simpa using zero_mem_prodLimitingNormalCone (hxy k).2⟩
  choose qk hqk hqk_ne using hq
  let wk : ℕ → H₁ × H₂ := fun k ↦ ‖qk k‖⁻¹ • qk k
  have hwk_sph : ∀ k, wk k ∈ Metric.sphere (0 : H₁ × H₂) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hqk_ne k))]
  obtain ⟨w, hw_sph, φ, hφ, hwk_lim⟩ :=
    (isCompact_sphere (0 : H₁ × H₂) 1).isSeqCompact hwk_sph
  have hw_ne : w ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    exact norm_ne_zero_iff.1 (by rw [hw_sph]; exact one_ne_zero)
  have hx_inf : Tendsto (fun j ↦ ‖xk (φ j)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    have hj : (j : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.2 (hφ.id_le j)
    linarith [hxR (φ j)]
  have hy_lim : Tendsto (fun j ↦ yk (φ j)) atTop (𝓝 yBar) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_)
      tendsto_inv_nat_add_one)
    have hball : dist (yk (φ j)) yBar < ((φ j : ℝ) + 1)⁻¹ := Metric.mem_ball.1 (hyV (φ j))
    have hj : ((φ j : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr; exact hφ.id_le j)
    exact (hball.le).trans hj
  have hw1 : w ∈ normalConeAtInf Ω₁ yBar := by
    rw [show w = (w.1, w.2) from Prod.mk.eta.symm, mem_normalConeAtInf_iff_exists_limiting]
    refine ⟨xk ∘ φ, yk ∘ φ, fun j ↦ (wk (φ j)).1, fun j ↦ (wk (φ j)).2, fun j ↦ ?_,
      hx_inf, hy_lim, (continuous_fst.tendsto w).comp hwk_lim,
      (continuous_snd.tendsto w).comp hwk_lim⟩
    exact smul_mem_prodLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hqk (φ j)).1
  have hw2 : -w ∈ normalConeAtInf Ω₂ yBar := by
    rw [show -w = (-w.1, -w.2) from rfl, mem_normalConeAtInf_iff_exists_limiting]
    refine ⟨xk ∘ φ, yk ∘ φ, fun j ↦ -(wk (φ j)).1, fun j ↦ -(wk (φ j)).2, fun j ↦ ?_,
      hx_inf, hy_lim, ((continuous_fst.tendsto w).comp hwk_lim).neg,
      ((continuous_snd.tendsto w).comp hwk_lim).neg⟩
    have hneg : (-wk (φ j)) = ‖qk (φ j)‖⁻¹ • (-qk (φ j)) := by simp [wk]
    rw [show (-(wk (φ j)).1, -(wk (φ j)).2) = -wk (φ j) from rfl, hneg]
    exact smul_mem_prodLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hqk (φ j)).2
  have hw_inter : w ∈ normalConeAtInf Ω₁ yBar ∩ (-normalConeAtInf Ω₂ yBar) := ⟨hw1, hw2⟩
  rw [hCQ, mem_singleton_iff] at hw_inter
  exact hw_ne hw_inter

/-- **Proposition 3.4 (normal cone intersection rule, `main.tex:384-393`)**: Under local
closedness at `(∞, yBar)` and the basic normal cone qualification
`N_{Ω₁}(∞, yBar) ∩ (-N_{Ω₂}(∞, yBar)) = {0}`, one has
`N_{Ω₁ ∩ Ω₂}(∞, yBar) ⊆ N_{Ω₁}(∞, yBar) + N_{Ω₂}(∞, yBar)`. -/
theorem normalConeAtInf_inter_subset
    {Ω₁ Ω₂ : Set (H₁ × H₂)} {yBar : H₂}
    (hΩ₁ : IsLocallyClosedAtInf Ω₁ yBar) (hΩ₂ : IsLocallyClosedAtInf Ω₂ yBar)
    (hCQ : normalConeAtInf Ω₁ yBar ∩ (-normalConeAtInf Ω₂ yBar) = {0}) :
    normalConeAtInf (Ω₁ ∩ Ω₂) yBar ⊆ normalConeAtInf Ω₁ yBar + normalConeAtInf Ω₂ yBar := by
  classical
  obtain ⟨R₀, V₀, _, hV₀, hcq_near⟩ := normalCone_inter_cq_near_inf hCQ
  rw [isLocallyClosedAtInf_iff] at hΩ₁ hΩ₂
  rcases hΩ₁ with ⟨R₁, V₁, _, hV₁, hcl₁⟩
  rcases hΩ₂ with ⟨R₂, V₂, _, hV₂, hcl₂⟩
  let R : ℝ := max R₀ (max R₁ R₂)
  let V : Set H₂ := V₀ ∩ (interior V₁ ∩ interior V₂)
  have hV_nhds : V ∈ 𝓝 yBar :=
    inter_mem hV₀ (inter_mem (interior_mem_nhds.2 hV₁) (interior_mem_nhds.2 hV₂))
  rintro ⟨u, v⟩ huv
  rcases mem_normalConeAtInf_iff.1 huv with ⟨xk, yk, uk, vk, hmem, hx, hy, hu, hv⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hx.eventually (eventually_gt_atTop R)).and (hy.eventually hV_nhds))
  let x' : ℕ → H₁ := fun m ↦ xk (m + N)
  let y' : ℕ → H₂ := fun m ↦ yk (m + N)
  let u' : ℕ → H₁ := fun m ↦ uk (m + N)
  let v' : ℕ → H₂ := fun m ↦ vk (m + N)
  have hx'_inf : Tendsto (fun m ↦ ‖x' m‖) atTop atTop := hx.comp (tendsto_add_atTop_nat N)
  have hy'_lim : Tendsto y' atTop (𝓝 yBar) := hy.comp (tendsto_add_atTop_nat N)
  have hu'_lim : Tendsto u' atTop (𝓝 u) := hu.comp (tendsto_add_atTop_nat N)
  have hv'_lim : Tendsto v' atTop (𝓝 v) := hv.comp (tendsto_add_atTop_nat N)
  have hsplit : ∀ m : ℕ, ∃ w₁ w₂ : H₁ × H₂,
      w₁ ∈ prodLimitingNormalCone Ω₁ (x' m, y' m) ∧
      w₂ ∈ prodLimitingNormalCone Ω₂ (x' m, y' m) ∧
      w₁ + w₂ = (u' m, v' m) := fun m ↦ by
    have hmN := hN (m + N) (Nat.le_add_left N m)
    have hR0 : R₀ < ‖x' m‖ := lt_of_le_of_lt (le_max_left _ _) hmN.1
    have hR1 : R₁ < ‖x' m‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hmN.1
    have hR2 : R₂ < ‖x' m‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hmN.1
    have hxym : (x' m, y' m) ∈ Ω₁ ∩ Ω₂ :=
      (VariationalAnalysis.mem_frechetNormalCone_iff.1
        (mem_prodFrechetNormalCone_iff.1 (hmem (m + N)))).1
    have hloc1 := isLocallyClosedAt_withLp_of_isLocallyClosedAtInf hcl₁ hR1 hmN.2.2.1
    have hloc2 := isLocallyClosedAt_withLp_of_isLocallyClosedAtInf hcl₂ hR2 hmN.2.2.2
    have hcq_m :
        VariationalAnalysis.innerLimitingNormalCone (WithLp.ofLp ⁻¹' Ω₁)
            (WithLp.toLp 2 (x' m, y' m)) ∩
          (-VariationalAnalysis.innerLimitingNormalCone (WithLp.ofLp ⁻¹' Ω₂)
            (WithLp.toLp 2 (x' m, y' m))) = {0} := by
      have hcq_prod := hcq_near (x' m) hR0 (y' m) hmN.2.1 hxym
      ext q
      simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff]
      constructor
      · rintro ⟨hq1, hq2⟩
        have hq_eta : WithLp.toLp 2 (q.fst, q.snd) = q := WithLp.ofLp_injective (p := 2) rfl
        have hq_neg : WithLp.toLp 2 (-q.fst, -q.snd) = -q :=
          WithLp.ofLp_injective (p := 2) rfl
        have hmem_prod : WithLp.ofLp q ∈
            prodLimitingNormalCone Ω₁ (x' m, y' m) ∩
              (-prodLimitingNormalCone Ω₂ (x' m, y' m)) := by
          refine ⟨?_, ?_⟩
          · rw [show WithLp.ofLp q = (q.fst, q.snd) from rfl,
              mem_prodLimitingNormalCone_iff_withLp, hq_eta]
            exact hq1
          · rw [Set.mem_neg, show -(WithLp.ofLp q) = (-q.fst, -q.snd) from rfl,
              mem_prodLimitingNormalCone_iff_withLp, hq_neg]
            exact hq2
        rw [hcq_prod, mem_singleton_iff] at hmem_prod
        exact WithLp.ofLp_injective (p := 2) hmem_prod
      · rintro rfl
        have h0 : WithLp.toLp 2 ((0 : H₁), (0 : H₂)) = 0 :=
          WithLp.ofLp_injective (p := 2) rfl
        refine ⟨?_, ?_⟩
        · rw [← h0, ← mem_prodLimitingNormalCone_iff_withLp]
          exact zero_mem_prodLimitingNormalCone hxym.1
        · rw [neg_zero, ← h0, ← mem_prodLimitingNormalCone_iff_withLp]
          exact zero_mem_prodLimitingNormalCone hxym.2
    have h_inter := finiteDim_normalCone_inter_subset (H := WithLp 2 (H₁ × H₂))
      (hx := (hxym : WithLp.toLp 2 (x' m, y' m) ∈
        (WithLp.ofLp ⁻¹' Ω₁) ∩ (WithLp.ofLp ⁻¹' Ω₂)))
      hloc1 hloc2 hcq_m
    have huv_lim : WithLp.toLp 2 (u' m, v' m) ∈
        VariationalAnalysis.innerLimitingNormalCone
          ((WithLp.ofLp ⁻¹' Ω₁) ∩ (WithLp.ofLp ⁻¹' Ω₂)) (WithLp.toLp 2 (x' m, y' m)) :=
      mem_prodLimitingNormalCone_iff_withLp.1
        (prodFrechetNormalCone_subset_prodLimitingNormalCone _ _ (hmem (m + N)))
    rcases h_inter huv_lim with ⟨q₁, hq₁, q₂, hq₂, hsum⟩
    have hq₁_eta : WithLp.toLp 2 (q₁.fst, q₁.snd) = q₁ := WithLp.ofLp_injective (p := 2) rfl
    have hq₂_eta : WithLp.toLp 2 (q₂.fst, q₂.snd) = q₂ := WithLp.ofLp_injective (p := 2) rfl
    refine ⟨WithLp.ofLp q₁, WithLp.ofLp q₂, ?_, ?_, congrArg WithLp.ofLp hsum⟩
    · rw [show WithLp.ofLp q₁ = (q₁.fst, q₁.snd) from rfl,
        mem_prodLimitingNormalCone_iff_withLp, hq₁_eta]
      exact hq₁
    · rw [show WithLp.ofLp q₂ = (q₂.fst, q₂.snd) from rfl,
        mem_prodLimitingNormalCone_iff_withLp, hq₂_eta]
      exact hq₂
  choose w₁ w₂ hw₁ hw₂ hw_sum using hsplit
  by_cases hbdd : ∃ C : ℝ, ∀ m, ‖w₁ m‖ ≤ C
  · rcases hbdd with ⟨C, hC⟩
    have hC0 : ∀ m, w₁ m ∈ Metric.closedBall (0 : H₁ × H₂) (max 0 C) := fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC m).trans (le_max_right _ _)
    obtain ⟨w₁Lim, _, φ, hφ, hw₁_lim⟩ :=
      (isCompact_closedBall (0 : H₁ × H₂) (max 0 C)).isSeqCompact hC0
    let w₂Lim : H₁ × H₂ := (u, v) - w₁Lim
    have hw₂_lim : Tendsto (fun j ↦ w₂ (φ j)) atTop (𝓝 w₂Lim) := by
      have h_eq : (fun j ↦ w₂ (φ j)) = fun j ↦ (u' (φ j), v' (φ j)) - w₁ (φ j) := funext fun j ↦
        eq_sub_of_add_eq' (hw_sum (φ j))
      rw [h_eq]
      exact ((hu'_lim.comp hφ.tendsto_atTop).prodMk_nhds
        (hv'_lim.comp hφ.tendsto_atTop)).sub hw₁_lim
    have hw1_inf : w₁Lim ∈ normalConeAtInf Ω₁ yBar := by
      rw [show w₁Lim = (w₁Lim.1, w₁Lim.2) from Prod.mk.eta.symm,
        mem_normalConeAtInf_iff_exists_limiting]
      exact ⟨x' ∘ φ, y' ∘ φ, fun j ↦ (w₁ (φ j)).1, fun j ↦ (w₁ (φ j)).2,
        fun j ↦ hw₁ (φ j), hx'_inf.comp hφ.tendsto_atTop, hy'_lim.comp hφ.tendsto_atTop,
        (continuous_fst.tendsto w₁Lim).comp hw₁_lim,
        (continuous_snd.tendsto w₁Lim).comp hw₁_lim⟩
    have hw2_inf : w₂Lim ∈ normalConeAtInf Ω₂ yBar := by
      rw [show w₂Lim = (w₂Lim.1, w₂Lim.2) from Prod.mk.eta.symm,
        mem_normalConeAtInf_iff_exists_limiting]
      exact ⟨x' ∘ φ, y' ∘ φ, fun j ↦ (w₂ (φ j)).1, fun j ↦ (w₂ (φ j)).2,
        fun j ↦ hw₂ (φ j), hx'_inf.comp hφ.tendsto_atTop, hy'_lim.comp hφ.tendsto_atTop,
        (continuous_fst.tendsto w₂Lim).comp hw₂_lim,
        (continuous_snd.tendsto w₂Lim).comp hw₂_lim⟩
    exact ⟨w₁Lim, hw1_inf, w₂Lim, hw2_inf, by simp [w₂Lim]⟩
  · obtain ⟨φ, hφ, hφ_pos, hφ_inf⟩ := exists_subseq_tendsto_norm_atTop hbdd
    let t : ℕ → ℝ := fun j ↦ ‖w₁ (φ j)‖⁻¹
    let z₁ : ℕ → H₁ × H₂ := fun j ↦ t j • w₁ (φ j)
    let z₂ : ℕ → H₁ × H₂ := fun j ↦ t j • w₂ (φ j)
    have hz₁_sph : ∀ j, z₁ j ∈ Metric.sphere (0 : H₁ × H₂) 1 := fun j ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hφ_pos j).ne']
    obtain ⟨z₁Lim, hz₁_sph', ψ, hψ, hz₁_lim⟩ :=
      (isCompact_sphere (0 : H₁ × H₂) 1).isSeqCompact hz₁_sph
    have hz₁_ne : z₁Lim ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hz₁_sph'
      exact norm_ne_zero_iff.1 (by rw [hz₁_sph']; exact one_ne_zero)
    have ht_lim : Tendsto (fun i ↦ t (ψ i)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (hφ_inf.comp hψ.tendsto_atTop)
    have hz₂_lim : Tendsto (fun i ↦ z₂ (ψ i)) atTop (𝓝 (-z₁Lim)) := by
      have h_sum_lim : Tendsto (fun i ↦ z₁ (ψ i) + z₂ (ψ i)) atTop (𝓝 (0 : H₁ × H₂)) := by
        have h_lim : Tendsto (fun i ↦ t (ψ i) • (u' (φ (ψ i)), v' (φ (ψ i))))
            atTop (𝓝 (0 : H₁ × H₂)) := by
          have h0 := ht_lim.smul
            ((hu'_lim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).prodMk_nhds
              (hv'_lim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)))
          rwa [zero_smul] at h0
        exact h_lim.congr fun i ↦ by dsimp [z₁, z₂]; rw [← smul_add, hw_sum]; rfl
      simpa using h_sum_lim.sub hz₁_lim
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hz₁_inf : z₁Lim ∈ normalConeAtInf Ω₁ yBar := by
      rw [show z₁Lim = (z₁Lim.1, z₁Lim.2) from Prod.mk.eta.symm,
        mem_normalConeAtInf_iff_exists_limiting]
      refine ⟨x' ∘ χ, y' ∘ χ, fun i ↦ (z₁ (ψ i)).1, fun i ↦ (z₁ (ψ i)).2, fun i ↦ ?_,
        hx'_inf.comp hχ, hy'_lim.comp hχ,
        (continuous_fst.tendsto z₁Lim).comp hz₁_lim,
        (continuous_snd.tendsto z₁Lim).comp hz₁_lim⟩
      exact smul_mem_prodLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hw₁ (χ i))
    have hz₂_inf : -z₁Lim ∈ normalConeAtInf Ω₂ yBar := by
      rw [show -z₁Lim = (-z₁Lim.1, -z₁Lim.2) from rfl,
        mem_normalConeAtInf_iff_exists_limiting]
      refine ⟨x' ∘ χ, y' ∘ χ, fun i ↦ (z₂ (ψ i)).1, fun i ↦ (z₂ (ψ i)).2, fun i ↦ ?_,
        hx'_inf.comp hχ, hy'_lim.comp hχ,
        (continuous_fst.tendsto (-z₁Lim)).comp hz₂_lim,
        (continuous_snd.tendsto (-z₁Lim)).comp hz₂_lim⟩
      exact smul_mem_prodLimitingNormalCone (inv_nonneg.2 (norm_nonneg _)) (hw₂ (χ i))
    have hz_inter : z₁Lim ∈ normalConeAtInf Ω₁ yBar ∩ (-normalConeAtInf Ω₂ yBar) :=
      ⟨hz₁_inf, hz₂_inf⟩
    rw [hCQ, mem_singleton_iff] at hz_inter
    exact absurd hz_inter hz₁_ne

end InterRule

end Prop34

/-! ### 3. Proposition 3.7: Limiting Coderivative Characterization at Infinity -/

section Prop37

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Proposition 3.7 (`main.tex:516`)**: Membership in
`coderivativeAtInf F yBar v` is equivalently characterized by limits of inner limiting
coderivatives `VariationalAnalysis.innerLimitingCoderivative`. -/
theorem mem_coderivativeAtInf_iff_exists_limiting [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → Set H₂} {yBar v : H₂} {u : H₁} :
    u ∈ coderivativeAtInf F yBar v ↔
      ∃ (xk uk : ℕ → H₁) (yk vk : ℕ → H₂),
        (∀ k, uk k ∈ VariationalAnalysis.innerLimitingCoderivative F (xk k) (yk k) (vk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto vk atTop (𝓝 v) ∧ Tendsto uk atTop (𝓝 u) := by
  rw [mem_coderivativeAtInf_iff, mem_normalConeAtInf_iff_exists_limiting]
  constructor
  · rintro ⟨xk, yk, uk, wk, hmem, hx, hy, hu, hw⟩
    refine ⟨xk, uk, yk, fun k ↦ -wk k, fun k ↦ ?_, hx, hy, ?_, hu⟩
    · rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_neg]
      exact hmem k
    · simpa using hw.neg
  · rintro ⟨xk, uk, yk, vk, hmem, hx, hy, hv, hu⟩
    refine ⟨xk, yk, uk, fun k ↦ -vk k, fun k ↦ ?_, hx, hy, hu, hv.neg⟩
    rw [mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative]
    exact hmem k

/-- Set equality form of **Proposition 3.7 (`main.tex:516`)**:
`D*F(∞, yBar)(v) = Limsup_{(x, y) →_{gph F} (∞, yBar), v' → v} D*F(x, y)(v')`. -/
theorem coderivativeAtInf_eq_limsup [CompleteSpace H₁] [CompleteSpace H₂]
    (F : H₁ → Set H₂) (yBar v : H₂) :
    coderivativeAtInf F yBar v =
      {u | ∃ (xk uk : ℕ → H₁) (yk vk : ℕ → H₂),
        (∀ k, uk k ∈ VariationalAnalysis.innerLimitingCoderivative F (xk k) (yk k) (vk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto yk atTop (𝓝 yBar) ∧
          Tendsto vk atTop (𝓝 v) ∧ Tendsto uk atTop (𝓝 u)} := by
  ext u
  exact mem_coderivativeAtInf_iff_exists_limiting

end Prop37

/-! ### 4. Theorem 3.8: Coderivative Sum Rule at Infinity -/

section SumRule

/-- **Theorem 3.8 (local closedness, `main.tex:547`)**: Under closedness of `graph F₁` and
`graph F₂` and the local boundedness condition (a), `graph (setValuedAdd F₁ F₂)` is locally
closed at `(∞, yBar)`. -/
theorem isLocallyClosedAtInf_graph_setValuedAdd {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F₁ F₂ : H₁ → Set H₂} {yBar : H₂}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    (hbdd : ∃ (R ρ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ρ ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y₁ ∈ F₁ x, ∀ y₂ ∈ F₂ x, y₁ + y₂ ∈ V →
        ‖y₁‖ < ρ ∧ ‖y₂‖ < ρ) :
    IsLocallyClosedAtInf (SetValuedMap.graph (setValuedAdd F₁ F₂)) yBar := by
  rcases hbdd with ⟨R, ρ, V₀, hR, _, hV₀, hbdd_ineq⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_closedBall_subset_nhds hV₀
  refine isLocallyClosedAtInf_iff.2 ⟨R + 1, Metric.closedBall yBar δ, by linarith,
    Metric.closedBall_mem_nhds yBar hδ, isSeqClosed_iff_isClosed.1 ?_⟩
  intro pn p hpn hp_lim
  have hcl_box : IsClosed ({x : H₁ | R + 1 ≤ ‖x‖} ×ˢ Metric.closedBall yBar δ) :=
    (isClosed_le continuous_const continuous_norm).prod Metric.isClosed_closedBall
  have hp_box : p ∈ {x : H₁ | R + 1 ≤ ‖x‖} ×ˢ Metric.closedBall yBar δ :=
    hcl_box.mem_of_tendsto hp_lim (.of_forall fun k ↦ (hpn k).2)
  choose y1k hy1k y2k hy2k hy_sum using fun k ↦
    mem_setValuedAdd_iff.1 (SetValuedMap.mem_graph_iff.1 (hpn k).1)
  have hy1_ball : ∀ k, y1k k ∈ Metric.closedBall (0 : H₂) ρ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRk : R < ‖(pn k).1‖ := lt_of_lt_of_le (by linarith) (hpn k).2.1
    have hyV : y1k k + y2k k ∈ V₀ := hδ_sub (hy_sum k ▸ (hpn k).2.2)
    exact (hbdd_ineq (pn k).1 hRk (y1k k) (hy1k k) (y2k k) (hy2k k) hyV).1.le
  obtain ⟨y₁, _, φ, hφ, hy1_lim⟩ :=
    (isCompact_closedBall (0 : H₂) ρ).isSeqCompact hy1_ball
  let y₂ : H₂ := p.2 - y₁
  have hp1_lim : Tendsto (fun j ↦ (pn (φ j)).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp (hp_lim.comp hφ.tendsto_atTop)
  have hp2_lim : Tendsto (fun j ↦ (pn (φ j)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp (hp_lim.comp hφ.tendsto_atTop)
  have hy2_lim : Tendsto (fun j ↦ y2k (φ j)) atTop (𝓝 y₂) := by
    have heq : (fun j ↦ y2k (φ j)) = fun j ↦ (pn (φ j)).2 - y1k (φ j) := funext fun j ↦
      eq_sub_of_add_eq' (hy_sum (φ j)).symm
    rw [heq]
    exact hp2_lim.sub hy1_lim
  have hy1_mem : y₁ ∈ F₁ p.1 := hF₁.mem_of_tendsto (hp1_lim.prodMk_nhds hy1_lim)
    (.of_forall fun j ↦ SetValuedMap.mem_graph_iff.2 (hy1k (φ j)))
  have hy2_mem : y₂ ∈ F₂ p.1 := hF₂.mem_of_tendsto (hp1_lim.prodMk_nhds hy2_lim)
    (.of_forall fun j ↦ SetValuedMap.mem_graph_iff.2 (hy2k (φ j)))
  refine ⟨SetValuedMap.mem_graph_iff.2 (mem_setValuedAdd_iff.2 ⟨y₁, hy1_mem, y₂, hy2_mem, ?_⟩),
    hp_box⟩
  simp [y₂]

section SumRuleCalc

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

private lemma sumRule_cq_near_inf
    {F₁ F₂ : H₁ → Set H₂} {yBar : H₂}
    (hbdd : ∃ (R ρ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ρ ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y₁ ∈ F₁ x, ∀ y₂ ∈ F₂ x, y₁ + y₂ ∈ V →
        ‖y₁‖ < ρ ∧ ‖y₂‖ < ρ)
    (hCQ : ∀ p ∈ jelonekSumSet F₁ F₂ yBar,
      coderivativeAtInf F₁ p.1 0 ∩ (-coderivativeAtInf F₂ p.2 0) = {0}) :
    ∃ (R₁ : ℝ) (V₁ : Set H₂), 0 < R₁ ∧ V₁ ∈ 𝓝 yBar ∧
      ∀ x : H₁, R₁ < ‖x‖ → ∀ y₁ ∈ F₁ x, ∀ y₂ ∈ F₂ x, y₁ + y₂ ∈ V₁ →
        VariationalAnalysis.innerLimitingCoderivative F₁ x y₁ 0 ∩
          (-VariationalAnalysis.innerLimitingCoderivative F₂ x y₂ 0) = {0} := by
  rcases hbdd with ⟨R, ρ, V, _, _, hV, hbdd_ineq⟩
  by_contra hnot
  push Not at hnot
  choose xk hxR y1k hy1k y2k hy2k hyV hne using fun k : ℕ ↦
    hnot (max R ((k : ℝ) + 1)) (V ∩ Metric.ball yBar (((k : ℝ) + 1)⁻¹))
      (lt_max_of_lt_right (by positivity))
      (inter_mem hV (Metric.ball_mem_nhds yBar (by positivity)))
  have hu : ∀ k : ℕ, ∃ u : H₁,
      u ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (xk k) (y1k k) 0 ∩
        (-VariationalAnalysis.innerLimitingCoderivative F₂ (xk k) (y2k k) 0) ∧ u ≠ 0 :=
    fun k ↦ by
      by_contra hu0
      push Not at hu0
      apply hne k
      ext u
      simp only [mem_singleton_iff]
      refine ⟨fun h ↦ hu0 u h, fun h ↦ ?_⟩
      subst h
      have h01 : (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (xk k) (y1k k) 0 := by
        rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
        exact zero_mem_prodLimitingNormalCone (SetValuedMap.mem_graph_iff.2 (hy1k k))
      have h02 : (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₂ (xk k) (y2k k) 0 := by
        rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
        exact zero_mem_prodLimitingNormalCone (SetValuedMap.mem_graph_iff.2 (hy2k k))
      exact ⟨h01, by simpa using h02⟩
  choose uk huk huk_ne using hu
  have hy_bdd : ∀ k : ℕ, y1k k ∈ Metric.closedBall (0 : H₂) ρ ∧
      y2k k ∈ Metric.closedBall (0 : H₂) ρ := fun k ↦ by
    have hRk : R < ‖xk k‖ := lt_of_le_of_lt (le_max_left _ _) (hxR k)
    have hbd := hbdd_ineq (xk k) hRk (y1k k) (hy1k k) (y2k k) (hy2k k) (hyV k).1
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hbd.1.le,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hbd.2.le⟩
  let wk : ℕ → H₁ := fun k ↦ ‖uk k‖⁻¹ • uk k
  have hwk_sph : ∀ k, wk k ∈ Metric.sphere (0 : H₁) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (huk_ne k))]
  obtain ⟨y₁, _, φ₁, hφ₁, hy1_lim⟩ :=
    (isCompact_closedBall (0 : H₂) ρ).isSeqCompact fun k ↦ (hy_bdd k).1
  obtain ⟨y₂, _, φ₂, hφ₂, hy2_lim⟩ :=
    (isCompact_closedBall (0 : H₂) ρ).isSeqCompact fun j ↦ (hy_bdd (φ₁ j)).2
  obtain ⟨w, hw_sph, φ₃, hφ₃, hw_lim⟩ :=
    (isCompact_sphere (0 : H₁) 1).isSeqCompact fun i ↦ hwk_sph (φ₁ (φ₂ i))
  let ψ : ℕ → ℕ := fun i ↦ φ₁ (φ₂ (φ₃ i))
  have hψ_mono : StrictMono ψ := hφ₁.comp (hφ₂.comp hφ₃)
  have hy1_lim' : Tendsto (fun i ↦ y1k (ψ i)) atTop (𝓝 y₁) :=
    hy1_lim.comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  have hy2_lim' : Tendsto (fun i ↦ y2k (ψ i)) atTop (𝓝 y₂) :=
    hy2_lim.comp hφ₃.tendsto_atTop
  have hw_ne : w ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    exact norm_ne_zero_iff.1 (by rw [hw_sph]; exact one_ne_zero)
  have hx_inf : Tendsto (fun i ↦ ‖xk (ψ i)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) tendsto_natCast_atTop_atTop
    have hi : (i : ℝ) ≤ (ψ i : ℝ) := Nat.cast_le.2 (hψ_mono.id_le i)
    have hRk : (ψ i : ℝ) + 1 < ‖xk (ψ i)‖ := lt_of_le_of_lt (le_max_right _ _) (hxR (ψ i))
    linarith
  have hsum_lim : Tendsto (fun i ↦ y1k (ψ i) + y2k (ψ i)) atTop (𝓝 yBar) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
      tendsto_inv_nat_add_one)
    have hball : dist (y1k (ψ i) + y2k (ψ i)) yBar < ((ψ i : ℝ) + 1)⁻¹ :=
      Metric.mem_ball.1 (hyV (ψ i)).2
    have hi : ((ψ i : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr; exact hψ_mono.id_le i)
    exact (hball.le).trans hi
  have hy_sum : y₁ + y₂ = yBar := tendsto_nhds_unique (hy1_lim'.add hy2_lim') hsum_lim
  have hp_mem : (y₁, y₂) ∈ jelonekSumSet F₁ F₂ yBar :=
    mem_jelonekSumSet_iff.2 ⟨hy_sum, xk ∘ ψ, y1k ∘ ψ, y2k ∘ ψ,
      fun i ↦ hy1k (ψ i), fun i ↦ hy2k (ψ i), hx_inf, hy1_lim', hy2_lim'⟩
  have hw1 : w ∈ coderivativeAtInf F₁ y₁ 0 := by
    rw [mem_coderivativeAtInf_iff_exists_limiting]
    refine ⟨xk ∘ ψ, wk ∘ ψ, y1k ∘ ψ, fun _ ↦ 0, fun i ↦ ?_,
      hx_inf, hy1_lim', tendsto_const_nhds, hw_lim⟩
    have hsm := VariationalAnalysis.smul_mem_innerLimitingCoderivative
      (inv_nonneg.2 (norm_nonneg (uk (ψ i)))) (huk (ψ i)).1
    simpa [wk] using hsm
  have hw2 : -w ∈ coderivativeAtInf F₂ y₂ 0 := by
    rw [mem_coderivativeAtInf_iff_exists_limiting]
    refine ⟨xk ∘ ψ, fun i ↦ -wk (ψ i), y2k ∘ ψ, fun _ ↦ 0, fun i ↦ ?_,
      hx_inf, hy2_lim', tendsto_const_nhds, hw_lim.neg⟩
    have hsm := VariationalAnalysis.smul_mem_innerLimitingCoderivative
      (inv_nonneg.2 (norm_nonneg (uk (ψ i)))) (huk (ψ i)).2
    simpa [wk] using hsm
  have hw_inter : w ∈ coderivativeAtInf F₁ (y₁, y₂).1 0 ∩ (-coderivativeAtInf F₂ (y₁, y₂).2 0) :=
    ⟨hw1, hw2⟩
  rw [hCQ (y₁, y₂) hp_mem, mem_singleton_iff] at hw_inter
  exact hw_ne hw_inter

/-- **Theorem 3.8 (coderivative sum rule, `main.tex:536-551`)**:
Under closed graphs, local boundedness (a), and the constraint qualification (b) on
`jelonekSumSet F₁ F₂ yBar`, for all `v : H₂`,
`D*(F₁ + F₂)(∞, yBar)(v) ⊆ ⋃_{(y₁, y₂) ∈ J⁺(F₁ + F₂, yBar)} (D*F₁(∞, y₁)(v) + D*F₂(∞, y₂)(v))`. -/
theorem coderivativeAtInf_setValuedAdd_subset
    {F₁ F₂ : H₁ → Set H₂}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    {yBar : H₂}
    (hbdd : ∃ (R ρ : ℝ) (V : Set H₂), 0 < R ∧ 0 < ρ ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y₁ ∈ F₁ x, ∀ y₂ ∈ F₂ x, y₁ + y₂ ∈ V →
        ‖y₁‖ < ρ ∧ ‖y₂‖ < ρ)
    (hCQ : ∀ p ∈ jelonekSumSet F₁ F₂ yBar,
      coderivativeAtInf F₁ p.1 0 ∩ (-coderivativeAtInf F₂ p.2 0) = {0})
    (v : H₂) :
    coderivativeAtInf (setValuedAdd F₁ F₂) yBar v ⊆
      {u | ∃ p ∈ jelonekSumSet F₁ F₂ yBar,
        u ∈ coderivativeAtInf F₁ p.1 v + coderivativeAtInf F₂ p.2 v} := by
  classical
  obtain ⟨R₁, V₁, _, hV₁, hcq_near⟩ := sumRule_cq_near_inf hbdd hCQ
  rcases hbdd with ⟨R₀, ρ, V₀, _, hρ, hV₀, hbdd_ineq⟩
  let R : ℝ := max R₀ R₁
  let V : Set H₂ := interior (V₀ ∩ V₁)
  have hV_nhds : V ∈ 𝓝 yBar := interior_mem_nhds.2 (inter_mem hV₀ hV₁)
  intro u hu
  rcases mem_normalConeAtInf_iff.1 (mem_coderivativeAtInf_iff.1 hu) with
    ⟨xk, yk, uk, wk, hmem, hx, hy, huk, hwk⟩
  let vk : ℕ → H₂ := fun k ↦ -wk k
  have hvk : Tendsto vk atTop (𝓝 v) := by simpa [vk] using hwk.neg
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hx.eventually (eventually_gt_atTop R)).and (hy.eventually hV_nhds))
  let x' : ℕ → H₁ := fun m ↦ xk (m + N)
  let y' : ℕ → H₂ := fun m ↦ yk (m + N)
  let u' : ℕ → H₁ := fun m ↦ uk (m + N)
  let v' : ℕ → H₂ := fun m ↦ vk (m + N)
  have hx'_inf : Tendsto (fun m ↦ ‖x' m‖) atTop atTop := hx.comp (tendsto_add_atTop_nat N)
  have hy'_lim : Tendsto y' atTop (𝓝 yBar) := hy.comp (tendsto_add_atTop_nat N)
  have hu'_lim : Tendsto u' atTop (𝓝 u) := huk.comp (tendsto_add_atTop_nat N)
  have hv'_lim : Tendsto v' atTop (𝓝 v) := hvk.comp (tendsto_add_atTop_nat N)
  have hsplit : ∀ m : ℕ, ∃ z₁ ∈ F₁ (x' m), ∃ z₂ ∈ F₂ (x' m), z₁ + z₂ = y' m ∧
      ∃ u₁ ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (x' m) z₁ (v' m),
      ∃ u₂ ∈ VariationalAnalysis.innerLimitingCoderivative F₂ (x' m) z₂ (v' m),
        u₁ + u₂ = u' m := fun m ↦ by
    have hmN := hN (m + N) (Nat.le_add_left N m)
    have hbdd_m : ∃ U ∈ 𝓝 (x' m), ∃ V' ∈ 𝓝 (y' m), ∃ ρ' > (0 : ℝ),
        ∀ x'' ∈ U, ∀ z₁ ∈ F₁ x'', ∀ z₂ ∈ F₂ x'', z₁ + z₂ ∈ V' →
          ‖z₁‖ ≤ ρ' ∧ ‖z₂‖ ≤ ρ' := by
      refine ⟨{x'' : H₁ | R < ‖x''‖},
        (isOpen_lt continuous_const continuous_norm).mem_nhds hmN.1,
        V, isOpen_interior.mem_nhds hmN.2, ρ, hρ,
        fun x'' hx'' z₁ hz₁ z₂ hz₂ hsum ↦ ?_⟩
      have hbd := hbdd_ineq x'' (lt_of_le_of_lt (le_max_left _ _) hx'') z₁ hz₁ z₂ hz₂
        (interior_subset hsum).1
      exact ⟨hbd.1.le, hbd.2.le⟩
    have hcq_m : ∀ z₁ ∈ F₁ (x' m), ∀ z₂ ∈ F₂ (x' m), z₁ + z₂ = y' m →
        VariationalAnalysis.innerLimitingCoderivative F₁ (x' m) z₁ 0 ∩
          (-VariationalAnalysis.innerLimitingCoderivative F₂ (x' m) z₂ 0) = {0} :=
      fun z₁ hz₁ z₂ hz₂ hsum ↦
        hcq_near (x' m) (lt_of_le_of_lt (le_max_right _ _) hmN.1) z₁ hz₁ z₂ hz₂
          (hsum ▸ (interior_subset hmN.2).2)
    have hu'_mem : u' m ∈ VariationalAnalysis.innerLimitingCoderivative
        (setValuedAdd F₁ F₂) (x' m) (y' m) (v' m) := by
      refine VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative
        _ _ _ _ ?_
      rw [← mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative]
      simpa [x', y', u', v', vk] using hmem (m + N)
    rcases finiteDim_coderivative_add_subset hF₁ hF₂ hbdd_m hcq_m hu'_mem with
      ⟨z₁, hz₁, z₂, hz₂, hsum, u₁, hu₁, u₂, hu₂, husum⟩
    exact ⟨z₁, hz₁, z₂, hz₂, hsum, u₁, hu₁, u₂, hu₂, husum⟩
  choose z₁ hz₁ z₂ hz₂ hz_sum u₁ hu₁ u₂ hu₂ hu_sum using hsplit
  have hz1_ball : ∀ m, z₁ m ∈ Metric.closedBall (0 : H₂) ρ := fun m ↦ by
    have hmN := hN (m + N) (Nat.le_add_left N m)
    have hbd := hbdd_ineq (x' m) (lt_of_le_of_lt (le_max_left _ _) hmN.1) (z₁ m) (hz₁ m)
      (z₂ m) (hz₂ m) (hz_sum m ▸ (interior_subset hmN.2).1)
    simpa [Metric.mem_closedBall, dist_zero_right] using hbd.1.le
  obtain ⟨yBar₁, _, φ, hφ, hz1_lim⟩ :=
    (isCompact_closedBall (0 : H₂) ρ).isSeqCompact hz1_ball
  let yBar₂ : H₂ := yBar - yBar₁
  have hz2_lim : Tendsto (fun j ↦ z₂ (φ j)) atTop (𝓝 yBar₂) := by
    have heq : (fun j ↦ z₂ (φ j)) = fun j ↦ y' (φ j) - z₁ (φ j) := funext fun j ↦
      eq_sub_of_add_eq' (hz_sum (φ j))
    rw [heq]
    exact (hy'_lim.comp hφ.tendsto_atTop).sub hz1_lim
  have hp_mem : (yBar₁, yBar₂) ∈ jelonekSumSet F₁ F₂ yBar :=
    mem_jelonekSumSet_iff.2 ⟨by simp [yBar₂], x' ∘ φ, z₁ ∘ φ, z₂ ∘ φ,
      fun j ↦ hz₁ (φ j), fun j ↦ hz₂ (φ j),
      hx'_inf.comp hφ.tendsto_atTop, hz1_lim, hz2_lim⟩
  by_cases hu1_bdd : ∃ C : ℝ, ∀ j, ‖u₁ (φ j)‖ ≤ C
  · rcases hu1_bdd with ⟨C, hC⟩
    have hC0 : ∀ j, u₁ (φ j) ∈ Metric.closedBall (0 : H₁) (max 0 C) := fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC j).trans (le_max_right _ _)
    obtain ⟨u₁Lim, _, ψ, hψ, hu1_lim⟩ :=
      (isCompact_closedBall (0 : H₁) (max 0 C)).isSeqCompact hC0
    let u₂Lim : H₁ := u - u₁Lim
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hu2_lim : Tendsto (fun i ↦ u₂ (χ i)) atTop (𝓝 u₂Lim) := by
      have heq : (fun i ↦ u₂ (χ i)) = fun i ↦ u' (χ i) - u₁ (χ i) := funext fun i ↦
        eq_sub_of_add_eq' (hu_sum (χ i))
      rw [heq]
      exact (hu'_lim.comp hχ).sub hu1_lim
    have hu1_inf : u₁Lim ∈ coderivativeAtInf F₁ yBar₁ v :=
      mem_coderivativeAtInf_iff_exists_limiting.2 ⟨x' ∘ χ, u₁ ∘ χ, z₁ ∘ χ, v' ∘ χ,
        fun i ↦ hu₁ (χ i), hx'_inf.comp hχ, hz1_lim.comp hψ.tendsto_atTop,
        hv'_lim.comp hχ, hu1_lim⟩
    have hu2_inf : u₂Lim ∈ coderivativeAtInf F₂ yBar₂ v :=
      mem_coderivativeAtInf_iff_exists_limiting.2 ⟨x' ∘ χ, u₂ ∘ χ, z₂ ∘ χ, v' ∘ χ,
        fun i ↦ hu₂ (χ i), hx'_inf.comp hχ, hz2_lim.comp hψ.tendsto_atTop,
        hv'_lim.comp hχ, hu2_lim⟩
    exact ⟨(yBar₁, yBar₂), hp_mem, u₁Lim, hu1_inf, u₂Lim, hu2_inf, by simp [u₂Lim]⟩
  · obtain ⟨ψ, hψ, hψ_pos, hψ_inf⟩ := exists_subseq_tendsto_norm_atTop hu1_bdd
    let t : ℕ → ℝ := fun i ↦ ‖u₁ (φ (ψ i))‖⁻¹
    let w₁ : ℕ → H₁ := fun i ↦ t i • u₁ (φ (ψ i))
    let w₂ : ℕ → H₁ := fun i ↦ t i • u₂ (φ (ψ i))
    have hw1_sph : ∀ i, w₁ i ∈ Metric.sphere (0 : H₁) 1 := fun i ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hψ_pos i).ne']
    obtain ⟨w, hw_sph, α, hα, hw1_lim⟩ :=
      (isCompact_sphere (0 : H₁) 1).isSeqCompact hw1_sph
    have hw_ne : w ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw_sph
      exact norm_ne_zero_iff.1 (by rw [hw_sph]; exact one_ne_zero)
    let χ : ℕ → ℕ := fun l ↦ φ (ψ (α l))
    have hχ : Tendsto χ atTop atTop :=
      hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop)
    have ht_lim : Tendsto (fun l ↦ t (α l)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (hψ_inf.comp hα.tendsto_atTop)
    have hw2_lim : Tendsto (fun l ↦ w₂ (α l)) atTop (𝓝 (-w)) := by
      have h_sum_lim : Tendsto (fun l ↦ w₁ (α l) + w₂ (α l)) atTop (𝓝 (0 : H₁)) := by
        have heq : (fun l ↦ w₁ (α l) + w₂ (α l)) = fun l ↦ t (α l) • u' (χ l) :=
          funext fun l ↦ by dsimp [w₁, w₂, χ]; rw [← smul_add, hu_sum]
        rw [heq]
        simpa using ht_lim.smul (hu'_lim.comp hχ)
      simpa using h_sum_lim.sub hw1_lim
    have htv_lim : Tendsto (fun l ↦ t (α l) • v' (χ l)) atTop (𝓝 (0 : H₂)) := by
      simpa using ht_lim.smul (hv'_lim.comp hχ)
    have hw1_inf : w ∈ coderivativeAtInf F₁ yBar₁ 0 := by
      refine mem_coderivativeAtInf_iff_exists_limiting.2 ⟨x' ∘ χ, w₁ ∘ α, z₁ ∘ χ,
        fun l ↦ t (α l) • v' (χ l), fun l ↦ ?_, hx'_inf.comp hχ,
        hz1_lim.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop), htv_lim, hw1_lim⟩
      exact VariationalAnalysis.smul_mem_innerLimitingCoderivative
        (inv_nonneg.2 (norm_nonneg _)) (hu₁ (χ l))
    have hw2_inf : -w ∈ coderivativeAtInf F₂ yBar₂ 0 := by
      refine mem_coderivativeAtInf_iff_exists_limiting.2 ⟨x' ∘ χ, w₂ ∘ α, z₂ ∘ χ,
        fun l ↦ t (α l) • v' (χ l), fun l ↦ ?_, hx'_inf.comp hχ,
        hz2_lim.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop), htv_lim, hw2_lim⟩
      exact VariationalAnalysis.smul_mem_innerLimitingCoderivative
        (inv_nonneg.2 (norm_nonneg _)) (hu₂ (χ l))
    have hw_inter : w ∈ coderivativeAtInf F₁ (yBar₁, yBar₂).1 0 ∩
        (-coderivativeAtInf F₂ (yBar₁, yBar₂).2 0) := ⟨hw1_inf, hw2_inf⟩
    rw [hCQ (yBar₁, yBar₂) hp_mem, mem_singleton_iff] at hw_inter
    exact absurd hw_inter hw_ne

end SumRuleCalc

end SumRule

/-! ### 5. Theorem 3.9: Coderivative Chain Rule at Infinity -/

section ChainRule

/-- **Theorem 3.9 (local closedness, `main.tex:624`)**: Under closedness of `graph F₁` and
`graph F₂` and the local boundedness condition (a), `graph (setValuedComp F₂ F₁)` is locally
closed at `(∞, yBar)`. -/
theorem isLocallyClosedAtInf_graph_setValuedComp {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    [SeminormedAddCommGroup H₃]
    {F₁ : H₁ → Set H₂} {F₂ : H₂ → Set H₃} {yBar : H₃}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    (hbdd : ∃ (R R' : ℝ) (V : Set H₃), 0 < R ∧ 0 < R' ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, ∀ z ∈ F₁ x ∩ SetValuedMap.inv F₂ y, ‖z‖ ≤ R') :
    IsLocallyClosedAtInf (SetValuedMap.graph (setValuedComp F₂ F₁)) yBar := by
  rcases hbdd with ⟨R, R', V₀, hR, _, hV₀, hbdd_ineq⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := exists_closedBall_subset_nhds hV₀
  refine isLocallyClosedAtInf_iff.2 ⟨R + 1, Metric.closedBall yBar δ, by linarith,
    Metric.closedBall_mem_nhds yBar hδ, isSeqClosed_iff_isClosed.1 ?_⟩
  intro pn p hpn hp_lim
  have hcl_box : IsClosed ({x : H₁ | R + 1 ≤ ‖x‖} ×ˢ Metric.closedBall yBar δ) :=
    (isClosed_le continuous_const continuous_norm).prod Metric.isClosed_closedBall
  have hp_box : p ∈ {x : H₁ | R + 1 ≤ ‖x‖} ×ˢ Metric.closedBall yBar δ :=
    hcl_box.mem_of_tendsto hp_lim (.of_forall fun k ↦ (hpn k).2)
  choose zk hzk1 hzk2 using fun k ↦
    mem_setValuedComp_iff.1 (SetValuedMap.mem_graph_iff.1 (hpn k).1)
  have hzk_ball : ∀ k, zk k ∈ Metric.closedBall (0 : H₂) R' := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hRk : R < ‖(pn k).1‖ := lt_of_lt_of_le (by linarith) (hpn k).2.1
    exact hbdd_ineq (pn k).1 hRk (pn k).2 (hδ_sub (hpn k).2.2) (zk k)
      ⟨hzk1 k, SetValuedMap.mem_inv_iff.2 (hzk2 k)⟩
  obtain ⟨z, _, φ, hφ, hz_lim⟩ :=
    (isCompact_closedBall (0 : H₂) R').isSeqCompact hzk_ball
  have hp1_lim : Tendsto (fun j ↦ (pn (φ j)).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp (hp_lim.comp hφ.tendsto_atTop)
  have hp2_lim : Tendsto (fun j ↦ (pn (φ j)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp (hp_lim.comp hφ.tendsto_atTop)
  have hz1_mem : z ∈ F₁ p.1 := hF₁.mem_of_tendsto (hp1_lim.prodMk_nhds hz_lim)
    (.of_forall fun j ↦ SetValuedMap.mem_graph_iff.2 (hzk1 (φ j)))
  have hz2_mem : p.2 ∈ F₂ z := hF₂.mem_of_tendsto (hz_lim.prodMk_nhds hp2_lim)
    (.of_forall fun j ↦ SetValuedMap.mem_graph_iff.2 (hzk2 (φ j)))
  exact ⟨SetValuedMap.mem_graph_iff.2 (mem_setValuedComp_iff.2 ⟨z, hz1_mem, hz2_mem⟩), hp_box⟩

section ChainRuleCalc

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [FiniteDimensional ℝ H₃]

omit [FiniteDimensional ℝ H₃] in
private lemma chainRule_cq_near_inf
    {F₁ : H₁ → Set H₂} {F₂ : H₂ → Set H₃} {yBar : H₃}
    (hbdd : ∃ (R R' : ℝ) (V : Set H₃), 0 < R ∧ 0 < R' ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, ∀ z ∈ F₁ x ∩ SetValuedMap.inv F₂ y, ‖z‖ ≤ R')
    (hCQ : ∀ z ∈ jelonekCompSet F₂ F₁ yBar,
      VariationalAnalysis.innerLimitingCoderivative F₂ z yBar 0 ∩
        kerCoderivativeAtInf F₁ z = {0}) :
    ∃ (R₁ : ℝ) (V₁ : Set H₃), 0 < R₁ ∧ V₁ ∈ 𝓝 yBar ∧
      ∀ x : H₁, R₁ < ‖x‖ → ∀ y ∈ V₁, ∀ z ∈ F₁ x ∩ SetValuedMap.inv F₂ y,
        VariationalAnalysis.innerLimitingCoderivative F₂ z y 0 ∩
          {w | (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ x z w} = {0} := by
  rcases hbdd with ⟨R, R', V, _, _, hV, hbdd_ineq⟩
  by_contra hnot
  push Not at hnot
  choose xk hxR yk hyV zk hzk hne using fun k : ℕ ↦
    hnot (max R ((k : ℝ) + 1)) (V ∩ Metric.ball yBar (((k : ℝ) + 1)⁻¹))
      (lt_max_of_lt_right (by positivity))
      (inter_mem hV (Metric.ball_mem_nhds yBar (by positivity)))
  have hw : ∀ k : ℕ, ∃ w : H₂,
      w ∈ VariationalAnalysis.innerLimitingCoderivative F₂ (zk k) (yk k) 0 ∩
        {w | (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (xk k) (zk k) w} ∧
      w ≠ 0 := fun k ↦ by
    by_contra hw0
    push Not at hw0
    apply hne k
    ext w
    simp only [mem_singleton_iff]
    refine ⟨fun h ↦ hw0 w h, fun h ↦ ?_⟩
    subst h
    have h02 : (0 : H₂) ∈ VariationalAnalysis.innerLimitingCoderivative F₂ (zk k) (yk k) 0 := by
      rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
      exact zero_mem_prodLimitingNormalCone
        (SetValuedMap.mem_graph_iff.2 (SetValuedMap.mem_inv_iff.1 (hzk k).2))
    have h01 : (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (xk k) (zk k) 0 := by
      rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
      exact zero_mem_prodLimitingNormalCone (SetValuedMap.mem_graph_iff.2 (hzk k).1)
    exact ⟨h02, h01⟩
  choose wk hwk hwk_ne using hw
  have hz_ball : ∀ k, zk k ∈ Metric.closedBall (0 : H₂) R' := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd_ineq (xk k) (lt_of_le_of_lt (le_max_left _ _) (hxR k)) (yk k) (hyV k).1
      (zk k) (hzk k)
  let w' : ℕ → H₂ := fun k ↦ ‖wk k‖⁻¹ • wk k
  have hw'_sph : ∀ k, w' k ∈ Metric.sphere (0 : H₂) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hwk_ne k))]
  obtain ⟨zBar, _, φ₁, hφ₁, hz_lim⟩ :=
    (isCompact_closedBall (0 : H₂) R').isSeqCompact hz_ball
  obtain ⟨wBar, hw_sph, φ₂, hφ₂, hw_lim⟩ :=
    (isCompact_sphere (0 : H₂) 1).isSeqCompact fun j ↦ hw'_sph (φ₁ j)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁.comp hφ₂
  have hz_lim' : Tendsto (fun i ↦ zk (ψ i)) atTop (𝓝 zBar) := hz_lim.comp hφ₂.tendsto_atTop
  have hw_ne : wBar ≠ 0 := by
    rw [Metric.mem_sphere, dist_zero_right] at hw_sph
    exact norm_ne_zero_iff.1 (by rw [hw_sph]; exact one_ne_zero)
  have hx_inf : Tendsto (fun i ↦ ‖xk (ψ i)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) tendsto_natCast_atTop_atTop
    have hi : (i : ℝ) ≤ (ψ i : ℝ) := Nat.cast_le.2 (hψ_mono.id_le i)
    have hRk : (ψ i : ℝ) + 1 < ‖xk (ψ i)‖ := lt_of_le_of_lt (le_max_right _ _) (hxR (ψ i))
    linarith
  have hy_lim : Tendsto (fun i ↦ yk (ψ i)) atTop (𝓝 yBar) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
      tendsto_inv_nat_add_one)
    have hball : dist (yk (ψ i)) yBar < ((ψ i : ℝ) + 1)⁻¹ := Metric.mem_ball.1 (hyV (ψ i)).2
    have hi : ((ψ i : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr; exact hψ_mono.id_le i)
    exact (hball.le).trans hi
  have hz_mem : zBar ∈ jelonekCompSet F₂ F₁ yBar :=
    mem_jelonekCompSet_iff.2 ⟨xk ∘ ψ, zk ∘ ψ, yk ∘ ψ,
      fun i ↦ (hzk (ψ i)).1, fun i ↦ SetValuedMap.mem_inv_iff.1 (hzk (ψ i)).2,
      hx_inf, hz_lim', hy_lim⟩
  have hw_F2 : wBar ∈ VariationalAnalysis.innerLimitingCoderivative F₂ zBar yBar 0 := by
    refine VariationalAnalysis.mem_innerLimitingCoderivative_of_tendsto (F := F₂)
      (fun i ↦ ?_) hz_lim' hy_lim tendsto_const_nhds hw_lim
    have hsm := VariationalAnalysis.smul_mem_innerLimitingCoderivative
      (inv_nonneg.2 (norm_nonneg (wk (ψ i)))) (hwk (ψ i)).1
    rw [smul_zero] at hsm
    exact hsm
  have hw_F1 : wBar ∈ kerCoderivativeAtInf F₁ zBar := by
    rw [mem_kerCoderivativeAtInf_iff, mem_coderivativeAtInf_iff_exists_limiting]
    refine ⟨xk ∘ ψ, fun _ ↦ 0, zk ∘ ψ, w' ∘ ψ, fun i ↦ ?_,
      hx_inf, hz_lim', hw_lim, tendsto_const_nhds⟩
    have hsm := VariationalAnalysis.smul_mem_innerLimitingCoderivative
      (inv_nonneg.2 (norm_nonneg (wk (ψ i)))) (hwk (ψ i)).2
    rw [smul_zero] at hsm
    exact hsm
  have hw_inter : wBar ∈ VariationalAnalysis.innerLimitingCoderivative F₂ zBar yBar 0 ∩
      kerCoderivativeAtInf F₁ zBar := ⟨hw_F2, hw_F1⟩
  rw [hCQ zBar hz_mem, mem_singleton_iff] at hw_inter
  exact hw_ne hw_inter

/-- **Theorem 3.9 (coderivative chain rule, `main.tex:610-628`)**: Under closed graphs, local
boundedness (a), and the constraint qualification (b) on `jelonekCompSet F₂ F₁ yBar`, for all
`v : H₃`,
`D*(F₂ ∘ F₁)(∞, yBar)(v) ⊆ ⋃_{z ∈ J°(F₂ ∘ F₁, yBar)} D*F₁(∞, z)(D*F₂(z, yBar)(v))`. -/
theorem coderivativeAtInf_setValuedComp_subset
    {F₁ : H₁ → Set H₂} {F₂ : H₂ → Set H₃}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    {yBar : H₃}
    (hbdd : ∃ (R R' : ℝ) (V : Set H₃), 0 < R ∧ 0 < R' ∧ V ∈ 𝓝 yBar ∧
      ∀ x : H₁, R < ‖x‖ → ∀ y ∈ V, ∀ z ∈ F₁ x ∩ SetValuedMap.inv F₂ y, ‖z‖ ≤ R')
    (hCQ : ∀ z ∈ jelonekCompSet F₂ F₁ yBar,
      VariationalAnalysis.innerLimitingCoderivative F₂ z yBar 0 ∩
        kerCoderivativeAtInf F₁ z = {0})
    (v : H₃) :
    coderivativeAtInf (setValuedComp F₂ F₁) yBar v ⊆
      {u | ∃ z ∈ jelonekCompSet F₂ F₁ yBar,
        ∃ w ∈ VariationalAnalysis.innerLimitingCoderivative F₂ z yBar v,
          u ∈ coderivativeAtInf F₁ z w} := by
  classical
  obtain ⟨R₁, V₁, _, hV₁, hcq_near⟩ := chainRule_cq_near_inf hbdd hCQ
  rcases hbdd with ⟨R₀, R', V₀, _, hR', hV₀, hbdd_ineq⟩
  let R : ℝ := max R₀ R₁
  let V : Set H₃ := interior (V₀ ∩ V₁)
  have hV_nhds : V ∈ 𝓝 yBar := interior_mem_nhds.2 (inter_mem hV₀ hV₁)
  intro u hu
  rcases mem_normalConeAtInf_iff.1 (mem_coderivativeAtInf_iff.1 hu) with
    ⟨xk, yk, uk, wk, hmem, hx, hy, huk, hwk⟩
  let vk : ℕ → H₃ := fun k ↦ -wk k
  have hvk : Tendsto vk atTop (𝓝 v) := by simpa [vk] using hwk.neg
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hx.eventually (eventually_gt_atTop R)).and (hy.eventually hV_nhds))
  let x' : ℕ → H₁ := fun m ↦ xk (m + N)
  let y' : ℕ → H₃ := fun m ↦ yk (m + N)
  let u' : ℕ → H₁ := fun m ↦ uk (m + N)
  let v' : ℕ → H₃ := fun m ↦ vk (m + N)
  have hx'_inf : Tendsto (fun m ↦ ‖x' m‖) atTop atTop := hx.comp (tendsto_add_atTop_nat N)
  have hy'_lim : Tendsto y' atTop (𝓝 yBar) := hy.comp (tendsto_add_atTop_nat N)
  have hu'_lim : Tendsto u' atTop (𝓝 u) := huk.comp (tendsto_add_atTop_nat N)
  have hv'_lim : Tendsto v' atTop (𝓝 v) := hvk.comp (tendsto_add_atTop_nat N)
  have hsplit : ∀ m : ℕ, ∃ z ∈ F₁ (x' m), y' m ∈ F₂ z ∧
      ∃ wHat ∈ VariationalAnalysis.innerLimitingCoderivative F₂ z (y' m) (v' m),
        u' m ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (x' m) z wHat := fun m ↦ by
    have hmN := hN (m + N) (Nat.le_add_left N m)
    have hbdd_m : ∃ U ∈ 𝓝 (x' m), ∃ V' ∈ 𝓝 (y' m), ∃ ρ > (0 : ℝ),
        ∀ x'' ∈ U, ∀ z' ∈ F₁ x'', ∀ y'' ∈ F₂ z', y'' ∈ V' → ‖z'‖ ≤ ρ := by
      refine ⟨{x'' : H₁ | R < ‖x''‖},
        (isOpen_lt continuous_const continuous_norm).mem_nhds hmN.1,
        V, isOpen_interior.mem_nhds hmN.2, R', hR',
        fun x'' hx'' z' hz' y'' hy'' hyV' ↦ ?_⟩
      exact hbdd_ineq x'' (lt_of_le_of_lt (le_max_left _ _) hx'') y'' (interior_subset hyV').1 z'
        ⟨hz', SetValuedMap.mem_inv_iff.2 hy''⟩
    have hcq_m : ∀ z ∈ F₁ (x' m), y' m ∈ F₂ z →
        VariationalAnalysis.innerLimitingCoderivative F₂ z (y' m) 0 ∩
          {w | (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ (x' m) z w} = {0} :=
      fun z hz1 hz2 ↦ hcq_near (x' m) (lt_of_le_of_lt (le_max_right _ _) hmN.1) (y' m)
        (interior_subset hmN.2).2 z ⟨hz1, SetValuedMap.mem_inv_iff.2 hz2⟩
    have hu'_mem : u' m ∈ VariationalAnalysis.innerLimitingCoderivative
        (setValuedComp F₂ F₁) (x' m) (y' m) (v' m) := by
      refine VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative
        _ _ _ _ ?_
      rw [← mem_prodFrechetNormalCone_graph_iff_innerRegularCoderivative]
      simpa [x', y', u', v', vk] using hmem (m + N)
    rcases finiteDim_coderivative_comp_subset hF₁ hF₂ hbdd_m hcq_m hu'_mem with
      ⟨z, hz1, hz2, himg⟩
    rw [SetValuedMap.mem_image_iff] at himg
    rcases himg with ⟨wHat, hwHat, huHat⟩
    exact ⟨z, hz1, hz2, wHat, hwHat, huHat⟩
  choose zk hzk1 hzk2 wHat hwHat_F2 hu_F1 using hsplit
  have hzk_ball : ∀ m, zk m ∈ Metric.closedBall (0 : H₂) R' := fun m ↦ by
    have hmN := hN (m + N) (Nat.le_add_left N m)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd_ineq (x' m) (lt_of_le_of_lt (le_max_left _ _) hmN.1) (y' m)
      (interior_subset hmN.2).1 (zk m) ⟨hzk1 m, SetValuedMap.mem_inv_iff.2 (hzk2 m)⟩
  obtain ⟨zBar, _, φ, hφ, hz_lim⟩ :=
    (isCompact_closedBall (0 : H₂) R').isSeqCompact hzk_ball
  have hz_mem : zBar ∈ jelonekCompSet F₂ F₁ yBar :=
    mem_jelonekCompSet_iff.2 ⟨x' ∘ φ, zk ∘ φ, y' ∘ φ,
      fun j ↦ hzk1 (φ j), fun j ↦ hzk2 (φ j),
      hx'_inf.comp hφ.tendsto_atTop, hz_lim, hy'_lim.comp hφ.tendsto_atTop⟩
  by_cases hw_bdd : ∃ C : ℝ, ∀ j, ‖wHat (φ j)‖ ≤ C
  · rcases hw_bdd with ⟨C, hC⟩
    have hC0 : ∀ j, wHat (φ j) ∈ Metric.closedBall (0 : H₂) (max 0 C) := fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC j).trans (le_max_right _ _)
    obtain ⟨wBar, _, ψ, hψ, hw_lim⟩ :=
      (isCompact_closedBall (0 : H₂) (max 0 C)).isSeqCompact hC0
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hw_F2 : wBar ∈ VariationalAnalysis.innerLimitingCoderivative F₂ zBar yBar v :=
      VariationalAnalysis.mem_innerLimitingCoderivative_of_tendsto
        (fun i ↦ hwHat_F2 (χ i)) (hz_lim.comp hψ.tendsto_atTop) (hy'_lim.comp hχ)
        (hv'_lim.comp hχ) hw_lim
    have hu_F1' : u ∈ coderivativeAtInf F₁ zBar wBar :=
      mem_coderivativeAtInf_iff_exists_limiting.2 ⟨x' ∘ χ, u' ∘ χ, zk ∘ χ, wHat ∘ χ,
        fun i ↦ hu_F1 (χ i), hx'_inf.comp hχ, hz_lim.comp hψ.tendsto_atTop,
        hw_lim, hu'_lim.comp hχ⟩
    exact ⟨zBar, hz_mem, wBar, hw_F2, hu_F1'⟩
  · obtain ⟨ψ, hψ, hψ_pos, hψ_inf⟩ := exists_subseq_tendsto_norm_atTop hw_bdd
    let t : ℕ → ℝ := fun i ↦ ‖wHat (φ (ψ i))‖⁻¹
    let w' : ℕ → H₂ := fun i ↦ t i • wHat (φ (ψ i))
    have hw'_sph : ∀ i, w' i ∈ Metric.sphere (0 : H₂) 1 := fun i ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (hψ_pos i).ne']
    obtain ⟨wBar, hw_sph, α, hα, hw_lim⟩ :=
      (isCompact_sphere (0 : H₂) 1).isSeqCompact hw'_sph
    have hw_ne : wBar ≠ 0 := by
      rw [Metric.mem_sphere, dist_zero_right] at hw_sph
      exact norm_ne_zero_iff.1 (by rw [hw_sph]; exact one_ne_zero)
    let χ : ℕ → ℕ := fun l ↦ φ (ψ (α l))
    have hχ : Tendsto χ atTop atTop :=
      hφ.tendsto_atTop.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop)
    have ht_lim : Tendsto (fun l ↦ t (α l)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (hψ_inf.comp hα.tendsto_atTop)
    have htv_lim : Tendsto (fun l ↦ t (α l) • v' (χ l)) atTop (𝓝 (0 : H₃)) := by
      simpa using ht_lim.smul (hv'_lim.comp hχ)
    have htu_lim : Tendsto (fun l ↦ t (α l) • u' (χ l)) atTop (𝓝 (0 : H₁)) := by
      simpa using ht_lim.smul (hu'_lim.comp hχ)
    have hw_F2 : wBar ∈ VariationalAnalysis.innerLimitingCoderivative F₂ zBar yBar 0 := by
      refine VariationalAnalysis.mem_innerLimitingCoderivative_of_tendsto (F := F₂)
        (fun l ↦ ?_) (hz_lim.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop))
        (hy'_lim.comp hχ) htv_lim hw_lim
      exact VariationalAnalysis.smul_mem_innerLimitingCoderivative
        (inv_nonneg.2 (norm_nonneg _)) (hwHat_F2 (χ l))
    have hw_F1 : wBar ∈ kerCoderivativeAtInf F₁ zBar := by
      rw [mem_kerCoderivativeAtInf_iff, mem_coderivativeAtInf_iff_exists_limiting]
      refine ⟨x' ∘ χ, fun l ↦ t (α l) • u' (χ l), zk ∘ χ, w' ∘ α, fun l ↦ ?_,
        hx'_inf.comp hχ, hz_lim.comp (hψ.tendsto_atTop.comp hα.tendsto_atTop),
        hw_lim, htu_lim⟩
      exact VariationalAnalysis.smul_mem_innerLimitingCoderivative
        (inv_nonneg.2 (norm_nonneg _)) (hu_F1 (χ l))
    have hw_inter : wBar ∈ VariationalAnalysis.innerLimitingCoderivative F₂ zBar yBar 0 ∩
        kerCoderivativeAtInf F₁ zBar := ⟨hw_F2, hw_F1⟩
    rw [hCQ zBar hz_mem, mem_singleton_iff] at hw_inter
    exact absurd hw_inter hw_ne

end ChainRuleCalc

end ChainRule

/-! ### 6. Example 3.6(iv) and Limiting Characterization of `normalConeSetAtInf` -/

section IndicatorAndSetNormal

/-- Unconditional inclusion `J(Δ_Ω) ⊆ {0}` for the indicator set-valued mapping. -/
theorem jelonekSet_indicatorMap_subset {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [TopologicalSpace H₂] [Zero H₂] [T2Space H₂]
    (Ω : Set H₁) :
    jelonekSet (indicatorMap Ω : H₁ → Set H₂) ⊆ {0} := by
  intro y hy
  rcases mem_jelonekSet_iff.1 hy with ⟨xk, yk, hyk, _, hy_lim⟩
  have hconst : yk = fun _ ↦ (0 : H₂) := funext fun k ↦ (mem_indicatorMap_iff.1 (hyk k)).2
  rw [hconst] at hy_lim
  exact mem_singleton_iff.2 (tendsto_nhds_unique hy_lim tendsto_const_nhds)

/-- **Example 3.6(iv) (Jelonek set, `main.tex:502`)**: If `Ω` is unbounded, then
`J(Δ_Ω) = {0}`. -/
theorem jelonekSet_indicatorMap {H₁ H₂ : Type*}
    [SeminormedAddCommGroup H₁] [TopologicalSpace H₂] [Zero H₂] [T2Space H₂]
    {Ω : Set H₁} (hΩ : ¬ Bornology.IsBounded Ω) :
    jelonekSet (indicatorMap Ω : H₁ → Set H₂) = {0} := by
  refine Subset.antisymm (jelonekSet_indicatorMap_subset Ω) ?_
  intro y hy
  rw [mem_singleton_iff] at hy
  subst hy
  have hstep : ∀ k : ℕ, ∃ x ∈ Ω, (k : ℝ) < ‖x‖ := fun k ↦ by
    by_contra hnot
    push Not at hnot
    refine hΩ ((Metric.isBounded_iff_subset_closedBall (0 : H₁)).2 ⟨(k : ℝ), fun x hx ↦ ?_⟩)
    simpa [Metric.mem_closedBall, dist_zero_right] using hnot x hx
  choose xk hxk hxk_norm using hstep
  refine mem_jelonekSet_iff.2 ⟨xk, fun _ ↦ (0 : H₂),
    fun k ↦ mem_indicatorMap_iff.2 ⟨hxk k, rfl⟩,
    tendsto_atTop_mono (fun k ↦ (hxk_norm k).le) tendsto_natCast_atTop_atTop,
    tendsto_const_nhds⟩

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Example 3.6(iv) (normal cone at infinity, `main.tex:503-506`)**:
`N_{gph Δ_Ω}(∞, 0) = N_Ω(∞) ×ˢ Set.univ`. -/
theorem normalConeAtInf_graph_indicatorMap (Ω : Set H₁) :
    normalConeAtInf (SetValuedMap.graph (indicatorMap Ω : H₁ → Set H₂)) 0 =
      normalConeSetAtInf Ω ×ˢ Set.univ := by
  have hgraph : SetValuedMap.graph (indicatorMap Ω : H₁ → Set H₂) = Ω ×ˢ ({0} : Set H₂) := by
    ext ⟨x, y⟩
    simp [SetValuedMap.mem_graph_iff, mem_indicatorMap_iff]
  ext ⟨u, v⟩
  rw [hgraph, mem_normalConeAtInf_iff, mem_prod, mem_normalConeSetAtInf_iff]
  constructor
  · rintro ⟨xk, yk, uk, vk, hmem, hx, _, hu, _⟩
    refine ⟨⟨xk, uk, fun k ↦ ?_, hx, hu⟩, trivial⟩
    have hprod := VariationalAnalysis.mem_innerFrechetNormalCone_prodLp_iff.1
      (mem_prodFrechetNormalCone_iff_withLp.1 (hmem k))
    exact hprod.1
  · rintro ⟨⟨xk, uk, hmem, hx, hu⟩, _⟩
    refine ⟨xk, fun _ ↦ 0, uk, fun _ ↦ v, fun k ↦ ?_, hx, tendsto_const_nhds,
      hu, tendsto_const_nhds⟩
    rw [mem_prodFrechetNormalCone_iff_withLp,
      VariationalAnalysis.mem_innerFrechetNormalCone_prodLp_iff]
    refine ⟨hmem k, ?_⟩
    change v ∈ VariationalAnalysis.innerFrechetNormalCone ({0} : Set H₂) 0
    rw [VariationalAnalysis.innerFrechetNormalCone_singleton_self]
    trivial

/-- **Example 3.6(iv) (coderivative at infinity, `main.tex:510`)**: For all `v : H₂`,
`D*Δ_Ω(∞, 0)(v) = N_Ω(∞)`. -/
theorem coderivativeAtInf_indicatorMap_eq_normalConeSetAtInf (Ω : Set H₁) (v : H₂) :
    coderivativeAtInf (indicatorMap Ω : H₁ → Set H₂) 0 v = normalConeSetAtInf Ω := by
  ext u
  rw [mem_coderivativeAtInf_iff, normalConeAtInf_graph_indicatorMap, mem_prod]
  simp

/-- Limiting normal characterization of `normalConeSetAtInf` (`main.tex:1185-1188`):
`N_Ω(∞) = Limsup_{x →_Ω ∞} N_Ω(x)`. -/
theorem mem_normalConeSetAtInf_iff_exists_limiting [CompleteSpace H₁]
    {Ω : Set H₁} {u : H₁} :
    u ∈ normalConeSetAtInf Ω ↔
      ∃ (xk uk : ℕ → H₁),
        (∀ k, uk k ∈ VariationalAnalysis.innerLimitingNormalCone Ω (xk k)) ∧
          Tendsto (fun k ↦ ‖xk k‖) atTop atTop ∧ Tendsto uk atTop (𝓝 u) := by
  rw [mem_normalConeSetAtInf_iff]
  constructor
  · rintro ⟨xk, uk, hmem, hx, hu⟩
    exact ⟨xk, uk, fun k ↦ VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      _ _ (hmem k), hx, hu⟩
  · rintro ⟨xk, uk, hmem, hx, hu⟩
    have hinv : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    choose x' u' hmem' hx' hu' using fun k : ℕ ↦
      show ∃ x' u', u' ∈ VariationalAnalysis.innerFrechetNormalCone Ω x' ∧
          dist x' (xk k) < 1 / ((k : ℝ) + 1) ∧ dist u' (uk k) < 1 / ((k : ℝ) + 1) by
        rcases VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.1 (hmem k) with
          ⟨xn, wn, _, hxn_lim, hwn_lim, hwn_mem⟩
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((hxn_lim.eventually (Metric.ball_mem_nhds (xk k) (hinv k))).and
            (hwn_lim.eventually (Metric.ball_mem_nhds (uk k) (hinv k))))
        have hNN := hN N le_rfl
        exact ⟨xn N, wn N, hwn_mem N, hNN.1, hNN.2⟩
    exact ⟨x', u', hmem', tendsto_norm_of_dist_lt_inv_nat hx' hx,
      tendsto_of_dist_lt_inv_nat hu' hu⟩

end IndicatorAndSetNormal

end Papers.arxiv_2311_18370
