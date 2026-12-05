module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Negative type and
   bi-lipschitz embeddings into Hilbert space", arXiv:2309.16070,
   https://arxiv.org/abs/2309.16070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16070.DistortedNegativeType

/-!
# Strict Distorted $p$-Negative Type and Polygonal Equalities

This module formalizes the core results of Section 3 (*Strictness and Polygonal Equalities*,
`main.tex:245-357`) of Gavin Robertson, *Negative type and bi-lipschitz embeddings into Hilbert
space* (`arXiv:2309.16070`), under standard Lean axioms.

## Main Definitions & Results

- `rank_le_one_centeredPosSemidef_iff`: Characterization of centered positive semidefinite
  matrices of rank at most $1$ as rank-one outer products $\xi \xi^T$ with $\sum_i \xi_i = 0$
  (`main.tex:262-268`).
- `distortedGap`, `exists_distortedGap_attained`: The distorted type gap function
  $\Delta_X(p, C)$ and attainment of its infimum on the compact unit slice of
  $\mathcal{O}_X(\mathbb{R})$ (`Definition 3.2`, `main.tex:275-289`).
- `continuous_iInf_of_isCompact`, `continuous_distortedGap`: Joint continuity of the infimum
  over a compact parameter space and continuity of $(p, C) \mapsto \Delta_X(p, C)$
  (`Proposition 3.3` and `Corollary 3.4`, `main.tex:292-301`).
- `hasDistortedPNegativeType_iff_distortedGap_nonneg`,
  `hasStrictDistortedPNegativeType_iff_distortedGap_pos`: Characterization of distorted and
  strict distorted $p$-negative type via $\Delta_X(p, C) \ge 0$ and $\Delta_X(p, C) > 0$
  (`main.tex:303` and `Theorem 3.5`, `main.tex:305-326`).
- `exists_pos_strict_extension`: Local openness of strict distorted $p$-negative type in
  $(p, C)$ (`Corollary 3.6`, `main.tex:330-332`).
-/

public section

universe u

namespace Papers.arxiv_2309_16070

open scoped ENNReal Matrix Topology

section PolygonalEqualities

/-- **Rank-one characterization (`main.tex:262-268`).** A centered positive semidefinite
matrix $Q \in \mathcal{O}_n(\mathbb{R})$ has $\mathrm{rank}(Q) \le 1$ if and only if there
exist $\xi_1, \dots, \xi_n \in \mathbb{R}$ with $\sum_{i = 1}^n \xi_i = 0$ such that
$q_{ij} = \xi_i \xi_j$ for all $1 \le i, j \le n$. -/
theorem rank_le_one_centeredPosSemidef_iff {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsCenteredPosSemidef) :
    Q.rank ≤ 1 ↔
      ∃ ξ : Fin n → ℝ, (∑ i : Fin n, ξ i = 0) ∧ Q = Matrix.of fun i j ↦ ξ i * ξ j := by
  refine ⟨fun hrank ↦ ?_, fun ⟨ξ, _, hQ_eq⟩ ↦ ?_⟩
  · by_cases hQ0 : Q = 0
    · refine ⟨0, Finset.sum_const_zero, ?_⟩
      ext i j
      simp [hQ0]
    · obtain ⟨j₀, hj₀⟩ := hQ.exists_diag_pos_of_ne_zero hQ0
      let v : Fin n → ℝ := Q.col j₀
      have hv_ne : v ≠ 0 := by
        intro hv0
        have := congr_fun hv0 j₀
        simp only [v, Matrix.col_apply, Pi.zero_apply] at this
        linarith
      have hv_sum : ∑ i : Fin n, v i = 0 := hQ.col_sum j₀
      have hv_mem : v ∈ Submodule.span ℝ (Set.range Q.col) :=
        Submodule.subset_span ⟨j₀, rfl⟩
      have hspan_le : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) ≤
          Submodule.span ℝ (Set.range Q.col) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
      have hfinrank_v : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) = 1 :=
        finrank_span_singleton hv_ne
      have hfinrank_cols : Module.finrank ℝ (Submodule.span ℝ (Set.range Q.col)) ≤ 1 := by
        rwa [← Matrix.rank_eq_finrank_span_cols]
      have hspan_eq : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) =
          Submodule.span ℝ (Set.range Q.col) :=
        Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
      let c : ℝ := (Real.sqrt (Q j₀ j₀))⁻¹
      refine ⟨fun i ↦ c * v i, ?_, ?_⟩
      · rw [← Finset.mul_sum, hv_sum, mul_zero]
      · ext i j
        have hcol_mem : Q.col j ∈ Submodule.span ℝ ({v} : Set (Fin n → ℝ)) := by
          rw [hspan_eq]
          exact Submodule.subset_span ⟨j, rfl⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hcol_mem
        have ha_entry (k : Fin n) : Q k j = a * v k := by
          have := congr_fun ha.symm k
          simpa only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] using this
        have hsymm : Q j₀ j = v j := by
          simpa [v, Matrix.col_apply] using (Matrix.IsSymm.apply hQ.isSymm j₀ j).symm
        have ha_eq : a = (Q j₀ j₀)⁻¹ * v j := by
          have h1 : v j = a * Q j₀ j₀ := by
            rw [← hsymm, ha_entry j₀]
            rfl
          calc a = a * Q j₀ j₀ * (Q j₀ j₀)⁻¹ := by field_simp [hj₀.ne']
            _ = (Q j₀ j₀)⁻¹ * v j := by rw [← h1]; ring
        have hc_sq : c * c = (Q j₀ j₀)⁻¹ := by
          simp only [c, ← mul_inv, Real.mul_self_sqrt hj₀.le]
        rw [ha_entry i, ha_eq]
        calc (Q j₀ j₀)⁻¹ * v j * v i = c * c * v j * v i := by rw [hc_sq]
          _ = c * v i * (c * v j) := by ring
  · rw [Matrix.rank_eq_finrank_span_cols]
    have hspan_le : Submodule.span ℝ (Set.range Q.col) ≤
        Submodule.span ℝ ({ξ} : Set (Fin n → ℝ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨ξ j, ?_⟩
      ext i
      simp [hQ_eq, Matrix.col_apply, mul_comm]
    by_cases hξ0 : ξ = 0
    · have hbot : Submodule.span ℝ ({ξ} : Set (Fin n → ℝ)) = ⊥ := by
        simp [hξ0]
      have hzero : Module.finrank ℝ (Submodule.span ℝ (Set.range Q.col)) = 0 :=
        Nat.eq_zero_of_le_zero ((Submodule.finrank_mono hspan_le).trans (by simp [hbot]))
      omega
    · exact (Submodule.finrank_mono hspan_le).trans (finrank_span_singleton hξ0).le

/-- **Definition 3.2 (`Delta Definition`, `main.tex:275-280`).** For a finite semimetric space
$(X, d)$, the *distorted type gap function* $\Delta_X(p, C)$ is defined by
$\Delta_X(p, C) = \inf_{Q \in \mathcal{O}_X(\mathbb{R}),\, \mathrm{pos}(Q) = 1}
(-C^2 \sum_{q_{ij} < 0} d(x_i, x_j)^p q_{ij} - \sum_{q_{ij} > 0} d(x_i, x_j)^p q_{ij})$. -/
noncomputable def distortedGap {X : Type*} [Fintype X] (d : X → X → ℝ) (p C : ℝ) : ℝ :=
  sInf ((fun Q : Matrix X X ℝ ↦
    -Metric.distortedQuad (Metric.semimetricDistPow d p) C Q) ''
      Matrix.centeredPosSemidefUnit X)

private lemma continuous_neg_distortedQuad {X : Type*} [Fintype X]
    (d : X → X → ℝ) (p C : ℝ) :
    Continuous fun Q : Matrix X X ℝ ↦
      -Metric.distortedQuad (Metric.semimetricDistPow d p) C Q :=
  (Metric.continuous_distortedQuad (d := fun _ ↦ Metric.semimetricDistPow d p)
    (C := fun _ ↦ C) (Q := id) (fun _ _ ↦ continuous_const) continuous_const continuous_id).neg

private lemma distortedGap_le_of_mem_unit {X : Type*} [Fintype X]
    (d : X → X → ℝ) (p C : ℝ) {Q : Matrix X X ℝ} (hQ : Q ∈ Matrix.centeredPosSemidefUnit X) :
    distortedGap d p C ≤ -Metric.distortedQuad (Metric.semimetricDistPow d p) C Q := by
  have hbdd : BddBelow ((fun R : Matrix X X ℝ ↦
      -Metric.distortedQuad (Metric.semimetricDistPow d p) C R) ''
        Matrix.centeredPosSemidefUnit X) :=
    ((Matrix.isCompact_centeredPosSemidefUnit X).image
      (continuous_neg_distortedQuad d p C)).bddBelow
  exact csInf_le hbdd ⟨Q, hQ, rfl⟩

/-- **Gap attainment (`main.tex:282-289`).** When $|X| \ge 2$, the infimum defining
$\Delta_X(p, C)$ is attained at some $Q_0 \in \mathcal{O}_X(\mathbb{R})$ with
$\mathrm{pos}(Q_0) = 1$. -/
theorem exists_distortedGap_attained {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) (p C : ℝ) :
    ∃ Q₀ ∈ Matrix.centeredPosSemidefUnit X,
      distortedGap d p C = -Metric.distortedQuad (Metric.semimetricDistPow d p) C Q₀ := by
  have hcomp : IsCompact (Matrix.centeredPosSemidefUnit X) :=
    Matrix.isCompact_centeredPosSemidefUnit X
  have hne : (Matrix.centeredPosSemidefUnit X).Nonempty :=
    Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard
  have hcont := continuous_neg_distortedQuad d p C
  obtain ⟨Q₀, hQ₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨Q₀, hQ₀, le_antisymm (distortedGap_le_of_mem_unit d p C hQ₀) ?_⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact hmin hQ

/-- **Non-strict gap characterization (`main.tex:303`).** For a finite space $X$ with
$|X| \ge 2$, $(X, d)$ has $p$-negative type with distortion $C$ if and only if
$\Delta_X(p, C) \ge 0$. -/
theorem hasDistortedPNegativeType_iff_distortedGap_nonneg {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) (p C : ℝ) :
    HasDistortedPNegativeType d p C ↔ 0 ≤ distortedGap d p C := by
  rw [hasDistortedPNegativeType_fintype_iff]
  refine ⟨fun h ↦ ?_, fun hgap Q hQ ↦ ?_⟩
  · obtain ⟨Q₀, hQ₀, heq⟩ := exists_distortedGap_attained hcard d p C
    have hQ₀_cpsd : Q₀.IsCenteredPosSemidef :=
      (Matrix.mem_centeredPosSemidefUnit_iff.mp hQ₀).1
    have hle := h Q₀ hQ₀_cpsd
    linarith
  · by_cases hQ0 : Q = 0
    · rw [hQ0, Metric.distortedQuad_zero]
    · have hpos : 0 < Matrix.posEntrySum Q := hQ.posEntrySum_pos_of_ne_zero hQ0
      let R : Matrix X X ℝ := (Matrix.posEntrySum Q)⁻¹ • Q
      have hR : R ∈ Matrix.centeredPosSemidefUnit X := by
        rw [Matrix.mem_centeredPosSemidefUnit_iff]
        refine ⟨hQ.smul (inv_nonneg.mpr hpos.le), ?_⟩
        rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le) Q, inv_mul_cancel₀ hpos.ne']
      have hle := hgap.trans (distortedGap_le_of_mem_unit d p C hR)
      rw [Metric.distortedQuad_smul (Metric.semimetricDistPow d p) C
        (inv_nonneg.mpr hpos.le) Q] at hle
      have hneg : (Matrix.posEntrySum Q)⁻¹ *
          Metric.distortedQuad (Metric.semimetricDistPow d p) C Q ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hneg (inv_pos.mpr hpos)

/-- **Proposition 3.3 (`Inf Continuity`, `main.tex:292-297`).** If $Y$ is a topological space,
$Z$ is a nonempty compact topological space, and $f : Y \times Z \to \mathbb{R}$ is continuous,
then $y \mapsto \inf_{z \in Z} f(y, z)$ is continuous. -/
theorem continuous_iInf_of_isCompact {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] {f : Y × Z → ℝ} (hf : Continuous f) :
    Continuous fun y : Y ↦ ⨅ z : Z, f (y, z) := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hbdd (y : Y) : BddBelow (Set.range fun z : Z ↦ f (y, z)) :=
    (isCompact_range (hf.comp (continuous_const.prodMk continuous_id))).bddBelow
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hsub : ({y₀} : Set Y) ×ˢ (Set.univ : Set Z) ⊆ f ⁻¹' Set.Ioi a := by
      rintro ⟨y, z⟩ ⟨hy, _⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ha.trans_le (ciInf_le (hbdd y) z)
    obtain ⟨u, v, hu_open, _, hy₀u, huniv_v, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ
        (hf.isOpen_preimage (Set.Ioi a) isOpen_Ioi) hsub
    filter_upwards [hu_open.mem_nhds (hy₀u (Set.mem_singleton y₀))] with y hy
    obtain ⟨z₁, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hinf_eq : (⨅ z : Z, f (y, z)) = f (y, z₁) :=
      le_antisymm (ciInf_le (hbdd y) z₁) (le_ciInf fun z ↦ hmin (Set.mem_univ z))
    rw [hinf_eq]
    exact huv (Set.mk_mem_prod hy (huniv_v (Set.mem_univ z₁)))
  · obtain ⟨z₀, hz₀⟩ := (ciInf_lt_iff (hbdd y₀)).mp hb
    have hcont_left : Continuous fun y : Y ↦ f (y, z₀) :=
      hf.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hcont_left.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz₀)] with y hy
    exact (ciInf_le (hbdd y) z₀).trans_lt hy

/-- **Corollary 3.4 (`Continuity Results`, `main.tex:299-301`).** For a finite space $X$ with
$|X| \ge 2$, the distorted type gap function $(p, C) \mapsto \Delta_X(p, C)$ is continuous. -/
theorem continuous_distortedGap {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) :
    Continuous fun pc : ℝ × ℝ ↦ distortedGap d pc.1 pc.2 := by
  let Z := Matrix.centeredPosSemidefUnit X
  have hcomp : CompactSpace Z :=
    isCompact_iff_compactSpace.mp (Matrix.isCompact_centeredPosSemidefUnit X)
  have hne : Nonempty Z :=
    (Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard).to_subtype
  let f : (ℝ × ℝ) × Z → ℝ := fun x ↦
    -Metric.distortedQuad (Metric.semimetricDistPow d x.1.1) x.1.2 x.2.1
  have hf : Continuous f := by
    have hpow : (fun x : (ℝ × ℝ) × Z ↦
        Metric.distortedQuad (Metric.semimetricDistPow d x.1.1) x.1.2 x.2.1) =
        (fun y : ℝ × ℝ × Matrix X X ℝ ↦
          Metric.distortedQuad (fun i j ↦ if d i j = 0 then 0 else d i j ^ y.1) y.2.1 y.2.2) ∘
        (fun x : (ℝ × ℝ) × Z ↦ (x.1.1, x.1.2, x.2.1)) := by
      ext x
      simp only [Function.comp_apply]
      congr 1
      ext i j
      exact Metric.semimetricDistPow_def d x.1.1 i j
    refine Continuous.neg ?_
    rw [hpow]
    exact (Metric.continuous_distortedQuad_uncurry d).comp
      (continuous_fst.fst.prodMk
        (continuous_fst.snd.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hcont := continuous_iInf_of_isCompact hf
  have heq : (fun pc : ℝ × ℝ ↦ distortedGap d pc.1 pc.2) = fun pc : ℝ × ℝ ↦ ⨅ Q : Z, f (pc, Q) := by
    ext pc
    simp only [distortedGap, f, sInf_image', Z]
  rwa [heq]

/-- **Theorem 3.5 (`Correct Delta`, `main.tex:305-326`).** For a finite space $X$ with
$|X| \ge 2$, $(X, d)$ has strict $p$-negative type with distortion $C$ if and only if
$\Delta_X(p, C) > 0$. -/
theorem hasStrictDistortedPNegativeType_iff_distortedGap_pos {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) (p C : ℝ) :
    HasStrictDistortedPNegativeType d p C ↔ 0 < distortedGap d p C := by
  rw [hasStrictDistortedPNegativeType_fintype_iff]
  refine ⟨fun h ↦ ?_, fun hgap Q hQ hQ0 ↦ ?_⟩
  · obtain ⟨Q₀, hQ₀, heq⟩ := exists_distortedGap_attained hcard d p C
    obtain ⟨hQ₀_cpsd, hQ₀_sum⟩ := Matrix.mem_centeredPosSemidefUnit_iff.mp hQ₀
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0
      rw [h0, Matrix.posEntrySum_zero] at hQ₀_sum
      norm_num at hQ₀_sum
    have hlt := h Q₀ hQ₀_cpsd hQ₀_ne
    linarith
  · have hpos : 0 < Matrix.posEntrySum Q := hQ.posEntrySum_pos_of_ne_zero hQ0
    let R : Matrix X X ℝ := (Matrix.posEntrySum Q)⁻¹ • Q
    have hR : R ∈ Matrix.centeredPosSemidefUnit X := by
      rw [Matrix.mem_centeredPosSemidefUnit_iff]
      refine ⟨hQ.smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le) Q, inv_mul_cancel₀ hpos.ne']
    have hlt := hgap.trans_le (distortedGap_le_of_mem_unit d p C hR)
    rw [Metric.distortedQuad_smul (Metric.semimetricDistPow d p) C
      (inv_nonneg.mpr hpos.le) Q] at hlt
    have hneg : (Matrix.posEntrySum Q)⁻¹ *
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q < 0 := by linarith
    exact neg_of_mul_neg_right hneg (inv_nonneg.mpr hpos.le)

/-- **Corollary 3.6 (`Small Extension`, `main.tex:330-332`).** If $(X, d)$ is a finite space
with $|X| \ge 2$, $0 \le p$, $1 \le C$, and $(X, d)$ has strict $p$-negative type with
distortion $C$, then there exists $\zeta > 0$ such that $(X, d)$ has strict $q$-negative type
with distortion $K$ for all $q \in [p, p + \zeta]$ and $K \in [\max(C - \zeta, 1), C]$. -/
theorem exists_pos_strict_extension {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) (d : X → X → ℝ) {p C : ℝ}
    (_ : 0 ≤ p) (_ : 1 ≤ C) (hstrict : HasStrictDistortedPNegativeType d p C) :
    ∃ ζ > 0, ∀ q ∈ Set.Icc p (p + ζ), ∀ K ∈ Set.Icc (max (C - ζ) 1) C,
      HasStrictDistortedPNegativeType d q K := by
  have hpos : 0 < distortedGap d p C :=
    (hasStrictDistortedPNegativeType_iff_distortedGap_pos hcard d p C).mp hstrict
  have hnhds : (fun pc : ℝ × ℝ ↦ distortedGap d pc.1 pc.2) ⁻¹' Set.Ioi 0 ∈ 𝓝 (p, C) :=
    (continuous_distortedGap hcard d).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U, hU, V, hV, hsub⟩ := hnhds
  obtain ⟨δ₁, hδ₁, hU_ball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₂, hδ₂, hV_ball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁) (half_pos hδ₂), fun q hq K hK ↦ ?_⟩
  have hq_ball : q ∈ Metric.ball p δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
    linarith [hq.2, min_le_left (δ₁ / 2) (δ₂ / 2)]
  have hK_ball : K ∈ Metric.ball C δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hK.2)]
    have hK_ge : C - min (δ₁ / 2) (δ₂ / 2) ≤ K := (le_max_left _ _).trans hK.1
    linarith [min_le_right (δ₁ / 2) (δ₂ / 2)]
  exact (hasStrictDistortedPNegativeType_iff_distortedGap_pos hcard d q K).mpr
    (hsub (Set.mk_mem_prod (hU_ball hq_ball) (hV_ball hK_ball)))

/-- **Strictness via absence of non-trivial polygonal equalities (`main.tex:258`).** A semimetric
space $(X, d)$ has strict $p$-negative type with distortion $C$ if and only if it has $p$-negative
type with distortion $C$ and admits no non-trivial $p$-polygonal equality with distortion $C$. -/
theorem hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality
    {X : Type*} (d : X → X → ℝ) (p C : ℝ) :
    HasStrictDistortedPNegativeType d p C ↔
      HasDistortedPNegativeType d p C ∧
        ¬ ∃ (n : ℕ) (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ),
          IsNonTrivialDistortedPolygonalEquality d p C x Q := by
  rw [hasStrictDistortedPNegativeType_iff, hasDistortedPNegativeType_iff]
  simp_rw [isNonTrivialDistortedPolygonalEquality_iff, isDistortedPolygonalEquality_iff]
  refine ⟨fun h ↦ ⟨fun n hn x hinj Q hQ ↦ ?_, ?_⟩, fun ⟨hle, hno⟩ n hn x hinj Q hQ hQ0 ↦ ?_⟩
  · by_cases hQ0 : Q = 0
    · rw [hQ0, Metric.distortedQuad_zero]
    · exact (h n hn x hinj Q hQ hQ0).le
  · rintro ⟨n, x, Q, ⟨hn, hinj, hQ, hquad⟩, hQ0⟩
    exact (h n hn x hinj Q hQ hQ0).ne hquad
  · exact lt_of_le_of_ne (hle n hn x hinj Q hQ) fun hquad ↦
      hno ⟨n, x, Q, ⟨hn, hinj, hQ, hquad⟩, hQ0⟩

private lemma one_le_toReal_euclideanDistortion {X : Type*} [Finite X]
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) :
    1 ≤ (euclideanDistortion d).toReal := by
  rw [euclideanDistortion_def]
  have hne : Metric.infEuclideanDistortion d ≠ ⊤ := hd.infEuclideanDistortion_ne_top_of_finite
  have h1 : (1 : ℝ≥0∞) ≤ Metric.infEuclideanDistortion d := by
    rw [Metric.infEuclideanDistortion_def, Metric.infSemimetricDistortion_def]
    exact le_iInf (α := ℝ≥0∞) fun f ↦ Metric.one_le_semimetricDistortion d dist f
  simpa using ENNReal.toReal_mono hne h1

private lemma hasDistortedPNegativeType_euclideanDistortion {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {d : X → X → ℝ} (hd : Metric.IsSemimetric d) (p : ℝ) :
    HasDistortedPNegativeType d p
      (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal := by
  set dp := Metric.semimetricDistPow d (p / 2)
  have hdp : Metric.IsSemimetric dp := hd.semimetricDistPow (p / 2)
  set C : ℝ := (euclideanDistortion dp).toReal
  have hC_one : 1 ≤ C := one_le_toReal_euclideanDistortion hdp
  have hsq := euclideanDistortion_distPow_sq_eq_max_one_sSup hcard hd p
  have hsSup_le : sSup (Matrix.llrRatio dp '' Matrix.centeredPosSemidefUnit X) ≤ C ^ 2 := by
    have hmax : max 1 (sSup (Matrix.llrRatio dp '' Matrix.centeredPosSemidefUnit X)) ≤ C ^ 2 := by
      rw [← hsq]
    exact (le_max_right _ _).trans hmax
  have hbdd : BddAbove (Matrix.llrRatio dp '' Matrix.centeredPosSemidefUnit X) :=
    ((Matrix.isCompact_centeredPosSemidefUnit X).image_of_continuousOn
      (Matrix.continuousOn_llrRatio hdp)).bddAbove
  refine (hasDistortedPNegativeType_fintype_iff d p C).mpr fun Q hQ ↦ ?_
  by_cases hQ0 : Q = 0
  · simp [hQ0, Metric.distortedQuad_zero]
  · have hpos := hQ.posEntrySum_pos_of_ne_zero hQ0
    let Q₁ : Matrix X X ℝ := (Matrix.posEntrySum Q)⁻¹ • Q
    have hQ₁_mem : Q₁ ∈ Matrix.centeredPosSemidefUnit X := by
      rw [Matrix.mem_centeredPosSemidefUnit_iff]
      refine ⟨hQ.smul (inv_nonneg.mpr hpos.le), ?_⟩
      rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hratio_le : Matrix.llrRatio dp Q ≤ C ^ 2 := by
      rw [← Matrix.llrRatio_smul dp (inv_pos.mpr hpos)]
      exact (le_csSup hbdd ⟨Q₁, hQ₁_mem, rfl⟩).trans hsSup_le
    have hquad' := (Matrix.llrRatio_le_sq_iff hdp hQ hQ0 C).mp hratio_le
    convert hquad' using 2
    ext u v
    exact (Metric.semimetricDistPow_div_two_sq p (hd.nonneg u v)).symm

/-- **Corollary 3.7 (`Existence Of Poly Eq`, `main.tex:336-338`).** If $(X, d)$ is a finite
semimetric space with $|X| \ge 2$ and $p \ge \wp_X$, then $(X, d)$ admits a non-trivial
$p$-polygonal equality with distortion $c_2(X, d^{p/2})$. -/
theorem exists_nonTrivial_distortedPolygonalEquality_of_supremalPNegativeType_le
    {X : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d)
    {p : ℝ} (hp : supremalPNegativeType d ≤ ENNReal.ofReal p) :
    ∃ (n : ℕ) (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ),
      IsNonTrivialDistortedPolygonalEquality d p
        (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal x Q := by
  rw [supremalPNegativeType_def] at hp
  have hfin : Metric.supremalSemimetricPNegativeType d ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
  have hsup_pos : 0 < Metric.supremalSemimetricPNegativeType d :=
    hd.supremalSemimetricPNegativeType_pos
  have hp_pos : 0 < p := ENNReal.ofReal_pos.mp (hsup_pos.trans_le hp)
  set dp := Metric.semimetricDistPow d (p / 2)
  have hdp : Metric.IsSemimetric dp := hd.semimetricDistPow (p / 2)
  set C : ℝ := (euclideanDistortion dp).toReal
  have hC_one : 1 ≤ C := one_le_toReal_euclideanDistortion hdp
  have hdist_C : HasDistortedPNegativeType d p C :=
    hasDistortedPNegativeType_euclideanDistortion hcard hd p
  have hgap_nonneg : 0 ≤ distortedGap d p C :=
    (hasDistortedPNegativeType_iff_distortedGap_nonneg hcard d p C).mp hdist_C
  have hgap_zero : distortedGap d p C = 0 := by
    by_contra hne
    have hgap_pos : 0 < distortedGap d p C := lt_of_le_of_ne hgap_nonneg (Ne.symm hne)
    have hstrict_pC : HasStrictDistortedPNegativeType d p C :=
      (hasStrictDistortedPNegativeType_iff_distortedGap_pos hcard d p C).mpr hgap_pos
    obtain ⟨ζ, hζ, hext⟩ := exists_pos_strict_extension hcard d hp_pos.le hC_one hstrict_pC
    have hstrict_zeta : HasStrictDistortedPNegativeType d (p + ζ) C :=
      hext (p + ζ) ⟨by linarith, le_rfl⟩ C ⟨(max_le_iff.mpr ⟨by linarith, hC_one⟩), le_rfl⟩
    have hdist_zeta : HasDistortedPNegativeType d (p + ζ) C :=
      ((hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality d (p + ζ) C).mp
        hstrict_zeta).1
    have hstrict_pow : HasStrictDistortedPNegativeType d p (C ^ (p / (p + ζ))) :=
      hdist_zeta.strict_of_lt_exponent hd hp_pos (by linarith) hC_one
    rcases eq_or_lt_of_le hC_one with hC_eq | hC_gt
    · have hstrict_one : HasStrictDistortedPNegativeType d p 1 := by
        have hpow_one : C ^ (p / (p + ζ)) = 1 := by rw [← hC_eq, Real.one_rpow]
        rwa [← hpow_one]
      have hstrict_p : HasStrictPNegativeType d p :=
        (hasStrictDistortedPNegativeType_one_iff d p).mpr hstrict_one
      have hstrict_semi : Metric.IsSemimetricStrictPNegativeType d p :=
        (hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType d p).mp hstrict_p
      set wp : ℝ := (Metric.supremalSemimetricPNegativeType d).toReal
      have hwp_ofReal : ENNReal.ofReal wp = Metric.supremalSemimetricPNegativeType d :=
        Metric.ofReal_toReal_supremalSemimetricPNegativeType hfin
      have hwp_le_p : wp ≤ p := by
        rw [← hwp_ofReal] at hp
        exact (ENNReal.ofReal_le_ofReal_iff hp_pos.le).mp hp
      rcases eq_or_lt_of_le hwp_le_p with rfl | hwp_lt
      · exact Metric.not_isSemimetricStrictPNegativeType_supremal hfin hstrict_semi
      · have hneg_p : Metric.IsSemimetricPNegativeType d p :=
          hstrict_semi.isSemimetricPNegativeType
        have hle_sup : ENNReal.ofReal p ≤ Metric.supremalSemimetricPNegativeType d :=
          Metric.le_supremalSemimetricPNegativeType_of hneg_p
        rw [← hwp_ofReal] at hle_sup
        have hwp_nn : 0 ≤ wp := ENNReal.toReal_nonneg
        have hp_le_wp : p ≤ wp := (ENNReal.ofReal_le_ofReal_iff hwp_nn).mp hle_sup
        linarith
    · set C' : ℝ := C ^ (p / (p + ζ))
      have hratio_pos : 0 < p / (p + ζ) := div_pos hp_pos (by linarith)
      have hratio_lt : p / (p + ζ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hC'_one : 1 ≤ C' := Real.one_le_rpow hC_one hratio_pos.le
      have hC'_lt : C' < C := by
        have h := Real.rpow_lt_rpow_of_exponent_lt hC_gt hratio_lt
        rwa [Real.rpow_one] at h
      have hdist_C' : HasDistortedPNegativeType d p C' :=
        ((hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality d p C').mp
          hstrict_pow).1
      obtain ⟨Φ, hΦ⟩ := ((finite_distorted_embedding_tfae hd hp_pos.le hC'_one).out 1 2).mp hdist_C'
      rw [hasDistortionAtMost_iff] at hΦ
      have heuc_le_map :
          Metric.infEuclideanDistortion dp ≤ Metric.semimetricDistortion dp dist Φ := by
        refine (Metric.infEuclideanDistortion_le_infFiniteEuclideanDistortion dp
          (Fintype.card X)).trans ?_
        rw [Metric.infFiniteEuclideanDistortion_def, Metric.infSemimetricDistortion_def]
        exact iInf_le _ Φ
      have hmap_le : Metric.semimetricDistortion dp dist Φ ≤ ENNReal.ofReal C' :=
        Metric.semimetricDistortion_le_ofReal hC'_one hΦ
      have hC_le_C' : C ≤ C' := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (heuc_le_map.trans hmap_le)
        rw [ENNReal.toReal_ofReal (zero_le_one.trans hC'_one)] at h
        simpa [C, euclideanDistortion_def] using h
      linarith
  obtain ⟨Q₀, hQ₀, heq⟩ := exists_distortedGap_attained hcard d p C
  rw [hgap_zero] at heq
  have hquad0 : Metric.distortedQuad (Metric.semimetricDistPow d p) C Q₀ = 0 := by linarith
  obtain ⟨hQ₀_cpsd, hQ₀_pos⟩ := Matrix.mem_centeredPosSemidefUnit_iff.mp hQ₀
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let Q₀' : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X)) ℝ :=
    Matrix.reindex e.symm e.symm Q₀
  have hQ₀'_cpsd : Q₀'.IsCenteredPosSemidef := hQ₀_cpsd.equiv_reindex e.symm
  have hQ₀'_ne : Q₀' ≠ 0 := by
    intro h0
    have hQ₀0 : Q₀ = 0 := by
      ext u v
      have := congr_fun (congr_fun h0 (e.symm u)) (e.symm v)
      simpa [Q₀'] using this
    rw [hQ₀0, Matrix.posEntrySum_zero] at hQ₀_pos
    exact zero_ne_one hQ₀_pos
  have hquad0' :
      Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (e i) (e j)) C Q₀' = 0 := by
    have hre : Metric.distortedQuad (Metric.semimetricDistPow d p) C Q₀ =
        Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (e i) (e j)) C Q₀' := by
      rw [Metric.distortedQuad_reindex]
      simp only [Metric.distortedQuad_def, Equiv.apply_symm_apply]
    linarith
  refine ⟨Fintype.card X, e, Q₀', ?_⟩
  rw [isNonTrivialDistortedPolygonalEquality_iff, isDistortedPolygonalEquality_iff]
  exact ⟨⟨hcard, e.injective, hQ₀'_cpsd, hquad0'⟩, hQ₀'_ne⟩

/-- **Corollary 3.8 (`Distorted Strict Characterisation`, `main.tex:350-352`).** For a finite
semimetric space $(X, d)$ with $|X| \ge 2$, $0 \le p < \infty$, and $C \ge 1$, $(X, d)$ has strict
$p$-negative type with distortion $C$ if and only if $p < \wp_X$ or $C > c_2(X, d^{p/2})$. -/
theorem hasStrictDistortedPNegativeType_iff_lt_supremal_or_gt_euclideanDistortion
    {X : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) :
    HasStrictDistortedPNegativeType d p C ↔
      ENNReal.ofReal p < supremalPNegativeType d ∨
        (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal < C := by
  rw [supremalPNegativeType_def]
  refine ⟨fun hstrict ↦ ?_, fun h ↦ ?_⟩
  · by_cases hlt_sup : ENNReal.ofReal p < Metric.supremalSemimetricPNegativeType d
    · exact Or.inl hlt_sup
    · right
      have hsup_le : Metric.supremalSemimetricPNegativeType d ≤ ENNReal.ofReal p :=
        not_lt.mp hlt_sup
      have hp_pos : 0 < p :=
        ENNReal.ofReal_pos.mp (hd.supremalSemimetricPNegativeType_pos.trans_le hsup_le)
      set C₁ : ℝ := (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal
      have hdist_C : HasDistortedPNegativeType d p C :=
        ((hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality d p C).mp
          hstrict).1
      obtain ⟨Φ, hΦ⟩ := ((finite_distorted_embedding_tfae hd hp hC).out 1 2).mp hdist_C
      rw [hasDistortionAtMost_iff] at hΦ
      have heuc_le : Metric.infEuclideanDistortion (Metric.semimetricDistPow d (p / 2)) ≤
          ENNReal.ofReal C := by
        have h1 : Metric.infEuclideanDistortion (Metric.semimetricDistPow d (p / 2)) ≤
            Metric.semimetricDistortion (Metric.semimetricDistPow d (p / 2)) dist Φ := by
          refine (Metric.infEuclideanDistortion_le_infFiniteEuclideanDistortion
            (Metric.semimetricDistPow d (p / 2)) (Fintype.card X)).trans ?_
          rw [Metric.infFiniteEuclideanDistortion_def, Metric.infSemimetricDistortion_def]
          exact iInf_le _ Φ
        exact h1.trans (Metric.semimetricDistortion_le_ofReal hC hΦ)
      have hC₁_le_C : C₁ ≤ C := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top heuc_le
        rw [ENNReal.toReal_ofReal (zero_le_one.trans hC)] at h
        simpa [C₁, euclideanDistortion_def] using h
      refine lt_of_le_of_ne hC₁_le_C fun hC₁_eq ↦ ?_
      have hsup_le' : supremalPNegativeType d ≤ ENNReal.ofReal p := by
        rwa [supremalPNegativeType_def]
      obtain ⟨n, x, Q, hpoly⟩ :=
        exists_nonTrivial_distortedPolygonalEquality_of_supremalPNegativeType_le hcard hd hsup_le'
      change IsNonTrivialDistortedPolygonalEquality d p C₁ x Q at hpoly
      rw [hC₁_eq] at hpoly
      exact ((hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality d p C).mp
        hstrict).2 ⟨n, x, Q, hpoly⟩
  · have hstrict_of_one : HasStrictDistortedPNegativeType d p 1 →
        HasStrictDistortedPNegativeType d p C := by
      intro h1
      rcases eq_or_lt_of_le hC with rfl | hC_gt
      · exact h1
      · rcases eq_or_lt_of_le hp with rfl | hp_pos
        · refine (hasStrictDistortedPNegativeType_fintype_iff d 0 C).mpr fun Q hQ hQ0 ↦ ?_
          have hlt1 := (hasStrictDistortedPNegativeType_fintype_iff d 0 1).mp h1 Q hQ hQ0
          exact (Metric.distortedQuad_mono
            (fun u v ↦ (hd.semimetricDistPow 0).nonneg u v) zero_le_one hC Q).trans_lt hlt1
        · have hdist1 : HasDistortedPNegativeType d p 1 :=
            ((hasStrictDistortedPNegativeType_iff_and_not_exists_polygonalEquality d p 1).mp
              h1).1
          exact hdist1.strict_of_lt_distortion hd hp_pos le_rfl hC_gt
    rcases h with hlt_sup | hgt_C₁
    · have hstrict_semi : Metric.IsSemimetricStrictPNegativeType d p :=
        hd.isSemimetricStrictPNegativeType_of_lt_supremal hp hlt_sup
      have hstrict_p : HasStrictPNegativeType d p :=
        (hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType d p).mpr hstrict_semi
      exact hstrict_of_one ((hasStrictDistortedPNegativeType_one_iff d p).mp hstrict_p)
    · rcases eq_or_lt_of_le hp with rfl | hp_pos
      · have hstrict_zero : HasStrictPNegativeType d 0 :=
          (hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType d 0).mpr
            hd.isSemimetricStrictPNegativeType_zero
        exact hstrict_of_one ((hasStrictDistortedPNegativeType_one_iff d 0).mp hstrict_zero)
      · set C₁ : ℝ := (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal
        have hC₁_one : 1 ≤ C₁ := one_le_toReal_euclideanDistortion (hd.semimetricDistPow (p / 2))
        have hdist_C₁ : HasDistortedPNegativeType d p C₁ :=
          hasDistortedPNegativeType_euclideanDistortion hcard hd p
        exact hdist_C₁.strict_of_lt_distortion hd hp_pos hC₁_one hgt_C₁

end PolygonalEqualities

end Papers.arxiv_2309_16070

end
