module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11657.DownCoupling

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Broadcasting with Random Matrices: Non-Reconstruction on Trees

Formalization of Section 5 (Theorem `thrm:ReconBoundNonUniform`, Markov $L^2$-to-$L^1$ decay,
and the non-reconstruction half of Theorem `thrm:GeneralDeltary`) of Efthymiou and Zampetakis,
*"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`).

## Main declarations

- `Papers.arxiv_2302_11657.nonUniform_sphereTV_sq_le`,
  `Papers.arxiv_2302_11657.nonUniform_sphereTV_le`: Theorem `thrm:ReconBoundNonUniform`
  (`\eqref{eq:Base4thrm:GeneralDeltary}` and `\eqref{eq:thrm:ReconBoundNonUniform}`).
- `Papers.arxiv_2302_11657.measurable_spinGlassSphereTV`,
  `Papers.arxiv_2302_11657.card_treePathEdges_of_mem_sphere`: measurability of sphere TV and
  path-length identity on finite trees.
- `Papers.arxiv_2302_11657.expected_sphereTV_sq_le_sum_ksThreshold`,
  `Papers.arxiv_2302_11657.expected_sphereTV_sq_le_card_mul_pow`: expected squared sphere TV
  bounds under i.i.d. edge couplings (`\eqref{eq:ExpQSqareBound}`).
- `Papers.arxiv_2302_11657.card_spinGlassSphereFinset_ulamHarrisTreeGraph`,
  `Papers.arxiv_2302_11657.card_spinGlassSphereFinset_deltaAry`: sphere cardinalities on
  Ulam–Harris and regular $\Delta$-ary trees.
- `Papers.arxiv_2302_11657.integral_le_two_mul_rpow_quarter_of_sq_le`,
  `Papers.arxiv_2302_11657.tendsto_zero_of_sq_integral_le_pow`,
  `Papers.arxiv_2302_11657.deltaAry_nonReconstruction`: Markov $L^2$-to-$L^1$ decay and
  Theorem `thrm:GeneralDeltary` (non-reconstruction half).

## Source correspondence

- Section 5 (`thrm:ReconBoundNonUniform`, `thrm:GeneralDeltary`): `nonUniform_sphereTV_sq_le`,
  `nonUniform_sphereTV_le`, `expected_sphereTV_sq_le_sum_ksThreshold`,
  `expected_sphereTV_sq_le_card_mul_pow`, `card_spinGlassSphereFinset_ulamHarrisTreeGraph`,
  `card_spinGlassSphereFinset_deltaAry`, `integral_le_two_mul_rpow_quarter_of_sq_le`,
  `tendsto_zero_of_sq_integral_le_pow`, `deltaAry_nonReconstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### Theorem `thrm:ReconBoundNonUniform` and `Δ`-ary non-reconstruction -/

section NonReconstruction

/-- Squared form of **Theorem `thrm:ReconBoundNonUniform` (`\eqref{eq:Base4thrm:GeneralDeltary}`)**.
-/
theorem nonUniform_sphereTV_sq_le {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) {h : ℕ} (hh : 0 < h) :
    spinGlassSphereTV T J β r h ^ 2 ≤ ∑ v ∈ spinGlassSphereFinset T r h,
      ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2 :=
  (sphereTV_sq_le_downUpTV T J β r h).trans (downUpTV_le_sum_prod_sq T hT J β r hh)

/-- **Theorem `thrm:ReconBoundNonUniform` (`\eqref{eq:thrm:ReconBoundNonUniform}`)**:
`‖μ_h(· | σ_r = +1) - μ_h(· | σ_r = -1)‖_TV ≤ √(∑_{v ∈ Λ} ∏_{e ∈ path(r, v)} Γ_e^2)`. -/
theorem nonUniform_sphereTV_le {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) {h : ℕ} (hh : 0 < h) :
    spinGlassSphereTV T J β r h ≤ Real.sqrt (∑ v ∈ spinGlassSphereFinset T r h,
      ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2) :=
  (sphereTV_le_sqrt_downUpTV T J β r h).trans
    (Real.sqrt_le_sqrt (downUpTV_le_sum_prod_sq T hT J β r hh))

/-- Measurability of `J ↦ spinGlassSphereTV G J β r h` on `Sym2 V → ℝ`. -/
@[fun_prop]
theorem measurable_spinGlassSphereTV {V : Type*} [Fintype V] (G : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) : Measurable fun J : Sym2 V → ℝ ↦ spinGlassSphereTV G J β r h := by
  classical
  have hm_en (σ : V → Bool) : Measurable fun J : Sym2 V → ℝ ↦ spinGlassIndEnergy G J σ := by
    simp only [spinGlassIndEnergy_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun u _ ↦
      Finset.measurable_sum Finset.univ fun v _ ↦ ?_)
    by_cases hcond : G.Adj u v ∧ σ u = σ v
    · simp only [ite_eq_left hcond]; exact measurable_pi_apply s(u, v)
    · simp only [ite_eq_right hcond]; exact measurable_const
  have hm_wt (σ : V → Bool) : Measurable fun J : Sym2 V → ℝ ↦ spinGlassIndWeight G J β σ := by
    simp only [spinGlassIndWeight_def]; exact (measurable_const.mul (hm_en σ)).exp
  have hm_part : Measurable fun J : Sym2 V → ℝ ↦ spinGlassIndPartition G J β := by
    simp only [spinGlassIndPartition_def]; exact Finset.measurable_sum _ fun σ _ ↦ hm_wt σ
  have hm_ev (A : Set (V → Bool)) :
      Measurable fun J : Sym2 V → ℝ ↦ (spinGlassGibbsMeasure G J β).real A := by
    have heq : (fun J : Sym2 V → ℝ ↦ (spinGlassGibbsMeasure G J β).real A) =
        fun J ↦ ∑ σ ∈ (Finset.univ : Finset (V → Bool)).filter (· ∈ A),
          spinGlassIndWeight G J β σ / spinGlassIndPartition G J β := funext fun J ↦ by
      nth_rw 1 [show A = ⋃ σ ∈ (Finset.univ : Finset (V → Bool)).filter (· ∈ A), ({σ} : Set _)
        by ext σ; simp]
      rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun σ _ ↦ measurableSet_singleton σ)]
      exact Finset.sum_congr rfl fun σ _ ↦ spinGlassGibbsMeasure_real_singleton G J β σ
    rw [heq]; exact Finset.measurable_sum _ fun σ _ ↦ (hm_wt σ).div hm_part
  have htv_eq : (fun J : Sym2 V → ℝ ↦ spinGlassSphereTV G J β r h) =
      fun J ↦ (1 / 2 : ℝ) * ∑ τ : spinGlassSphereFinset G r h → Bool,
        |2 * (spinGlassGibbsMeasure G J β).real
            {σ : V → Bool | σ r = true ∧ ∀ v : spinGlassSphereFinset G r h, σ v.1 = τ v} -
          2 * (spinGlassGibbsMeasure G J β).real
            {σ : V → Bool | σ r = false ∧ ∀ v : spinGlassSphereFinset G r h, σ v.1 = τ v}| :=
    funext fun J ↦ by
      rw [spinGlassSphereTV_eq_half_sum]; congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [spinGlassCondSphereLaw_real_singleton, spinGlassCondSphereLaw_real_singleton]
  rw [htv_eq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun τ _ ↦
    continuous_abs.measurable.comp
      ((measurable_const.mul (hm_ev _)).sub (measurable_const.mul (hm_ev _))))

/-- On any finite tree `T`, every vertex `v` on the `h`-sphere around `r` has path length `h`. -/
theorem card_treePathEdges_of_mem_sphere {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} {h : ℕ} (hv : v ∈ spinGlassSphereFinset T r h) :
    (treePathEdges T r v).card = h := by
  classical
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path r v
  have hed : T.edist r v = p.length := le_antisymm (SimpleGraph.edist_le p) <| le_iInf fun q ↦
    Nat.cast_le.mpr ((huniq q.bypass q.bypass_isPath) ▸ q.length_bypass_le_length)
  rw [mem_spinGlassSphereFinset, hed, Nat.cast_inj] at hv
  rw [treePathEdges_eq_edges_toFinset T hT hp, List.toFinset_card_of_nodup hp.edges_nodup,
    SimpleGraph.Walk.length_edges, hv]

private lemma integral_prod_edgeInfluence_sq {V : Type*} [Fintype (Sym2 V)] (β : ℝ)
    (φ : Measure ℝ) [IsProbabilityMeasure φ] (S : Finset (Sym2 V)) :
    (∫ J : Sym2 V → ℝ, (∏ e ∈ S, edgeInfluence β (J e) ^ 2) ∂treeSpinGlassMeasure V φ) =
      ∏ _e ∈ S, (∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ) := by
  classical
  let f (e : Sym2 V) (x : ℝ) : ℝ := if e ∈ S then edgeInfluence β x ^ 2 else 1
  have hprod (J : Sym2 V → ℝ) : (∏ e ∈ S, edgeInfluence β (J e) ^ 2) = ∏ e : Sym2 V, f e (J e) := by
    simp only [f]; rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [integral_congr_ae (ae_of_all _ hprod), treeSpinGlassMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod f]
  have hterm (e : Sym2 V) :
      (∫ x : ℝ, f e x ∂φ) = if e ∈ S then ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ else 1 := by
    by_cases he : e ∈ S <;> simp [f, he]
  simp_rw [hterm]; rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Expected squared `h`-sphere TV bound under i.i.d. couplings (`\eqref{eq:ExpQSqareBound}`). -/
theorem expected_sphereTV_sq_le_sum_ksThreshold {V : Type*} [Fintype V] [Fintype (Sym2 V)]
    (T : SimpleGraph V) (hT : T.IsTree) (β : ℝ) (r : V) {h : ℕ} (hh : 0 < h)
    (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    (∫ J : Sym2 V → ℝ, spinGlassSphereTV T J β r h ^ 2 ∂treeSpinGlassMeasure V φ) ≤
      ∑ v ∈ spinGlassSphereFinset T r h,
        ∏ _e ∈ treePathEdges T r v, (∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ) := by
  have hint_lhs : Integrable (fun J : Sym2 V → ℝ ↦ spinGlassSphereTV T J β r h ^ 2)
      (treeSpinGlassMeasure V φ) :=
    Integrable.of_bound ((measurable_spinGlassSphereTV T β r h).pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun J ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [spinGlassSphereTV_nonneg T J β r h, spinGlassSphereTV_le_one T J β r h])
  have hm_edge (e : Sym2 V) : Measurable fun J : Sym2 V → ℝ ↦ edgeInfluence β (J e) ^ 2 := by
    simp_rw [edgeInfluence_sq_eq]; fun_prop
  have hint_prod : ∀ v ∈ spinGlassSphereFinset T r h,
      Integrable (fun J : Sym2 V → ℝ ↦ ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2)
        (treeSpinGlassMeasure V φ) := fun v _ ↦
    Integrable.of_bound
      (Finset.measurable_prod (treePathEdges T r v) fun e _ ↦ hm_edge e).aestronglyMeasurable 1
      (ae_of_all _ fun J ↦ by
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun e _ ↦ by
          rw [edgeInfluence_sq_eq]; exact ksIntegrand_le_one β (J e))
  calc (∫ J : Sym2 V → ℝ, spinGlassSphereTV T J β r h ^ 2 ∂treeSpinGlassMeasure V φ)
      ≤ ∫ J : Sym2 V → ℝ, (∑ v ∈ spinGlassSphereFinset T r h,
          ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2) ∂treeSpinGlassMeasure V φ :=
        integral_mono hint_lhs (integrable_finsetSum _ hint_prod)
          (fun J ↦ nonUniform_sphereTV_sq_le T hT J β r hh)
    _ = ∑ v ∈ spinGlassSphereFinset T r h,
          ∫ J : Sym2 V → ℝ, (∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2)
            ∂treeSpinGlassMeasure V φ := integral_finsetSum _ hint_prod
    _ = ∑ v ∈ spinGlassSphereFinset T r h,
          ∏ _e ∈ treePathEdges T r v, (∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ) :=
        Finset.sum_congr rfl fun v _ ↦ integral_prod_edgeInfluence_sq β φ (treePathEdges T r v)

/-- Closed-form expected squared `h`-sphere TV bound on any finite tree. -/
theorem expected_sphereTV_sq_le_card_mul_pow {V : Type*} [Fintype V] [Fintype (Sym2 V)]
    (T : SimpleGraph V) (hT : T.IsTree) (β : ℝ) (r : V) {h : ℕ} (hh : 0 < h)
    (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    (∫ J : Sym2 V → ℝ, spinGlassSphereTV T J β r h ^ 2 ∂treeSpinGlassMeasure V φ) ≤
      (spinGlassSphereFinset T r h).card *
        (∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ) ^ h := by
  refine (expected_sphereTV_sq_le_sum_ksThreshold T hT β r hh φ).trans_eq ?_
  have hterm : ∀ v ∈ spinGlassSphereFinset T r h,
      (∏ _e ∈ treePathEdges T r v, (∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ)) =
        (∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ) ^ h := fun v hv ↦ by
    rw [Finset.prod_const, card_treePathEdges_of_mem_sphere hT hv]; simp_rw [edgeInfluence_sq_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- The `h`-sphere cardinality in `ulamHarrisTreeGraph ω h` equals `ulamHarrisGenSize ω h`. -/
theorem card_spinGlassSphereFinset_ulamHarrisTreeGraph (ω : List ℕ → ℕ) (h : ℕ) :
    (spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) h).card =
      ulamHarrisGenSize ω h := by
  rw [ulamHarrisGenSize_apply]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ by
      rw [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot, Nat.cast_inj] at hu
      exact mem_ulamHarrisGenFinset.mpr ⟨hu, (mem_ulamHarrisBallFinset.mp u.2).2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun w hw ↦ by
      obtain ⟨hlen, halive⟩ := mem_ulamHarrisGenFinset.mp hw
      refine ⟨⟨w, mem_ulamHarrisBallFinset.mpr ⟨hlen.le, halive⟩⟩, ?_, rfl⟩
      rw [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot, hlen])

/-- On the regular `Δ`-ary Ulam–Harris tree of height `h`, the `h`-sphere has cardinality `Δ ^ h`.
-/
theorem card_spinGlassSphereFinset_deltaAry (Δ h : ℕ) :
    (spinGlassSphereFinset (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h)
      (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) h).card = Δ ^ h := by
  rw [card_spinGlassSphereFinset_ulamHarrisTreeGraph]
  induction h with
  | zero => simp
  | succ n ih =>
    rw [ulamHarrisGenSize_succ_eq_sum, Finset.sum_const, smul_eq_mul, ← ulamHarrisGenSize_apply,
      ih, pow_succ]

/-- **Markov $L^2$-to-$L^1$ decay step** (Section 5, `\eqref{eq:ExpQSqareBound}`–line 1204):
if `0 ≤ X ω ≤ 1` and `𝔼[X^2] ≤ (1 - ε)^h` with `ε ∈ (0, 1]`, `h > 0`, then
`𝔼[X] ≤ 2 * (1 - ε) ^ ((h : ℝ) / 4)`. -/
theorem integral_le_two_mul_rpow_quarter_of_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : ℕ} (hh : 0 < h) (hsq : ∫ ω, X ω ^ 2 ∂μ ≤ (1 - ε) ^ h) :
    ∫ ω, X ω ∂μ ≤ 2 * (1 - ε) ^ ((h : ℝ) / 4) := by
  have hintX : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hX0 ω)]; exact hX1 ω)
  have hintX2 : Integrable (fun ω ↦ X ω ^ 2) μ :=
    Integrable.of_bound (hX.pow_const 2).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hX0 ω, hX1 ω])
  rcases eq_or_lt_of_le hε1 with rfl | hε_lt
  · rw [sub_self, zero_pow hh.ne'] at hsq
    have hzero_ae : (fun ω ↦ X ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hintX2).mp
        (le_antisymm hsq (integral_nonneg fun _ ↦ sq_nonneg _))
    have hX_ae : X =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := hzero_ae.mono fun ω hω ↦ sq_eq_zero_iff.mp hω
    rw [integral_congr_ae hX_ae, integral_zero]; positivity
  · set q : ℝ := 1 - ε
    have hq0 : 0 < q := sub_pos.mpr hε_lt
    set c : ℝ := q ^ ((h : ℝ) / 4)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hq0 _
    have hc2_eq : c ^ 2 = q ^ ((h : ℝ) / 2) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hq0.le]; congr 1; norm_num; ring
    have hqh_eq : q ^ h = c ^ 2 * q ^ ((h : ℝ) / 2) := by
      rw [hc2_eq, ← Real.rpow_add hq0, show (h : ℝ) / 2 + (h : ℝ) / 2 = (h : ℝ) by ring,
        Real.rpow_natCast]
    let A : Set Ω := {ω | c ≤ X ω}
    have hmA : MeasurableSet A := measurableSet_le measurable_const hX
    have hmarkov : μ.real A ≤ q ^ ((h : ℝ) / 2) := by
      refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hc_pos)
      calc c ^ 2 * μ.real A
          = ∫ _ in A, c ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in A, X ω ^ 2 ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
              hintX2.integrableOn hmA fun ω hω ↦ by nlinarith [hX0 ω, show c ≤ X ω from hω]
        _ ≤ ∫ ω, X ω ^ 2 ∂μ := setIntegral_le_integral hintX2 (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ ≤ c ^ 2 * q ^ ((h : ℝ) / 2) := hsq.trans_eq hqh_eq
    have hpt : ∀ ω : Ω, X ω ≤ c + Set.indicator A (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; linarith [hX1 ω]
      · rw [Set.indicator_of_notMem hω, add_zero]; exact le_of_lt (not_le.mp hω)
    have hq_half_le : q ^ ((h : ℝ) / 2) ≤ c :=
      Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) (by
        have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h; linarith)
    calc (∫ ω, X ω ∂μ)
        ≤ ∫ ω, (c + Set.indicator A (fun _ ↦ (1 : ℝ)) ω) ∂μ :=
          integral_mono hintX ((integrable_const c).add ((integrable_const 1).indicator hmA)) hpt
      _ = c + μ.real A := by
          rw [integral_add (integrable_const c) ((integrable_const 1).indicator hmA),
            integral_const, probReal_univ, one_smul, integral_indicator hmA, setIntegral_const,
            smul_eq_mul, mul_one]
      _ ≤ 2 * c := by linarith

/-- Limit corollary of `integral_le_two_mul_rpow_quarter_of_sq_le`. -/
theorem tendsto_zero_of_sq_integral_le_pow {Ω : ℕ → Type*} [∀ h, MeasurableSpace (Ω h)]
    (μ : ∀ h : ℕ, Measure (Ω h)) [∀ h, IsProbabilityMeasure (μ h)]
    (X : ∀ h : ℕ, Ω h → ℝ) (hX : ∀ h, Measurable (X h))
    (hX0 : ∀ h ω, 0 ≤ X h ω) (hX1 : ∀ h ω, X h ω ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsq : ∀ h : ℕ, 0 < h → (∫ ω, X h ω ^ 2 ∂μ h) ≤ (1 - ε) ^ h) :
    Filter.Tendsto (fun h : ℕ ↦ ∫ ω, X h ω ∂μ h) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun h : ℕ ↦ 2 * (1 - ε) ^ ((h : ℝ) / 4)) Filter.atTop (nhds 0) := by
    rcases eq_or_lt_of_le hε1 with rfl | hε_lt
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ ?_⟩)
      have hh_pos : 0 < (h : ℝ) / 4 := by
        have : (0 : ℝ) < h := Nat.cast_pos.mpr hh; positivity
      dsimp only; rw [sub_self, Real.zero_rpow hh_pos.ne', mul_zero]
    · set q : ℝ := 1 - ε
      have hq0 : 0 < q := sub_pos.mpr hε_lt
      let r : ℝ := q ^ (1 / 4 : ℝ)
      have hfn : (fun h : ℕ ↦ 2 * q ^ ((h : ℝ) / 4)) = fun h : ℕ ↦ 2 * r ^ h := funext fun h ↦ by
        rw [← Real.rpow_natCast r h, ← Real.rpow_mul hq0.le,
          show (1 / 4 : ℝ) * (h : ℝ) = (h : ℝ) / 4 by ring]
      rw [hfn, show (0 : ℝ) = 2 * 0 by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq0.le _)
        (Real.rpow_lt_one hq0.le (by linarith) (by norm_num))).const_mul 2
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun h _ ↦ integral_nonneg (hX0 h)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun h hh ↦
      integral_le_two_mul_rpow_quarter_of_sq_le (hX h) (hX0 h) (hX1 h) hε0 hε1 hh (hsq h hh)⟩)
    hupper

/-- **Theorem `thrm:GeneralDeltary` (Non-Reconstruction Half, Section 5)**:
For `(Δ : ℝ≥0∞) < ksThreshold β φ`, `deltaArySpinGlassExpectedTV Δ β φ h → 0`, its `limsup` is `0`,
and `¬ DeltaArySpinGlassReconstruction Δ β φ`. -/
theorem deltaAry_nonReconstruction {Δ : ℕ} {β : ℝ} {φ : Measure ℝ} [IsProbabilityMeasure φ]
    (hΔ : (Δ : ℝ≥0∞) < ksThreshold β φ) :
    Filter.Tendsto (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop (nhds 0) ∧
      Filter.limsup (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop = 0 ∧
      ¬ DeltaArySpinGlassReconstruction Δ β φ := by
  let I : ℝ := ∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ
  have hI0 : 0 ≤ I := integral_nonneg (ksIntegrand_nonneg β)
  have hΔI_lt : (Δ : ℝ) * I < 1 := by
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
    · simp
    · have hΔ_cast_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ_pos
      rw [ksThreshold_def, ENNReal.lt_inv_iff_lt_inv] at hΔ
      have hinv : ((Δ : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((Δ : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hΔ_cast_pos, ENNReal.ofReal_natCast]
      rw [hinv, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hΔ_cast_pos),
        inv_eq_one_div, lt_div_iff₀ hΔ_cast_pos] at hΔ
      linarith
  set ε : ℝ := 1 - (Δ : ℝ) * I
  have hε0 : 0 < ε := sub_pos.mpr hΔI_lt
  have hε1 : ε ≤ 1 := by
    have : 0 ≤ (Δ : ℝ) * I := mul_nonneg (Nat.cast_nonneg Δ) hI0
    linarith
  have htend : Filter.Tendsto (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop (nhds 0) := by
    have hfn : deltaArySpinGlassExpectedTV Δ β φ = fun h : ℕ ↦
        ∫ J : Sym2 (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) → ℝ,
          spinGlassSphereTV (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h) J β
            (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) h
          ∂treeSpinGlassMeasure (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) φ :=
      funext fun h ↦ deltaArySpinGlassExpectedTV_def Δ β φ h
    rw [hfn]
    exact tendsto_zero_of_sq_integral_le_pow _ _
      (fun h ↦ measurable_spinGlassSphereTV _ β _ h)
      (fun h J ↦ spinGlassSphereTV_nonneg _ J β _ h)
      (fun h J ↦ spinGlassSphereTV_le_one _ J β _ h)
      hε0 hε1 fun h hh ↦ by
        refine (expected_sphereTV_sq_le_card_mul_pow
          (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h)
          (isTree_ulamHarrisTreeGraph _ h) β _ hh φ).trans_eq ?_
        rw [card_spinGlassSphereFinset_deltaAry Δ h, Nat.cast_pow, ← mul_pow]
        congr 1; dsimp only [ε, I]; ring
  have hlimsup : Filter.limsup (deltaArySpinGlassExpectedTV Δ β φ) Filter.atTop = 0 :=
    htend.limsup_eq
  exact ⟨htend, hlimsup, by rw [deltaArySpinGlassReconstruction_iff, hlimsup]; exact lt_irrefl 0⟩

end NonReconstruction

end Papers.arxiv_2302_11657
