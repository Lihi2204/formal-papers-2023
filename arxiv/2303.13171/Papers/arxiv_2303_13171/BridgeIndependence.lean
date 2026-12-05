module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.GridEulerBridge

/-!
# Independence of Brownian Bridges from Grid Wiener Vectors and Product $L^2$ Integrability

This module establishes the probabilistic independence and product $L^2(\Omega \times (0, T])$
integrability prerequisites needed for the conditional-expectation projection identities in
Section 3 of Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven
by countably dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23) under standard
Lean axioms:

1. **Independence of shifted Brownian bridges from $\mathcal{N}_{M, k}(W)$**: proves
   `indepFun_bridge_eval_gridWienerVec`, showing that for each coordinate $m < M$ and subinterval
   $(t_j, t_{j+1}]$, the shifted Brownian bridge evaluation is independent of the full grid
   Wiener evaluation vector $\mathcal{N}_{M, k}(W)$.
2. **Product $L^2(\Omega \times (0, T])$ membership**: proves `memLp_gridCondEulerDiff_and_bridge`,
   showing that both `gridCondEulerDiff` and the residual `gridEulerDiff - gridCondEulerDiff`
   belong to $L^2(P \otimes \mathrm{Leb}|_{(0, T]})$.

## Main declarations

* `Papers.arxiv_2303_13171.indepFun_bridge_eval_gridWienerVec`,
  `Papers.arxiv_2303_13171.memLp_gridCondEulerDiff_and_bridge`.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * Section 3:
    `indepFun_bridge_eval_gridWienerVec`, `memLp_gridCondEulerDiff_and_bridge`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

section BridgeIndependence

private lemma memLp_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma indepFun_prod_right_of_indepFun_prod
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (_hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  have hYZ : IndepFun Y Z P := hXYZ.comp measurable_snd measurable_id
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hXY hXYZ hYZ ⊢
  intro s t hs ht
  let μ₁ : Measure (β × γ) := (P.restrict (X ⁻¹' s)).map (fun ω ↦ (Y ω, Z ω))
  let μ₂ : Measure (β × γ) := (P (X ⁻¹' s)) • P.map (fun ω ↦ (Y ω, Z ω))
  have hfin1 : IsFiniteMeasure μ₁ := by
    have : IsFiniteMeasure (P.restrict (X ⁻¹' s)) := inferInstance
    exact Measure.isFiniteMeasure_map _ _
  have huniv : μ₁ Set.univ = μ₂ Set.univ := by
    rw [Measure.map_apply (hY.prodMk hZ) MeasurableSet.univ,
      smul_apply, Measure.map_apply (hY.prodMk hZ) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, measure_univ, smul_eq_mul, mul_one]
  have hrect : ∀ r ∈ Set.image2 (· ×ˢ ·) {u : Set β | MeasurableSet u}
      {v : Set γ | MeasurableSet v}, μ₁ r = μ₂ r := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [Measure.map_apply (hY.prodMk hZ) (hu.prod hv),
      smul_apply, Measure.map_apply (hY.prodMk hZ) (hu.prod hv),
      Measure.restrict_apply ((hY.prodMk hZ) (hu.prod hv)), smul_eq_mul]
    have hpre1 : (fun ω ↦ (Y ω, Z ω)) ⁻¹' (u ×ˢ v) ∩ X ⁻¹' s =
        (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ u) ∩ Z ⁻¹' v := by
      ext ω; simp [and_assoc, and_comm]
    have hpre2 : (fun ω ↦ (Y ω, Z ω)) ⁻¹' (u ×ˢ v) = Y ⁻¹' u ∩ Z ⁻¹' v := by
      ext ω; simp
    have hpre3 : (fun ω ↦ (X ω, Y ω)) ⁻¹' (s ×ˢ u) = X ⁻¹' s ∩ Y ⁻¹' u := by
      ext ω; simp
    rw [hpre1, hpre2, hXYZ (s ×ˢ u) v (hs.prod hu) hv, hpre3, hXY s u hs hu,
      hYZ u v hu hv, mul_assoc]
  have hμ_eq : μ₁ = μ₂ :=
    ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod hrect huniv
  have h_eval := congrArg (fun μ ↦ μ t) hμ_eq
  rw [Measure.map_apply (hY.prodMk hZ) ht,
    smul_apply, Measure.map_apply (hY.prodMk hZ) ht,
    Measure.restrict_apply ((hY.prodMk hZ) ht), smul_eq_mul, Set.inter_comm] at h_eval
  exact h_eval

private lemma indepFun_bridge_eval_single_coord
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u, Measurable (B u))
    (k : ℕ) {t_grid : ℕ → ℝ} (ht0 : t_grid 0 = 0)
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) {j : ℕ} (hj : j < k)
    {t : ℝ} (ht : t ∈ Ioc (t_grid j) (t_grid (j + 1))) :
    IndepFun
      (brownianBridge
        (⟨t_grid (j + 1) - t_grid j,
          sub_nonneg.mpr
            (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))⟩ : ℝ≥0)
        (fun s ω ↦ B ((t_grid j).toNNReal + s) ω - B (t_grid j).toNNReal ω)
        (t - t_grid j).toNNReal)
      (fun ω (i : Fin k) ↦ B (t_grid (i.1 + 1)).toNNReal ω) P := by
  have hdt_pos : 0 < t_grid (j + 1) - t_grid j :=
    sub_pos.mpr (ht_strict hj.le (Nat.succ_le_of_lt hj) (Nat.lt_succ_self j))
  have ht_ge0 : 0 ≤ t_grid j := by
    rw [← ht0]
    exact ht_strict.monotoneOn (Nat.zero_le k) hj.le (Nat.zero_le j)
  let τ : ℕ → ℝ≥0 := fun i ↦ (t_grid i).toNNReal
  let h : ℝ≥0 := ⟨t_grid (j + 1) - t_grid j, hdt_pos.le⟩
  have hh_pos : 0 < h := NNReal.coe_pos.mp hdt_pos
  have hτ_succ : τ (j + 1) = τ j + h := by
    apply NNReal.coe_injective
    change ((t_grid (j + 1)).toNNReal : ℝ) =
      ((t_grid j).toNNReal : ℝ) + (t_grid (j + 1) - t_grid j)
    rw [Real.coe_toNNReal _ ht_ge0,
      Real.coe_toNNReal _ (ht_ge0.trans (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj)
        (Nat.le_succ j)))]
    ring
  let B_shift : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (τ j + s) ω - B (τ j) ω
  have hB_shift : IsPreBrownianReal B_shift P := hB.shift (τ j)
  let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
  let X₁ : Ω → ℝ := brownianBridge h B_shift s₀
  let X₂ : Ω → ℝ := B_shift h
  let Past : Ω → (Set.Iic (τ j) → ℝ) := fun ω u ↦ B u.1 ω
  let Future : Ω → (ℝ≥0 → ℝ) := fun ω u ↦ B (τ (j + 1) + u) ω - B (τ (j + 1)) ω
  have hX₁_meas : Measurable X₁ :=
    measurable_brownianBridge_eval (fun u ↦ (hB_meas _).sub (hB_meas _)) h s₀
  have hX₂_meas : Measurable X₂ := (hB_meas _).sub (hB_meas _)
  have hPast_meas : Measurable Past := Measurable.of_eval fun u ↦ hB_meas u.1
  have hFuture_meas : Measurable Future :=
    Measurable.of_eval fun u ↦ (hB_meas _).sub (hB_meas _)
  have h12 : IndepFun X₁ X₂ P := by
    have hind := indepFun_brownianBridge_eval hB_shift hh_pos
    exact hind.comp (measurable_pi_apply s₀) measurable_id
  have h12_Past : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) Past P := by
    have hshift_past := hB.indepFun_shift (τ j)
    let ψ : (ℝ≥0 → ℝ) → ℝ × ℝ := fun f ↦
      (brownianBridge h (fun s (_ : Unit) ↦ f s) s₀ (), f h)
    have hψ : Measurable ψ := by
      refine Measurable.prodMk ?_ (measurable_pi_apply h)
      by_cases hs₀ : s₀ < h
      · have heq : (fun f : ℝ≥0 → ℝ ↦
            brownianBridge h (fun s (_ : Unit) ↦ f s) s₀ ()) =
            fun f ↦ f s₀ - (s₀ : ℝ) / (h : ℝ) * f h := by
          ext f; exact brownianBridge_of_lt hs₀ _ ()
        rw [heq]
        exact (measurable_pi_apply s₀).sub ((measurable_pi_apply h).const_mul _)
      · have heq : (fun f : ℝ≥0 → ℝ ↦
            brownianBridge h (fun s (_ : Unit) ↦ f s) s₀ ()) = fun _ ↦ (0 : ℝ) := by
          ext f; exact brownianBridge_of_ge (le_of_not_gt hs₀) _ ()
        rw [heq]
        exact measurable_const
    have hcomp : ψ ∘ (fun ω s ↦ B (τ j + s) ω - B (τ j) ω) = fun ω ↦ (X₁ ω, X₂ ω) := by
      ext ω
      · simp only [Function.comp_apply, ψ, X₁, B_shift]
        by_cases hs₀ : s₀ < h
        · rw [brownianBridge_of_lt hs₀, brownianBridge_of_lt hs₀]
        · rw [brownianBridge_of_ge (le_of_not_gt hs₀), brownianBridge_of_ge (le_of_not_gt hs₀)]
      · simp [ψ, X₂, B_shift]
    rw [← hcomp]
    exact hshift_past.comp hψ measurable_id
  have h1_2Past : IndepFun X₁ (fun ω ↦ (X₂ ω, Past ω)) P :=
    indepFun_prod_right_of_indepFun_prod hX₁_meas hX₂_meas hPast_meas h12 h12_Past
  have hFuture_all : IndepFun Future (fun ω ↦ (X₁ ω, (X₂ ω, Past ω))) P := by
    have hshift_fut := hB.indepFun_shift (τ (j + 1))
    have hs₀_le : τ j + s₀ ≤ τ (j + 1) := by
      rw [hτ_succ]
      refine add_le_add_right ?_ _
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr ht.1.le)]
      exact sub_le_sub_right ht.2 _
    have hτj_le : τ j ≤ τ (j + 1) := hτ_succ ▸ le_self_add
    let χ : (Set.Iic (τ (j + 1)) → ℝ) → ℝ × (ℝ × (Set.Iic (τ j) → ℝ)) := fun g ↦
      (brownianBridge h (fun s (_ : Unit) ↦
        if hs : s ≤ h then g ⟨τ j + s, hτ_succ ▸ add_le_add_right hs _⟩ - g ⟨τ j, hτj_le⟩
        else 0) s₀ (),
       (g ⟨τ (j + 1), le_rfl⟩ - g ⟨τ j, hτj_le⟩,
        fun u : Set.Iic (τ j) ↦ g ⟨u.1, u.2.trans hτj_le⟩))
    have hχ : Measurable χ := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · by_cases hs₀ : s₀ < h
        · have heq : (fun g : Set.Iic (τ (j + 1)) → ℝ ↦
              brownianBridge h (fun s (_ : Unit) ↦
                if hs : s ≤ h then g ⟨τ j + s, hτ_succ ▸ add_le_add_right hs _⟩ - g ⟨τ j, hτj_le⟩
                else 0) s₀ ()) =
              fun g ↦ (g ⟨τ j + s₀, hs₀_le⟩ - g ⟨τ j, hτj_le⟩) -
                (s₀ : ℝ) / (h : ℝ) * (g ⟨τ j + h, hτ_succ ▸ le_rfl⟩ - g ⟨τ j, hτj_le⟩) := by
            ext g
            rw [brownianBridge_of_lt hs₀, dite_eq_left hs₀.le, dite_eq_left le_rfl]
          rw [heq]
          exact Measurable.sub (f := fun g : Set.Iic (τ (j + 1)) → ℝ ↦
              g ⟨τ j + s₀, hs₀_le⟩ - g ⟨τ j, hτj_le⟩)
            (g := fun g : Set.Iic (τ (j + 1)) → ℝ ↦
              (s₀ : ℝ) / (h : ℝ) * (g ⟨τ j + h, hτ_succ ▸ le_rfl⟩ - g ⟨τ j, hτj_le⟩))
            (Measurable.sub (measurable_pi_apply _) (measurable_pi_apply _))
            (Measurable.const_mul
              (Measurable.sub
                (f := fun g : Set.Iic (τ (j + 1)) → ℝ ↦ g ⟨τ j + h, hτ_succ ▸ le_rfl⟩)
                (g := fun g : Set.Iic (τ (j + 1)) → ℝ ↦ g ⟨τ j, hτj_le⟩)
                (measurable_pi_apply _) (measurable_pi_apply _)) _)
        · have heq : (fun g : Set.Iic (τ (j + 1)) → ℝ ↦
              brownianBridge h (fun s (_ : Unit) ↦
                if hs : s ≤ h then g ⟨τ j + s, hτ_succ ▸ add_le_add_right hs _⟩ - g ⟨τ j, hτj_le⟩
                else 0) s₀ ()) = fun _ ↦ (0 : ℝ) := by
            ext g; exact brownianBridge_of_ge (le_of_not_gt hs₀) _ ()
          rw [heq]
          exact measurable_const
      · exact Measurable.sub (measurable_pi_apply _) (measurable_pi_apply _)
      · exact Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hcomp : χ ∘ (fun ω (u : Set.Iic (τ (j + 1))) ↦ B u.1 ω) =
        fun ω ↦ (X₁ ω, (X₂ ω, Past ω)) := by
      ext ω
      · simp only [Function.comp_apply, χ, X₁, B_shift]
        by_cases hs₀ : s₀ < h
        · rw [brownianBridge_of_lt hs₀, brownianBridge_of_lt hs₀,
            dite_eq_left hs₀.le, dite_eq_left le_rfl]
        · rw [brownianBridge_of_ge (le_of_not_gt hs₀), brownianBridge_of_ge (le_of_not_gt hs₀)]
      · simp [χ, X₂, B_shift, hτ_succ]
      · rfl
    rw [← hcomp]
    exact hshift_fut.comp measurable_id hχ
  have h1_all : IndepFun X₁ (fun ω ↦ ((X₂ ω, Past ω), Future ω)) P :=
    indepFun_prod_right_of_indepFun_prod hX₁_meas (hX₂_meas.prodMk hPast_meas)
      hFuture_meas h1_2Past hFuture_all.symm
  let Ψ : (ℝ × (Set.Iic (τ j) → ℝ)) × (ℝ≥0 → ℝ) → (Fin k → ℝ) := fun q i ↦
    if h1 : i.1 + 1 ≤ j then
      q.1.2 ⟨τ (i.1 + 1), by
        apply Real.toNNReal_le_toNNReal
        exact ht_strict.monotoneOn (h1.trans hj.le) hj.le h1⟩
    else if h2 : i.1 = j then
      q.1.2 ⟨τ j, le_rfl⟩ + q.1.1
    else
      q.1.2 ⟨τ j, le_rfl⟩ + q.1.1 + q.2 (τ (i.1 + 1) - τ (j + 1))
  have hΨ : Measurable Ψ := by
    refine Measurable.of_eval fun i ↦ ?_
    dsimp only [Ψ]
    split_ifs with h1 h2
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact Measurable.add
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_fst)
    · exact Measurable.add
        (Measurable.add
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
          (measurable_fst.comp measurable_fst))
        ((measurable_pi_apply _).comp measurable_snd)
  have hgrid_eq : Ψ ∘ (fun ω ↦ ((X₂ ω, Past ω), Future ω)) =
      fun ω (i : Fin k) ↦ B (t_grid (i.1 + 1)).toNNReal ω := by
    ext ω i
    simp only [Function.comp_apply, Ψ, X₂, Past, Future, B_shift]
    split_ifs with h1 h2
    · rfl
    · subst h2
      change B (τ i.1) ω + (B (τ i.1 + h) ω - B (τ i.1) ω) = B (τ (i.1 + 1)) ω
      rw [hτ_succ]
      ring
    · have hj1_le : τ (j + 1) ≤ τ (i.1 + 1) := by
        apply Real.toNNReal_le_toNNReal
        exact ht_strict.monotoneOn (Nat.succ_le_of_lt hj) (Nat.succ_le_of_lt i.2) (by omega)
      change B (τ j) ω + (B (τ j + h) ω - B (τ j) ω) +
          (B (τ (j + 1) + (τ (i.1 + 1) - τ (j + 1))) ω - B (τ (j + 1)) ω) =
        B (τ (i.1 + 1)) ω
      rw [add_tsub_cancel_of_le hj1_le, ← hτ_succ]
      ring
  rw [← hgrid_eq]
  exact h1_all.comp measurable_id hΨ

/-- Independence of the shifted coordinate Brownian bridge evaluation from the discrete grid
Wiener evaluation vector `gridWienerVec W M k t_grid`. -/
theorem indepFun_bridge_eval_gridWienerVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (M k : ℕ)
    {t_grid : ℕ → ℝ} (ht0 : t_grid 0 = 0)
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) {j : ℕ} (hj : j < k)
    {t : ℝ} (ht : t ∈ Ioc (t_grid j) (t_grid (j + 1))) {m : ℕ} (_hm : m < M) :
    IndepFun
      (brownianBridge
        (⟨t_grid (j + 1) - t_grid j,
          sub_nonneg.mpr
            (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))⟩ : ℝ≥0)
        (fun s ω ↦ W m ((t_grid j).toNNReal + s) ω - W m (t_grid j).toNNReal ω)
        (t - t_grid j).toNNReal)
      (gridWienerVec W M k t_grid) P := by
  have := hW.isProbabilityMeasure
  let h : ℝ≥0 := ⟨t_grid (j + 1) - t_grid j,
    sub_nonneg.mpr (ht_strict.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))⟩
  let s₀ : ℝ≥0 := (t - t_grid j).toNNReal
  let X₁ : Ω → ℝ := brownianBridge h
    (fun s ω ↦ W m ((t_grid j).toNNReal + s) ω - W m (t_grid j).toNNReal ω) s₀
  let X₂ : Ω → (Fin k → ℝ) := fun ω (i : Fin k) ↦ W m (t_grid (i.1 + 1)).toNNReal ω
  let S : Finset ℕ := {m}
  let T_set : Finset ℕ := (Finset.range M).erase m
  let X₃ : Ω → (T_set → Fin k → ℝ) := fun ω m' (i : Fin k) ↦ W m'.1 (t_grid (i.1 + 1)).toNNReal ω
  have hX₁_meas : Measurable X₁ :=
    measurable_brownianBridge_eval
      (fun u ↦ (measurable_eval_cylindricalBrownian hW m _).sub
        (measurable_eval_cylindricalBrownian hW m _)) h s₀
  have hX₂_meas : Measurable X₂ :=
    Measurable.of_eval fun _ ↦ measurable_eval_cylindricalBrownian hW m _
  have hX₃_meas : Measurable X₃ :=
    Measurable.of_eval fun m' ↦ Measurable.of_eval fun _ ↦
      measurable_eval_cylindricalBrownian hW m'.1 _
  have h12 : IndepFun X₁ X₂ P :=
    indepFun_bridge_eval_single_coord (hW.isBrownianReal m).toIsPreBrownianReal
      (measurable_eval_cylindricalBrownian hW m) k ht0 ht_strict hj ht
  have hdisj : Disjoint S T_set := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m _)
  have hind_finset :
      IndepFun (fun ω (n : S) (u : ℝ≥0) ↦ W n.1 u ω)
        (fun ω (n : T_set) (u : ℝ≥0) ↦ W n.1 u ω) P :=
    hW.iIndepFun.indepFun_finset S T_set hdisj
      (fun n ↦ Measurable.of_eval fun u ↦ measurable_eval_cylindricalBrownian hW n u)
  let Φ₁ : (S → ℝ≥0 → ℝ) → ℝ × (Fin k → ℝ) := fun g ↦
    (brownianBridge h
      (fun s (_ : Unit) ↦ g ⟨m, Finset.mem_singleton_self m⟩ ((t_grid j).toNNReal + s) -
        g ⟨m, Finset.mem_singleton_self m⟩ (t_grid j).toNNReal) s₀ (),
     fun i : Fin k ↦ g ⟨m, Finset.mem_singleton_self m⟩ (t_grid (i.1 + 1)).toNNReal)
  let Φ₂ : (T_set → ℝ≥0 → ℝ) → (T_set → Fin k → ℝ) := fun g m' (i : Fin k) ↦
    g m' (t_grid (i.1 + 1)).toNNReal
  have hΦ₁ : Measurable Φ₁ := by
    refine Measurable.prodMk ?_ (Measurable.of_eval fun _ ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _))
    by_cases hs₀ : s₀ < h
    · have heq : (fun g : S → ℝ≥0 → ℝ ↦
          brownianBridge h
            (fun s (_ : Unit) ↦ g ⟨m, Finset.mem_singleton_self m⟩ ((t_grid j).toNNReal + s) -
              g ⟨m, Finset.mem_singleton_self m⟩ (t_grid j).toNNReal) s₀ ()) =
          fun g ↦ (g ⟨m, Finset.mem_singleton_self m⟩ ((t_grid j).toNNReal + s₀) -
              g ⟨m, Finset.mem_singleton_self m⟩ (t_grid j).toNNReal) -
            (s₀ : ℝ) / (h : ℝ) *
              (g ⟨m, Finset.mem_singleton_self m⟩ ((t_grid j).toNNReal + h) -
                g ⟨m, Finset.mem_singleton_self m⟩ (t_grid j).toNNReal) := by
        ext g; exact brownianBridge_of_lt hs₀ _ ()
      rw [heq]
      have heval (u : ℝ≥0) : Measurable (fun g : S → ℝ≥0 → ℝ ↦
          g ⟨m, Finset.mem_singleton_self m⟩ u) :=
        (measurable_pi_apply u).comp (measurable_pi_apply (⟨m, Finset.mem_singleton_self m⟩ : S))
      exact ((heval _).sub (heval _)).sub (((heval _).sub (heval _)).const_mul _)
    · have heq : (fun g : S → ℝ≥0 → ℝ ↦
          brownianBridge h
            (fun s (_ : Unit) ↦ g ⟨m, Finset.mem_singleton_self m⟩ ((t_grid j).toNNReal + s) -
              g ⟨m, Finset.mem_singleton_self m⟩ (t_grid j).toNNReal) s₀ ()) =
          fun _ ↦ (0 : ℝ) := by
        ext g; exact brownianBridge_of_ge (le_of_not_gt hs₀) _ ()
      rw [heq]
      exact measurable_const
  have hΦ₂ : Measurable Φ₂ :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _)
  have h12_3 : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) X₃ P := by
    have hc1 : Φ₁ ∘ (fun ω (n : S) (u : ℝ≥0) ↦ W n.1 u ω) = fun ω ↦ (X₁ ω, X₂ ω) := by
      ext ω
      · simp only [Function.comp_apply, Φ₁, X₁]
        by_cases hs₀ : s₀ < h
        · rw [brownianBridge_of_lt hs₀, brownianBridge_of_lt hs₀]
        · rw [brownianBridge_of_ge (le_of_not_gt hs₀), brownianBridge_of_ge (le_of_not_gt hs₀)]
      · rfl
    have hc2 : Φ₂ ∘ (fun ω (n : T_set) (u : ℝ≥0) ↦ W n.1 u ω) = X₃ := rfl
    rw [← hc1, ← hc2]
    exact hind_finset.comp hΦ₁ hΦ₂
  have h1_23 : IndepFun X₁ (fun ω ↦ (X₂ ω, X₃ ω)) P :=
    indepFun_prod_right_of_indepFun_prod hX₁_meas hX₂_meas hX₃_meas h12 h12_3
  let Γ : (Fin k → ℝ) × (T_set → Fin k → ℝ) → (Fin M × Fin k → ℝ) := fun q p ↦
    if hpm : p.1.1 = m then
      q.1 p.2
    else
      q.2 ⟨p.1.1, Finset.mem_erase.mpr ⟨hpm, Finset.mem_range.mpr p.1.2⟩⟩ p.2
  have hΓ : Measurable Γ := by
    refine Measurable.of_eval fun p ↦ ?_
    dsimp only [Γ]
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  have hvec_eq : Γ ∘ (fun ω ↦ (X₂ ω, X₃ ω)) = gridWienerVec W M k t_grid := by
    ext ω p
    simp only [Function.comp_apply, Γ, X₂, X₃, gridWienerVec_apply]
    split_ifs with hpm
    · subst hpm; rfl
    · rfl
  rw [← hvec_eq]
  exact h1_23.comp measurable_id hΓ

/-- Product $L^2(\Omega \times (0, T])$ membership of `gridCondEulerDiff` and the Brownian bridge
residual `gridEulerDiff - gridCondEulerDiff`. -/
theorem memLp_gridCondEulerDiff_and_bridge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) (M k : ℕ) {T : ℝ} {t_grid : ℕ → ℝ}
    (ht0 : t_grid 0 = 0) (htk : t_grid k = T)
    (ht_strict : StrictMonoOn t_grid (Set.Iic k)) (σ : ℝ → SeqL2) :
    MemLp (fun p : Ω × ℝ ↦ gridCondEulerDiff W M k t_grid σ p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) ∧
    MemLp (fun p : Ω × ℝ ↦
      gridEulerDiff W M k t_grid σ p.2 p.1 - gridCondEulerDiff W M k t_grid σ p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have := hW.isProbabilityMeasure
  have hT : 0 ≤ T := by
    rw [← ht0, ← htk]
    exact ht_strict.monotoneOn (Nat.zero_le k) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le k)
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hν_fin : IsFiniteMeasure ν := inferInstance
  set μ : Measure (Ω × ℝ) := P.prod ν
  have hW_memLp (m : ℕ) (u : ℝ≥0) : MemLp (fun p : Ω × ℝ ↦ W m u p.1) 2 μ := by
    have h1 : MemLp (W m u) 2 P :=
      ((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval u).memLp
        (memLp_id_gaussianReal 2)
    have hmeas : Measurable (fun p : Ω × ℝ ↦ W m u p.1) :=
      (measurable_eval_cylindricalBrownian hW m u).comp measurable_fst
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    refine (integrable_prod_iff' (μ := P) (ν := ν) (f := fun p ↦ W m u p.1 ^ 2)
      (hmeas.pow_const 2).aestronglyMeasurable).mpr ⟨.of_forall fun _ ↦ h1.integrable_sq, ?_⟩
    exact integrable_const (∫ x, ‖W m u x ^ 2‖ ∂P)
  have hW_path_memLp (m : ℕ) : MemLp (fun p : Ω × ℝ ↦ W m p.2.toNNReal p.1) 2 μ := by
    have hmeas_prod : Measurable (fun p : Ω × ℝ ↦ W m p.2.toNNReal p.1) := by
      have hcara : StronglyMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦ W m t.toNNReal ω) :=
        stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (fun ω ↦ (hW.continuous_path m ω).comp continuous_real_toNNReal)
          (fun t ↦ (measurable_eval_cylindricalBrownian hW m t.toNNReal).stronglyMeasurable)
      exact hcara.measurable.comp (measurable_snd.prodMk measurable_fst)
    rw [memLp_two_iff_integrable_sq hmeas_prod.aestronglyMeasurable]
    have h1 (t : ℝ) : MemLp (fun ω ↦ W m t.toNNReal ω) 2 P :=
      ((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval _).memLp
        (memLp_id_gaussianReal 2)
    refine (integrable_prod_iff' (μ := P) (ν := ν)
      (f := fun p ↦ W m p.2.toNNReal p.1 ^ 2)
      (hmeas_prod.pow_const 2).aestronglyMeasurable).mpr
      ⟨.of_forall fun t ↦ (h1 t).integrable_sq, ?_⟩
    have hdom : Integrable (fun _ : ℝ ↦ T) ν := integrable_const T
    refine hdom.mono'
      (hmeas_prod.pow_const 2).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm_sq : (fun ω : Ω ↦ ‖W m t.toNNReal ω ^ 2‖) =
        fun ω ↦ W m t.toNNReal ω * W m t.toNNReal ω := by
      ext ω
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    change ‖∫ ω : Ω, ‖W m t.toNNReal ω ^ 2‖ ∂P‖ ≤ T
    rw [hnorm_sq, Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_self_nonneg _)]
    have hbm := (hW.isBrownianReal m).toIsPreBrownianReal
    have hcov : ∫ ω, W m t.toNNReal ω * W m t.toNNReal ω ∂P = (t.toNNReal : ℝ) := by
      have hc := covariance_eq_sub (h1 t) (h1 t)
      rw [hbm.covariance_eval, min_self, hbm.integral_eval] at hc
      dsimp only [Pi.mul_apply] at hc
      linarith
    rw [hcov, Real.coe_toNNReal t ht.1.le]
    exact ht.2
  have hind_memLp {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf_cont : Continuous f)
      {Z : Ω × ℝ → ℝ} (hZ : MemLp Z 2 μ) :
      MemLp (fun p : Ω × ℝ ↦ if p.2 ∈ Ioc a b then f p.2 * Z p else 0) 2 μ := by
    have hmeas_ind : Measurable (fun p : Ω × ℝ ↦ if p.2 ∈ Ioc a b then f p.2 else 0) :=
      Measurable.ite (measurable_snd measurableSet_Ioc) (hf_cont.measurable.comp measurable_snd)
        measurable_const
    let C : ℝ := sSup (|f| '' Icc a b)
    have hC_nn : 0 ≤ C :=
      (abs_nonneg (f a)).trans (le_csSup (isCompact_Icc.image hf_cont.abs).bddAbove
        ⟨a, left_mem_Icc.mpr hab, rfl⟩)
    have hmul_eq : (fun p : Ω × ℝ ↦ if p.2 ∈ Ioc a b then f p.2 * Z p else 0) =
        fun p ↦ (if p.2 ∈ Ioc a b then f p.2 else 0) * Z p := by
      ext p; split_ifs <;> simp
    rw [hmul_eq]
    refine (hZ.norm.const_mul C).mono' (hmeas_ind.aestronglyMeasurable.mul hZ.aestronglyMeasurable)
      (.of_forall fun p ↦ ?_)
    change ‖(if p.2 ∈ Ioc a b then f p.2 else 0) * Z p‖ ≤ C * ‖Z p‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    split_ifs with hp
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact le_csSup (isCompact_Icc.image hf_cont.abs).bddAbove ⟨p.2, Ioc_subset_Icc_self hp, rfl⟩
    · simp [mul_nonneg hC_nn (abs_nonneg _)]
  have hae_ioc : ∀ᵐ p : Ω × ℝ ∂μ, p.2 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hcond_eq : ∀ᵐ p ∂μ, gridCondEulerDiff W M k t_grid σ p.2 p.1 =
      ∑ j ∈ range k, if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
        (∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal p.1 - W m (t_grid i).toNNReal p.1)) +
        ∑ m ∈ range M, σ (t_grid j) m *
          (((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
            (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1))
      else 0 := by
    filter_upwards [hae_ioc] with p hp
    have hp_grid : p.2 ∈ Ioc (t_grid 0) (t_grid k) := by rwa [ht0, htk]
    obtain ⟨j₀, hj₀_mem, hj₀_in, hj₀_uniq⟩ := existsUnique_grid_Ioc ht_strict hp_grid
    rw [Finset.sum_eq_single j₀, ite_eq_left_iff.mpr fun h ↦ absurd hj₀_in h]
    · exact gridCondEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ (mem_range.mp hj₀_mem)
        (Ioc_subset_Icc_self hj₀_in) p.1
    · intro j hj hjj₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj₀_uniq j hj hjj₀)
    · intro hnot; exact absurd hj₀_mem hnot
  have hdiff_eq : ∀ᵐ p ∂μ,
      gridEulerDiff W M k t_grid σ p.2 p.1 - gridCondEulerDiff W M k t_grid σ p.2 p.1 =
      ∑ j ∈ range k, if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
        ∑ m ∈ range M, σ (t_grid j) m *
          ((W m p.2.toNNReal p.1 - W m (t_grid j).toNNReal p.1) -
            ((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
              (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1))
      else 0 := by
    filter_upwards [hae_ioc] with p hp
    have hp_grid : p.2 ∈ Ioc (t_grid 0) (t_grid k) := by rwa [ht0, htk]
    obtain ⟨j₀, hj₀_mem, hj₀_in, hj₀_uniq⟩ := existsUnique_grid_Ioc ht_strict hp_grid
    rw [Finset.sum_eq_single j₀, ite_eq_left_iff.mpr fun h ↦ absurd hj₀_in h,
      gridEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ (mem_range.mp hj₀_mem)
        (Ioc_subset_Icc_self hj₀_in) p.1,
      gridCondEulerDiff_eq_sum_of_mem_Icc W M k ht_strict σ (mem_range.mp hj₀_mem)
        (Ioc_subset_Icc_self hj₀_in) p.1,
      add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun m _ ↦ by ring
    · intro j hj hjj₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (hj₀_uniq j hj hjj₀)
    · intro hnot; exact absurd hj₀_mem hnot
  refine ⟨?_, ?_⟩
  · refine (memLp_finset_sum_aux (range k) fun j hj ↦ ?_).ae_eq (Filter.EventuallyEq.symm hcond_eq)
    have hj_lt : j < k := mem_range.mp hj
    have hle : t_grid j ≤ t_grid (j + 1) :=
      ht_strict.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
    have h1 : MemLp (fun p : Ω × ℝ ↦
        ∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
          (W m (t_grid (i + 1)).toNNReal p.1 - W m (t_grid i).toNNReal p.1)) 2 μ :=
      memLp_finset_sum_aux _ fun i _ ↦ memLp_finset_sum_aux _ fun m _ ↦
        ((hW_memLp m _).sub (hW_memLp m _)).const_mul _
    have h2 : MemLp (fun p : Ω × ℝ ↦
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1)) 2 μ :=
      memLp_finset_sum_aux _ fun m _ ↦ ((hW_memLp m _).sub (hW_memLp m _)).const_mul _
    have hpart1 := hind_memLp hle (fun _ ↦ (1 : ℝ)) continuous_const h1
    have hpart2 := hind_memLp hle (fun t ↦ (t - t_grid j) / (t_grid (j + 1) - t_grid j))
      ((continuous_id.sub continuous_const).div_const _) h2
    have hsum_eq : (fun p : Ω × ℝ ↦
        if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
          (∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
            (W m (t_grid (i + 1)).toNNReal p.1 - W m (t_grid i).toNNReal p.1)) +
          ∑ m ∈ range M, σ (t_grid j) m *
            (((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
              (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1))
        else 0) =
        fun p : Ω × ℝ ↦
          (if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
            (1 : ℝ) * (∑ i ∈ range j, ∑ m ∈ range M, σ (t_grid i) m *
              (W m (t_grid (i + 1)).toNNReal p.1 - W m (t_grid i).toNNReal p.1)) else 0) +
          (if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
            ((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
              (∑ m ∈ range M, σ (t_grid j) m *
                (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1)) else 0) := by
      ext p
      split_ifs
      · rw [one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      · simp
    rw [hsum_eq]
    exact hpart1.add hpart2
  · refine (memLp_finset_sum_aux (range k) fun j hj ↦ ?_).ae_eq (Filter.EventuallyEq.symm hdiff_eq)
    have hj_lt : j < k := mem_range.mp hj
    have hle : t_grid j ≤ t_grid (j + 1) :=
      ht_strict.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)
    have ha : MemLp (fun p : Ω × ℝ ↦
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m p.2.toNNReal p.1 - W m (t_grid j).toNNReal p.1)) 2 μ :=
      memLp_finset_sum_aux _ fun m _ ↦ ((hW_path_memLp m).sub (hW_memLp m _)).const_mul _
    have hb : MemLp (fun p : Ω × ℝ ↦
        ∑ m ∈ range M, σ (t_grid j) m *
          (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1)) 2 μ :=
      memLp_finset_sum_aux _ fun m _ ↦ ((hW_memLp m _).sub (hW_memLp m _)).const_mul _
    have hparta := hind_memLp hle (fun _ ↦ (1 : ℝ)) continuous_const ha
    have hpartb := hind_memLp hle (fun t ↦ (t - t_grid j) / (t_grid (j + 1) - t_grid j))
      ((continuous_id.sub continuous_const).div_const _) hb
    have hsub_eq : (fun p : Ω × ℝ ↦
        if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
          ∑ m ∈ range M, σ (t_grid j) m *
            ((W m p.2.toNNReal p.1 - W m (t_grid j).toNNReal p.1) -
              ((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
                (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1))
        else 0) =
        fun p : Ω × ℝ ↦
          (if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
            (1 : ℝ) * (∑ m ∈ range M, σ (t_grid j) m *
              (W m p.2.toNNReal p.1 - W m (t_grid j).toNNReal p.1)) else 0) -
          (if p.2 ∈ Ioc (t_grid j) (t_grid (j + 1)) then
            ((p.2 - t_grid j) / (t_grid (j + 1) - t_grid j)) *
              (∑ m ∈ range M, σ (t_grid j) m *
                (W m (t_grid (j + 1)).toNNReal p.1 - W m (t_grid j).toNNReal p.1)) else 0) := by
      ext p
      split_ifs
      · rw [one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      · simp
    rw [hsub_eq]
    exact hparta.sub hpartb

end BridgeIndependence

end Papers.arxiv_2303_13171
