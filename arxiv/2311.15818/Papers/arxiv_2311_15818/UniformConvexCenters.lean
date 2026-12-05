module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2311_15818.Defs

/-!
# Restricted Weighted Chebyshev Centers in $C_b(T, X)$

This module formalizes **Theorem 3.1** (`main.tex` lines 463–465) of Das and Paul
(`arXiv:2311.15818v2`): for a uniformly convex Banach space `X` and any topological space `T`,
the Banach space `T →ᵇ X` ($C_b(T, X)$) has the weighted Chebyshev center property (`wrcp`) for
all nonempty closed bounded subsets and nonnegative bounded weights.

## Main declarations

* `theorem_3_1`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.1 (lines 463–465): `theorem_3_1`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators BoundedContinuousFunction NNReal

namespace Papers.arxiv_2311_15818

section Theorem31

private noncomputable def cutoffWeight (a s : ℝ) : ℝ :=
  if s ≤ a then 1 else if s ≤ 2 * a then 3 / 2 - s / (2 * a) else a / s

private lemma continuous_cutoffWeight {a : ℝ} (ha : 0 < a) : Continuous (cutoffWeight a) := by
  let f₁ : ℝ → ℝ := fun s ↦ if s ≤ a then 1 else 3 / 2 - s / (2 * a)
  have hf₁ : Continuous f₁ :=
    Continuous.if (fun s hs ↦ by
      have hsa : s = a := by
        change s ∈ frontier (Set.Iic a) at hs
        rwa [frontier_Iic, Set.mem_singleton_iff] at hs
      subst hsa; field_simp; norm_num)
      continuous_const (continuous_const.sub (continuous_id.div_const (2 * a)))
  let f₂ : ℝ → ℝ := fun s ↦ a / max (2 * a) s
  have hf₂ : Continuous f₂ :=
    continuous_const.div (continuous_const.max continuous_id) fun s ↦
      (lt_of_lt_of_le (by positivity) (le_max_left (2 * a) s)).ne'
  have h123 : Continuous (fun s : ℝ ↦ if s ≤ 2 * a then f₁ s else f₂ s) :=
    Continuous.if (fun s hs ↦ by
      have hs2 : s = 2 * a := by
        change s ∈ frontier (Set.Iic (2 * a)) at hs
        rwa [frontier_Iic, Set.mem_singleton_iff] at hs
      subst hs2
      dsimp only [f₁, f₂]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)), max_self]
      field_simp; norm_num) hf₁ hf₂
  refine h123.congr fun s ↦ ?_
  dsimp only [cutoffWeight, f₁, f₂]
  by_cases h1 : s ≤ a <;> by_cases h2 : s ≤ 2 * a
  · simp [h1, h2]
  · exfalso; linarith
  · simp [h1, h2]
  · simp [h1, h2, max_eq_right (le_of_not_ge h2)]

private lemma cutoffWeight_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    0 ≤ cutoffWeight a s ∧ cutoffWeight a s ≤ 1 ∧ s * cutoffWeight a s ≤ 2 * a := by
  dsimp only [cutoffWeight]; split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl, by nlinarith⟩
  · push Not at h1
    have hdiv_le : s / (2 * a) ≤ 1 := (div_le_one (by positivity)).mpr h2
    have hdiv_ge : 1 / 2 ≤ s / (2 * a) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · push Not at h1 h2; have hs_pos : 0 < s := by linarith
    refine ⟨div_nonneg ha.le hs_pos.le, (div_le_one hs_pos).mpr (by linarith), ?_⟩
    rw [mul_div_cancel₀ _ hs_pos.ne']; linarith

private lemma uniform_convex_midpoint_drop {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {F : Type*} (ρ : F → ℝ) (_hρ : ∀ i, 0 ≤ ρ i)
    {R M ε : ℝ} (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε) :
    ∃ δ_cap > 0, ∃ η > 0, δ_cap ≤ 1 ∧ η ≤ R ∧ ∀ (x y : X) (z : F → X),
      (∀ i, ‖x - z i‖ ≤ M) → (∀ i, ‖y - z i‖ ≤ M) →
      (∀ i, ρ i * ‖x - z i‖ ≤ R + δ_cap) → (∀ i, ρ i * ‖y - z i‖ ≤ R + δ_cap) →
      ε ≤ ‖x - y‖ → ∀ i, ρ i * ‖((1 / 2 : ℝ) • (x + y)) - z i‖ ≤ R - η := by
  let α : ℝ := R * ε / (2 * M * (R + 1))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    exists_forall_closed_ball_dist_add_le_two_sub X (by positivity : 0 < α)
  let δ_cap : ℝ := min 1 (R * δ₀ / 4)
  have hδ_cap_pos : 0 < δ_cap := lt_min zero_lt_one (by positivity)
  have hδ_cap_le1 : δ_cap ≤ 1 := min_le_left 1 (R * δ₀ / 4)
  have hδ_cap_le4 : δ_cap ≤ R * δ₀ / 4 := min_le_right 1 (R * δ₀ / 4)
  refine ⟨δ_cap, hδ_cap_pos, min (R / 2) (R * δ₀ / 4), lt_min (half_pos hR) (by positivity),
    hδ_cap_le1, (min_le_left _ _).trans (by linarith), fun x y z hxM hyM hxR hyR hxy i ↦ ?_⟩
  by_cases hρi : ρ i ≤ R / (2 * M)
  · have hmid_M : ‖((1 / 2 : ℝ) • (x + y)) - z i‖ ≤ M := by
      have heq : ((1 / 2 : ℝ) • (x + y)) - z i =
          (1 / 2 : ℝ) • (x - z i) + (1 / 2 : ℝ) • (y - z i) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hxM i, hyM i]
    calc ρ i * ‖((1 / 2 : ℝ) • (x + y)) - z i‖
        ≤ (R / (2 * M)) * M := mul_le_mul hρi hmid_M (norm_nonneg _) (by positivity)
      _ = R / 2 := by field_simp
      _ ≤ R - min (R / 2) (R * δ₀ / 4) := by linarith [min_le_left (R / 2) (R * δ₀ / 4)]
  · push Not at hρi
    have hρi_pos : 0 < ρ i := lt_trans (by positivity) hρi
    let c : ℝ := ρ i / (R + δ_cap)
    have hc_pos : 0 < c := div_pos hρi_pos (by linarith)
    let u : X := c • (x - z i); let v : X := c • (y - z i)
    have hu_le : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_one (by linarith [hR, hδ_cap_pos] : (0 : ℝ) < R + δ_cap)]
      exact hxR i
    have hv_le : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_one (by linarith [hR, hδ_cap_pos] : (0 : ℝ) < R + δ_cap)]
      exact hyR i
    have huv_ge : α ≤ ‖u - v‖ := by
      have huv_eq : u - v = c • (x - y) := by dsimp only [u, v]; module
      rw [huv_eq, norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp only [c, α]
      have hdiv_le : (R / (2 * M)) / (R + 1) ≤ (R / (2 * M)) / (R + δ_cap) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc R * ε / (2 * M * (R + 1)) = (R / (2 * M)) / (R + 1) * ε := by field_simp
        _ ≤ (R / (2 * M)) / (R + δ_cap) * ε := mul_le_mul_of_nonneg_right hdiv_le hε.le
        _ ≤ (ρ i / (R + δ_cap)) * ‖x - y‖ :=
            mul_le_mul (div_le_div_of_nonneg_right hρi.le (by positivity)) hxy hε.le (by positivity)
    have hmid_eq : ((1 / 2 : ℝ) • (x + y)) - z i = (1 / (2 * c)) • (u + v) := by
      dsimp only [u, v]
      rw [← smul_add, smul_smul, show (1 / (2 * c)) * c = (1 / 2 : ℝ) by field_simp]
      module
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul_c : ρ i * (1 / (2 * c) * ‖u + v‖) = (R + δ_cap) / 2 * ‖u + v‖ := by
      dsimp only [c]; field_simp
    rw [hmul_c]
    have hstep1 : (R + δ_cap) / 2 * ‖u + v‖ ≤ (R + δ_cap) / 2 * (2 - δ₀) :=
      mul_le_mul_of_nonneg_left (hδ₀ hu_le hv_le huv_ge)
        (by linarith [hR, hδ_cap_pos] : (0 : ℝ) ≤ (R + δ_cap) / 2)
    have hstep2 : (R + δ_cap) / 2 * (2 - δ₀) ≤ R - R * δ₀ / 4 := by
      nlinarith
    exact (hstep1.trans hstep2).trans (by linarith [min_le_right (R / 2) (R * δ₀ / 4)])

/-- **Theorem 3.1** (`main.tex` lines 463–465, Amir 1978 Theorem 2): For a uniformly convex Banach
space `X` and any topological space `T`, the Banach space `T →ᵇ X` (`C_b(T, X)`) admits weighted
Chebyshev centers for every nonempty closed bounded subset and every nonnegative bounded weight. -/
theorem theorem_3_1 {T X : Type*} [TopologicalSpace T] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [UniformConvexSpace X] [CompleteSpace X] :
    HasRestrictedWeightedChebyshevProp (Set.univ : Set (T →ᵇ X))
      (nonemptyClosedBoundedSubsets (T →ᵇ X)) := by
  intro F hF ρ hρ
  rcases mem_nonemptyClosedBoundedSubsets_iff.mp hF with ⟨⟨f_any, hf_any⟩, _, hF_bdd⟩
  let f₀ : F := ⟨f_any, hf_any⟩
  have hbdd_univ : BddBelow ((fun g : T →ᵇ X ↦ weightedRadius ρ g) '' Set.univ) :=
    bddBelow_radiusFun_image_of_isMonotoneRadiusFun Set.univ (isMonotoneRadiusFun_weightedSupFun hρ)
  set R : ℝ := restrictedWeightedRadius Set.univ ρ
  have hR_nonneg : 0 ≤ R := le_restrictedRadius ⟨0, Set.mem_univ _⟩ fun g _ ↦
    weightedSupFun_nonneg hρ (distProfile_nonneg g F)
  by_cases hρ_zero : ∀ f : F, ρ f = 0
  · refine ⟨0, Set.mem_univ _,
      le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ 0))⟩
    refine le_restrictedRadius ⟨0, Set.mem_univ _⟩ fun g _ ↦ ?_
    have h0 : radiusFun F (weightedSupFun F ρ) 0 = 0 := by
      rw [radiusFun_def]
      refine le_antisymm ?_ (weightedSupFun_nonneg hρ (distProfile_nonneg 0 F))
      rw [weightedSupFun_le_iff ⟨f_any, hf_any⟩]; intro f; simp [hρ_zero f]
    rw [h0, radiusFun_def]
    exact weightedSupFun_nonneg hρ (distProfile_nonneg g F)
  · push Not at hρ_zero; obtain ⟨f₁, hf₁_pos⟩ := hρ_zero
    have hf₁_pos' : 0 < ρ f₁ := lt_of_le_of_ne (hρ f₁) (Ne.symm hf₁_pos)
    have hex_approx : ∀ δ : ℝ, 0 < δ → ∃ g : T →ᵇ X, weightedRadius ρ g ≤ R + δ := fun δ hδ ↦ by
      have hlt : sInf ((fun g : T →ᵇ X ↦ radiusFun F (weightedSupFun F ρ) g) '' Set.univ) <
          R + δ := by
        simpa [R, restrictedWeightedRadius_def, restrictedRadius_def] using
          lt_add_of_pos_right R hδ
      obtain ⟨_, ⟨g, _, rfl⟩, hg⟩ := exists_lt_of_csInf_lt
        (Set.Nonempty.image _ ⟨0, Set.mem_univ _⟩) hlt
      exact ⟨g, hg.le⟩
    have hcont : Continuous (fun g : T →ᵇ X ↦ weightedRadius ρ g) :=
      continuous_radiusFun (continuous_weightedSupFun ρ) hF_bdd
    rcases hR_nonneg.eq_or_lt with hR0 | hR_pos
    · have ht_lim : Tendsto (fun n : ℕ ↦ Classical.choose (hex_approx (1 / (n + 1 : ℝ))
          (by positivity))) atTop (𝓝 f₁.1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (ρ f₁))
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        have hgn := Classical.choose_spec (hex_approx (1 / (n + 1 : ℝ)) (by positivity))
        have hmul : ρ f₁ * ‖Classical.choose (hex_approx (1 / (n + 1 : ℝ)) (by positivity)) -
            f₁.1‖ ≤ 1 / (n + 1 : ℝ) := by
          linarith [((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hgn) f₁, hR0]
        rw [le_div_iff₀ hf₁_pos', mul_comm]
        simpa [one_div] using hmul
      have h_rhs : Tendsto (fun n : ℕ ↦ R + 1 / (n + 1 : ℝ)) atTop (𝓝 R) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ⟨f₁.1, Set.mem_univ _, le_antisymm
        (le_of_tendsto_of_tendsto ((hcont.tendsto f₁.1).comp ht_lim) h_rhs
          (Eventually.of_forall fun n ↦
            Classical.choose_spec (hex_approx (1 / (n + 1 : ℝ)) (by positivity))))
        (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ f₁.1))⟩
    · obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hF_bdd
      let M : ℝ := (R + 1) / ρ f₁ + max D 0 + 1; have hM : 0 < M := by positivity
      have hbound_M : ∀ (g : T →ᵇ X), weightedRadius ρ g ≤ R + 1 →
          ∀ (t : T) (f : F), ‖g t - f.1 t‖ ≤ M := fun g hg t f ↦ by
        have hgf₁ : ‖g - f₁.1‖ ≤ (R + 1) / ρ f₁ := by
          rw [le_div_iff₀ hf₁_pos', mul_comm]
          exact ((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hg) f₁
        calc ‖g t - f.1 t‖ ≤ ‖g - f.1‖ := BoundedContinuousFunction.norm_coe_le_norm (g - f.1) t
          _ = ‖(g - f₁.1) + (f₁.1 - f.1)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖g - f₁.1‖ + ‖f₁.1 - f.1‖ := norm_add_le _ _
          _ ≤ M := by
              have := (by simpa [dist_eq_norm] using hD f₁.2 f.2 : ‖f₁.1 - f.1‖ ≤ D)
              dsimp only [M]; linarith [le_max_left D 0]
      let step_data : ∀ m : ℕ,
          {p : ℝ × ℝ × ℝ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.1 ≤ 1 ∧ p.2.2 ≤ R} :=
        fun m ↦
          let hex := uniform_convex_midpoint_drop (X := X) (fun f : F ↦ ρ f) hρ hR_pos hM
            (by positivity : 0 < (2⁻¹ : ℝ) ^ (m + 1))
          let δ_cap := Classical.choose hex
          let η := Classical.choose (Classical.choose_spec hex).2
          ⟨(min δ_cap (2 * ((2⁻¹ : ℝ) ^ (m + 1) / (2 * M)) * η), δ_cap, η),
            lt_min (Classical.choose_spec hex).1
              (by have := (Classical.choose_spec (Classical.choose_spec hex).2).1; positivity),
            (Classical.choose_spec hex).1,
            (Classical.choose_spec (Classical.choose_spec hex).2).1,
            (Classical.choose_spec (Classical.choose_spec hex).2).2.1,
            (Classical.choose_spec (Classical.choose_spec hex).2).2.2.1⟩
      let δ : ℕ → ℝ := Nat.rec (step_data 0).1.1 fun m prev ↦ min prev (step_data (m + 1)).1.1
      have hδ_pos : ∀ m, 0 < δ m := Nat.rec (step_data 0).2.1 fun m ih ↦
        lt_min ih (step_data (m + 1)).2.1
      have hδ_antitone : ∀ m, δ (m + 1) ≤ δ m := fun m ↦ min_le_left _ _
      have hδ_le_raw : ∀ m, δ m ≤ (step_data m).1.1 := Nat.rec le_rfl fun m _ ↦ min_le_right _ _
      let advance : ∀ (m : ℕ) (h : T →ᵇ X), weightedRadius ρ h ≤ R + δ m →
          {h' : T →ᵇ X // ‖h' - h‖ ≤ (2⁻¹ : ℝ) ^ m ∧ weightedRadius ρ h' ≤ R + δ (m + 1)} := by
        intro m h hh
        let g : T →ᵇ X := Classical.choose (hex_approx (δ (m + 1)) (hδ_pos (m + 1)))
        have hg : weightedRadius ρ g ≤ R + δ (m + 1) :=
          Classical.choose_spec (hex_approx (δ (m + 1)) (hδ_pos (m + 1)))
        let a : ℝ := (2⁻¹ : ℝ) ^ (m + 1); have ha : 0 < a := by positivity
        let lam : T → ℝ := fun t ↦ cutoffWeight a ‖h t - g t‖
        let h' : T →ᵇ X := BoundedContinuousFunction.ofNormedAddCommGroup
          (fun t ↦ (1 - lam t) • h t + lam t • g t)
          (((continuous_const.sub ((continuous_cutoffWeight ha).comp
            (continuous_norm.comp (h.continuous.sub g.continuous)))).smul h.continuous).add
            (((continuous_cutoffWeight ha).comp
              (continuous_norm.comp (h.continuous.sub g.continuous))).smul g.continuous))
          (‖h‖ + ‖g‖) fun t ↦ by
            obtain ⟨h0, h1, _⟩ := cutoffWeight_bounds ha (norm_nonneg (h t - g t))
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
            nlinarith [h.norm_coe_le_norm t, g.norm_coe_le_norm t, norm_nonneg h, norm_nonneg g]
        refine ⟨h', ?_, ?_⟩
        · rw [BoundedContinuousFunction.norm_le (by positivity)]; intro t
          rw [FunLike.coe_sub, Pi.sub_apply]
          have hdiff : h' t - h t = lam t • (g t - h t) := by
            change ((1 - lam t) • h t + lam t • g t) - h t = lam t • (g t - h t); module
          obtain ⟨h0, _, hmul_le⟩ := cutoffWeight_bounds ha (norm_nonneg (h t - g t))
          rw [hdiff, norm_smul, Real.norm_of_nonneg h0, mul_comm, norm_sub_rev (g t) (h t)]
          exact hmul_le.trans_eq (by dsimp only [a]; rw [pow_succ]; ring)
        · rw [weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ]; intro f
          by_cases hρf0 : ρ f = 0
          · simp [hρf0]; linarith [hR_nonneg, hδ_pos (m + 1)]
          · have hρf_pos : 0 < ρ f := lt_of_le_of_ne (hρ f) (Ne.symm hρf0)
            rw [mul_comm, ← le_div_iff₀ hρf_pos]
            rw [BoundedContinuousFunction.norm_le (div_nonneg
              (add_nonneg hR_nonneg (hδ_pos (m + 1)).le) hρf_pos.le)]
            intro t
            rw [le_div_iff₀ hρf_pos, mul_comm]
            change ρ f * ‖h' t - f.1 t‖ ≤ R + δ (m + 1)
            have hh_cap : weightedRadius ρ h ≤ R + (step_data m).1.2.1 :=
              hh.trans (add_le_add_right ((hδ_le_raw m).trans (min_le_left _ _)) R)
            have hg_cap : weightedRadius ρ g ≤ R + (step_data m).1.2.1 :=
              hg.trans (add_le_add_right
                (((hδ_antitone m).trans (hδ_le_raw m)).trans (min_le_left _ _)) R)
            have hh1 : weightedRadius ρ h ≤ R + 1 :=
              hh_cap.trans (by linarith [(step_data m).2.2.2.2.1])
            have hg1 : weightedRadius ρ g ≤ R + 1 :=
              hg_cap.trans (by linarith [(step_data m).2.2.2.2.1])
            by_cases hs : ‖h t - g t‖ ≤ a
            · have hh't : h' t = g t := by
                change (1 - lam t) • h t + lam t • g t = g t
                have hlam1 : lam t = 1 := by dsimp only [lam, cutoffWeight]; simp [hs]
                rw [hlam1]; module
              rw [hh't]
              exact (mul_le_mul_of_nonneg_left ((g - f.1).norm_coe_le_norm t) (hρ f)).trans
                (((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hg) f)
            · push Not at hs
              have hmid := (Classical.choose_spec
                (Classical.choose_spec
                  (uniform_convex_midpoint_drop (X := X) (fun f : F ↦ ρ f)
                    hρ hR_pos hM ha)).2).2.2.2
                (h t) (g t) (fun f' : F ↦ f'.1 t) (hbound_M h hh1 t) (hbound_M g hg1 t)
                (fun f' : F ↦
                  (mul_le_mul_of_nonneg_left ((h - f'.1).norm_coe_le_norm t) (hρ f')).trans
                    (((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hh_cap) f'))
                (fun f' : F ↦
                  (mul_le_mul_of_nonneg_left ((g - f'.1).norm_coe_le_norm t) (hρ f')).trans
                    (((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hg_cap) f')) hs.le f
              have hhf_le : ρ f * ‖h t - f.1 t‖ ≤ R + δ m :=
                (mul_le_mul_of_nonneg_left ((h - f.1).norm_coe_le_norm t) (hρ f)).trans
                  (((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hh) f)
              have hgf_le : ρ f * ‖g t - f.1 t‖ ≤ R + δ (m + 1) :=
                (mul_le_mul_of_nonneg_left ((g - f.1).norm_coe_le_norm t) (hρ f)).trans
                  (((weightedRadius_le_iff ⟨f_any, hf_any⟩ hF_bdd ρ).mp hg) f)
              obtain ⟨h0, h1, _⟩ := cutoffWeight_bounds ha (norm_nonneg (h t - g t))
              have hη_nonneg : 0 ≤ (step_data m).1.2.2 := (step_data m).2.2.2.1.le
              rcases le_total (lam t) (1 / 2) with hlam_le | hlam_ge
              · have hdecomp : h' t - f.1 t = (1 - 2 * lam t) • (h t - f.1 t) +
                    (2 * lam t) • (((1 / 2 : ℝ) • (h t + g t)) - f.1 t) := by
                  change ((1 - lam t) • h t + lam t • g t) - f.1 t = _; module
                have hnorm_tri : ‖h' t - f.1 t‖ ≤ (1 - 2 * lam t) * ‖h t - f.1 t‖ +
                    (2 * lam t) * ‖((1 / 2 : ℝ) • (h t + g t)) - f.1 t‖ := by
                  rw [hdecomp]; refine (norm_add_le _ _).trans ?_
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg (by linarith)]
                have hlam_ge_θ : a / (2 * M) ≤ lam t := by
                  dsimp only [lam, cutoffWeight]
                  split_ifs with hs1 hs2
                  · exact absurd hs1 (not_le.mpr hs)
                  · have haM : a ≤ M := by
                      calc a = (2⁻¹ : ℝ) ^ (m + 1) := rfl
                        _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
                        _ ≤ M := by
                            dsimp only [M]
                            linarith [le_max_right D 0, show (0 : ℝ) ≤ (R + 1) / ρ f₁ by positivity]
                    have hdiv1 : a / (2 * M) ≤ 1 / 2 := by
                      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
                    have hdiv2 : ‖h t - g t‖ / (2 * a) ≤ 1 := (div_le_one (by positivity)).mpr hs2
                    linarith
                  · refine div_le_div_of_nonneg_left ha.le (lt_trans ha hs) ?_
                    calc ‖h t - g t‖ ≤ ‖h t - f₀.1 t‖ + ‖f₀.1 t - g t‖ :=
                          norm_sub_le_norm_sub_add_norm_sub _ _ _
                      _ = ‖h t - f₀.1 t‖ + ‖g t - f₀.1 t‖ := by rw [norm_sub_rev (f₀.1 t)]
                      _ ≤ 2 * M := by linarith [hbound_M h hh1 t f₀, hbound_M g hg1 t f₀]
                have hδ_le_prod : δ m ≤ 2 * (a / (2 * M)) * (step_data m).1.2.2 :=
                  (hδ_le_raw m).trans (min_le_right _ _)
                have hδ_nonneg : 0 ≤ δ m := (hδ_pos m).le
                calc ρ f * ‖h' t - f.1 t‖
                    ≤ (1 - 2 * lam t) * (ρ f * ‖h t - f.1 t‖) +
                        (2 * lam t) * (ρ f * ‖((1 / 2 : ℝ) • (h t + g t)) - f.1 t‖) := by
                          nlinarith [hρ f]
                  _ ≤ (1 - 2 * lam t) * (R + δ m) +
                        (2 * lam t) * (R - (step_data m).1.2.2) := by nlinarith
                  _ ≤ R + δ m - 2 * (a / (2 * M)) * (step_data m).1.2.2 := by nlinarith
                  _ ≤ R + δ (m + 1) := by linarith [hδ_pos (m + 1)]
              · have hdecomp : h' t - f.1 t = (2 * lam t - 1) • (g t - f.1 t) +
                    (2 * (1 - lam t)) • (((1 / 2 : ℝ) • (h t + g t)) - f.1 t) := by
                  change ((1 - lam t) • h t + lam t • g t) - f.1 t = _; module
                have hnorm_tri : ‖h' t - f.1 t‖ ≤ (2 * lam t - 1) * ‖g t - f.1 t‖ +
                    (2 * (1 - lam t)) * ‖((1 / 2 : ℝ) • (h t + g t)) - f.1 t‖ := by
                  rw [hdecomp]; refine (norm_add_le _ _).trans ?_
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg (by linarith)]
                calc ρ f * ‖h' t - f.1 t‖
                    ≤ (2 * lam t - 1) * (ρ f * ‖g t - f.1 t‖) +
                        (2 * (1 - lam t)) * (ρ f * ‖((1 / 2 : ℝ) • (h t + g t)) - f.1 t‖) := by
                          nlinarith [hρ f]
                  _ ≤ (2 * lam t - 1) * (R + δ (m + 1)) +
                        (2 * (1 - lam t)) * (R - (step_data m).1.2.2) := by nlinarith
                  _ ≤ R + δ (m + 1) := by nlinarith [hδ_pos (m + 1)]
      let seq : ∀ m : ℕ, {h : T →ᵇ X // weightedRadius ρ h ≤ R + δ m} :=
        Nat.rec ⟨Classical.choose (hex_approx (δ 0) (hδ_pos 0)),
          Classical.choose_spec (hex_approx (δ 0) (hδ_pos 0))⟩
          fun m prev ↦ ⟨(advance m prev.1 prev.2).1, (advance m prev.1 prev.2).2.2⟩
      have hcauchy : CauchySeq (fun m : ℕ ↦ (seq m).1) :=
        cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun m ↦ by
          rw [dist_eq_norm, norm_sub_rev, one_mul, one_div]
          simpa only [seq, inv_pow] using (advance m (seq m).1 (seq m).2).2.1
      obtain ⟨h_lim, hh_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
        have hp : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        have h_upper : Tendsto (fun m : ℕ ↦ 2 * ((2⁻¹ : ℝ) ^ (m + 1) / (2 * M)) * R)
            atTop (𝓝 0) := by
          simpa using ((hp.div_const (2 * M)).const_mul 2).mul_const R
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
          (fun m ↦ (hδ_pos m).le) fun m ↦ ?_
        have hη_le_R : (step_data m).1.2.2 ≤ R := (step_data m).2.2.2.2.2
        exact (hδ_le_raw m).trans ((min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left hη_le_R (by positivity)))
      have h_rhs : Tendsto (fun m : ℕ ↦ R + δ m) atTop (𝓝 R) := by
        simpa using tendsto_const_nhds.add hδ_tendsto
      exact ⟨h_lim, Set.mem_univ _, le_antisymm
        (le_of_tendsto_of_tendsto ((hcont.tendsto h_lim).comp hh_lim) h_rhs
          (Eventually.of_forall fun m ↦ (seq m).2))
        (restrictedRadius_le_radiusFun hbdd_univ (Set.mem_univ h_lim))⟩

end Theorem31

end Papers.arxiv_2311_15818

end
