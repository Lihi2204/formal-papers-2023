module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteApprox

/-!
# Cylinder Comparison Bounds (Lemma 8), Ball Scale Bounds (Lemma 9), and Theorem 10

This module formalizes the cylinder and ball measure comparison inequalities and the discrete
$A$-computability theorem of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Lemma 8**:
   `sierpinskiMeasure_iUnion_cylinders_le` and `sierpinskiApproxMeasure_le_iUnion_cylinders`.
2. **Lemma 9**:
   `sierpinskiMeasure_closedBall_ge_approx` and
   `exists_approxRadius_sierpinskiMeasure_closedBall_le`.
3. **Theorem 10 and Remark 11 ($A$-computability of $C^s(S)$)**:
   `discreteCenteredCandidates`, `discreteCenteredApprox` ($C_k$), `discreteCenteredScaleFactor`
   ($K_k$), `discreteCenteredLowerBound` ($C_k^{\inf}$), `discreteCenteredUpperBound`
   ($C_k^{\sup}$), `discreteCentered_bounds`, and `tendsto_discreteCenteredApprox`.

## Main declarations

- `sierpinskiMeasure_iUnion_cylinders_le`, `sierpinskiApproxMeasure_le_iUnion_cylinders`.
- `sierpinskiMeasure_closedBall_ge_approx`,
  `exists_approxRadius_sierpinskiMeasure_closedBall_le`.
- `discreteCenteredCandidates`, `discreteCenteredCandidates_nonempty`, `discreteCenteredApprox`,
  `exists_discreteCenteredMinimizer`, `discreteCenteredScaleFactor`,
  `discreteCenteredLowerBound`, `discreteCenteredUpperBound`, `discreteCentered_bounds`,
  `tendsto_discreteCenteredApprox`.

## Source correspondence

- Lemma 8: comparison of $\mu^*$ and $\mu_k$ on unions of
  $k$-cylinders and hitting cylinders.
- Lemma 9: upper and lower discrete ball bounds
  at scale $2^{-k}$.
- Theorem 10 and Remark 11: explicit error bounds $C_k^{\inf} \le C^s(S) \le
  C_k^{\sup}$ for $k \ge 4$ and algorithmic convergence $C_k \to C^s(S)$.

## Formalization Notes

None in Lemma 8, Lemma 9, Theorem 10, or Remark 11.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

/-! ### Lemma 8: Comparison of $\mu^*$ and $\mu_k$ on Unions of Cylinders -/

section DiscreteBoundsSection

/-- Lemma 8 (i): for any collection $\{S_i : i \in I\}$ of
$k$-cylinders ($k \ge 1$), $\mu^*\!\left(\bigcup_{i \in I} S_i\right) \le
\mu_k\!\left(\bigcup_{i \in I} S_i\right)$. -/
theorem sierpinskiMeasure_iUnion_cylinders_le {k : ℕ} (hk : 1 ≤ k)
    (I : Finset (Fin k → Fin 3)) :
    sierpinskiMeasure (⋃ f ∈ I, sierpinskiCylinder (List.ofFn f)) ≤
      sierpinskiApproxMeasure k (⋃ f ∈ I, sierpinskiCylinder (List.ofFn f)) := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ f ∈ I, sierpinskiCylinder (List.ofFn f)
  rw [sierpinskiMeasure_iUnion_cylinders_eq I, sierpinskiApproxMeasure_apply_set hk U,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  refine mul_le_mul_right ?_ (ENNReal.ofReal ((1 / 3 : ℝ) ^ k))
  rw [ENNReal.ofReal_natCast]
  norm_cast
  rw [Finset.filter_congr_decidable]
  let W_U := (sierpinskiWordsFinset k).filter fun u ↦
    if hu : u ≠ [] then cylinderTip u hu ∈ U else False
  let tip : Word (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ if hu : u ≠ [] then cylinderTip u hu else sierpinskiVertex 0
  let V := sierpinskiApproxFinset k |>.filter fun x ↦ x ∈ U
  have hmaps : Set.MapsTo tip (W_U : Set (Word (Fin 3))) (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu
    simp only [W_U, V, Finset.coe_filter, Set.mem_ofPred_eq] at hu ⊢
    have hw_ne : u ≠ [] := by
      intro h0; have := mem_sierpinskiWordsFinset_iff.mp hu.1; rw [h0] at this; simp at this; omega
    simp only [tip, dite_eq_left_of_eq_true (eq_true hw_ne)] at hu ⊢
    exact ⟨cylinderTip_mem_sierpinskiApproxSet hk hu.1, hu.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := tip) (t := V) hmaps]
  have hI_bound : I.card ≤ ∑ x ∈ V, (if x ∈ sierpinskiApproxSet 1 then 1 else 2) := by
    let tipFn : (Fin k → Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun f ↦ cylinderTip (List.ofFn f)
        (by intro h0; have := congr_arg List.length h0; simp at this; omega)
    have hmapsI : Set.MapsTo tipFn (I : Set (Fin k → Fin 3))
        (V : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro f hf
      simp only [V, Finset.mem_coe, Finset.mem_filter]
      have hfW : List.ofFn f ∈ sierpinskiWordsFinset k :=
        mem_sierpinskiWordsFinset_iff.mpr (by simp)
      refine ⟨cylinderTip_mem_sierpinskiApproxSet hk hfW, ?_⟩
      exact mem_iUnion₂.mpr ⟨f, hf, cylinderTip_mem_sierpinskiCylinder _ _⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := tipFn) (t := V) hmapsI]
    refine Finset.sum_le_sum fun x hxV ↦ ?_
    have hxA : x ∈ sierpinskiApproxSet k := (Finset.mem_filter.mp hxV).1
    have hinj_fib : Set.InjOn (fun f : Fin k → Fin 3 ↦ List.ofFn f)
        ((I.filter fun f ↦ tipFn f = x) : Set (Fin k → Fin 3)) :=
      fun _ _ _ _ h ↦ List.ofFn_injective h
    calc (I.filter fun f ↦ tipFn f = x).card
        = ((I.filter fun f ↦ tipFn f = x).image (fun f ↦ List.ofFn f)).card :=
          (Finset.card_image_of_injOn hinj_fib).symm
      _ ≤ ((sierpinskiWordsFinset k).filter fun u ↦
            if hu : u ≠ [] then cylinderTip u hu = x else False).card := by
          refine Finset.card_le_card fun u hu ↦ ?_
          rcases Finset.mem_image.mp hu with ⟨f, hf, rfl⟩
          rw [Finset.mem_filter] at hf ⊢
          have hne : (List.ofFn f : Word (Fin 3)) ≠ [] := by
            intro h0; have := congr_arg List.length h0; simp at this; omega
          refine ⟨mem_sierpinskiWordsFinset_iff.mpr (by simp), ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          exact hf.2
      _ = if x ∈ sierpinskiApproxSet 1 then 1 else 2 := by
          rcases Nat.eq_or_lt_of_le hk with rfl | hk2
          · have hx1 : x ∈ sierpinskiApproxSet 1 := hxA
            simp only [hx1, ↓reduceIte]
            rw [sierpinskiApproxSet_one] at hx1
            rcases hx1 with ⟨i, rfl⟩
            have hW1 : sierpinskiWordsFinset 1 =
                (Finset.univ : Finset (Fin 3)).image fun a ↦ [a] := by
              ext u; simp only [mem_sierpinskiWordsFinset_iff, Finset.mem_univ, true_and,
                Finset.mem_image]
              constructor
              · intro hu; rcases u with _ | ⟨a, _ | _⟩ <;> simp at hu; exact ⟨a, rfl⟩
              · rintro ⟨a, rfl⟩; simp
            rw [hW1, Finset.filter_image,
              Finset.card_image_of_injOn (fun a _ b _ h ↦ (List.cons.inj h).1)]
            have hfilt1 : ((Finset.univ : Finset (Fin 3)).filter fun a ↦
                if hu : ([a] : Word (Fin 3)) ≠ [] then cylinderTip [a] hu = sierpinskiVertex i
                else False) = {i} := by
              ext a; simp [cylinderTip_def, injective_sierpinskiVertex.eq_iff]
            rw [hfilt1]; simp
          · have hcnt := count_cylinderTip_eq_of_mem_approxSet hk2 hxA
            rw [Finset.filter_congr_decidable] at hcnt
            rw [hcnt]
  refine hI_bound.trans (Finset.sum_le_sum fun x hxV ↦ ?_)
  have hxA : x ∈ sierpinskiApproxSet k := (Finset.mem_filter.mp hxV).1
  have hxU : x ∈ U := (Finset.mem_filter.mp hxV).2
  have hfib_eq : (W_U.filter fun u ↦ tip u = x).card =
      ((sierpinskiWordsFinset k).filter fun u ↦
        if hu : u ≠ [] then cylinderTip u hu = x else False).card := by
    congr 1; ext u
    simp only [W_U, tip, Finset.mem_filter]
    constructor
    · rintro ⟨⟨huW, _⟩, htip⟩
      have hw_ne : u ≠ [] := by
        intro h0; have := mem_sierpinskiWordsFinset_iff.mp huW; rw [h0] at this; simp at this; omega
      rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at htip ⊢; exact ⟨huW, htip⟩
    · rintro ⟨huW, htip⟩
      have hw_ne : u ≠ [] := by
        intro h0; have := mem_sierpinskiWordsFinset_iff.mp huW; rw [h0] at this; simp at this; omega
      rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at htip
      refine ⟨⟨huW, ?_⟩, ?_⟩ <;> simp [hw_ne, htip, hxU]
  rw [hfib_eq]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hx1 : x ∈ sierpinskiApproxSet 1 := hxA
    simp only [hx1, ↓reduceIte]
    rw [sierpinskiApproxSet_one] at hx1
    rcases hx1 with ⟨i, rfl⟩
    have hW1 : sierpinskiWordsFinset 1 =
        (Finset.univ : Finset (Fin 3)).image fun a ↦ [a] := by
      ext u; simp only [mem_sierpinskiWordsFinset_iff, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu; rcases u with _ | ⟨a, _ | _⟩ <;> simp at hu; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; simp
    rw [hW1, Finset.filter_image,
      Finset.card_image_of_injOn (fun a _ b _ h ↦ (List.cons.inj h).1)]
    have hfilt1 : ((Finset.univ : Finset (Fin 3)).filter fun a ↦
        if hu : ([a] : Word (Fin 3)) ≠ [] then cylinderTip [a] hu = sierpinskiVertex i
        else False) = {i} := by
      ext a; simp [cylinderTip_def, injective_sierpinskiVertex.eq_iff]
    rw [hfilt1]; simp
  · have hcnt := count_cylinderTip_eq_of_mem_approxSet hk2 hxA
    rw [Finset.filter_congr_decidable] at hcnt
    rw [hcnt]

/-- Lemma 8 (ii): for any set $A \subseteq S$ and $k \ge 1$, if
$I := \{i \in M^k : S_i \cap A \neq \emptyset\}$, then
$\mu_k(A) \le \mu^*\!\left(\bigcup_{i \in I} S_i\right)$. -/
theorem sierpinskiApproxMeasure_le_iUnion_cylinders {k : ℕ} (hk : 1 ≤ k)
    (A : Set (EuclideanSpace ℝ (Fin 2)))
    (I : Finset (Fin k → Fin 3))
    (hI : ∀ f : Fin k → Fin 3,
      (sierpinskiCylinder (List.ofFn f) ∩ A).Nonempty → f ∈ I) :
    sierpinskiApproxMeasure k A ≤
      sierpinskiMeasure (⋃ f ∈ I, sierpinskiCylinder (List.ofFn f)) := by
  classical
  rw [sierpinskiApproxMeasure_apply_set hk A, sierpinskiMeasure_iUnion_cylinders_eq I,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
  refine mul_le_mul_left ?_ (ENNReal.ofReal ((1 / 3 : ℝ) ^ k))
  rw [ENNReal.ofReal_natCast]
  norm_cast
  rw [Finset.filter_congr_decidable]
  let W_A := (sierpinskiWordsFinset k).filter fun u ↦
    if hu : u ≠ [] then cylinderTip u hu ∈ A else False
  let fnOf : Word (Fin 3) → (Fin k → Fin 3) :=
    fun u i ↦ u.getD i.1 0
  have hmaps : Set.MapsTo fnOf (W_A : Set (Word (Fin 3))) (I : Set (Fin k → Fin 3)) := by
    intro u hu
    simp only [W_A, Finset.coe_filter, Set.mem_ofPred_eq] at hu ⊢
    have hw_len : u.length = k := mem_sierpinskiWordsFinset_iff.mp hu.1
    have hw_ne : u ≠ [] := by intro h0; rw [h0] at hw_len; simp at hw_len; omega
    rw [dite_eq_left_of_eq_true (eq_true hw_ne)] at hu
    have hofFn : List.ofFn (fnOf u) = u := by
      apply List.ext_getElem (by simp [hw_len])
      intro idx h1 h2
      simp [fnOf, List.getD_eq_getElem?_getD, h2]
    refine hI (fnOf u) ⟨cylinderTip u hw_ne, ?_, hu.2⟩
    rw [hofFn]
    exact cylinderTip_mem_sierpinskiCylinder u hw_ne
  refine Finset.card_le_card_of_injOn fnOf hmaps ?_
  intro u₁ hu₁ u₂ hu₂ heq
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hu₁ hu₂
  have h1 : u₁.length = k := mem_sierpinskiWordsFinset_iff.mp hu₁.1
  have h2 : u₂.length = k := mem_sierpinskiWordsFinset_iff.mp hu₂.1
  apply List.ext_getElem (h1.trans h2.symm)
  intro idx hidx1 hidx2
  have hidx_k : idx < k := h1 ▸ hidx1
  have hget := congr_fun heq ⟨idx, hidx_k⟩
  simpa [fnOf, List.getD_eq_getElem?_getD, hidx1, hidx2] using hget

/-! ### Lemma 9: Upper and Lower Discrete Ball Bounds at Scale $2^{-k}$ -/

/-- Lemma 9 (i): for every $k \ge 1$, $x \in \mathbb{R}^2$, and
$d > 2^{-k}$, $\mu_k(B(x, d - 2^{-k})) \le \mu^*(B(x, d))$. -/
theorem sierpinskiMeasure_closedBall_ge_approx {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : (1 / 2 : ℝ) ^ k < d) :
    sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k)) ≤
      sierpinskiMeasure (Metric.closedBall x d) := by
  classical
  have hsub_pos : 0 < d - (1 / 2 : ℝ) ^ k := sub_pos.mpr hd
  let H_k : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
    (sierpinskiCylinder (List.ofFn f) ∩ Metric.closedBall x (d - (1 / 2 : ℝ) ^ k)).Nonempty
  have hH_sub : (⋃ f ∈ H_k, sierpinskiCylinder (List.ofFn f)) ⊆ Metric.closedBall x d := by
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨f, hf, hyf⟩
    obtain ⟨z, hzf, hzb⟩ := (Finset.mem_filter.mp hf).2
    rw [Metric.mem_closedBall] at hzb ⊢
    have hzx_lt : dist z x < d := by
      linarith [hsub_pos, show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
    have hyz : dist y z ≤ (1 / 2 : ℝ) ^ k := by
      have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hzf hyf
      simpa using h1
    linarith [dist_triangle y z x, hzx_lt]
  calc sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k))
      ≤ sierpinskiMeasure (⋃ f ∈ H_k, sierpinskiCylinder (List.ofFn f)) :=
        sierpinskiApproxMeasure_le_iUnion_cylinders hk _ H_k fun f hf ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
    _ ≤ sierpinskiMeasure (Metric.closedBall x d) := measure_mono hH_sub

/-- Lemma 9 (ii): if $k \ge 1$, $d > 2^{-k}$, $S \nsubseteq B(x, d)$, and
$B(x, d) \cap A_k \neq \emptyset$, then there exists $y_k \in A_k$ such that
$d - 2^{-k} \le |y_k - x| \le d + 2^{-k}$ and
$\mu^*(B(x, d)) \le \mu_k(B(x, |y_k - x|))$. -/
theorem exists_approxRadius_sierpinskiMeasure_closedBall_le {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : (1 / 2 : ℝ) ^ k < d)
    (hnot_sub : ¬ sierpinskiGasket ⊆ Metric.closedBall x d)
    (hnonempty : (Metric.closedBall x d ∩ sierpinskiApproxSet k).Nonempty) :
    ∃ y_k ∈ sierpinskiApproxSet k,
      d - (1 / 2 : ℝ) ^ k ≤ dist y_k x ∧
      dist y_k x ≤ d + (1 / 2 : ℝ) ^ k ∧
      sierpinskiMeasure (Metric.closedBall x d) ≤
        sierpinskiApproxMeasure k (Metric.closedBall x (dist y_k x)) := by
  classical
  let I_k : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
    (Metric.closedBall x d ∩ sierpinskiCylinder (List.ofFn f)).Nonempty
  let G_k : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
    (Metric.sphere x d ∩ sierpinskiCylinder (List.ofFn f)).Nonempty
  have hGk_ne : G_k.Nonempty := by
    by_contra hG_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hG_empty
    have hno_sph : ∀ z ∈ sierpinskiGasket, z ∉ Metric.sphere x d := by
      intro z hzS hzsph
      rw [sierpinskiGasket_eq_iUnion_length k] at hzS
      rcases mem_iUnion₂.mp hzS with ⟨w, hw, hzw⟩
      let f : Fin k → Fin 3 := fun i ↦ w[i.1]'(hw ▸ i.2)
      have hf_eq : List.ofFn f = w := by
        apply List.ext_getElem (by simp [hw]); intro i hi1 hi2; simp [f]
      have hfG : f ∈ G_k := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f, ⟨z, hzsph, hf_eq ▸ hzw⟩⟩
      rw [hG_empty] at hfG
      exact Finset.notMem_empty f hfG
    have hcov : sierpinskiGasket ⊆ Metric.ball x d ∪ (Metric.closedBall x d)ᶜ := by
      intro z hzS
      by_cases hzb : z ∈ Metric.closedBall x d
      · refine Or.inl ?_
        have hne_sph : dist z x ≠ d := fun h ↦ hno_sph z hzS (Metric.mem_sphere.mpr h)
        exact Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hzb) hne_sph)
      · exact Or.inr hzb
    have hne1 : (sierpinskiGasket ∩ Metric.ball x d).Nonempty := by
      obtain ⟨z₀, hz₀B, hz₀A⟩ := hnonempty
      have hz₀S := sierpinskiApproxSet_subset_sierpinskiGasket hk hz₀A
      have hne_sph : dist z₀ x ≠ d := fun h ↦ hno_sph z₀ hz₀S (Metric.mem_sphere.mpr h)
      exact ⟨z₀, hz₀S, Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hz₀B) hne_sph)⟩
    have hne2 : (sierpinskiGasket ∩ (Metric.closedBall x d)ᶜ).Nonempty := by
      rcases Set.not_subset.mp hnot_sub with ⟨z₁, hz₁S, hz₁nB⟩
      exact ⟨z₁, hz₁S, hz₁nB⟩
    obtain ⟨w, hwS, hwb, hwcb⟩ := isConnected_sierpinskiGasket.isPreconnected
      (Metric.ball x d) (Metric.closedBall x d)ᶜ Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl hcov hne1 hne2
    exact hwcb (Metric.ball_subset_closedBall hwb)
  obtain ⟨f_g, hf_gG⟩ := hGk_ne
  obtain ⟨z_g, hz_g_sph, hz_g_cyl⟩ := (Finset.mem_filter.mp hf_gG).2
  have hf_gI : f_g ∈ I_k := Finset.mem_filter.mpr
    ⟨Finset.mem_univ f_g, ⟨z_g, Metric.sphere_subset_closedBall hz_g_sph, hz_g_cyl⟩⟩
  have hfg_ne : (List.ofFn f_g : Word (Fin 3)) ≠ [] := by
    intro h0; have := congr_arg List.length h0; simp at this; omega
  let y_g := cylinderTip (List.ofFn f_g) hfg_ne
  have hyg_A : y_g ∈ sierpinskiApproxSet k := cylinderTip_mem_sierpinskiApproxSet hk
    (mem_sierpinskiWordsFinset_iff.mpr (by simp))
  have hyg_cyl : y_g ∈ sierpinskiCylinder (List.ofFn f_g) :=
    cylinderTip_mem_sierpinskiCylinder _ hfg_ne
  have hyg_dist : d - (1 / 2 : ℝ) ^ k ≤ dist y_g x := by
    have hzg_x : dist z_g x = d := Metric.mem_sphere.mp hz_g_sph
    have hyz : dist y_g z_g ≤ (1 / 2 : ℝ) ^ k := by
      have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hz_g_cyl hyg_cyl
      simpa using h1
    linarith [dist_triangle z_g y_g x, dist_comm y_g z_g]
  let V_k := (sierpinskiApproxFinset k).filter fun y ↦
    y ∈ ⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)
  have hyg_Vk : y_g ∈ V_k :=
    Finset.mem_filter.mpr ⟨hyg_A, mem_iUnion₂.mpr ⟨f_g, hf_gI, hyg_cyl⟩⟩
  obtain ⟨y_k, hyk_Vk, hyk_max⟩ := Finset.exists_max_image V_k (fun y ↦ dist y x) ⟨y_g, hyg_Vk⟩
  have hyk_A : y_k ∈ sierpinskiApproxSet k := (Finset.mem_filter.mp hyk_Vk).1
  have hyk_U : y_k ∈ ⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f) := (Finset.mem_filter.mp hyk_Vk).2
  refine ⟨y_k, hyk_A, hyg_dist.trans (hyk_max y_g hyg_Vk), ?_, ?_⟩
  · rcases mem_iUnion₂.mp hyk_U with ⟨f, hfI, hykf⟩
    obtain ⟨z, hzb, hzf⟩ := (Finset.mem_filter.mp hfI).2
    rw [Metric.mem_closedBall] at hzb
    have hyz : dist y_k z ≤ (1 / 2 : ℝ) ^ k := by
      have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hzf hykf
      simpa using h1
    linarith [dist_triangle y_k z x]
  · have hB_sub : Metric.closedBall x d ⊆
        sierpinskiGasketᶜ ∪ ⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f) := by
      intro z hzb
      by_cases hzS : z ∈ sierpinskiGasket
      · refine Or.inr ?_
        rw [sierpinskiGasket_eq_iUnion_length k] at hzS
        rcases mem_iUnion₂.mp hzS with ⟨w, hw, hzw⟩
        let f : Fin k → Fin 3 := fun i ↦ w[i.1]'(hw ▸ i.2)
        have hf_eq : List.ofFn f = w := by
          apply List.ext_getElem (by simp [hw]); intro i hi1 hi2; simp [f]
        have hfI : f ∈ I_k := Finset.mem_filter.mpr
          ⟨Finset.mem_univ f, ⟨z, hzb, hf_eq ▸ hzw⟩⟩
        exact mem_iUnion₂.mpr ⟨f, hfI, hf_eq ▸ hzw⟩
      · exact Or.inl hzS
    have hU_inter_sub : (⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) ∩ sierpinskiApproxSet k ⊆
        Metric.closedBall x (dist y_k x) := by
      rintro y ⟨hyU, hyA⟩
      rw [Metric.mem_closedBall]
      exact hyk_max y (Finset.mem_filter.mpr ⟨hyA, hyU⟩)
    calc sierpinskiMeasure (Metric.closedBall x d)
        ≤ sierpinskiMeasure (sierpinskiGasketᶜ ∪ ⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) :=
          measure_mono hB_sub
      _ ≤ sierpinskiMeasure sierpinskiGasketᶜ +
            sierpinskiMeasure (⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) :=
          measure_union_le _ _
      _ = sierpinskiMeasure (⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) := by
          rw [sierpinskiMeasure_sierpinskiGasket_compl, zero_add]
      _ ≤ sierpinskiApproxMeasure k (⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) :=
          sierpinskiMeasure_iUnion_cylinders_le hk I_k
      _ = sierpinskiApproxMeasure k
            ((⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) ∩ sierpinskiApproxSet k) :=
          (sierpinskiApproxMeasure_inter_approxSet hk _).symm
      _ ≤ sierpinskiApproxMeasure k (Metric.closedBall x (dist y_k x)) :=
          measure_mono hU_inter_sub

/-! ### Theorem 10 and Remark 11: $A$-Computability of $C^s(S)$ -/

/-- Finite candidate set of pairs $(x, d)$ at stage $k$:
$x \in A_k \cap S_{01}$ and $d = |y - x|$ with $y \in A_k$ and
$\frac{\sqrt{3}}{16} \le d \le \frac{\sqrt{3}}{8} + 2^{1-k}$. -/
@[expose]
noncomputable def discreteCenteredCandidates (k : ℕ) :
    Finset ((EuclideanSpace ℝ (Fin 2)) × ℝ) :=
  ((@Finset.filter _ (fun x ↦ x ∈ sierpinskiCylinder [0, 1]) (Classical.decPred _)
      (sierpinskiApproxFinset k) ×ˢ
      sierpinskiApproxFinset k).image (fun p ↦ (p.1, dist p.2 p.1))).filter fun q ↦
    Real.sqrt 3 / 16 ≤ q.2 ∧ q.2 ≤ Real.sqrt 3 / 8 + (1 / 2 : ℝ) ^ (k - 1)

lemma discreteCenteredCandidates_def (k : ℕ) :
    discreteCenteredCandidates k =
      ((@Finset.filter _ (fun x ↦ x ∈ sierpinskiCylinder [0, 1]) (Classical.decPred _)
          (sierpinskiApproxFinset k) ×ˢ
          sierpinskiApproxFinset k).image (fun p ↦ (p.1, dist p.2 p.1))).filter fun q ↦
        Real.sqrt 3 / 16 ≤ q.2 ∧ q.2 ≤ Real.sqrt 3 / 8 + (1 / 2 : ℝ) ^ (k - 1) := rfl

private lemma cylinderTip_three_mem_approxSet {k : ℕ} (hk : 3 ≤ k) (a b c : Fin 3) :
    wordMap sierpinskiSim [a, b] (sierpinskiVertex c) ∈ sierpinskiApproxFinset k := by
  have htip : cylinderTip [a, b, c] (by simp) =
      wordMap sierpinskiSim [a, b] (sierpinskiVertex c) := by
    simp [cylinderTip_def]
  have h3 := cylinderTip_mem_sierpinskiApproxSet (by norm_num : 1 ≤ 3)
    (mem_sierpinskiWordsFinset_iff (w := [a, b, c]).mpr rfl)
  rw [htip] at h3
  exact Finset.mem_coe.mp (sierpinskiApproxSet_mono (by norm_num : 1 ≤ 3) (by omega : 3 ≤ k) h3)

private lemma cylinderTip_four_mem_approxSet {k : ℕ} (hk : 4 ≤ k) (a b c d : Fin 3) :
    wordMap sierpinskiSim [a, b, c] (sierpinskiVertex d) ∈ sierpinskiApproxFinset k := by
  have htip : cylinderTip [a, b, c, d] (by simp) =
      wordMap sierpinskiSim [a, b, c] (sierpinskiVertex d) := by
    simp [cylinderTip_def]
  have h4 := cylinderTip_mem_sierpinskiApproxSet (by norm_num : 1 ≤ 4)
    (mem_sierpinskiWordsFinset_iff (w := [a, b, c, d]).mpr rfl)
  rw [htip] at h4
  exact Finset.mem_coe.mp (sierpinskiApproxSet_mono (by norm_num : 1 ≤ 4) (by omega : 4 ≤ k) h4)

/-- For every $k \ge 4$, the discrete candidate set is nonempty (witnessed by
$x = f_{01}(z_0) \in A_3 \cap S_{01} \subseteq A_k \cap S_{01}$ and
$y = f_{010}(z_2) \in A_4 \subseteq A_k$ at distance $d = 1/8$). -/
theorem discreteCenteredCandidates_nonempty {k : ℕ} (hk : 4 ≤ k) :
    (discreteCenteredCandidates k).Nonempty := by
  classical
  let x₀ := wordMap sierpinskiSim [0, 1] (sierpinskiVertex 0)
  let y₀ := wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 2)
  have hx₀A : x₀ ∈ sierpinskiApproxFinset k := cylinderTip_three_mem_approxSet (by omega) 0 1 0
  have hx₀_cyl : x₀ ∈ sierpinskiCylinder [0, 1] := by
    rw [sierpinskiCylinder_eq_image_wordMap]
    exact ⟨sierpinskiVertex 0, sierpinskiVertex_mem_sierpinskiGasket 0, rfl⟩
  have hy₀A : y₀ ∈ sierpinskiApproxFinset k := cylinderTip_four_mem_approxSet hk 0 1 0 2
  have hdist : dist y₀ x₀ = 1 / 8 := by
    have hx₀_eq : x₀ = wordMap sierpinskiSim [0, 1, 0] (sierpinskiVertex 0) := by
      simp only [x₀, wordMap_cons, wordMap_nil, Function.comp_apply, id_eq,
        sierpinskiSim_vertex_self]
    rw [hx₀_eq, dist_wordMap_sierpinskiSim, dist_sierpinskiVertex_of_ne (by decide)]
    norm_num
  have hsq3_lo : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsq3_hi : Real.sqrt 3 < 2 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(x₀, dist y₀ x₀), ?_⟩
  simp only [discreteCenteredCandidates, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  refine ⟨⟨(x₀, y₀), ⟨⟨hx₀A, hx₀_cyl⟩, hy₀A⟩, rfl⟩, ?_⟩
  rw [hdist]
  constructor <;> linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) by positivity]

/-- Discrete approximation $C_k$ of $C^s(S)$ at iteration $k$:
$C_k = \min \{(\theta_{\mu_k}^s(x, d))^{-1} : (x, d) \in \text{candidates}_k\}$. -/
@[expose]
noncomputable def discreteCenteredApprox (k : ℕ) : ℝ :=
  if h : (discreteCenteredCandidates k).Nonempty then
    (discreteCenteredCandidates k).inf' h fun q ↦
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim q.1 q.2)⁻¹).toReal
  else 0

lemma discreteCenteredApprox_def (k : ℕ) :
    discreteCenteredApprox k =
      if h : (discreteCenteredCandidates k).Nonempty then
        (discreteCenteredCandidates k).inf' h fun q ↦
          ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim q.1 q.2)⁻¹).toReal
      else 0 := rfl

/-- Every $k \ge 4$ admits a candidate pair $(x_k, d_k)$ minimizing $C_k$. -/
theorem exists_discreteCenteredMinimizer {k : ℕ} (hk : 4 ≤ k) :
    ∃ (x_k : EuclideanSpace ℝ (Fin 2)) (d_k : ℝ),
      (x_k, d_k) ∈ discreteCenteredCandidates k ∧
        ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x_k d_k)⁻¹).toReal =
          discreteCenteredApprox k := by
  have hne := discreteCenteredCandidates_nonempty hk
  obtain ⟨⟨x_k, d_k⟩, hmem, hmin⟩ := Finset.exists_mem_eq_inf' hne fun q ↦
    ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim q.1 q.2)⁻¹).toReal
  refine ⟨x_k, d_k, hmem, ?_⟩
  simp only [discreteCenteredApprox, dite_eq_left_of_eq_true (eq_true hne), hmin]

/-- Lower scaling factor $K_k = \left(1 + \frac{2^{5-k}}{\sqrt{3}}\right)^{-s}$. -/
@[expose]
noncomputable def discreteCenteredScaleFactor (k : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ (-sierpinskiDim)

lemma discreteCenteredScaleFactor_def (k : ℕ) :
    discreteCenteredScaleFactor k =
      (1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ (-sierpinskiDim) := rfl

/-- Lower bound $C_k^{\inf} = K_k C_k$. -/
@[expose]
noncomputable def discreteCenteredLowerBound (k : ℕ) : ℝ :=
  discreteCenteredScaleFactor k * discreteCenteredApprox k

lemma discreteCenteredLowerBound_def (k : ℕ) :
    discreteCenteredLowerBound k = discreteCenteredScaleFactor k * discreteCenteredApprox k := rfl

/-- Upper bound $C_k^{\sup} = \frac{(2 d_k)^s}{\mu_k(B(x_k, d_k - 2^{-k}))}$. -/
@[expose]
noncomputable def discreteCenteredUpperBound (k : ℕ)
    (x_k : EuclideanSpace ℝ (Fin 2)) (d_k : ℝ) : ℝ :=
  (2 * d_k) ^ sierpinskiDim /
    (sierpinskiApproxMeasure k (Metric.closedBall x_k (d_k - (1 / 2 : ℝ) ^ k))).toReal

lemma discreteCenteredUpperBound_def (k : ℕ) (x_k : EuclideanSpace ℝ (Fin 2)) (d_k : ℝ) :
    discreteCenteredUpperBound k x_k d_k =
      (2 * d_k) ^ sierpinskiDim /
        (sierpinskiApproxMeasure k (Metric.closedBall x_k (d_k - (1 / 2 : ℝ) ^ k))).toReal := rfl

private lemma inv_closedBallDensity_approx_eq_div {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) :
    ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x d)⁻¹).toReal =
      (2 * d) ^ sierpinskiDim / (sierpinskiApproxMeasure k (Metric.closedBall x d)).toReal := by
  have h2d_pos : ENNReal.ofReal (2 * d) ^ sierpinskiDim ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hmeas_ne_top : sierpinskiApproxMeasure k (Metric.closedBall x d) ≠ ⊤ := by
    have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
      isProbabilityMeasure_sierpinskiApproxMeasure hk
    exact measure_ne_top _ _
  rw [closedBallDensity_def, ENNReal.inv_div (Or.inr hmeas_ne_top) (Or.inl h2d_pos),
    ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Theorem 10 (Eq. (24)): for every $k \ge 4$ and
every ball $B(x_k, d_k)$ minimizing $C_k$,
$C_k^{\inf} \le C^s(S) \le C_k^{\sup}$. -/
theorem discreteCentered_bounds {k : ℕ} (hk : 4 ≤ k)
    {x_k : EuclideanSpace ℝ (Fin 2)} {d_k : ℝ}
    (hmin_mem : (x_k, d_k) ∈ discreteCenteredCandidates k)
    (hmin_val :
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x_k d_k)⁻¹).toReal =
        discreteCenteredApprox k) :
    discreteCenteredLowerBound k ≤
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ∧
      (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        discreteCenteredUpperBound k x_k d_k := by
  classical
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lo : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsq3_hi : Real.sqrt 3 < 2 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
    isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
  simp only [discreteCenteredCandidates, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product] at hmin_mem
  obtain ⟨⟨⟨x_k', y_k'⟩, ⟨⟨hxkA, hxk01⟩, _⟩, hp_eq⟩, hdk_lo, hdk_hi⟩ := hmin_mem
  have hx_eq : x_k' = x_k := (Prod.mk.inj hp_eq).1
  subst hx_eq
  have hxkS : x_k' ∈ sierpinskiGasket :=
    sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ k) hxkA
  have hdk_pos : 0 < d_k := by linarith
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 16 := by norm_num
  have hdk_sub_pos : (1 / 2 : ℝ) ^ k < d_k := by linarith
  constructor
  · -- Lower bound $C_k^{\inf} \le C^s(S)$
    obtain ⟨x, d, hx01, hd_Icc, _, hCs_eq⟩ :=
      exists_isMinOn_centeredHausdorffMeasure_sierpinskiGasket
    have hxS : x ∈ sierpinskiGasket := sierpinskiCylinder_subset_sierpinskiGasket [0, 1] hx01
    have hd_pos : 0 < d := by linarith [hd_Icc.1]
    have hex_yk : ∃ y_k ∈ sierpinskiApproxSet k,
        y_k ∈ sierpinskiCylinder [0, 1] ∧ dist y_k x ≤ (1 / 2 : ℝ) ^ k := by
      let corners : Finset (EuclideanSpace ℝ (Fin 2)) :=
        {wordMap sierpinskiSim [0, 1] (sierpinskiVertex 0),
         wordMap sierpinskiSim [0, 1] (sierpinskiVertex 1),
         wordMap sierpinskiSim [0, 1] (sierpinskiVertex 2)}
      by_cases hcorner : x ∈ corners
      · refine ⟨x, ?_, hx01, by simp⟩
        simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hcorner
        rcases hcorner with rfl | rfl | rfl
        · exact cylinderTip_three_mem_approxSet (by omega) 0 1 0
        · exact cylinderTip_three_mem_approxSet (by omega) 0 1 1
        · exact cylinderTip_three_mem_approxSet (by omega) 0 1 2
      · have hx_decomp := hxS
        rw [sierpinskiGasket_eq_iUnion_length k] at hx_decomp
        rcases mem_iUnion₂.mp hx_decomp with ⟨w, hw, hxw⟩
        have hw_ne : w ≠ [] := by intro h0; rw [h0] at hw; simp at hw; omega
        let y_k := cylinderTip w hw_ne
        have hykA : y_k ∈ sierpinskiApproxSet k :=
          cylinderTip_mem_sierpinskiApproxSet (by omega : 1 ≤ k)
            (mem_sierpinskiWordsFinset_iff.mpr hw)
        have hyk_cyl : y_k ∈ sierpinskiCylinder w := cylinderTip_mem_sierpinskiCylinder w hw_ne
        have hyx_dist : dist y_k x ≤ (1 / 2 : ℝ) ^ k := by
          have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hxw hyk_cyl
          simpa [hw] using h1
        have hw2 : w.take 2 = [0, 1] := by
          have hpref : w = w.take 2 ++ w.drop 2 := (List.take_append_drop 2 w).symm
          have hx_take : x ∈ sierpinskiCylinder (w.take 2) := by
            rw [hpref] at hxw
            exact sierpinskiCylinder_append_subset (w.take 2) (w.drop 2) hxw
          rcases w with _ | ⟨a, _ | ⟨b, w'⟩⟩
          · simp at hw; omega
          · simp at hw; omega
          · simp only [List.take_succ_cons, List.take_zero] at hx_take ⊢
            by_cases h_ab : ([a, b] : Word (Fin 3)) = [0, 1]
            · exact h_ab
            · exfalso
              apply hcorner
              simp only [corners, Finset.mem_insert, Finset.mem_singleton]
              by_cases ha0 : a = 0
              · subst ha0
                have hb1 : b ≠ 1 := fun hb ↦ h_ab (by simp [hb])
                have hinter : x ∈ sierpinskiCylinder [0, 1] ∩ sierpinskiCylinder [0, b] :=
                  ⟨hx01, hx_take⟩
                have hcyl_01 : sierpinskiCylinder [0, 1] =
                    sierpinskiSim 0 '' sierpinskiCylinder [1] := sierpinskiCylinder_cons 0 [1]
                have hcyl_0b : sierpinskiCylinder [0, b] =
                    sierpinskiSim 0 '' sierpinskiCylinder [b] := sierpinskiCylinder_cons 0 [b]
                rw [hcyl_01, hcyl_0b, ← Set.image_inter (injective_sierpinskiSim 0),
                  sierpinskiCylinder_inter_eq_singleton (Ne.symm hb1), Set.image_singleton,
                  mem_singleton_iff] at hinter
                rcases fin3_eq_local b with rfl | rfl | rfl
                · exact Or.inl hinter
                · exact absurd rfl hb1
                · exact Or.inr (Or.inr hinter)
              · have hinter : x ∈ sierpinskiCylinder [0] ∩ sierpinskiCylinder [a] :=
                  ⟨sierpinskiCylinder_append_subset [0] [1] hx01,
                   sierpinskiCylinder_append_subset [a] [b] hx_take⟩
                rw [sierpinskiCylinder_inter_eq_singleton (Ne.symm ha0),
                  mem_singleton_iff] at hinter
                rcases fin3_eq_local a with rfl | rfl | rfl
                · exact absurd rfl ha0
                · refine Or.inr (Or.inl ?_)
                  rw [hinter]
                  simp only [wordMap_cons, wordMap_nil, Function.comp_apply, id_eq,
                    sierpinskiSim_vertex_self]
                · exfalso
                  have hx01' : sierpinskiSim 0 (sierpinskiVertex 2) ∈
                      sierpinskiSim 0 '' sierpinskiCylinder [1] := by
                    rw [← sierpinskiCylinder_cons, ← hinter]; exact hx01
                  rcases hx01' with ⟨z, hz1, hz_eq⟩
                  have hz2 : z = sierpinskiVertex 2 := injective_sierpinskiSim 0 hz_eq
                  subst hz2
                  have hz12 : sierpinskiVertex 2 ∈
                      sierpinskiCylinder [1] ∩ sierpinskiCylinder [2] := by
                    refine ⟨hz1, ?_⟩
                    rw [sierpinskiCylinder_singleton]
                    exact ⟨sierpinskiVertex 2, sierpinskiVertex_mem_sierpinskiGasket 2,
                      sierpinskiSim_vertex_self 2⟩
                  rw [sierpinskiCylinder_inter_eq_singleton (by decide : (1 : Fin 3) ≠ 2),
                    mem_singleton_iff] at hz12
                  have hdist21 := dist_sierpinskiVertex_of_ne (by decide : (2 : Fin 3) ≠ 1)
                  have hdist_half :
                      dist (sierpinskiSim 1 (sierpinskiVertex 2)) (sierpinskiVertex 1) = 1 / 2 := by
                    rw [← sierpinskiSim_vertex_self 1, dist_sierpinskiSim, hdist21]; norm_num
                  rw [← hz12, dist_comm] at hdist_half
                  linarith [dist_comm (sierpinskiVertex 2) (sierpinskiVertex 1)]
        have hpref : w = [0, 1] ++ w.drop 2 := by
          rw [← hw2]; exact (List.take_append_drop 2 w).symm
        rw [hpref] at hyk_cyl
        exact ⟨y_k, hykA, sierpinskiCylinder_append_subset [0, 1] (w.drop 2) hyk_cyl, hyx_dist⟩
    obtain ⟨y_k, hykA, hyk01, hyx_dist⟩ := hex_yk
    have hball_sub1 : Metric.closedBall x d ⊆ Metric.closedBall y_k (d + (1 / 2 : ℝ) ^ k) := by
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      linarith [dist_triangle z x y_k, dist_comm x y_k]
    have hnot_sub : ¬ sierpinskiGasket ⊆ Metric.closedBall y_k (d + (1 / 2 : ℝ) ^ k) := by
      intro hsub
      have h0 := Metric.mem_closedBall.mp (hsub (sierpinskiVertex_mem_sierpinskiGasket 0))
      have h1 := Metric.mem_closedBall.mp (hsub (sierpinskiVertex_mem_sierpinskiGasket 1))
      have h01 := dist_sierpinskiVertex_of_ne (by decide : (0 : Fin 3) ≠ 1)
      have htri := dist_triangle (sierpinskiVertex 0) y_k (sierpinskiVertex 1)
      have hcomm := dist_comm y_k (sierpinskiVertex 1)
      have hd_up : d + (1 / 2 : ℝ) ^ k < 1 / 2 := by linarith [hd_Icc.2]
      linarith
    have hnonempty :
        (Metric.closedBall y_k (d + (1 / 2 : ℝ) ^ k) ∩ sierpinskiApproxSet k).Nonempty :=
      ⟨y_k, Metric.mem_closedBall_self (by positivity), hykA⟩
    obtain ⟨z_k, hzkA, hdz_lo, hdz_hi, hmeas_le2⟩ :=
      exists_approxRadius_sierpinskiMeasure_closedBall_le (by omega : 1 ≤ k) y_k
        (by linarith) hnot_sub hnonempty
    let d_star := dist z_k y_k
    have hd_star_lo : d ≤ d_star := by dsimp [d_star]; linarith
    have hd_star_hi : d_star ≤ d + (1 / 2 : ℝ) ^ (k - 1) := by
      have hpow_add : (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
        rw [Nat.add_comm 1 m]
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
      dsimp [d_star]; linarith
    have hd_star_pos : 0 < d_star := lt_of_lt_of_le hd_pos hd_star_lo
    have hcand_mem : (y_k, d_star) ∈ discreteCenteredCandidates k := by
      simp only [discreteCenteredCandidates, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product]
      exact ⟨⟨(y_k, z_k), ⟨⟨hykA, hyk01⟩, hzkA⟩, rfl⟩,
        hd_Icc.1.trans hd_star_lo, hd_star_hi.trans (add_le_add_left hd_Icc.2 _)⟩
    have hCk_le : discreteCenteredApprox k ≤
        ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim y_k d_star)⁻¹).toReal := by
      have hne := discreteCenteredCandidates_nonempty hk
      simp only [discreteCenteredApprox, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.inf'_le _ hcand_mem
    have hmeas_chain : sierpinskiMeasure (Metric.closedBall x d) ≤
        sierpinskiApproxMeasure k (Metric.closedBall y_k d_star) :=
      (measure_mono hball_sub1).trans hmeas_le2
    have hmeas_x_pos : 0 < (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
      ENNReal.toReal_pos (sierpinskiMeasure_closedBall_pos hxS hd_pos).ne' (measure_ne_top _ _)
    have hmeas_chain_r : (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
        (sierpinskiApproxMeasure k (Metric.closedBall y_k d_star)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_chain
    have hCs_real : (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal =
        (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
      rw [hCs_eq, ← ofReal_invClosedBallDensityReal hxS hd_pos,
        ENNReal.toReal_ofReal (by
          rw [invClosedBallDensityReal_eq_div hd_pos]; positivity),
        invClosedBallDensityReal_eq_div hd_pos]
    have hratio_le : d_star / d ≤ 1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3) := by
      calc d_star / d ≤ (d + (1 / 2 : ℝ) ^ (k - 1)) / d :=
            div_le_div_of_nonneg_right hd_star_hi hd_pos.le
        _ = 1 + (1 / 2 : ℝ) ^ (k - 1) / d := by field_simp
        _ ≤ 1 + (1 / 2 : ℝ) ^ (k - 1) / (Real.sqrt 3 / 16) :=
            add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hd_Icc.1) 1
        _ = 1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3) := by field_simp
    have hrpow_ge : discreteCenteredScaleFactor k ≤ (d_star / d) ^ (-sierpinskiDim) := by
      dsimp [discreteCenteredScaleFactor]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hratio_le
        (neg_nonpos.mpr sierpinskiDim_pos.le)
    have hpow_rewrite : (2 * d) ^ sierpinskiDim =
        (d_star / d) ^ (-sierpinskiDim) * (2 * d_star) ^ sierpinskiDim := by
      have h2d : 2 * d = (d_star / d) ^ (-1 : ℝ) * (2 * d_star) := by
        rw [Real.rpow_neg_one, inv_div]; field_simp
      calc (2 * d) ^ sierpinskiDim
          = ((d_star / d) ^ (-1 : ℝ) * (2 * d_star)) ^ sierpinskiDim := by rw [h2d]
        _ = ((d_star / d) ^ (-1 : ℝ)) ^ sierpinskiDim * (2 * d_star) ^ sierpinskiDim :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (d_star / d) ^ ((-1 : ℝ) * sierpinskiDim) * (2 * d_star) ^ sierpinskiDim := by
            rw [← Real.rpow_mul (by positivity)]
        _ = (d_star / d) ^ (-sierpinskiDim) * (2 * d_star) ^ sierpinskiDim := by ring_nf
    have hCk_nn : 0 ≤ discreteCenteredApprox k := by
      have hne := discreteCenteredCandidates_nonempty hk
      simp only [discreteCenteredApprox, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.le_inf' hne _ fun _ _ ↦ ENNReal.toReal_nonneg
    rw [hCs_real]
    rw [inv_closedBallDensity_approx_eq_div (by omega : 1 ≤ k) y_k hd_star_pos] at hCk_le
    calc discreteCenteredLowerBound k
        = discreteCenteredScaleFactor k * discreteCenteredApprox k := rfl
      _ ≤ (d_star / d) ^ (-sierpinskiDim) *
            ((2 * d_star) ^ sierpinskiDim /
              (sierpinskiApproxMeasure k (Metric.closedBall y_k d_star)).toReal) :=
          mul_le_mul hrpow_ge hCk_le hCk_nn (Real.rpow_nonneg (by positivity) _)
      _ = (2 * d) ^ sierpinskiDim /
            (sierpinskiApproxMeasure k (Metric.closedBall y_k d_star)).toReal := by
          rw [hpow_rewrite, mul_div_assoc]
      _ ≤ (2 * d) ^ sierpinskiDim / (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
          div_le_div_of_nonneg_left (by positivity) hmeas_x_pos hmeas_chain_r
  · -- Upper bound $C^s(S) \le C_k^{\sup}$
    have hCs_le : (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal ≤
        invClosedBallDensityReal (x_k', d_k) := by
      have hle : centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
          (closedBallDensity sierpinskiMeasure sierpinskiDim x_k' d_k)⁻¹ := by
        rw [centeredHausdorffMeasure_sierpinskiGasket_eq_iInf_cylinder_zero_one]
        exact (iInf₂_le d_k hdk_pos).trans'
          (iInf_le (fun y : sierpinskiCylinder [0, 1] ↦ ⨅ r > (0 : ℝ),
            (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) ⟨x_k', hxk01⟩)
      exact ENNReal.toReal_mono
        (ofReal_invClosedBallDensityReal hxkS hdk_pos ▸ ENNReal.ofReal_ne_top) hle
    rw [invClosedBallDensityReal_eq_div hdk_pos] at hCs_le
    dsimp [discreteCenteredUpperBound]
    have hmeas_ge := sierpinskiMeasure_closedBall_ge_approx (by omega : 1 ≤ k) x_k' hdk_sub_pos
    have happrox_pos :
        0 < (sierpinskiApproxMeasure k (Metric.closedBall x_k' (d_k - (1 / 2 : ℝ) ^ k))).toReal :=
      ENNReal.toReal_pos
        (sierpinskiApproxMeasure_pos_of_mem_approxSet (by omega : 1 ≤ k) hxkA
          (Metric.mem_closedBall_self (by linarith))).ne'
        (measure_ne_top _ _)
    have hmeas_ge_r :
        (sierpinskiApproxMeasure k (Metric.closedBall x_k' (d_k - (1 / 2 : ℝ) ^ k))).toReal ≤
          (sierpinskiMeasure (Metric.closedBall x_k' d_k)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge
    exact hCs_le.trans (div_le_div_of_nonneg_left (by positivity) happrox_pos hmeas_ge_r)

private noncomputable def discreteCenteredMinimizerPick (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) × ℝ :=
  if hk : 4 ≤ k then
    ⟨(exists_discreteCenteredMinimizer hk).choose,
     (exists_discreteCenteredMinimizer hk).choose_spec.choose⟩
  else (sierpinskiVertex 0, 1 / 8)

private lemma discreteCenteredMinimizerPick_spec {k : ℕ} (hk : 4 ≤ k) :
    discreteCenteredMinimizerPick k ∈ discreteCenteredCandidates k ∧
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
        (discreteCenteredMinimizerPick k).1 (discreteCenteredMinimizerPick k).2)⁻¹).toReal =
        discreteCenteredApprox k := by
  simp only [discreteCenteredMinimizerPick, dite_eq_left_of_eq_true (eq_true hk)]
  exact (exists_discreteCenteredMinimizer hk).choose_spec.choose_spec

private lemma mem_discreteCenteredCandidates {k : ℕ} {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q ∈ discreteCenteredCandidates k) :
    q.1 ∈ sierpinskiApproxSet k ∧ q.1 ∈ sierpinskiCylinder [0, 1] ∧
      Real.sqrt 3 / 16 ≤ q.2 ∧ q.2 ≤ Real.sqrt 3 / 8 + (1 / 2 : ℝ) ^ (k - 1) := by
  classical
  simp only [discreteCenteredCandidates, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product] at hq
  rcases hq with ⟨⟨⟨x', _⟩, ⟨⟨hxA, hx01⟩, _⟩, rfl⟩, hlo, hhi⟩
  exact ⟨hxA, hx01, hlo, hhi⟩

/-- Remark 11: $A$-computability of $C^s(S)$ — the discrete approximations $C_k$ converge to
$C^s(S)$ as $k \to \infty$. -/
theorem tendsto_discreteCenteredApprox :
    Tendsto discreteCenteredApprox atTop
      (𝓝 (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal) := by
  let Cs : ℝ := (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal
  have hCs_nn : 0 ≤ Cs := ENNReal.toReal_nonneg
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lo : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq3_hi : Real.sqrt 3 < 2 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  -- Uniform positive lower bound $m_0 > 0$ on $\mu(B(x, \sqrt{3}/16 - 1/16))$ for $x \in S$.
  let r₀ : ℝ := Real.sqrt 3 / 16 - 1 / 16
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  obtain ⟨x_m, hx_mS, hx_m_min⟩ := isCompact_sierpinskiGasket.exists_isMinOn
    sierpinskiGasket_nonempty
    (continuous_sierpinskiMeasure_closedBall.comp (Continuous.prodMk_left r₀)).continuousOn
  let m₀ : ℝ := (sierpinskiMeasure (Metric.closedBall x_m r₀)).toReal
  have hm₀_pos : 0 < m₀ :=
    ENNReal.toReal_pos (sierpinskiMeasure_closedBall_pos hx_mS hr₀_pos).ne' (measure_ne_top _ _)
  have hdenom_ge_m₀ : ∀ {k : ℕ} (hk : 5 ≤ k),
      m₀ ≤ (sierpinskiApproxMeasure k
        (Metric.closedBall (discreteCenteredMinimizerPick k).1
          ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k))).toReal := by
    intro k hk
    classical
    have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
      isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
    obtain ⟨hxkA, _, hdk_lo, _⟩ :=
      mem_discreteCenteredCandidates (discreteCenteredMinimizerPick_spec (by omega : 4 ≤ k)).1
    have hxkS : (discreteCenteredMinimizerPick k).1 ∈ sierpinskiGasket :=
      sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ k) hxkA
    have hpow5 : (1 / 2 : ℝ) ^ k ≤ 1 / 32 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 32 := by norm_num
    let J_k : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
      (Metric.closedBall (discreteCenteredMinimizerPick k).1 r₀ ∩
        sierpinskiCylinder (List.ofFn f)).Nonempty
    have hB0_sub : Metric.closedBall (discreteCenteredMinimizerPick k).1 r₀ ⊆
        sierpinskiGasketᶜ ∪ ⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f) := by
      intro z hzb
      by_cases hzS : z ∈ sierpinskiGasket
      · refine Or.inr ?_
        rw [sierpinskiGasket_eq_iUnion_length k] at hzS
        rcases mem_iUnion₂.mp hzS with ⟨w, hw, hzw⟩
        let f : Fin k → Fin 3 := fun i ↦ w[i.1]'(hw ▸ i.2)
        have hf_eq : List.ofFn f = w := by
          apply List.ext_getElem (by simp [hw]); intro i hi1 hi2; simp [f]
        have hfJ : f ∈ J_k := Finset.mem_filter.mpr
          ⟨Finset.mem_univ f, ⟨z, hzb, hf_eq ▸ hzw⟩⟩
        exact mem_iUnion₂.mpr ⟨f, hfJ, hf_eq ▸ hzw⟩
      · exact Or.inl hzS
    have hJ_sub_B : (⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f)) ⊆
        Metric.closedBall (discreteCenteredMinimizerPick k).1
          ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k) := by
      intro y hy
      rcases mem_iUnion₂.mp hy with ⟨f, hfJ, hyf⟩
      obtain ⟨z, hzb, hzf⟩ := (Finset.mem_filter.mp hfJ).2
      rw [Metric.mem_closedBall] at hzb ⊢
      have hyz : dist y z ≤ (1 / 2 : ℝ) ^ k := by
        have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hzf hyf
        simpa using h1
      dsimp [r₀] at hzb
      linarith [dist_triangle y z (discreteCenteredMinimizerPick k).1]
    have hmeas_le : sierpinskiMeasure (Metric.closedBall (discreteCenteredMinimizerPick k).1 r₀) ≤
        sierpinskiApproxMeasure k
          (Metric.closedBall (discreteCenteredMinimizerPick k).1
            ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k)) := by
      calc sierpinskiMeasure (Metric.closedBall (discreteCenteredMinimizerPick k).1 r₀)
          ≤ sierpinskiMeasure
              (sierpinskiGasketᶜ ∪ ⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f)) :=
            measure_mono hB0_sub
        _ ≤ sierpinskiMeasure sierpinskiGasketᶜ +
              sierpinskiMeasure (⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f)) :=
            measure_union_le _ _
        _ = sierpinskiMeasure (⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f)) := by
            rw [sierpinskiMeasure_sierpinskiGasket_compl, zero_add]
        _ ≤ sierpinskiApproxMeasure k (⋃ f ∈ J_k, sierpinskiCylinder (List.ofFn f)) :=
            sierpinskiMeasure_iUnion_cylinders_le (by omega : 1 ≤ k) J_k
        _ ≤ sierpinskiApproxMeasure k
              (Metric.closedBall (discreteCenteredMinimizerPick k).1
                ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k)) :=
            measure_mono hJ_sub_B
    exact (hx_m_min hxkS).trans (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le)
  -- Upper bound $C_k \le K_k^{-1} C^s(S) \to C^s(S)$
  let upperSeq : ℕ → ℝ := fun k ↦
    (1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ sierpinskiDim * Cs
  have hupper_lim : Tendsto upperSeq atTop (𝓝 Cs) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    have hbase : Tendsto (fun k : ℕ ↦ 1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hpow0.mul tendsto_const_nhds)
    have hrpow : Tendsto (fun k : ℕ ↦
        (1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ sierpinskiDim) atTop (𝓝 1) := by
      simpa using hbase.rpow tendsto_const_nhds (Or.inl one_ne_zero)
    simpa [upperSeq] using hrpow.mul tendsto_const_nhds
  -- Lower bound $C^s(S) - (C_k^{\sup} - C_k) \le C_k$ with $C_k^{\sup} - C_k \to 0$
  let gap : ℕ → ℝ := fun k ↦
    discreteCenteredUpperBound k (discreteCenteredMinimizerPick k).1
      (discreteCenteredMinimizerPick k).2 - discreteCenteredApprox k
  have hgap_tendsto : Tendsto gap atTop (𝓝 0) := by
    let δ : ℕ → ℝ := fun k ↦
      (sierpinskiApproxMeasure k
        (Metric.closedBall (discreteCenteredMinimizerPick k).1
          (discreteCenteredMinimizerPick k).2)).toReal -
      (sierpinskiApproxMeasure k
        (Metric.closedBall (discreteCenteredMinimizerPick k).1
          ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k))).toReal
    have hδ_nn : ∀ {k : ℕ} (hk : 5 ≤ k), 0 ≤ δ k := by
      intro k hk
      have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
        isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
      exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Metric.closedBall_subset_closedBall (sub_le_self _ (by positivity)))))
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_contra hnot
      push Not at hnot
      have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ δ k := by
        intro N
        obtain ⟨k', hk'N, hk'ge⟩ := hnot (max N 5)
        have hk'5 : 5 ≤ k' := le_of_max_le_right hk'N
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn hk'5)] at hk'ge
        exact ⟨k', (le_max_left N 5).trans hk'N, hk'ge⟩
      choose φ hφ_ge hφ_ε using hex
      let ψ : ℕ → ℕ := Nat.rec (φ 5) fun _ prev ↦ φ (prev + 1)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
        Nat.lt_of_succ_le (hφ_ge (ψ n + 1))
      have hψ_ge5 : ∀ n, 5 ≤ ψ n := fun n ↦ by
        induction n with
        | zero => exact hφ_ge 5
        | succ n ih => exact ih.trans (Nat.le_of_lt (hψ_mono (Nat.lt_succ_self n)))
      have hψ_ε : ∀ n, ε ≤ δ (ψ n) := fun n ↦ by
        cases n with
        | zero => exact hφ_ε 5
        | succ n => exact hφ_ε (ψ n + 1)
      let K : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
        sierpinskiGasket ×ˢ Set.Icc (Real.sqrt 3 / 16) (Real.sqrt 3 / 8 + 1)
      have hK_comp : IsCompact K := isCompact_sierpinskiGasket.prod isCompact_Icc
      have hseq_mem : ∀ n, discreteCenteredMinimizerPick (ψ n) ∈ K := fun n ↦ by
        have h5 := hψ_ge5 n
        obtain ⟨hxkA, _, hdk_lo, hdk_hi⟩ :=
          mem_discreteCenteredCandidates (discreteCenteredMinimizerPick_spec (by omega : 4 ≤ ψ n)).1
        refine ⟨sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ ψ n) hxkA, hdk_lo, ?_⟩
        have hpow_le1 : (1 / 2 : ℝ) ^ (ψ n - 1) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      obtain ⟨p_star, hp_starK, θ, hθ_mono, hθ_lim⟩ := hK_comp.tendsto_subseq hseq_mem
      have hshell_ge : ∀ m : ℕ,
          ε ≤ (sierpinskiMeasure
            (Metric.closedBall p_star.1 (p_star.2 + 1 / ((m : ℝ) + 1)) \
              Metric.ball p_star.1 (p_star.2 - 1 / ((m : ℝ) + 1)))).toReal := by
        intro m
        classical
        have hη_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hlim1 : Tendsto (fun n ↦ dist (discreteCenteredMinimizerPick (ψ (θ n))).1 p_star.1)
            atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto p_star).comp hθ_lim)
        have hlim2 : Tendsto (fun n ↦ |(discreteCenteredMinimizerPick (ψ (θ n))).2 - p_star.2|)
            atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp
            (sub_self p_star.2 ▸ ((continuous_snd.tendsto p_star).comp hθ_lim).sub_const p_star.2)
        have hlim3 : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ (ψ (θ n) - 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by
              have h3 : n ≤ ψ (θ n) := (hθ_mono.id_le n).trans (hψ_mono.id_le (θ n))
              omega⟩)
        have hsum_lim : Tendsto (fun n ↦
            dist (discreteCenteredMinimizerPick (ψ (θ n))).1 p_star.1 +
              |(discreteCenteredMinimizerPick (ψ (θ n))).2 - p_star.2| +
              (1 / 2 : ℝ) ^ (ψ (θ n) - 1)) atTop (𝓝 0) := by
          simpa using (hlim1.add hlim2).add hlim3
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hsum_lim).2 _ hη_pos)
        obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = ψ (θ N) := ⟨_, rfl⟩
        have hk5 : 5 ≤ k := hk_def ▸ hψ_ge5 (θ N)
        have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
          isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
        let xk := (discreteCenteredMinimizerPick k).1
        let dk := (discreteCenteredMinimizerPick k).2
        let Ann_k : Set (EuclideanSpace ℝ (Fin 2)) :=
          (Metric.closedBall xk dk \ Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k)) ∩
            sierpinskiGasket
        let I_ann : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
          (sierpinskiCylinder (List.ofFn f) ∩ Ann_k).Nonempty
        have hI_sub_shell : (⋃ f ∈ I_ann, sierpinskiCylinder (List.ofFn f)) ⊆
            Metric.closedBall p_star.1 (p_star.2 + 1 / ((m : ℝ) + 1)) \
              Metric.ball p_star.1 (p_star.2 - 1 / ((m : ℝ) + 1)) := by
          intro y hy
          rcases mem_iUnion₂.mp hy with ⟨f, hf, hyf⟩
          have hf_prop : (sierpinskiCylinder (List.ofFn f) ∩ Ann_k).Nonempty :=
            (Finset.mem_filter.mp hf).2
          rcases hf_prop with ⟨z, hzf, ⟨hzB, hznB⟩, _⟩
          have hyz : dist y z ≤ (1 / 2 : ℝ) ^ k := by
            have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hzf hyf
            simpa using h1
          have hpow_two : 2 * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) := by
            cases k with
            | zero => omega
            | succ n => simp [pow_succ]; ring
          have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          have hsmall := hN N le_rfl
          rw [← hk_def] at hsmall
          change dist xk p_star.1 + |dk - p_star.2| + (1 / 2 : ℝ) ^ (k - 1) <
            1 / ((m : ℝ) + 1) at hsmall
          have hd_lo_abs : p_star.2 - dk ≤ |dk - p_star.2| := by
            have := neg_le_abs (dk - p_star.2); linarith
          have hd_hi_abs : dk - p_star.2 ≤ |dk - p_star.2| := le_abs_self (dk - p_star.2)
          rw [Metric.mem_closedBall] at hzB
          rw [Metric.mem_closedBall, not_le] at hznB
          refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
          · linarith [dist_triangle y z xk, dist_triangle y xk p_star.1]
          · rw [Metric.mem_ball, not_lt]
            linarith [dist_triangle z y p_star.1, dist_triangle z p_star.1 xk,
              dist_comm y z, dist_comm p_star.1 xk]
        have hδ_le_ann : δ k ≤ (sierpinskiApproxMeasure k Ann_k).toReal := by
          have hdiff : Metric.closedBall xk dk =
              Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k) ∪
                (Metric.closedBall xk dk \ Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k)) :=
            (Set.union_sdiff_cancel
              (Metric.closedBall_subset_closedBall (sub_le_self _ (by positivity)))).symm
          have hdisj_ann : Disjoint (Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k))
              (Metric.closedBall xk dk \ Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k)) :=
            disjoint_sdiff_self_right
          have hmeas_union := measure_union (μ := sierpinskiApproxMeasure k) hdisj_ann
            (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
          rw [← hdiff] at hmeas_union
          have htoReal_u := congr_arg ENNReal.toReal hmeas_union
          rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal_u
          have hsupp : sierpinskiApproxMeasure k Ann_k =
              sierpinskiApproxMeasure k
                (Metric.closedBall xk dk \ Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k)) := by
            have hsub_sdiff :
                (Metric.closedBall xk dk \ Metric.closedBall xk (dk - (1 / 2 : ℝ) ^ k)) ∩
                  sierpinskiApproxSet k ⊆ Ann_k := by
              rintro y ⟨hy1, hyA⟩
              exact ⟨hy1, sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ k) hyA⟩
            exact le_antisymm (measure_mono inter_subset_left)
              ((sierpinskiApproxMeasure_inter_approxSet (by omega : 1 ≤ k) _).symm.trans_le
                (measure_mono hsub_sdiff))
          dsimp [δ, xk, dk]
          rw [hsupp, htoReal_u]
          linarith
        calc ε ≤ δ k := hk_def ▸ hψ_ε (θ N)
          _ ≤ (sierpinskiApproxMeasure k Ann_k).toReal := hδ_le_ann
          _ ≤ (sierpinskiMeasure (⋃ f ∈ I_ann, sierpinskiCylinder (List.ofFn f))).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _)
                (sierpinskiApproxMeasure_le_iUnion_cylinders (by omega : 1 ≤ k) Ann_k I_ann
                  fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩)
          _ ≤ (sierpinskiMeasure
                (Metric.closedBall p_star.1 (p_star.2 + 1 / ((m : ℝ) + 1)) \
                  Metric.ball p_star.1 (p_star.2 - 1 / ((m : ℝ) + 1)))).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hI_sub_shell)
      let Shell : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦
        Metric.closedBall p_star.1 (p_star.2 + 1 / ((m : ℝ) + 1)) \
          Metric.ball p_star.1 (p_star.2 - 1 / ((m : ℝ) + 1))
      have hShell_anti : Antitone Shell := by
        intro m n hmn y hy
        dsimp [Shell] at hy ⊢
        rcases hy with ⟨hy1, hy2⟩
        have hstep : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        exact ⟨Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp hy1]),
          fun hmem ↦ hy2 (Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hmem]))⟩
      have hiInter_Shell : (⋂ m, Shell m) = Metric.sphere p_star.1 p_star.2 := by
        ext y; simp only [Shell, mem_iInter, Set.mem_sdiff, Metric.mem_closedBall,
          Metric.mem_ball, not_lt, Metric.mem_sphere]
        constructor
        · intro h
          refine le_antisymm ?_ ?_
          · refine le_of_forall_pos_le_add fun η hη ↦ ?_
            obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
            have h1 : 1 / ((m : ℝ) + 1) < η := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hη).mp hm
              nlinarith
            linarith [(h m).1]
          · refine le_of_forall_pos_le_add fun η hη ↦ ?_
            obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
            have h1 : 1 / ((m : ℝ) + 1) < η := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hη).mp hm
              nlinarith
            linarith [(h m).2]
        · intro hy m
          exact ⟨by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity],
            by linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]⟩
      have hShell_lim : Tendsto (fun m ↦ (sierpinskiMeasure (Shell m)).toReal) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ sierpinskiMeasure (Shell m)) atTop
            (𝓝 (sierpinskiMeasure (⋂ m, Shell m))) :=
          MeasureTheory.tendsto_measure_iInter_atTop
            (fun m ↦ (Metric.isClosed_closedBall.measurableSet.diff
              Metric.isOpen_ball.measurableSet).nullMeasurableSet)
            hShell_anti ⟨0, measure_ne_top _ _⟩
        rw [hiInter_Shell, sierpinskiMeasure_sphere_eq_zero] at h1
        exact (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp h1
      have hε_le0 : ε ≤ 0 := ge_of_tendsto' hShell_lim hshell_ge
      linarith
    have hgap_bound : ∀ k ≥ 5, 0 ≤ gap k ∧
        gap k ≤ (2 * (Real.sqrt 3 / 8 + 1)) ^ sierpinskiDim / m₀ ^ 2 * δ k := by
      intro k hk
      obtain ⟨hmem, hval⟩ := discreteCenteredMinimizerPick_spec (by omega : 4 ≤ k)
      obtain ⟨_, _, hdk_lo, hdk_hi⟩ := mem_discreteCenteredCandidates hmem
      have hdk_pos : 0 < (discreteCenteredMinimizerPick k).2 := by linarith
      have hdk_ub : (discreteCenteredMinimizerPick k).2 ≤ Real.sqrt 3 / 8 + 1 := by
        have hpow_le1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hCk_div : discreteCenteredApprox k =
          (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim /
            (sierpinskiApproxMeasure k
              (Metric.closedBall (discreteCenteredMinimizerPick k).1
                (discreteCenteredMinimizerPick k).2)).toReal := by
        rw [← hval, inv_closedBallDensity_approx_eq_div (by omega : 1 ≤ k) _ hdk_pos]
      let a := (sierpinskiApproxMeasure k
        (Metric.closedBall (discreteCenteredMinimizerPick k).1
          ((discreteCenteredMinimizerPick k).2 - (1 / 2 : ℝ) ^ k))).toReal
      let b := (sierpinskiApproxMeasure k
        (Metric.closedBall (discreteCenteredMinimizerPick k).1
          (discreteCenteredMinimizerPick k).2)).toReal
      have ha_ge : m₀ ≤ a := hdenom_ge_m₀ hk
      have ha_pos : 0 < a := lt_of_lt_of_le hm₀_pos ha_ge
      have hab : a ≤ b := by
        have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
          isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Metric.closedBall_subset_closedBall (sub_le_self _ (by positivity))))
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      have hgap_eq : gap k =
          (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim * (b - a) / (a * b) := by
        dsimp [gap, discreteCenteredUpperBound]
        rw [hCk_div]
        change (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim / a -
          (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim / b = _
        field_simp
      rw [hgap_eq]
      refine ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (by positivity), ?_⟩
      have hnum_le : (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim ≤
          (2 * (Real.sqrt 3 / 8 + 1)) ^ sierpinskiDim :=
        Real.rpow_le_rpow (by positivity) (by linarith) sierpinskiDim_pos.le
      have hden_ge : m₀ ^ 2 ≤ a * b := by nlinarith
      calc (2 * (discreteCenteredMinimizerPick k).2) ^ sierpinskiDim * (b - a) / (a * b)
          ≤ (2 * (Real.sqrt 3 / 8 + 1)) ^ sierpinskiDim * δ k / (m₀ ^ 2) := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hnum_le (sub_nonneg.mpr hab))
              (by positivity) hden_ge
        _ = (2 * (Real.sqrt 3 / 8 + 1)) ^ sierpinskiDim / m₀ ^ 2 * δ k := by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul hδ_tendsto)
      (Filter.eventually_atTop.mpr ⟨5, fun k hk ↦ (hgap_bound k hk).1⟩)
      (Filter.eventually_atTop.mpr ⟨5, fun k hk ↦ (hgap_bound k hk).2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hgap_tendsto) hupper_lim
    (Filter.eventually_atTop.mpr ⟨5, fun k hk ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨5, fun k hk ↦ ?_⟩)
  · obtain ⟨hmem, hval⟩ := discreteCenteredMinimizerPick_spec (by omega : 4 ≤ k)
    have hup := (discreteCentered_bounds (by omega : 4 ≤ k)
      (x_k := (discreteCenteredMinimizerPick k).1)
      (d_k := (discreteCenteredMinimizerPick k).2) hmem hval).2
    dsimp [gap] at hup ⊢
    linarith
  · obtain ⟨hmem, hval⟩ := discreteCenteredMinimizerPick_spec (by omega : 4 ≤ k)
    have hlo := (discreteCentered_bounds (by omega : 4 ≤ k)
      (x_k := (discreteCenteredMinimizerPick k).1)
      (d_k := (discreteCenteredMinimizerPick k).2) hmem hval).1
    dsimp [discreteCenteredLowerBound, discreteCenteredScaleFactor] at hlo
    have hbase_pos : 0 < 1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlo
      (Real.rpow_nonneg hbase_pos.le sierpinskiDim)
    have hcancel : (1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ sierpinskiDim *
        ((1 + (1 / 2 : ℝ) ^ (k - 1) * (16 / Real.sqrt 3)) ^ (-sierpinskiDim) *
          discreteCenteredApprox k) = discreteCenteredApprox k := by
      rw [← mul_assoc, ← Real.rpow_add hbase_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcancel] at hmul
    exact hmul

end DiscreteBoundsSection

end Papers.arxiv_2301_08298
