module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01361.OrliczLogMinkowski
public import Papers.arxiv_2304_01361.OrliczMinkowski

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Genuine-Carrier Counterexamples and Joint-Hypothesis Non-Vacuity for `arXiv:2304.01361v1`

Constructs concrete convex bodies in $\mathbb{R}^2$ (`ConvexBody (EuclideanSpace ℝ (Fin 2))`)
satisfying all standing hypotheses of Chang-Jian Zhao (`arXiv:2304.01361v1`), disproving the
five literal statement discrepancies documented in `Papers/arxiv-2304.01361/README.md`
(`## Formalization Notes`), and establishing joint non-vacuity of the standing hypotheses of
Theorem 4.3 (`(4.9)`):
1. `counterexample_orliczLogAF_index_eq_dim`: at $n = 2$, $r = n = 2$, $\varphi = \mathrm{id}$,
   $L_1 = L_2 = B$, and $K_2 = \frac{1}{2} B$, the $r = n$ boundary case of `(1.4)` (`main.tex:101`)
   and Theorem 4.3 `(4.9)` (`main.tex:312`) fails ($\ln(1/2) < 0$).
2. `counterexample_orliczAF_swapped_last_slot`: at $n = 2$, $r = 1$, $\varphi(t) = t^2$,
   $K_1 = K_2 = B$, and $L_2 = \frac{1}{2} B$, the printed argument order in `(3.2)`
   (`main.tex:246-249`) fails ($\frac{1}{4} V(B) < 2 V(B)$).
3. `counterexample_homothetic_not_dilate_strict`: at $n = 2$, $i = 0$, $\varphi = \mathrm{id}$,
   $L = B$, and $K = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$ and $L$ are homothetic
   (`Convex.IsHomotheticSet`) and contain $0$ in their interior, yet equality fails strictly
   (`(1.2)` `main.tex:73`, `(4.16)` `main.tex:402`, and Corollary 4.4 `(4.17)` `main.tex:414`).
4. `counterexample_orliczMinkowski_homothetic_not_dilate_strict`: at $n = 2$, $i = 0$,
   $\varphi(t) = t^2$, $K = B$, and $L = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$ and $L$ are
   homothetic and contain $0$ in their interior, yet strict inequality holds in `(3.3)` and
   `(3.4)` (`main.tex:259, 266`).
5. `counterexample_normalization_slot_mismatch`: at $n = 2$, $\varphi(t) = t^2$, $C = (B)$,
   $K_2 = \frac{1}{2} B$, and $L_2 = B$, the total mass of $dv_\varphi(L_1, K_2, L_2)$ is
   $V_\varphi(L_1, L_2, K_2) = \frac{1}{4} V(B)$ whereas `(1.5)` (`main.tex:107-114`) and
   `(4.6)` (`main.tex:302-307`) divide by $V_\varphi(L_1, K_2, L_2) = 2 V(B)$, yielding ratio
   $1 / 8 \neq 1$.
6. `counterexample_entropy_homothetic_not_dilate_strict`: at $n = 2$, $\varphi = \mathrm{id}$,
   $C = (B)$, $L = B$, and $K = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$ and $L$ are homothetic
   and contain $0$ in their interior, yet strict inequality holds directly in `(4.16)`
   (`main.tex:402`).
7. `nonvacuity_orliczLogAF_joint_hypotheses`: explicit witness with $\varphi(t) = t^2$ and
   pairwise distinct concentric balls $L_1 = B$, $L_2 = 2 B$, and $K_2 = 3 B$ containing $0$ in
   their interior.

## Main declarations

- `Papers.«arxiv-2304.01361».counterexample_orliczLogAF_index_eq_dim`
- `Papers.«arxiv-2304.01361».counterexample_orliczAF_swapped_last_slot`
- `Papers.«arxiv-2304.01361».counterexample_homothetic_not_dilate_strict`
- `Papers.«arxiv-2304.01361».counterexample_orliczMinkowski_homothetic_not_dilate_strict`
- `Papers.«arxiv-2304.01361».counterexample_normalization_slot_mismatch`
- `Papers.«arxiv-2304.01361».counterexample_entropy_homothetic_not_dilate_strict`
- `Papers.«arxiv-2304.01361».nonvacuity_orliczLogAF_joint_hypotheses`

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 1 (`main.tex:70-75`, `main.tex:100-115`), equations `(1.2)` and `(1.4)`--`(1.7)`.
- Section 3 (`main.tex:244-266`), equations `(3.2)`--`(3.4)`.
- Section 4 (`main.tex:301-315`, `main.tex:399-416`), equations `(4.5)`--`(4.6)`, `(4.9)`, `(4.16)`,
  and `(4.17)`.

## Formalization notes

See `Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open PaperLib Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

private lemma mixedVolume_unitBall_two_pos :
    0 < ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) :=
  mixedVolume_pos_of_nonempty_interior fun _ ↦ ⟨0, zero_mem_interior_unitBall 2⟩

private lemma mixedVolume_consBody_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ConvexBody.mixedVolume (consBody (c • K) C) = c * ConvexBody.mixedVolume (consBody K C) := by
  rw [mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn (c • K) C,
    mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C]
  have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (c • K).innerSupportFun u.1 ∂mixedAreaMeasure C =
      c * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.1 ∂mixedAreaMeasure C := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    exact innerSupportFun_smul hc K u.1
  rw [hcongr]; ring

private lemma unitBall_two_innerSupportFun (y : EuclideanSpace ℝ (Fin 2)) :
    (unitBall 2).innerSupportFun y = ‖y‖ := by
  apply le_antisymm
  · refine innerSupportFun_le_iff.mpr fun z hz ↦ ?_
    rw [← SetLike.mem_coe, coe_unitBall, mem_closedBall_zero_iff] at hz
    calc ⟪z, y⟫ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  · by_cases hy : y = 0
    · subst hy; simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem : (‖y‖⁻¹ • y) ∈ unitBall 2 := by
        rw [← SetLike.mem_coe, coe_unitBall, mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hle_s := (unitBall 2).inner_le_innerSupportFun y hmem
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle_s
      have heq_n : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp [hy_pos.ne']
      linarith

private lemma zero_mem_interior_vadd_half_e0_unitBall :
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (((v +ᵥ unitBall 2 : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro v
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hv_norm : ‖v‖ = 1 / 2 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm]
    norm_num
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      ((v +ᵥ unitBall 2 : ConvexBody _) : Set _) := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    rw [coe_vadd]
    refine ⟨y - v, ?_, add_sub_cancel v y⟩
    rw [coe_unitBall, mem_closedBall_zero_iff]
    calc ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
      _ ≤ 1 := by linarith
  exact interior_maximal hsub isOpen_ball (mem_ball_self (by norm_num))

private lemma vadd_half_e0_unitBall_ne_smul {c : ℝ} (hc : 0 < c) :
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    (v +ᵥ unitBall 2 : ConvexBody (EuclideanSpace ℝ (Fin 2))) ≠ c • unitBall 2 := by
  intro v heq
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have h1 := congrArg (fun X : ConvexBody _ ↦ X.innerSupportFun e0) heq
  have h2 := congrArg (fun X : ConvexBody _ ↦ X.innerSupportFun (-e0)) heq
  rw [innerSupportFun_vadd, innerSupportFun_smul hc.le (unitBall 2) e0,
    unitBall_two_innerSupportFun] at h1
  rw [innerSupportFun_vadd, innerSupportFun_smul hc.le (unitBall 2) (-e0),
    unitBall_two_innerSupportFun, norm_neg] at h2
  have hve0 : ⟪v, e0⟫ = 1 / 2 := by
    dsimp only [v, e0]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he0_norm]
    norm_num
  have hve0_neg : ⟪v, -e0⟫ = -(1 / 2) := by
    rw [inner_neg_right, hve0]
  rw [hve0, he0_norm] at h1
  rw [hve0_neg, he0_norm] at h2
  linarith

/-- **Counterexample 1 (`main.tex:101, 103` and `main.tex:312, 314`)**: at $n = 2$, $r = n = 2$,
$\varphi = \mathrm{id}$, $L_1 = L_2 = B$, and $K_2 = \frac{1}{2} B$, the $r = n$ boundary case
of `(1.4)` / `(4.9)` fails strictly ($\ln(1/2) < 0$). -/
theorem counterexample_orliczLogAF_index_eq_dim :
    let L : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ unitBall 2
    let C : Fin 1 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ unitBall 2
    let Ln : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • unitBall 2
    (∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L j : Set _)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) ∧
    IsOrliczFunction id ∧
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.log (id (K.innerSupportFun u.1 / Ln.innerSupportFun u.1))
      ∂normalizedOrliczMultipleMixedVolumeMeasure id C K Ln <
    Real.log (id ((∏ i : Fin 2,
      ConvexBody.mixedVolume (afSymmTuple 2 le_rfl L i) ^ ((1 : ℝ) / (2 : ℝ))) /
      ConvexBody.mixedVolume L)) := by
  intro L C Ln K
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    zero_mem_interior_smul h0B (by norm_num)
  have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (C j : Set _) := fun _ ↦ h0B
  have : IsProbabilityMeasure (normalizedOrliczMultipleMixedVolumeMeasure id C K Ln) :=
    isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure (by omega)
      isOrliczFunction_id hC h0K h0B
  have hratio : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      K.innerSupportFun u.1 / Ln.innerSupportFun u.1 = 1 / 2 := fun u ↦ by
    dsimp only [K, Ln]
    have hsmul : ((1 / 2 : ℝ) • unitBall 2).innerSupportFun u.1 =
        (1 / 2 : ℝ) * (unitBall 2).innerSupportFun u.1 :=
      innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (unitBall 2) u.1
    rw [hsmul, mul_div_cancel_right₀ _ (innerSupportFun_pos_of_zero_mem_interior h0B u).ne']
  have hlhs : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.log (id (K.innerSupportFun u.1 / Ln.innerSupportFun u.1))
      ∂normalizedOrliczMultipleMixedVolumeMeasure id C K Ln = Real.log (1 / 2) := by
    simp_rw [id_eq, hratio]
    rw [integral_const, probReal_univ, one_smul]
  have hsymm : ∀ i : Fin 2, afSymmTuple 2 le_rfl L i = L := fun i ↦ by
    funext j
    rw [afSymmTuple_def]
    simp [j.2, L]
  have hvB_pos : 0 < ConvexBody.mixedVolume L := mixedVolume_unitBall_two_pos
  have hrhs : Real.log (id ((∏ i : Fin 2,
      ConvexBody.mixedVolume (afSymmTuple 2 le_rfl L i) ^ ((1 : ℝ) / (2 : ℝ))) /
      ConvexBody.mixedVolume L)) = 0 := by
    simp_rw [id_eq, hsymm]
    rw [Fin.prod_univ_two, ← Real.rpow_add hvB_pos]
    norm_num [div_self hvB_pos.ne']
  refine ⟨fun _ ↦ h0B, h0K, isOrliczFunction_id, ?_⟩
  rw [hlhs, hrhs]
  exact Real.log_neg (by norm_num) (by norm_num)

/-- **Counterexample 2 (`main.tex:246-249`, eq. `(3.2)`)**: at $n = 2$, $r = 1$,
$\varphi(t) = t^2$, $C = (B)$, $K_2 = B$, and $L_2 = \frac{1}{2} B$, the printed argument order
in `(3.2)` yields $\frac{1}{4} V(B) \ge 2 V(B)$, which fails strictly. -/
theorem counterexample_orliczAF_swapped_last_slot :
    let φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
    let C : Fin 1 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ unitBall 2
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • unitBall 2
    IsOrliczFunction φ ∧
    (∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (C j : Set _)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _) ∧
    orliczMultipleMixedVolume φ C K L <
      ConvexBody.mixedVolume (appendBody C L) *
        φ ((∏ i : Fin 1, ConvexBody.mixedVolume (afSymmAppendBody 1 (by omega) C K i) ^
          ((1 : ℝ) / (1 : ℝ))) / ConvexBody.mixedVolume (appendBody C L)) := by
  intro φ C K L
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _) :=
    zero_mem_interior_smul h0B (by norm_num)
  have hφ : IsOrliczFunction φ := isOrliczFunction_rpow (by norm_num)
  have hvB_pos : 0 < ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) :=
    mixedVolume_unitBall_two_pos
  have hconsB : consBody (unitBall 2) C = fun _ : Fin 2 ↦ unitBall 2 := by
    funext j; rcases j with ⟨_ | m, hm⟩ <;> simp [consBody_def, C]
  have hratio : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      L.innerSupportFun u.1 / K.innerSupportFun u.1 = 1 / 2 := fun u ↦ by
    dsimp only [K, L]
    have hsmul : ((1 / 2 : ℝ) • unitBall 2).innerSupportFun u.1 =
        (1 / 2 : ℝ) * (unitBall 2).innerSupportFun u.1 :=
      innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (unitBall 2) u.1
    rw [hsmul, mul_div_cancel_right₀ _ (innerSupportFun_pos_of_zero_mem_interior h0B u).ne']
  have hlhs : orliczMultipleMixedVolume φ C K L =
      (1 / 4 : ℝ) * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) := by
    rw [orliczMultipleMixedVolume_def, ← hconsB,
      mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega) (unitBall 2) C]
    have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
        ∂mixedAreaMeasure C =
        (1 / 4 : ℝ) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (unitBall 2).innerSupportFun u.1 ∂mixedAreaMeasure C := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [hratio]
      dsimp only [φ, K]
      norm_num
    rw [hcongr]; ring
  have happL : ConvexBody.mixedVolume (appendBody C L) =
      (1 / 2 : ℝ) * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) := by
    rw [mixedVolume_appendBody_eq_consBody (by omega)]
    dsimp only [L]
    rw [mixedVolume_consBody_smul (by omega) (by norm_num), hconsB]
  have hsymm0 : afSymmAppendBody 1 (by omega) C K 0 = fun _ : Fin 2 ↦ unitBall 2 := by
    funext j; rw [afSymmAppendBody_def]; dsimp only; split_ifs <;> rfl
  have hrhs : ConvexBody.mixedVolume (appendBody C L) *
      φ ((∏ i : Fin 1, ConvexBody.mixedVolume (afSymmAppendBody 1 (by omega) C K i) ^
        ((1 : ℝ) / (1 : ℝ))) / ConvexBody.mixedVolume (appendBody C L)) =
      2 * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) := by
    rw [Fin.prod_univ_one, hsymm0, div_one, Real.rpow_one, happL]
    dsimp only [φ]
    have hdiv : ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) /
        ((1 / 2 : ℝ) * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2)) = 2 := by
      field_simp [hvB_pos.ne']
    rw [hdiv]
    norm_num
    ring
  refine ⟨hφ, fun _ ↦ h0B, h0B, h0L, ?_⟩
  rw [hlhs, hrhs]
  linarith

/-- **Counterexample 3 (`main.tex:73`, `main.tex:402`, and `main.tex:414`)**: at $n = 2$, $i = 0$,
$\varphi = \mathrm{id}$, $L = B$, and $K = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$ and $L$ are
homothetic (`Convex.IsHomotheticSet`) and contain $0$ in their interior, yet strict inequality
holds in `(1.2)`, `(4.16)`, and `(4.17)`. -/
theorem counterexample_homothetic_not_dilate_strict :
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := v +ᵥ unitBall 2
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Convex.IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (1 / (2 : ℝ)) * Real.log (quermassintegralMixed 0 K / quermassintegralMixed 0 L) <
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure id 0 L K := by
  intro v L K
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    zero_mem_interior_vadd_half_e0_unitBall
  have hhom : Convex.IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨-v, (1 : ℝ), zero_lt_one, ?_⟩
    ext y
    dsimp only [K, L]
    rw [coe_vadd, one_smul, vadd_vadd, neg_add_cancel, zero_vadd]
  have hle := orlicz_log_minkowski_quermassintegral (n := 2) (i := 0) (by omega) (by omega)
    isOrliczFunction_id h0K h0B
  rw [show ((2 - 0 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hle
  have hne : (1 / (2 : ℝ)) * Real.log (quermassintegralMixed 0 K / quermassintegralMixed 0 L) ≠
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
        ∂normalizedOrliczMixedQuermassintegralMeasure id 0 L K := by
    intro heq
    obtain ⟨c, hc, hKcL⟩ :=
      (orlicz_log_minkowski_quermassintegral_eq_iff_smul (n := 2) (i := 0)
        (by omega) (by omega) isOrliczFunction_id h0K h0B).mp heq
    exact vadd_half_e0_unitBall_ne_smul hc hKcL
  exact ⟨h0K, h0B, hhom, lt_of_le_of_ne hle hne⟩

/-- **Counterexample 4 (`main.tex:258-259`, `main.tex:265-266`)**: at $n = 2$, $i = 0$,
$\varphi(t) = t^2$ (strictly convex), $K = B$, and $L = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$
and $L$ are homothetic and contain $0$ in their interior, yet strict inequality holds in the
Orlicz--Minkowski inequalities `(3.3)` and `(3.4)`. -/
theorem counterexample_orliczMinkowski_homothetic_not_dilate_strict :
    let φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := v +ᵥ unitBall 2
    IsOrliczFunction φ ∧
    StrictConvexOn ℝ (Set.Ici 0) φ ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Convex.IsHomotheticSet (L : Set (EuclideanSpace ℝ (Fin 2)))
      (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set (EuclideanSpace ℝ (Fin 2))) *
      φ (((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (L : Set (EuclideanSpace ℝ (Fin 2))) /
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (K : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / (2 : ℝ))) <
      orliczMixedVolume φ K L := by
  intro φ v K L
  have hφ : IsOrliczFunction φ := isOrliczFunction_rpow (by norm_num)
  have hφ_strict : StrictConvexOn ℝ (Set.Ici 0) φ := strictConvexOn_rpow (by norm_num)
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    zero_mem_interior_unitBall 2
  have h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _) :=
    zero_mem_interior_vadd_half_e0_unitBall
  have hhom : Convex.IsHomotheticSet (L : Set (EuclideanSpace ℝ (Fin 2)))
      (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨-v, (1 : ℝ), zero_lt_one, ?_⟩
    ext y
    dsimp only [K, L]
    rw [coe_vadd, one_smul, vadd_vadd, neg_add_cancel, zero_vadd]
  have hle := orlicz_minkowski_inequality (n := 2) (by omega) hφ h0K (interior_subset h0L)
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at hle
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (K : Set (EuclideanSpace ℝ (Fin 2))) *
      φ (((volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (L : Set (EuclideanSpace ℝ (Fin 2))) /
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (K : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / (2 : ℝ))) ≠
      orliczMixedVolume φ K L := by
    intro heq
    obtain ⟨c, hc, hLcK⟩ :=
      (orlicz_minkowski_inequality_eq_iff (n := 2) (by omega) hφ hφ_strict h0K
        (interior_subset h0L) ⟨0, h0L⟩).mp heq
    exact vadd_half_e0_unitBall_ne_smul hc hLcK
  exact ⟨hφ, hφ_strict, h0K, h0L, hhom, lt_of_le_of_ne hle hne⟩

/-- **Counterexample 5 (`main.tex:107-114` and `main.tex:302-307`)**: at $n = 2$,
$\varphi(t) = t^2$, $C = (B)$, $K_2 = \frac{1}{2} B$, and $L_2 = B$, the total mass of
$dv_\varphi(L_1, K_2, L_2)$ is $V_\varphi(L_1, L_2, K_2) = \frac{1}{4} V(B)$, whereas dividing
by $V_\varphi(L_1, K_2, L_2) = 2 V(B)$ as printed in `(1.5)` / `(1.7)` and `(4.6)` / `(3.1)`
yields total mass $1 / 8 \neq 1$. -/
theorem counterexample_normalization_slot_mismatch :
    let φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
    let C : Fin 1 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ unitBall 2
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    IsOrliczFunction φ ∧
    (∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (C j : Set _)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set _) ∧
    (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ /
      orliczMultipleMixedVolume φ C K L = 1 / 8 ∧
    (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ /
      orliczMultipleMixedVolume φ C K L ≠ 1 := by
  intro φ C K L
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    zero_mem_interior_smul h0B (by norm_num)
  have hφ : IsOrliczFunction φ := isOrliczFunction_rpow (by norm_num)
  have hvB_pos : 0 < ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) :=
    mixedVolume_unitBall_two_pos
  have hconsB : consBody (unitBall 2) C = fun _ : Fin 2 ↦ unitBall 2 := by
    funext j; rcases j with ⟨_ | m, hm⟩ <;> simp [consBody_def, C]
  have hmass : (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ =
      (1 / 4 : ℝ) * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) := by
    rw [orliczMultipleMixedVolumeMeasure_real_univ hφ C h0K h0B, orliczMultipleMixedVolume_def,
      ← hconsB, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega) (unitBall 2) C]
    have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * L.innerSupportFun u.1
        ∂mixedAreaMeasure C =
        (1 / 4 : ℝ) * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (unitBall 2).innerSupportFun u.1 ∂mixedAreaMeasure C := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [φ, K, L]
      rw [innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_div_cancel_right₀ _ (innerSupportFun_pos_of_zero_mem_interior h0B u).ne']
      norm_num
    rw [hcongr]; ring
  have hdenom : orliczMultipleMixedVolume φ C K L =
      2 * ConvexBody.mixedVolume (fun _ : Fin 2 ↦ unitBall 2) := by
    rw [orliczMultipleMixedVolume_def, ← hconsB,
      mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega) (unitBall 2) C]
    have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
        ∂mixedAreaMeasure C =
        2 * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (unitBall 2).innerSupportFun u.1 ∂mixedAreaMeasure C := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [φ, K, L]
      have hBpos : (unitBall 2).innerSupportFun u.1 ≠ 0 :=
        (innerSupportFun_pos_of_zero_mem_interior h0B u).ne'
      rw [innerSupportFun_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hdiv : (unitBall 2).innerSupportFun u.1 /
          ((1 / 2 : ℝ) * (unitBall 2).innerSupportFun u.1) = 2 := by
        field_simp [hBpos]
      rw [hdiv]
      norm_num
    rw [hcongr]; ring
  have hratio : (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ /
      orliczMultipleMixedVolume φ C K L = 1 / 8 := by
    rw [hmass, hdenom]
    field_simp [hvB_pos.ne']
    norm_num
  refine ⟨hφ, fun _ ↦ h0B, h0K, h0B, hratio, ?_⟩
  rw [hratio]
  norm_num

/-- Direct counterexample to the homothetic equality claim in the Orlicz logarithmic entropy
inequality: at $n = 2$, $\varphi = \mathrm{id}$, $C = (B)$, $L = B$, and
$K = \frac{1}{2} e_1 +ᵥ B$, the bodies $K$ and $L$ are homothetic (`Convex.IsHomotheticSet`) and
contain $0$ in their interior, yet strict inequality holds directly in the entropy bound. -/
theorem counterexample_entropy_homothetic_not_dilate_strict :
    let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let C : Fin 1 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ unitBall 2
    let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := unitBall 2
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := v +ᵥ unitBall 2
    (∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Convex.IsHomotheticSet (K : Set (EuclideanSpace ℝ (Fin 2)))
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Real.log (orliczMultipleMixedVolume id C L K / ConvexBody.mixedVolume (consBody L C)) <
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Real.log (id (K.innerSupportFun u.1 / L.innerSupportFun u.1))
        ∂normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
  intro v C L K
  obtain ⟨h0K, h0L, hhom, hlt⟩ := counterexample_homothetic_not_dilate_strict
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have hcons_eq : consBody K C = Function.update (consBody L C) 0 (v +ᵥ consBody L C 0) := by
    funext j
    rcases j with ⟨_ | m, hm⟩
    · simp [consBody_def, K, L]
    · simp [consBody_def, C]
  have hmv_K_L : ConvexBody.mixedVolume (consBody K C) = ConvexBody.mixedVolume (consBody L C) := by
    rw [hcons_eq, ConvexBody.mixedVolume_update_vadd]
  have horlicz_eq : orliczMultipleMixedVolume id C L K = ConvexBody.mixedVolume (consBody L C) := by
    rw [orliczMultipleMixedVolume_def, ← hmv_K_L,
      mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega) K C]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [id_eq]
    exact div_mul_cancel₀ _ (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
  have hconsB : consBody L C = fun _ : Fin 2 ↦ unitBall 2 := by
    funext j; rcases j with ⟨_ | m, hm⟩ <;> simp [consBody_def, C, L]
  have hmv_pos : 0 < ConvexBody.mixedVolume (consBody L C) := by
    rw [hconsB]; exact mixedVolume_unitBall_two_pos
  have hlhs_zero :
      Real.log (orliczMultipleMixedVolume id C L K / ConvexBody.mixedVolume (consBody L C)) =
        0 := by
    rw [horlicz_eq, div_self hmv_pos.ne', Real.log_one]
  have hquerm_K_L : quermassintegralMixed 0 K = quermassintegralMixed 0 L := by
    have hK_eq : (fun r : Fin 2 ↦ if r.1 + 0 < 2 then K else unitBall 2) = fun _ ↦ K := by
      funext r; simp [r.2]
    have hL_eq : (fun r : Fin 2 ↦ if r.1 + 0 < 2 then L else unitBall 2) = fun _ ↦ L := by
      funext r; simp [r.2]
    rw [quermassintegralMixed_def, quermassintegralMixed_def, hK_eq, hL_eq]
    let f0 : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ L
    let f1 : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := Function.update f0 0 (v +ᵥ f0 0)
    have hf2 : (fun _ : Fin 2 ↦ K) = Function.update f1 1 (v +ᵥ f1 1) := by
      funext r
      fin_cases r <;> simp [f1, f0, K, L]
    rw [hf2, ConvexBody.mixedVolume_update_vadd, ConvexBody.mixedVolume_update_vadd]
  have hquerm_pos : 0 < quermassintegralMixed 0 L := by
    rw [quermassintegralMixed_def]
    have hL_eq : (fun r : Fin 2 ↦ if r.1 + 0 < 2 then L else unitBall 2) =
        fun _ ↦ unitBall 2 := by
      funext r; simp [r.2, L]
    rw [hL_eq]; exact mixedVolume_unitBall_two_pos
  have hlt0 : 0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Real.log (K.innerSupportFun u.1 / L.innerSupportFun u.1)
      ∂normalizedOrliczMixedQuermassintegralMeasure id 0 L K := by
    have hq_zero :
        (1 / (2 : ℝ)) * Real.log (quermassintegralMixed 0 K / quermassintegralMixed 0 L) = 0 := by
      rw [hquerm_K_L, div_self hquerm_pos.ne', Real.log_one, mul_zero]
    rwa [hq_zero] at hlt
  have hmeas : normalizedOrliczMixedQuermassintegralMeasure id 0 L K =
      normalizedOrliczMultipleMixedVolumeMeasure id C K L := by
    rw [normalizedOrliczMixedQuermassintegralMeasure_def]
    congr 1
    funext j
    simp [C, L]
  refine ⟨fun _ ↦ h0B, h0K, h0L, hhom, ?_⟩
  rw [hlhs_zero, ← hmeas]
  simpa only [id_eq] using hlt0

/-- **Joint-hypothesis non-vacuity witness**: in $\mathbb{R}^2$, $\varphi(t) = t^2$ is a strictly
convex admissible Orlicz function, and the pairwise distinct concentric balls $L_1 = B$,
$L_2 = 2 B$, and $K_2 = 3 B$ all contain $0$ in their interior, jointly satisfying all standing
hypotheses of Theorem 4.3 (`(4.9)`), `(3.2)`--`(3.4)`, and Corollary 4.4 (`(4.17)`). -/
theorem nonvacuity_orliczLogAF_joint_hypotheses :
    ∃ (φ : ℝ → ℝ) (L : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (K : ConvexBody (EuclideanSpace ℝ (Fin 2))),
      IsOrliczFunction φ ∧
      StrictConvexOn ℝ (Set.Ici 0) φ ∧
      (∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L j : Set _)) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) ∧
      L 0 ≠ L 1 ∧ L 1 ≠ K ∧ L 0 ≠ K := by
  let φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
  let L : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ if j.1 = 0 then unitBall 2 else (2 : ℝ) • unitBall 2
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (3 : ℝ) • unitBall 2
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitBall 2 : Set _) :=
    zero_mem_interior_unitBall 2
  have h0L : ∀ j : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L j : Set _) := fun j ↦ by
    dsimp only [L]
    split_ifs
    · exact h0B
    · exact zero_mem_interior_smul h0B (by norm_num)
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set _) :=
    zero_mem_interior_smul h0B (by norm_num)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hL0e0 : (L 0).innerSupportFun e0 = 1 := by
    simp [L, he0]
  have hL1e0 : (L 1).innerSupportFun e0 = 2 := by
    have h1 : (L 1 : ConvexBody _) = (2 : ℝ) • unitBall 2 := rfl
    rw [h1, innerSupportFun_smul (by norm_num), unitBall_two_innerSupportFun, he0, mul_one]
  have hKe0 : K.innerSupportFun e0 = 3 := by
    dsimp only [K]
    rw [innerSupportFun_smul (by norm_num), unitBall_two_innerSupportFun, he0, mul_one]
  refine ⟨φ, L, K, isOrliczFunction_rpow (by norm_num), strictConvexOn_rpow (by norm_num),
    h0L, h0K, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun X : ConvexBody _ ↦ X.innerSupportFun e0) h
    linarith
  · intro h
    have := congrArg (fun X : ConvexBody _ ↦ X.innerSupportFun e0) h
    linarith
  · intro h
    have := congrArg (fun X : ConvexBody _ ↦ X.innerSupportFun e0) h
    linarith

end Papers.arxiv_2304_01361
