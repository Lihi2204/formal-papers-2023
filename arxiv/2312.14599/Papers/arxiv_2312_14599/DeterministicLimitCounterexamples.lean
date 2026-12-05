module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.DeterministicOneD
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Limit Stationarity Counterexamples and 1D Cluster Witness

Explicit trajectory witnesses for Theorem 1 (Section 3) in the deterministic polarization opinion
model of Jacek Cyranka and Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded
Confidence Communications*, `arXiv:2312.14599v1`):

* `Papers.arxiv_2312_14599.oneD_cluster_witness`: concrete moving 1D quadratic trajectory
  (`N = 3, D = 1`, `g(w) = \|w\|^2`, `\Delta t = 1/2`, `z_0 = (0, -1, 1)`) realizing
  `detTrajectory_quadratic_oneD_converges` with `N_\infty = 2 < 3`, finite-time edge persistence,
  and cluster-index non-stationarity `friendVCH g V 1 = 0 \ne 1`.
* `Papers.arxiv_2312_14599.erratum_thm1_limit_not_stationary`: convergent 2D quadratic trajectory
  (`N = 6, D = 2`, `g(w) = \|w\|^2`, `\Delta t = 1/2`) whose limit configuration `V` fails even
  positional limit stationarity (`V (friendVCH g V 1) \ne V 1` and `detStep g (1/2) V \ne V`),
  refuting `l(k) = k` (Section 3, proof of Theorem 1) and showing that limit stationarity of `V`
  does not hold unconditionally in `D \ge 2`.

## Source correspondence

* Section 3 (Theorem 1 and Eq. (19)) of `arXiv:2312.14599v1`; see
  `Papers/arxiv_2312_14599/README.md` (Formalization Notes, item 1c).
-/

public section

namespace Papers.arxiv_2312_14599

noncomputable section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

/-- Non-vacuity and cluster-index sharpness witness for `detTrajectory_quadratic_oneD_converges`
(`N = 3, D = 1`, `g(w) = \|w\|^2`, `\Delta t = 1/2`, `z_0 = (0, -1, 1)`): the trajectory converges
to `V = (-1, -1, 1)` with `N_\infty = 2 < 3` clusters, `V (friendVCH g V k) = V k` holds for all
`k` (whereas `friendVCH g V 1 = 0 \ne 1`), and finite-time edge persistence and cluster
decomposition hold via `detTrajectory_quadratic_oneD_converges`. -/
theorem oneD_cluster_witness :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let z₀ : Config 3 1 := ![0, -e₀, e₀]
    let V : Config 3 1 := ![-e₀, -e₀, e₀]
    (∀ k : Fin 3, Tendsto (fun n ↦ detTrajectory g (1 / 2) z₀ n k) atTop (nhds (V k))) ∧
      (∀ k : Fin 3, V (friendVCH g V k) = V k) ∧
      friendVCH g V 1 = 0 ∧
      ∃ (N_inf : ℕ) (_ : NeZero N_inf)
        (I : Fin N_inf → Finset (Fin 3))
        (W : Fin N_inf → EuclideanSpace ℝ (Fin 1)),
        N_inf = 2 ∧
        (∀ p, (I p).Nonempty) ∧
        (∀ p q, p ≠ q → Disjoint (I p) (I q)) ∧
        (∀ k, ∃! p, k ∈ I p) ∧
        Function.Injective W ∧
        (∀ p, ∀ k ∈ I p, Tendsto (fun n ↦ detTrajectory g (1 / 2) z₀ n k) atTop (nhds (W p))) ∧
        (∀ p, W p ∈ (configConvexHull V).extremePoints ℝ) ∧
        ∃ n_star : ℕ, 0 < n_star ∧
          (∀ n ≥ n_star, ∀ k m : Fin 3,
            commEdge (friendVCH g (detTrajectory g (1 / 2) z₀ n_star)) k m →
              commEdge (friendVCH g (detTrajectory g (1 / 2) z₀ n)) k m) ∧
          (∀ n ≥ n_star, ∀ k m : Fin 3,
            commEdge (friendVCH g (detTrajectory g (1 / 2) z₀ n)) k m → ∃ p, k ∈ I p ∧ m ∈ I p) ∧
          (∀ n ≥ n_star, ∀ p q, p ≠ q → ∀ k ∈ I p, ∀ m ∈ I q,
            commMatrix (friendVCH g (detTrajectory g (1 / 2) z₀ n)) k m = 0) := by
  intro g e₀ z₀ V
  have hz0 : z₀ 0 = 0 := rfl
  have hz1 : z₀ 1 = -e₀ := rfl
  have hz2 : z₀ 2 = e₀ := rfl
  have hV0 : V 0 = -e₀ := rfl
  have hV1 : V 1 = -e₀ := rfl
  have hV2 : V 2 = e₀ := rfl
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have oneD_ext_min : ∀ (z : Config 3 1) {j₀ : Fin 3},
      (∀ j, z j₀ 0 ≤ z j 0) → j₀ ∈ vchIndices z := by
    intro z j₀ hle
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    have hbox : convexHull ℝ (Set.range z) ⊆
        {w : EuclideanSpace ℝ (Fin 1) | z j₀ 0 ≤ w 0} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩; exact hle j
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        have h1 : a * z j₀ 0 ≤ a * x 0 := mul_le_mul_of_nonneg_left hx ha
        have h2 : b * z j₀ 0 ≤ b * y 0 := mul_le_mul_of_nonneg_left hy hb
        have htot : a * z j₀ 0 + b * z j₀ 0 = z j₀ 0 := by rw [← add_mul, hab, one_mul]
        linarith
    refine ⟨subset_convexHull ℝ _ ⟨j₀, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
    have hx_ge : z j₀ 0 ≤ x 0 := hbox hx
    have hy_ge : z j₀ 0 ≤ y 0 := hbox hy
    have hcoord : a * x 0 + b * y 0 = z j₀ 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h1 := mul_le_mul_of_nonneg_left hx_ge ha.le
    have h2 := mul_le_mul_of_nonneg_left hy_ge hb.le
    have htot : a * z j₀ 0 + b * z j₀ 0 = z j₀ 0 := by rw [← add_mul, hab, one_mul]
    have hx0 : x 0 = z j₀ 0 := mul_left_cancel₀ ha.ne' (by linarith)
    ext i; fin_cases i; dsimp; exact hx0
  have oneD_ext_max : ∀ (z : Config 3 1) {j₁ : Fin 3},
      (∀ j, z j 0 ≤ z j₁ 0) → j₁ ∈ vchIndices z := by
    intro z j₁ hle
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    have hbox : convexHull ℝ (Set.range z) ⊆
        {w : EuclideanSpace ℝ (Fin 1) | w 0 ≤ z j₁ 0} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j, rfl⟩; exact hle j
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        have h1 : a * x 0 ≤ a * z j₁ 0 := mul_le_mul_of_nonneg_left hx ha
        have h2 : b * y 0 ≤ b * z j₁ 0 := mul_le_mul_of_nonneg_left hy hb
        have htot : a * z j₁ 0 + b * z j₁ 0 = z j₁ 0 := by rw [← add_mul, hab, one_mul]
        linarith
    refine ⟨subset_convexHull ℝ _ ⟨j₁, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
    have hx_le : x 0 ≤ z j₁ 0 := hbox hx
    have hy_le : y 0 ≤ z j₁ 0 := hbox hy
    have hcoord : a * x 0 + b * y 0 = z j₁ 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h1 := mul_le_mul_of_nonneg_left hx_le ha.le
    have h2 := mul_le_mul_of_nonneg_left hy_le hb.le
    have htot : a * z j₁ 0 + b * z j₁ 0 = z j₁ 0 := by rw [← add_mul, hab, one_mul]
    have hx0 : x 0 = z j₁ 0 := mul_left_cancel₀ ha.ne' (by linarith)
    ext i; fin_cases i; dsimp; exact hx0
  have htraj : ∀ n : ℕ, detTrajectory g (1 / 2) z₀ n =
      ![((1 / 2 : ℝ) ^ n - 1) • e₀, -e₀, e₀] := by
    intro n
    induction n with
    | zero =>
      rw [detTrajectory_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hz0, hz1, hz2]
    | succ n ih =>
      rw [detTrajectory_succ, ih]
      set c : ℝ := (1 / 2 : ℝ) ^ n - 1
      let zn : Config 3 1 := ![c • e₀, -e₀, e₀]
      have hzn0 : zn 0 = c • e₀ := rfl
      have hzn1 : zn 1 = -e₀ := rfl
      have hzn2 : zn 2 = e₀ := rfl
      have hc_gt : -1 < c := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        dsimp [c]
        linarith
      have hc_le : c ≤ 0 := by
        dsimp [c]
        have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hvch1 : (1 : Fin 3) ∈ vchIndices zn := by
        refine oneD_ext_min zn fun j ↦ ?_
        fin_cases j <;> simp [hzn0, hzn1, hzn2, he₀0]; linarith
      have hvch2 : (2 : Fin 3) ∈ vchIndices zn := by
        refine oneD_ext_max zn fun j ↦ ?_
        fin_cases j <;> simp [hzn0, hzn1, hzn2, he₀0]; linarith
      have hvch0 : (0 : Fin 3) ∉ vchIndices zn := by
        rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
        rintro ⟨_, hext⟩
        have hseg : zn 0 ∈ openSegment ℝ (zn 1) (zn 2) := by
          refine ⟨(1 - c) / 2, (1 + c) / 2, by linarith, by linarith, by ring, ?_⟩
          rw [hzn0, hzn1, hzn2]
          module
        have heq := hext (zn 1) (subset_convexHull ℝ _ ⟨1, rfl⟩)
          (zn 2) (subset_convexHull ℝ _ ⟨2, rfl⟩) hseg
        have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) heq
        simp only [hzn1, hzn0, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, he₀0] at hc
        linarith
      have hcom : centerOfMass zn = (c / 3) • e₀ := by
        rw [centerOfMass_apply, Fin.sum_univ_three, hzn0, hzn1, hzn2]
        module
      have htheta0 : thetaVec g zn 0 = (4 * c / 3) • e₀ := by
        dsimp [g]; rw [thetaVec_normSq, hcom, hzn0]; module
      have htheta1 : thetaVec g zn 1 = (2 * (-1 - c / 3)) • e₀ := by
        dsimp [g]; rw [thetaVec_normSq, hcom, hzn1]; module
      have htheta2 : thetaVec g zn 2 = (2 * (1 - c / 3)) • e₀ := by
        dsimp [g]; rw [thetaVec_normSq, hcom, hzn2]; module
      have hf0 : friendVCH g zn 0 = 1 := by
        rw [friendVCH_def]
        rcases eq_or_lt_of_le hc_le with hc0 | hc_lt
        · have hle1 : argStarMax (vchIndices zn) (vchIndices_nonempty zn)
              (fun j ↦ inner ℝ (thetaVec g zn 0) (zn j - zn 0)) ≤ 1 := by
            refine argStarMax_le_of_max _ _ _ hvch1 fun i _ ↦ ?_
            simp [htheta0, hc0]
          have hmem : argStarMax (vchIndices zn) (vchIndices_nonempty zn)
              (fun j ↦ inner ℝ (thetaVec g zn 0) (zn j - zn 0)) ∈ vchIndices zn :=
            argStarMax_mem _ _ _
          generalize argStarMax (vchIndices zn) (vchIndices_nonempty zn)
              (fun j ↦ inner ℝ (thetaVec g zn 0) (zn j - zn 0)) = x at hle1 hmem ⊢
          fin_cases x
          · exact False.elim (hvch0 hmem)
          · rfl
          · exact False.elim ((by decide : ¬ (2 : Fin 3) ≤ 1) hle1)
        · refine argStarMax_eq_of_strict _ _ _ hvch1 fun i hi hne ↦ ?_
          have hi12 : i = 1 ∨ i = 2 := by
            fin_cases i
            · exact False.elim (hvch0 hi)
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hi12 with rfl | rfl
          · exact False.elim (hne rfl)
          · simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
              star_trivial, dotProduct, htheta0, hzn0, hzn1, hzn2, PiLp.smul_apply, PiLp.neg_apply,
              smul_eq_mul, he₀0]
            nlinarith
      have hf1 : friendVCH g zn 1 = 1 := by
        rw [friendVCH_def]
        refine argStarMax_eq_of_strict _ _ _ hvch1 fun i hi hne ↦ ?_
        have hi12 : i = 1 ∨ i = 2 := by
          fin_cases i
          · exact False.elim (hvch0 hi)
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi12 with rfl | rfl
        · exact False.elim (hne rfl)
        · simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
            star_trivial, dotProduct, htheta1, hzn1, hzn2, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul, he₀0]
          nlinarith
      have hf2 : friendVCH g zn 2 = 2 := by
        rw [friendVCH_def]
        refine argStarMax_eq_of_strict _ _ _ hvch2 fun i hi hne ↦ ?_
        have hi12 : i = 1 ∨ i = 2 := by
          fin_cases i
          · exact False.elim (hvch0 hi)
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi12 with rfl | rfl
        · simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
            star_trivial, dotProduct, htheta2, hzn1, hzn2, PiLp.smul_apply, PiLp.neg_apply,
            smul_eq_mul, he₀0]
          nlinarith
        · exact False.elim (hne rfl)
      funext k
      rw [detStep_apply]
      fin_cases k <;> dsimp [zn]
      · rw [hf0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [pow_succ']
        have hc_eq : (1 - (1 / 2 : ℝ)) • c • e₀ + (1 / 2 : ℝ) • (-e₀) =
            ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n - 1) - 1 / 2) • e₀ := by
          dsimp [c]
          module
        rw [hc_eq]
        congr 1
        norm_num
        ring
      · rw [hf1]; simp; module
      · rw [hf2]; simp; module
  have hconv_V :
      ∀ k : Fin 3, Tendsto (fun n ↦ detTrajectory g (1 / 2) z₀ n k) atTop (nhds (V k)) := by
    intro k
    fin_cases k <;> dsimp
    · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hcoeff : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n - 1)) atTop (nhds (-1)) := by
        simpa using hpow.sub_const 1
      have hsmul := hcoeff.smul_const e₀
      have hfn : (fun n : ℕ ↦ detTrajectory g (1 / 2) z₀ n 0) =
          fun n ↦ ((1 / 2 : ℝ) ^ n - 1) • e₀ := by
        funext n; rw [htraj n]; rfl
      rw [hfn, hV0]
      simpa using hsmul
    · have hfn : (fun n : ℕ ↦ detTrajectory g (1 / 2) z₀ n 1) = fun _ ↦ -e₀ := by
        funext n; rw [htraj n]; rfl
      rw [hfn, hV1]
      exact tendsto_const_nhds
    · have hfn : (fun n : ℕ ↦ detTrajectory g (1 / 2) z₀ n 2) = fun _ ↦ e₀ := by
        funext n; rw [htraj n]; rfl
      rw [hfn, hV2]
      exact tendsto_const_nhds
  have hVvch0 : (0 : Fin 3) ∈ vchIndices V :=
    oneD_ext_min V fun j ↦ by fin_cases j <;> simp [hV0, hV1, hV2, he₀0]
  have hVvch2 : (2 : Fin 3) ∈ vchIndices V :=
    oneD_ext_max V fun j ↦ by fin_cases j <;> simp [hV0, hV1, hV2, he₀0]
  have hVcom : centerOfMass V = (-1 / 3 : ℝ) • e₀ := by
    rw [centerOfMass_apply, Fin.sum_univ_three, hV0, hV1, hV2]
    module
  have hVtheta0 : thetaVec g V 0 = (-4 / 3 : ℝ) • e₀ := by
    dsimp [g]; rw [thetaVec_normSq, hVcom, hV0]; module
  have hVtheta1 : thetaVec g V 1 = (-4 / 3 : ℝ) • e₀ := by
    dsimp [g]; rw [thetaVec_normSq, hVcom, hV1]; module
  have hVtheta2 : thetaVec g V 2 = (8 / 3 : ℝ) • e₀ := by
    dsimp [g]; rw [thetaVec_normSq, hVcom, hV2]; module
  have hVf0 : friendVCH g V 0 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hVvch0 fun i _ ↦ ?_)
    fin_cases i <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hVtheta0, hV0, hV1, hV2,
        smul_eq_mul, he₀0]; norm_num
  have hVf1 : friendVCH g V 1 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hVvch0 fun i _ ↦ ?_)
    fin_cases i <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hVtheta1, hV0, hV1, hV2,
        smul_eq_mul, he₀0]; norm_num
  have hVf2 : friendVCH g V 2 = 2 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ hVvch2 fun i _ hi ↦ ?_
    fin_cases i <;> dsimp
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hVtheta2, hV0, hV2,
        PiLp.neg_apply, smul_eq_mul, he₀0]; norm_num
    · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hVtheta2, hV1, hV2,
        PiLp.neg_apply, smul_eq_mul, he₀0]; norm_num
    · exact False.elim (hi rfl)
  have hVstat : ∀ k : Fin 3, V (friendVCH g V k) = V k := by
    intro k
    fin_cases k <;> simp [hVf0, hVf1, hVf2, hV0, hV1, hV2]
  obtain ⟨V', hconv_V', _, n_star, hn_star_pos, _, hedge_pers,
    N_inf, instN, I, W, hI_ne, hI_disj, hI_part, hW_inj, hlim_W, hext_W,
    hclust_edge, hclust_mat⟩ :=
    detTrajectory_quadratic_oneD_converges (Δt := 1 / 2) (by norm_num) (by norm_num) z₀
  have hV_eq : V' = V := by
    funext k
    exact tendsto_nhds_unique (hconv_V' k) (hconv_V k)
  subst hV_eq
  have hN_inf_eq : N_inf = 2 := by
    have hrange : Set.range W = ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        obtain ⟨k, hk⟩ := hI_ne p
        have hVk : V k = W p :=
          tendsto_nhds_unique (hconv_V k) (hlim_W p k hk)
        rw [← hVk]
        fin_cases k <;> simp [hV0, hV1, hV2]
      · rintro (rfl | rfl)
        · obtain ⟨p, hp, _⟩ := hI_part 0
          exact ⟨p, tendsto_nhds_unique (hlim_W p 0 hp) (hconv_V 0)⟩
        · obtain ⟨p, hp, _⟩ := hI_part 2
          exact ⟨p, tendsto_nhds_unique (hlim_W p 2 hp) (hconv_V 2)⟩
    have hcard_range :
        (Finset.univ : Finset (Fin N_inf)).card = ({-e₀, e₀} : Finset _).card := by
      have hfin_eq : (Finset.univ.image W) = ({-e₀, e₀} : Finset (EuclideanSpace ℝ (Fin 1))) := by
        ext x
        simpa [Set.ext_iff] using congr_fun (congr_arg Set.Mem hrange) x
      rw [← Finset.card_image_of_injective Finset.univ hW_inj, hfin_eq]
    have hne_pts : (-e₀ : EuclideanSpace ℝ (Fin 1)) ≠ e₀ := by
      intro h
      have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h
      simp [he₀0] at hc
      norm_num at hc
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne_pts] at hcard_range
    exact hcard_range
  exact ⟨hconv_V, hVstat, hVf1, N_inf, instN, I, W, hN_inf_eq, hI_ne, hI_disj, hI_part, hW_inj,
    hlim_W, hext_W, n_star, hn_star_pos, hedge_pers, hclust_edge, hclust_mat⟩

private def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma pt2_0 (x y : ℝ) : pt2 x y 0 = x := rfl

private lemma pt2_1 (x y : ℝ) : pt2 x y 1 = y := rfl

private def twoDConfig (c : ℝ) : Config 6 2 :=
  ![pt2 0 0, pt2 0 1, pt2 1 2, pt2 0 0, pt2 0 1, pt2 (1 - c) (2 - (3 / 2 : ℝ) * c)]

private lemma twoDConfig_0 (c : ℝ) : twoDConfig c 0 = pt2 0 0 := rfl
private lemma twoDConfig_1 (c : ℝ) : twoDConfig c 1 = pt2 0 1 := rfl
private lemma twoDConfig_2 (c : ℝ) : twoDConfig c 2 = pt2 1 2 := rfl
private lemma twoDConfig_3 (c : ℝ) : twoDConfig c 3 = pt2 0 0 := rfl
private lemma twoDConfig_4 (c : ℝ) : twoDConfig c 4 = pt2 0 1 := rfl
private lemma twoDConfig_5 (c : ℝ) :
    twoDConfig c 5 = pt2 (1 - c) (2 - (3 / 2 : ℝ) * c) := rfl

private lemma twoD_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]

private lemma twoDConfig_hull_subset {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100) :
    convexHull ℝ (Set.range (twoDConfig c)) ⊆
      {w : EuclideanSpace ℝ (Fin 2) | 0 ≤ w 0 ∧ 2 * w 0 - w 1 ≤ 0 ∧ w 1 - w 0 ≤ 1} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> dsimp
    · rw [twoDConfig_0, pt2_0, pt2_1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [twoDConfig_1, pt2_0, pt2_1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [twoDConfig_2, pt2_0, pt2_1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [twoDConfig_3, pt2_0, pt2_1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [twoDConfig_4, pt2_0, pt2_1]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    · rw [twoDConfig_5, pt2_0, pt2_1]; refine ⟨by linarith, by linarith, by linarith⟩
  · intro x hx y hy a b ha hb _
    rcases hx with ⟨hx0, hx1, hx2⟩
    rcases hy with ⟨hy0, hy1, hy2⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma twoDConfig_vch_0 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100) :
    (0 : Fin 6) ∈ vchIndices (twoDConfig c) := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, _, hcomb⟩ := hxy
  have hxs := twoDConfig_hull_subset hc0 hc1 hx
  have hys := twoDConfig_hull_subset hc0 hc1 hy
  have h0 : u * x 0 + v * y 0 = 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcomb
    simpa [twoDConfig_0, pt2_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have h1 : u * x 1 + v * y 1 = 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hcomb
    simpa [twoDConfig_0, pt2_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hx0 : x 0 = 0 := by nlinarith [hxs.1, hys.1]
  have hx1 : x 1 = 0 := by nlinarith [hxs.1, hxs.2.1, hys.1, hys.2.1]
  ext i
  fin_cases i <;> dsimp
  · simpa [twoDConfig_0, pt2_0] using hx0
  · simpa [twoDConfig_0, pt2_1] using hx1

private lemma twoDConfig_vch_1 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100) :
    (1 : Fin 6) ∈ vchIndices (twoDConfig c) := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ ⟨1, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
  have hxs := twoDConfig_hull_subset hc0 hc1 hx
  have hys := twoDConfig_hull_subset hc0 hc1 hy
  have h0 : u * x 0 + v * y 0 = 0 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcomb
    simpa [twoDConfig_1, pt2_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have h1 : u * x 1 + v * y 1 = 1 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hcomb
    simpa [twoDConfig_1, pt2_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hx0 : x 0 = 0 := by nlinarith [hxs.1, hys.1]
  have hy0 : y 0 = 0 := by nlinarith [hxs.1, hys.1]
  have hx1 : x 1 = 1 := by nlinarith [hxs.2.2, hys.2.2]
  ext i
  fin_cases i <;> dsimp
  · simpa [twoDConfig_1, pt2_0] using hx0
  · simpa [twoDConfig_1, pt2_1] using hx1

private lemma twoDConfig_vch_2 {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 100) :
    (2 : Fin 6) ∈ vchIndices (twoDConfig c) := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ _ ⟨2, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hxy
  have hxs := twoDConfig_hull_subset hc0 hc1 hx
  have hys := twoDConfig_hull_subset hc0 hc1 hy
  have h0 : u * x 0 + v * y 0 = 1 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hcomb
    simpa [twoDConfig_2, pt2_0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have h1 : u * x 1 + v * y 1 = 2 := by
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hcomb
    simpa [twoDConfig_2, pt2_1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hx0 : x 0 = 1 := by nlinarith [hxs.2.1, hxs.2.2, hys.2.1, hys.2.2]
  have hx1 : x 1 = 2 := by nlinarith [hxs.2.1, hxs.2.2, hys.2.1, hys.2.2]
  ext i
  fin_cases i <;> dsimp
  · simpa [twoDConfig_2, pt2_0] using hx0
  · simpa [twoDConfig_2, pt2_1] using hx1

private lemma twoDConfig_not_vch_5 {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) :
    (5 : Fin 6) ∉ vchIndices (twoDConfig c) := by
  rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
  rintro ⟨_, hext⟩
  let mid : EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • twoDConfig c 0 + (1 / 2 : ℝ) • twoDConfig c 1
  have hmid : mid ∈ convexHull ℝ (Set.range (twoDConfig c)) :=
    (convex_convexHull ℝ (Set.range (twoDConfig c)))
      (subset_convexHull ℝ (Set.range (twoDConfig c)) ⟨0, rfl⟩)
      (subset_convexHull ℝ (Set.range (twoDConfig c)) ⟨1, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have hseg : twoDConfig c 5 ∈ openSegment ℝ (twoDConfig c 2) mid := by
    refine ⟨1 - c, c, by linarith, hc0, by ring, ?_⟩
    ext i
    fin_cases i <;> dsimp
    · simp [mid, twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_5, pt2_0]
    · simp [mid, twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_5, pt2_1]; ring
  have heq := hext (twoDConfig c 2) (subset_convexHull ℝ _ ⟨2, rfl⟩) mid hmid hseg
  have hcoord := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
  simp only [twoDConfig_2, twoDConfig_5, pt2_0] at hcoord
  linarith

private lemma twoDConfig_centerOfMass (c : ℝ) :
    centerOfMass (twoDConfig c) = pt2 (1 / 3 - c / 6) (1 - c / 4) := by
  rw [centerOfMass_apply, Fin.sum_univ_six]
  ext i
  fin_cases i <;> dsimp <;>
    simp [twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_3, twoDConfig_4, twoDConfig_5,
      pt2_0, pt2_1] <;> ring

private lemma twoDConfig_friendVCH {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2
    friendVCH g (twoDConfig c) 0 = 0 ∧
    friendVCH g (twoDConfig c) 1 = 1 ∧
    friendVCH g (twoDConfig c) 2 = 2 ∧
    friendVCH g (twoDConfig c) 3 = 0 ∧
    friendVCH g (twoDConfig c) 4 = 1 ∧
    friendVCH g (twoDConfig c) 5 = 2 := by
  intro g
  have hvch0 := twoDConfig_vch_0 hc0.le hc1
  have hvch1 := twoDConfig_vch_1 hc0.le hc1
  have hvch2 := twoDConfig_vch_2 hc0.le hc1
  have hvch5 := twoDConfig_not_vch_5 hc0 hc1
  have htheta : ∀ k : Fin 6, thetaVec g (twoDConfig c) k =
      (2 : ℝ) • (twoDConfig c k - centerOfMass (twoDConfig c)) := fun k ↦
    thetaVec_normSq (twoDConfig c) k
  have hinner : ∀ k j : Fin 6,
      inner ℝ (thetaVec g (twoDConfig c) k) (twoDConfig c j - twoDConfig c k) =
        2 * ((twoDConfig c k 0 - centerOfMass (twoDConfig c) 0) *
            (twoDConfig c j 0 - twoDConfig c k 0) +
          (twoDConfig c k 1 - centerOfMass (twoDConfig c) 1) *
            (twoDConfig c j 1 - twoDConfig c k 1)) := by
    intro k j
    rw [htheta k, twoD_inner_eq, PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hcm0 : centerOfMass (twoDConfig c) 0 = 1 / 3 - c / 6 := by
    rw [twoDConfig_centerOfMass, pt2_0]
  have hcm1 : centerOfMass (twoDConfig c) 1 = 1 - c / 4 := by
    rw [twoDConfig_centerOfMass, pt2_1]
  have hf0 : friendVCH g (twoDConfig c) 0 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hvch0 fun i hi ↦ ?_)
    fin_cases i <;> dsimp
    · exact le_rfl
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_0, twoDConfig_1, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_0, twoDConfig_2, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, twoDConfig_0, twoDConfig_3]
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_0, twoDConfig_4, pt2_0, pt2_1]; linarith
    · exact False.elim (hvch5 hi)
  have hf3 : friendVCH g (twoDConfig c) 3 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hvch0 fun i hi ↦ ?_)
    fin_cases i <;> dsimp
    · exact le_rfl
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_3, twoDConfig_0, twoDConfig_1, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_3, twoDConfig_0, twoDConfig_2, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, twoDConfig_3, twoDConfig_0]
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_3, twoDConfig_0, twoDConfig_4, pt2_0, pt2_1]; linarith
    · exact False.elim (hvch5 hi)
  have hf1 : friendVCH g (twoDConfig c) 1 = 1 := by
    rw [friendVCH_def]
    have hle1 : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 1) (twoDConfig c j - twoDConfig c 1)) ≤ 1 := by
      refine argStarMax_le_of_max _ _ _ hvch1 fun i hi ↦ ?_
      fin_cases i <;> dsimp
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_0, twoDConfig_1, pt2_0, pt2_1]; linarith
      · exact le_rfl
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_1, twoDConfig_2, pt2_0, pt2_1]; linarith
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_1, twoDConfig_3, pt2_0, pt2_1]; linarith
      · rw [hinner, hinner, twoDConfig_1, twoDConfig_4]
      · exact False.elim (hvch5 hi)
    have hge1 : 1 ≤ argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 1) (twoDConfig c j - twoDConfig c 1)) := by
      have hne0 : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
          (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 1)
            (twoDConfig c j - twoDConfig c 1)) ≠ 0 := by
        intro h0
        have hmax := le_argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
          (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 1) (twoDConfig c j - twoDConfig c 1)) hvch1
        rw [h0, hinner, hinner, hcm0, hcm1] at hmax
        simp only [twoDConfig_0, twoDConfig_1, pt2_0, pt2_1] at hmax
        linarith
      generalize hfx : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 1)
          (twoDConfig c j - twoDConfig c 1)) = x at hne0
      fin_cases x
      · exact False.elim (hne0 rfl)
      all_goals decide
    exact le_antisymm hle1 hge1
  have hf4 : friendVCH g (twoDConfig c) 4 = 1 := by
    rw [friendVCH_def]
    have hle1 : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 4) (twoDConfig c j - twoDConfig c 4)) ≤ 1 := by
      refine argStarMax_le_of_max _ _ _ hvch1 fun i hi ↦ ?_
      fin_cases i <;> dsimp
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_4, twoDConfig_0, twoDConfig_1, pt2_0, pt2_1]; linarith
      · exact le_rfl
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_4, twoDConfig_1, twoDConfig_2, pt2_0, pt2_1]; linarith
      · rw [hinner, hinner, hcm0, hcm1]
        simp only [twoDConfig_4, twoDConfig_1, twoDConfig_3, pt2_0, pt2_1]; linarith
      · rw [hinner, hinner, twoDConfig_4, twoDConfig_1]
      · exact False.elim (hvch5 hi)
    have hge1 : 1 ≤ argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 4) (twoDConfig c j - twoDConfig c 4)) := by
      have hne0 : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
          (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 4)
            (twoDConfig c j - twoDConfig c 4)) ≠ 0 := by
        intro h0
        have hmax := le_argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
          (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 4) (twoDConfig c j - twoDConfig c 4)) hvch1
        rw [h0, hinner, hinner, hcm0, hcm1] at hmax
        simp only [twoDConfig_4, twoDConfig_0, twoDConfig_1, pt2_0, pt2_1] at hmax
        linarith
      generalize hfx : argStarMax (vchIndices (twoDConfig c)) (vchIndices_nonempty _)
        (fun j ↦ inner ℝ (thetaVec g (twoDConfig c) 4)
          (twoDConfig c j - twoDConfig c 4)) = x at hne0
      fin_cases x
      · exact False.elim (hne0 rfl)
      all_goals decide
    exact le_antisymm hle1 hge1
  have hf2 : friendVCH g (twoDConfig c) 2 = 2 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ hvch2 fun i hi hne ↦ ?_
    fin_cases i <;> dsimp
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_0, twoDConfig_2, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_1, twoDConfig_2, pt2_0, pt2_1]; linarith
    · exact False.elim (hne rfl)
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_2, twoDConfig_3, pt2_0, pt2_1]; linarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_2, twoDConfig_4, pt2_0, pt2_1]; linarith
    · exact False.elim (hvch5 hi)
  have hf5 : friendVCH g (twoDConfig c) 5 = 2 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ hvch2 fun i hi hne ↦ ?_
    fin_cases i <;> dsimp
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_0, twoDConfig_2, twoDConfig_5, pt2_0, pt2_1]; nlinarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_1, twoDConfig_2, twoDConfig_5, pt2_0, pt2_1]; nlinarith
    · exact False.elim (hne rfl)
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_2, twoDConfig_3, twoDConfig_5, pt2_0, pt2_1]; nlinarith
    · rw [hinner, hinner, hcm0, hcm1]
      simp only [twoDConfig_2, twoDConfig_4, twoDConfig_5, pt2_0, pt2_1]; nlinarith
    · exact False.elim (hvch5 hi)
  exact ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩

private lemma twoDConfig_detStep {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 100) :
    detStep (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) (1 / 2) (twoDConfig c) =
      twoDConfig (c / 2) := by
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := twoDConfig_friendVCH hc0 hc1
  ext k i
  rw [detStep_apply]
  fin_cases k <;> fin_cases i <;> dsimp
  · rw [hf0]; simp only [twoDConfig_0, pt2_0]; ring
  · rw [hf0]; simp only [twoDConfig_0, pt2_1]; ring
  · rw [hf1]; simp only [twoDConfig_1, pt2_0]; ring
  · rw [hf1]; simp only [twoDConfig_1, pt2_1]; ring
  · rw [hf2]; simp only [twoDConfig_2, pt2_0]; ring
  · rw [hf2]; simp only [twoDConfig_2, pt2_1]; ring
  · rw [hf3]; simp only [twoDConfig_3, twoDConfig_0, pt2_0]; ring
  · rw [hf3]; simp only [twoDConfig_3, twoDConfig_0, pt2_1]; ring
  · rw [hf4]; simp only [twoDConfig_4, twoDConfig_1, pt2_0]; ring
  · rw [hf4]; simp only [twoDConfig_4, twoDConfig_1, pt2_1]; ring
  · rw [hf5]; simp only [twoDConfig_5, twoDConfig_2, pt2_0]; ring
  · rw [hf5]; simp only [twoDConfig_5, twoDConfig_2, pt2_1]; ring

private lemma twoDConfig_traj (n : ℕ) :
    detTrajectory (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) (1 / 2) (twoDConfig (1 / 100)) n =
      twoDConfig ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp [detTrajectory_zero]
  | succ n ih =>
    rw [detTrajectory_succ, ih]
    have hc0 : 0 < (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
    have hc1 : (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 / 100 := by
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [twoDConfig_detStep hc0 hc1, pow_succ]
    congr 1
    ring

/-- Erratum 1c counterexample (`N = 6, D = 2`, `g(w) = \|w\|^2`, `\Delta t = 1/2`,
`z_0 = [(0, 0), (0, 1), (1, 2), (0, 0), (0, 1), (99/100, 1985/1000)]`): under all standing
hypotheses (`g \in C^\infty`, convex, even, nonnegative, `0 < \Delta t < 1`), the deterministic
trajectory converges to `V = [(0, 0), (0, 1), (1, 2), (0, 0), (0, 1), (1, 2)]` (`N_\infty = 3`
extreme-point clusters), yet at the limit configuration `V`, agent `1` satisfies
`\theta[1, V] = (-2/3, 0)`, `friendVCH g V 1 = 0`, `V (friendVCH g V 1) = (0, 0) \ne (0, 1) = V 1`,
and `detStep g (1/2) V \ne V`. Thus neither `l(k) = k` (`ieee_new.tex:620`) nor positional
stationarity `V (friendVCH g V k) = V k` holds at limit configurations of convergent 2D quadratic
trajectories. -/
theorem erratum_thm1_limit_not_stationary :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let z₀ : Config 6 2 :=
      ![0, e₁, e₀ + (2 : ℝ) • e₁, 0, e₁, (99 / 100 : ℝ) • e₀ + (1985 / 1000 : ℝ) • e₁]
    let V : Config 6 2 := ![0, e₁, e₀ + (2 : ℝ) • e₁, 0, e₁, e₀ + (2 : ℝ) • e₁]
    ConvexOn ℝ Set.univ g ∧
      (∀ w, g (-w) = g w) ∧
      ContDiff ℝ ⊤ g ∧
      (∀ w, 0 ≤ g w) ∧
      Tendsto (detTrajectory g (1 / 2) z₀) atTop (nhds V) ∧
      friendVCH g V 1 = 0 ∧
      V (friendVCH g V 1) ≠ V 1 ∧
      detStep g (1 / 2) V ≠ V := by
  intro g e₀ e₁ z₀ V
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h1 : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
        (a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2) =
        a * b * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real]
      have ha1 : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb1 : b * (1 - b) = a * b := by rw [← hab]; ring
      nlinarith [ha1, hb1]
    have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    dsimp only [g, smul_eq_mul]
    linarith
  have hg_even : ∀ w, g (-w) = g w := fun w ↦ by simp [g]
  have hg_smooth : ContDiff ℝ ⊤ g := by
    have hfn : g = fun w ↦ inner ℝ w w := by
      funext w
      exact (real_inner_self_eq_norm_sq w).symm
    rw [hfn]
    exact contDiff_id.inner ℝ contDiff_id
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ sq_nonneg _
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hz0_eq : z₀ = twoDConfig (1 / 100) := by
    ext k i
    fin_cases k <;> fin_cases i <;> dsimp <;>
      simp [z₀, twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_3, twoDConfig_4, twoDConfig_5,
        pt2_0, pt2_1, he₀_0, he₀_1, he₁_0, he₁_1] <;> norm_num
  have hV_eq : V = twoDConfig 0 := by
    ext k i
    fin_cases k <;> fin_cases i <;> dsimp <;>
      simp [V, twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_3, twoDConfig_4, twoDConfig_5,
        pt2_0, pt2_1, he₀_0, he₀_1, he₁_0, he₁_1]
  have htend : Tendsto (detTrajectory g (1 / 2) z₀) atTop (nhds V) := by
    rw [tendsto_pi_nhds]
    intro k
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim_c : Tendsto (fun n : ℕ ↦ (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      rw [← mul_zero (1 / 100 : ℝ)]
      exact hpow.const_mul (1 / 100 : ℝ)
    have hcont : Continuous (fun c : ℝ ↦ twoDConfig c k) := by
      have hpt : Continuous (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      fin_cases k <;> dsimp
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · simp only [twoDConfig_5]
        exact hpt.comp ((continuous_const.sub continuous_id).prodMk
          (continuous_const.sub (continuous_const.mul continuous_id)))
    have hfn : (fun n : ℕ ↦ detTrajectory g (1 / 2) z₀ n k) =
        fun n ↦ twoDConfig ((1 / 100 : ℝ) * (1 / 2 : ℝ) ^ n) k := by
      funext n
      rw [hz0_eq, twoDConfig_traj n]
    rw [hfn, hV_eq]
    exact (hcont.continuousAt.tendsto).comp hlim_c
  have hvch0 : (0 : Fin 6) ∈ vchIndices V := by
    rw [hV_eq]; exact twoDConfig_vch_0 le_rfl (by norm_num)
  have hVcm0 : centerOfMass V 0 = 1 / 3 := by
    rw [hV_eq, twoDConfig_centerOfMass, pt2_0]; norm_num
  have hVcm1 : centerOfMass V 1 = 1 := by
    rw [hV_eq, twoDConfig_centerOfMass, pt2_1]; norm_num
  have hinnerV : ∀ j : Fin 6,
      inner ℝ (thetaVec g V 1) (V j - V 1) =
        2 * ((V 1 0 - centerOfMass V 0) * (V j 0 - V 1 0) +
          (V 1 1 - centerOfMass V 1) * (V j 1 - V 1 1)) := by
    intro j
    rw [thetaVec_normSq V 1, twoD_inner_eq, PiLp.smul_apply, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hV_coord : ∀ k : Fin 6,
      (k = 0 → V k 0 = 0 ∧ V k 1 = 0) ∧
      (k = 1 → V k 0 = 0 ∧ V k 1 = 1) ∧
      (k = 2 → V k 0 = 1 ∧ V k 1 = 2) ∧
      (k = 3 → V k 0 = 0 ∧ V k 1 = 0) ∧
      (k = 4 → V k 0 = 0 ∧ V k 1 = 1) ∧
      (k = 5 → V k 0 = 1 ∧ V k 1 = 2) := by
    intro k
    rw [hV_eq]
    fin_cases k <;> dsimp <;>
      simp [twoDConfig_0, twoDConfig_1, twoDConfig_2, twoDConfig_3, twoDConfig_4, twoDConfig_5,
        pt2_0, pt2_1]
  have hV00 : V 0 0 = 0 := (hV_coord 0).1 rfl |>.1
  have hV01 : V 0 1 = 0 := (hV_coord 0).1 rfl |>.2
  have hV10 : V 1 0 = 0 := (hV_coord 1).2.1 rfl |>.1
  have hV11 : V 1 1 = 1 := (hV_coord 1).2.1 rfl |>.2
  have hV20 : V 2 0 = 1 := (hV_coord 2).2.2.1 rfl |>.1
  have hV21 : V 2 1 = 2 := (hV_coord 2).2.2.1 rfl |>.2
  have hV30 : V 3 0 = 0 := (hV_coord 3).2.2.2.1 rfl |>.1
  have hV31 : V 3 1 = 0 := (hV_coord 3).2.2.2.1 rfl |>.2
  have hV40 : V 4 0 = 0 := (hV_coord 4).2.2.2.2.1 rfl |>.1
  have hV41 : V 4 1 = 1 := (hV_coord 4).2.2.2.2.1 rfl |>.2
  have hV50 : V 5 0 = 1 := (hV_coord 5).2.2.2.2.2 rfl |>.1
  have hV51 : V 5 1 = 2 := (hV_coord 5).2.2.2.2.2 rfl |>.2
  have hVf1 : friendVCH g V 1 = 0 := by
    rw [friendVCH_def]
    refine Fin.le_zero_iff.mp (argStarMax_le_of_max _ _ _ hvch0 fun i _ ↦ ?_)
    fin_cases i <;> dsimp
    · exact le_rfl
    · rw [hinnerV, hinnerV, hVcm0, hVcm1, hV00, hV01, hV10, hV11]; norm_num
    · rw [hinnerV, hinnerV, hVcm0, hVcm1, hV00, hV01, hV10, hV11, hV20, hV21]; norm_num
    · rw [hinnerV, hinnerV, hVcm0, hVcm1, hV00, hV01, hV10, hV11, hV30, hV31]
    · rw [hinnerV, hinnerV, hVcm0, hVcm1, hV00, hV01, hV10, hV11, hV40, hV41]; norm_num
    · rw [hinnerV, hinnerV, hVcm0, hVcm1, hV00, hV01, hV10, hV11, hV50, hV51]; norm_num
  have hV_ne : V (friendVCH g V 1) ≠ V 1 := by
    rw [hVf1]
    intro h
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    rw [hV01, hV11] at hc
    norm_num at hc
  have hstep_ne : detStep g (1 / 2) V ≠ V := by
    intro h
    exact hV_ne ((detStep_eq_self_iff_val g (by norm_num) V).mp h 1)
  exact ⟨hg_conv, hg_even, hg_smooth, hg_nonneg, htend, hVf1, hV_ne, hstep_ne⟩

end

end Papers.arxiv_2312_14599
