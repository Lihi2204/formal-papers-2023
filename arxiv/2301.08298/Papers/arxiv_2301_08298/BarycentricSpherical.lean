module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.DiscreteBounds

/-!
# Barycentric Spherical Density Bounds (Lemma 14) and Restricted Ball Measure (Remark 15)

This module formalizes Section 3 of Marta Llorente, María Eugenia Mera, and Manuel Morán,
*"On the Centred Hausdorff Measure of the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Continuous and discrete barycentric spherical densities (Eqs. (32)–(33))**:
   `barycentricSphericalMaxDensity` ($C_{sph}(x_b)$),
   `exists_isMaxOn_barycentricSphericalMaxDensity`,
   `discreteBarycentricSphericalCandidates`, `discreteBarycentricSphericalSymmCandidates`,
   `discreteBarycentricSphericalSymmCandidates_eq` (symmetry reduction to $x \in A_k \cap S_2$
   with $x_1 \le 1/2$), `discreteBarycentricSphericalMaxDensity` ($C_{sph}^k(x_b)$), and
   `discreteBarycentricSphericalMaxDensity_eq_symm`.
2. **Lemma 14 and spherical upper bound (Eq. (34))**:
   `discreteBarycentricSphericalLowerBound` ($\underline{C}_{sph}^k(x_b)$),
   `discreteBarycentricSphericalScaleFactor` ($K_k^{sph} = (1 + 2^{2-k}\sqrt{3})^s$),
   `discreteBarycentricSphericalUpperBound` ($\overline{C}_{sph}^k(x_b)$),
   `barycentricSphericalDensity_bounds` ($\underline{C}_{sph}^k(x_b) \le C_{sph}(x_b) \le
   \overline{C}_{sph}^k(x_b)$ for $k \ge 3$), and
   `sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric`
   ($\mathcal{H}_{sph}^s(S) \le (C_{sph}(x_b))^{-1}$).
3. **Remark 15 (Eqs. (35)–(36))**:
   `centeredHausdorffMeasure_restrict_closedBall_eq`
   ($C^s\lfloor_S(B(x, d)) = C^s(S)\,\mu^*(B(x, d))$) and
   `centeredHausdorffMeasure_restrict_closedBall_bounds`
   ($C_k^{\inf} \mu_k(B(x, d - 2^{-k})) \le C^s\lfloor_S(B(x, d)) \le
   C_k^{\sup} \mu_k(B(x, d + 2^{-k}))$ for $k \ge 4$ and $d > 2^{-k}$).

## Main declarations

- `barycentricSphericalMaxDensity`, `exists_isMaxOn_barycentricSphericalMaxDensity`.
- `discreteBarycentricSphericalCandidates`, `discreteBarycentricSphericalSymmCandidates`,
  `discreteBarycentricSphericalSymmCandidates_eq`, `discreteBarycentricSphericalMaxDensity`,
  `discreteBarycentricSphericalMaxDensity_eq_symm`, `exists_discreteBarycentricSphericalMaximizer`.
- `discreteBarycentricSphericalLowerBound`, `discreteBarycentricSphericalScaleFactor`,
  `discreteBarycentricSphericalUpperBound`, `barycentricSphericalDensity_bounds`,
  `sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric`.
- `centeredHausdorffMeasure_restrict_closedBall_eq`,
  `centeredHausdorffMeasure_restrict_closedBall_bounds`.

## Source correspondence

- Section 3 (Eqs. (32)–(33)): maximum $\mu^*$- and
  $\mu_k$-densities of balls centered at the barycenter $x_b = (1/2, \sqrt{3}/6)$ for radii
  $d \in [\sqrt{3}/12, \sqrt{3}/3]$ and symmetry reduction to $A_k \cap S_2$ with $x_1 \le 1/2$.
- Lemma 14 and Eq. (34): two-sided discrete bounds on
  $C_{sph}(x_b)$ for $k \ge 3$ and upper bound on $\mathcal{H}_{sph}^s(S)$.
- Remark 15 (Eqs. (35)–(36)): exact scaling and discrete bounds for
  $C^s\lfloor_S(B(x, d))$.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics MeasureTheory PaperLib.MeasureTheory Set Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

/-! ### Continuous and Discrete Barycentric Spherical Densities -/

section BarycentricSphericalSection

private lemma closedBallDensity_sierpinskiMeasure_toReal_eq {x : EuclideanSpace ℝ (Fin 2)}
    {d : ℝ} (hd : 0 < d) :
    (closedBallDensity sierpinskiMeasure sierpinskiDim x d).toReal =
      (sierpinskiMeasure (Metric.closedBall x d)).toReal / (2 * d) ^ sierpinskiDim := by
  rw [closedBallDensity_def, ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

private lemma closedBallDensity_sierpinskiApproxMeasure_toReal_eq {k : ℕ}
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) :
    (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x d).toReal =
      (sierpinskiApproxMeasure k (Metric.closedBall x d)).toReal / (2 * d) ^ sierpinskiDim := by
  rw [closedBallDensity_def, ENNReal.toReal_div, ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

/-- Maximum continuous barycentric spherical density (Eq. (32)):
$C_{sph}(x_b) := \max \left\{ \theta_{\mu^*}^s(x_b, d) :
\frac{\sqrt{3}}{12} \le d \le \frac{\sqrt{3}}{3} \right\}$. -/
@[expose]
noncomputable def barycentricSphericalMaxDensity : ℝ :=
  sSup ((fun d : ℝ ↦
    (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal) ''
      Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3))

lemma barycentricSphericalMaxDensity_def :
    barycentricSphericalMaxDensity =
      sSup ((fun d : ℝ ↦
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal) ''
          Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3)) := rfl

/-- The maximum $C_{sph}(x_b)$ (Eq. (32)) is attained at some
$D \in [\sqrt{3}/12, \sqrt{3}/3]$. -/
theorem exists_isMaxOn_barycentricSphericalMaxDensity :
    ∃ D ∈ Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3),
      IsMaxOn (fun d : ℝ ↦
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal)
        (Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3)) D ∧
      barycentricSphericalMaxDensity =
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter D).toReal := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let I : Set ℝ := Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3)
  have hI_ne : I.Nonempty := ⟨Real.sqrt 3 / 12, le_rfl, by linarith⟩
  let g : ℝ → ℝ := fun d ↦
    (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter d)).toReal /
      (2 * d) ^ sierpinskiDim
  have hg_cont : ContinuousOn g I := by
    refine ContinuousOn.div
      (continuous_sierpinskiMeasure_closedBall.comp
        (Continuous.prodMk_right sierpinskiBarycenter)).continuousOn
      ((continuous_const.mul continuous_id).continuousOn.rpow continuousOn_const
        fun d hd ↦ Or.inl ?_)
      fun d hd ↦ ?_
    · have hpos : 0 < 2 * d := by linarith [hd.1]
      exact hpos.ne'
    · have : 0 < d := by linarith [hd.1]
      exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  obtain ⟨D, hDI, hD_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hg_cont
  have hfg : ∀ d ∈ I,
      (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal = g d :=
    fun d hd ↦ closedBallDensity_sierpinskiMeasure_toReal_eq (by linarith [hd.1])
  have hD_max' : IsMaxOn (fun d : ℝ ↦
      (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter d).toReal) I D := by
    rw [isMaxOn_iff]
    intro d hd
    rw [hfg d hd, hfg D hDI]
    exact hD_max hd
  refine ⟨D, hDI, hD_max', ?_⟩
  dsimp [barycentricSphericalMaxDensity]
  refine le_antisymm ?_ (le_csSup
    ⟨g D, by rintro _ ⟨d, hd, rfl⟩; dsimp only; rw [hfg d hd]; exact hD_max hd⟩ ⟨D, hDI, rfl⟩)
  refine csSup_le (hI_ne.image _) ?_
  rintro _ ⟨d, hd, rfl⟩
  exact hD_max' hd

/-- Discrete candidate radii $\{|x - x_b| : x \in A_k\}$ (Eq. (33)). -/
@[expose]
noncomputable def discreteBarycentricSphericalCandidates (k : ℕ) : Finset ℝ :=
  (sierpinskiApproxFinset k).image fun x ↦ dist x sierpinskiBarycenter

lemma discreteBarycentricSphericalCandidates_def (k : ℕ) :
    discreteBarycentricSphericalCandidates k =
      (sierpinskiApproxFinset k).image fun x ↦ dist x sierpinskiBarycenter := rfl

/-- Symmetry-reduced discrete candidate radii
$\{|x - x_b| : x = (x_1, x_2) \in A_k \cap S_2,\ x_1 \le 1/2\}$ (Eq. (33)). -/
@[expose]
noncomputable def discreteBarycentricSphericalSymmCandidates (k : ℕ) : Finset ℝ :=
  (@Finset.filter _ (fun x ↦
    x ∈ sierpinskiCylinder [2] ∧ x 0 ≤ 1 / 2) (Classical.decPred _)
    (sierpinskiApproxFinset k)).image fun x ↦ dist x sierpinskiBarycenter

lemma discreteBarycentricSphericalSymmCandidates_def (k : ℕ) :
    discreteBarycentricSphericalSymmCandidates k =
      (@Finset.filter _ (fun x ↦
        x ∈ sierpinskiCylinder [2] ∧ x 0 ≤ 1 / 2) (Classical.decPred _)
        (sierpinskiApproxFinset k)).image fun x ↦ dist x sierpinskiBarycenter := rfl

private lemma sierpinskiReflect_approxSet :
    ∀ {k : ℕ}, 1 ≤ k → ∀ (i : Fin 3) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ sierpinskiApproxSet k → sierpinskiReflect i x ∈ sierpinskiApproxSet k
  | 0, _, _, _, _ => by omega
  | 1, _, i, x, hx => by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [sierpinskiApproxSet_one] at hx ⊢
    rcases hx with ⟨j, rfl⟩
    rcases fin3_eq_local i with rfl | rfl | rfl <;>
      rcases fin3_eq_local j with rfl | rfl | rfl
    · exact ⟨0, by ext idx; fin_cases idx <;>
        simp [sierpinskiReflect_zero_apply, sierpinskiVertex_zero]⟩
    · exact ⟨2, by ext idx; fin_cases idx <;>
        simp [sierpinskiReflect_zero_apply, sierpinskiVertex_one, sierpinskiVertex_two]⟩
    · exact ⟨1, by
        ext idx; fin_cases idx
        · simp [sierpinskiReflect_zero_apply, sierpinskiVertex_one, sierpinskiVertex_two]
          ring_nf; rw [hsq3]; ring
        · simp [sierpinskiReflect_zero_apply, sierpinskiVertex_one, sierpinskiVertex_two]
          ring⟩
    · exact ⟨2, by
        ext idx; fin_cases idx
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_zero, sierpinskiVertex_two]
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_zero, sierpinskiVertex_two]⟩
    · exact ⟨1, by
        ext idx; fin_cases idx
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_one]; ring
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_one]⟩
    · exact ⟨0, by
        ext idx; fin_cases idx
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_zero, sierpinskiVertex_two]
          ring_nf; rw [hsq3]; ring
        · simp [sierpinskiReflect_one_apply, sierpinskiVertex_zero, sierpinskiVertex_two]
          ring⟩
    · exact ⟨1, by ext idx; fin_cases idx <;>
        simp [sierpinskiReflect_two_apply, sierpinskiVertex_zero, sierpinskiVertex_one]⟩
    · exact ⟨0, by ext idx; fin_cases idx <;>
        simp [sierpinskiReflect_two_apply, sierpinskiVertex_zero, sierpinskiVertex_one]⟩
    · exact ⟨2, by
        ext idx; fin_cases idx
        · simp [sierpinskiReflect_two_apply, sierpinskiVertex_two]; ring
        · simp [sierpinskiReflect_two_apply, sierpinskiVertex_two]⟩
  | m + 2, _, i, x, hx => by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [sierpinskiApproxSet_succ (by omega : 1 ≤ m + 1), setHutchinsonOp_apply] at hx ⊢
    rcases mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩
    have hconj : ∃ j' : Fin 3, sierpinskiReflect i (sierpinskiSim j y) =
        sierpinskiSim j' (sierpinskiReflect i y) := by
      rcases fin3_eq_local i with rfl | rfl | rfl <;>
        rcases fin3_eq_local j with rfl | rfl | rfl
      · exact ⟨0, by ext idx; fin_cases idx <;>
          simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
            sierpinskiShift_zero] <;> ring⟩
      · exact ⟨2, by ext idx; fin_cases idx <;>
          simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
            sierpinskiShift_one, sierpinskiShift_two] <;> ring⟩
      · exact ⟨1, by
          ext idx; fin_cases idx
          · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_one, sierpinskiShift_two]
            ring_nf; rw [hsq3]; ring
          · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_one, sierpinskiShift_two]
            ring⟩
      · exact ⟨2, by ext idx; fin_cases idx <;>
          simp [sierpinskiReflect_one_apply, sierpinskiSim_apply_coord,
            sierpinskiShift_zero, sierpinskiShift_two] <;> ring⟩
      · exact ⟨1, by ext idx; fin_cases idx <;>
          simp [sierpinskiReflect_one_apply, sierpinskiSim_apply_coord,
            sierpinskiShift_one] <;> ring⟩
      · exact ⟨0, by
          ext idx; fin_cases idx
          · simp [sierpinskiReflect_one_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_two]
            ring_nf; rw [hsq3]; ring
          · simp [sierpinskiReflect_one_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_two]
            ring⟩
      · exact ⟨1, by
          ext idx; fin_cases idx
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_one]; ring
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_one]⟩
      · exact ⟨0, by
          ext idx; fin_cases idx
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_one]; ring
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_zero, sierpinskiShift_one]⟩
      · exact ⟨2, by
          ext idx; fin_cases idx
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_two]; ring
          · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord,
              sierpinskiShift_two]⟩
    rcases hconj with ⟨j', hj'⟩
    exact mem_iUnion.mpr ⟨j', sierpinskiReflect i y,
      sierpinskiReflect_approxSet (by omega : 1 ≤ m + 1) i hy, hj'.symm⟩

private lemma reflect_into_cylinder_two_left {x : EuclideanSpace ℝ (Fin 2)}
    (hxS : x ∈ sierpinskiGasket) :
    ∃ x' ∈ sierpinskiCylinder [2], x' 0 ≤ 1 / 2 ∧
      dist x' sierpinskiBarycenter = dist x sierpinskiBarycenter ∧
      ∀ {k : ℕ}, 1 ≤ k → x ∈ sierpinskiApproxSet k → x' ∈ sierpinskiApproxSet k := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hstep1 : ∃ y ∈ sierpinskiCylinder [2],
      dist y sierpinskiBarycenter = dist x sierpinskiBarycenter ∧
      ∀ {k : ℕ}, 1 ≤ k → x ∈ sierpinskiApproxSet k → y ∈ sierpinskiApproxSet k := by
    rw [sierpinskiGasket_eq_union_three] at hxS
    rcases hxS with (hx0 | hx1) | hx2
    · refine ⟨sierpinskiReflect 1 x, ?_, ?_, fun hk hxA ↦ sierpinskiReflect_approxSet hk 1 hxA⟩
      · have h0 : x ∈ sierpinskiReflect 1 '' sierpinskiCylinder [2] := by
          rwa [image_sierpinskiReflect_one_two]
        rcases h0 with ⟨z, hz, rfl⟩
        rwa [involutive_sierpinskiReflect 1]
      · calc dist (sierpinskiReflect 1 x) sierpinskiBarycenter
            = dist (sierpinskiReflect 1 x) (sierpinskiReflect 1 sierpinskiBarycenter) := by
              rw [sierpinskiReflect_sierpinskiBarycenter]
          _ = dist x sierpinskiBarycenter := dist_sierpinskiReflect 1 x sierpinskiBarycenter
    · refine ⟨sierpinskiReflect 0 x, ?_, ?_, fun hk hxA ↦ sierpinskiReflect_approxSet hk 0 hxA⟩
      · have h0 : x ∈ sierpinskiReflect 0 '' sierpinskiCylinder [2] := by
          have himg : sierpinskiReflect 0 '' sierpinskiCylinder [2] = sierpinskiCylinder [1] := by
            ext z; constructor
            · rintro ⟨u, hu, rfl⟩
              rw [sierpinskiCylinder_singleton] at hu ⊢
              rcases hu with ⟨v, hv, rfl⟩
              refine ⟨sierpinskiReflect 0 v,
                image_sierpinskiReflect_sierpinskiGasket 0 ▸ ⟨v, hv, rfl⟩, ?_⟩
              ext idx; fin_cases idx
              · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
                  sierpinskiShift_one, sierpinskiShift_two]
                ring_nf; rw [hsq3]; ring
              · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
                  sierpinskiShift_one, sierpinskiShift_two]
                ring
            · intro hz
              refine ⟨sierpinskiReflect 0 z, ?_, involutive_sierpinskiReflect 0 z⟩
              rw [sierpinskiCylinder_singleton] at hz ⊢
              rcases hz with ⟨v, hv, rfl⟩
              refine ⟨sierpinskiReflect 0 v,
                image_sierpinskiReflect_sierpinskiGasket 0 ▸ ⟨v, hv, rfl⟩, ?_⟩
              ext idx; fin_cases idx
              · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
                  sierpinskiShift_one, sierpinskiShift_two]
                ring_nf
              · simp [sierpinskiReflect_zero_apply, sierpinskiSim_apply_coord,
                  sierpinskiShift_one, sierpinskiShift_two]
                ring
          rwa [himg]
        rcases h0 with ⟨z, hz, rfl⟩
        rwa [involutive_sierpinskiReflect 0]
      · calc dist (sierpinskiReflect 0 x) sierpinskiBarycenter
            = dist (sierpinskiReflect 0 x) (sierpinskiReflect 0 sierpinskiBarycenter) := by
              rw [sierpinskiReflect_sierpinskiBarycenter]
          _ = dist x sierpinskiBarycenter := dist_sierpinskiReflect 0 x sierpinskiBarycenter
    · exact ⟨x, hx2, rfl, fun _ hxA ↦ hxA⟩
  obtain ⟨y, hy2, hdist_y, hy_approx⟩ := hstep1
  by_cases hy_le : y 0 ≤ 1 / 2
  · exact ⟨y, hy2, hy_le, hdist_y, hy_approx⟩
  · push Not at hy_le
    rw [sierpinskiCylinder_singleton] at hy2
    refine ⟨sierpinskiReflect 2 y, ?_, ?_, ?_, fun hk hxA ↦
      sierpinskiReflect_approxSet hk 2 (hy_approx hk hxA)⟩
    · rw [sierpinskiCylinder_singleton]
      rcases hy2 with ⟨v, hv, rfl⟩
      refine ⟨sierpinskiReflect 2 v, image_sierpinskiReflect_sierpinskiGasket 2 ▸ ⟨v, hv, rfl⟩, ?_⟩
      ext idx; fin_cases idx
      · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord, sierpinskiShift_two]; ring
      · simp [sierpinskiReflect_two_apply, sierpinskiSim_apply_coord, sierpinskiShift_two]
    · have hcoord : (sierpinskiReflect 2 y) 0 = 1 - y 0 := by
        simp [sierpinskiReflect_two_apply]
      linarith
    · calc dist (sierpinskiReflect 2 y) sierpinskiBarycenter
          = dist (sierpinskiReflect 2 y) (sierpinskiReflect 2 sierpinskiBarycenter) := by
            rw [sierpinskiReflect_sierpinskiBarycenter]
        _ = dist y sierpinskiBarycenter := dist_sierpinskiReflect 2 y sierpinskiBarycenter
        _ = dist x sierpinskiBarycenter := hdist_y

/-- Symmetry equivalence of the full and $S_2$-half discrete barycentric distance candidate sets
(Eq. (33)). -/
theorem discreteBarycentricSphericalSymmCandidates_eq {k : ℕ} (hk : 1 ≤ k) :
    discreteBarycentricSphericalSymmCandidates k = discreteBarycentricSphericalCandidates k := by
  classical
  ext d
  simp only [discreteBarycentricSphericalSymmCandidates, discreteBarycentricSphericalCandidates,
    Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxA, _⟩, rfl⟩
    exact ⟨x, hxA, rfl⟩
  · rintro ⟨x, hxA, rfl⟩
    have hxS := sierpinskiApproxSet_subset_sierpinskiGasket hk hxA
    obtain ⟨x', hx'2, hx'0, hdist, hx'A⟩ := reflect_into_cylinder_two_left hxS
    exact ⟨x', ⟨Finset.mem_coe.mp (hx'A hk hxA), hx'2, hx'0⟩, hdist⟩

/-- Every discrete barycentric radius ($k \ge 1$) lies in $[\sqrt{3}/12, \sqrt{3}/3]$. -/
theorem discreteBarycentricSphericalCandidates_subset_Icc {k : ℕ} (hk : 1 ≤ k) :
    ∀ d ∈ discreteBarycentricSphericalCandidates k,
      d ∈ Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3) := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨x, hxA, rfl⟩
  exact dist_sierpinskiBarycenter_bounds x (sierpinskiApproxSet_subset_sierpinskiGasket hk hxA)

/-- Discrete barycentric spherical maximum density (Eq. (33)):
$C_{sph}^k(x_b) := \max \{ \theta_{\mu_k}^s(x_b, d) : d = |x - x_b|,\ x \in A_k \}$. -/
@[expose]
noncomputable def discreteBarycentricSphericalMaxDensity (k : ℕ) : ℝ :=
  if h : (discreteBarycentricSphericalCandidates k).Nonempty then
    (discreteBarycentricSphericalCandidates k).sup' h fun d ↦
      (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim sierpinskiBarycenter d).toReal
  else 0

lemma discreteBarycentricSphericalMaxDensity_def (k : ℕ) :
    discreteBarycentricSphericalMaxDensity k =
      if h : (discreteBarycentricSphericalCandidates k).Nonempty then
        (discreteBarycentricSphericalCandidates k).sup' h fun d ↦
          (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
            sierpinskiBarycenter d).toReal
      else 0 := rfl

/-- Symmetry-reduced formula (Eq. (33)) for $C_{sph}^k(x_b)$ over
$x = (x_1, x_2) \in A_k \cap S_2$ with $x_1 \le 1/2$. -/
theorem discreteBarycentricSphericalMaxDensity_eq_symm {k : ℕ} (hk : 1 ≤ k) :
    discreteBarycentricSphericalMaxDensity k =
      if h : (discreteBarycentricSphericalSymmCandidates k).Nonempty then
        (discreteBarycentricSphericalSymmCandidates k).sup' h fun d ↦
          (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
            sierpinskiBarycenter d).toReal
      else 0 := by
  have heq := discreteBarycentricSphericalSymmCandidates_eq hk
  simp only [discreteBarycentricSphericalMaxDensity, heq]

/-- For every $k \ge 1$, there exists a discrete radius $D_k \in \{|x - x_b| : x \in A_k\}$
attaining $C_{sph}^k(x_b)$. -/
theorem exists_discreteBarycentricSphericalMaximizer {k : ℕ} (hk : 1 ≤ k) :
    ∃ D_k ∈ discreteBarycentricSphericalCandidates k,
      (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
        sierpinskiBarycenter D_k).toReal = discreteBarycentricSphericalMaxDensity k := by
  obtain ⟨x₀, hx₀A⟩ := sierpinskiApproxSet_nonempty hk
  have hne : (discreteBarycentricSphericalCandidates k).Nonempty :=
    ⟨dist x₀ sierpinskiBarycenter, Finset.mem_image.mpr ⟨x₀, hx₀A, rfl⟩⟩
  obtain ⟨D_k, hmem, hmax⟩ := Finset.exists_mem_eq_sup' hne fun d ↦
    (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim sierpinskiBarycenter d).toReal
  refine ⟨D_k, hmem, ?_⟩
  simp only [discreteBarycentricSphericalMaxDensity, dite_eq_left_of_eq_true (eq_true hne), hmax]

/-! ### Lemma 14 and Upper Bound on $\mathcal{H}_{sph}^s(S)$ -/

/-- Lower discrete barycentric spherical bound (Lemma 14):
$\underline{C}_{sph}^k(x_b) := \frac{\mu_k(B(x_b, D_k - 2^{-k}))}{(2 D_k)^s}$. -/
@[expose]
noncomputable def discreteBarycentricSphericalLowerBound (k : ℕ) (D_k : ℝ) : ℝ :=
  (sierpinskiApproxMeasure k
    (Metric.closedBall sierpinskiBarycenter (D_k - (1 / 2 : ℝ) ^ k))).toReal /
    (2 * D_k) ^ sierpinskiDim

lemma discreteBarycentricSphericalLowerBound_def (k : ℕ) (D_k : ℝ) :
    discreteBarycentricSphericalLowerBound k D_k =
      (sierpinskiApproxMeasure k
        (Metric.closedBall sierpinskiBarycenter (D_k - (1 / 2 : ℝ) ^ k))).toReal /
        (2 * D_k) ^ sierpinskiDim := rfl

/-- Upper scaling factor (Lemma 14):
$K_k^{sph} := (1 + 2^{2-k}\sqrt{3})^s$. -/
@[expose]
noncomputable def discreteBarycentricSphericalScaleFactor (k : ℕ) : ℝ :=
  (1 + (1 / 2 : ℝ) ^ (k - 2) * Real.sqrt 3) ^ sierpinskiDim

lemma discreteBarycentricSphericalScaleFactor_def (k : ℕ) :
    discreteBarycentricSphericalScaleFactor k =
      (1 + (1 / 2 : ℝ) ^ (k - 2) * Real.sqrt 3) ^ sierpinskiDim := rfl

/-- Upper discrete barycentric spherical bound (Lemma 14):
$\overline{C}_{sph}^k(x_b) := K_k^{sph}\, C_{sph}^k(x_b)$. -/
@[expose]
noncomputable def discreteBarycentricSphericalUpperBound (k : ℕ) : ℝ :=
  discreteBarycentricSphericalScaleFactor k * discreteBarycentricSphericalMaxDensity k

lemma discreteBarycentricSphericalUpperBound_def (k : ℕ) :
    discreteBarycentricSphericalUpperBound k =
      discreteBarycentricSphericalScaleFactor k * discreteBarycentricSphericalMaxDensity k := rfl

/-- Lemma 14: for every $k \ge 3$ and any maximizer $D_k$ of
$C_{sph}^k(x_b)$ (Eq. (33)),
$\underline{C}_{sph}^k(x_b) \le C_{sph}(x_b) \le \overline{C}_{sph}^k(x_b)$. -/
theorem barycentricSphericalDensity_bounds {k : ℕ} (hk : 3 ≤ k) {D_k : ℝ}
    (hmax_mem : D_k ∈ discreteBarycentricSphericalCandidates k)
    (hmax_val :
      (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
        sierpinskiBarycenter D_k).toReal = discreteBarycentricSphericalMaxDensity k) :
    discreteBarycentricSphericalLowerBound k D_k ≤ barycentricSphericalMaxDensity ∧
      barycentricSphericalMaxDensity ≤ discreteBarycentricSphericalUpperBound k := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_lo : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
    isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
  have hDk_Icc := discreteBarycentricSphericalCandidates_subset_Icc (by omega : 1 ≤ k) D_k hmax_mem
  have hDk_pos : 0 < D_k := by linarith [hDk_Icc.1]
  have hpow3 : (1 / 2 : ℝ) ^ k ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 8 := by norm_num
  have hDk_sub_pos : (1 / 2 : ℝ) ^ k < D_k := by linarith [hDk_Icc.1]
  obtain ⟨D, hDI, hD_isMax, hCsph_eq⟩ := exists_isMaxOn_barycentricSphericalMaxDensity
  have hD_pos : 0 < D := by linarith [hDI.1]
  constructor
  · -- Lower bound $\underline{C}_{sph}^k(x_b) \le C_{sph}(x_b)$
    have hge_D :
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter D_k).toReal ≤
          barycentricSphericalMaxDensity := by
      rw [hCsph_eq]
      exact hD_isMax hDk_Icc
    rw [closedBallDensity_sierpinskiMeasure_toReal_eq hDk_pos] at hge_D
    dsimp [discreteBarycentricSphericalLowerBound]
    have hmeas_ge := sierpinskiMeasure_closedBall_ge_approx (by omega : 1 ≤ k)
      sierpinskiBarycenter hDk_sub_pos
    have hmeas_ge_r :
        (sierpinskiApproxMeasure k
          (Metric.closedBall sierpinskiBarycenter (D_k - (1 / 2 : ℝ) ^ k))).toReal ≤
          (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter D_k)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge
    exact (div_le_div_of_nonneg_right hmeas_ge_r (by positivity)).trans hge_D
  · -- Upper bound $C_{sph}(x_b) \le \overline{C}_{sph}^k(x_b)$
    -- Since $f_{01}(z_2) \in A_3 \subseteq A_k$ and $|f_{01}(z_2) - x_b| = \sqrt{3}/12 \le D$,
    -- we have $B(x_b, D) \cap A_k \neq \emptyset$.
    let x₀₁₂ := sierpinskiSim 0 (sierpinskiSim 1 (sierpinskiVertex 2))
    have hx₀₁₂_A : x₀₁₂ ∈ sierpinskiApproxSet k := by
      have htip : cylinderTip [0, 1, 2] (by simp) = x₀₁₂ := by
        simp [x₀₁₂, cylinderTip_def, wordMap_cons]
      have h3 := cylinderTip_mem_sierpinskiApproxSet (by norm_num : 1 ≤ 3)
        (mem_sierpinskiWordsFinset_iff (w := [0, 1, 2]).mpr rfl)
      rw [htip] at h3
      exact sierpinskiApproxSet_mono (by norm_num : 1 ≤ 3) hk h3
    have hx₀₁₂_ball : x₀₁₂ ∈ Metric.closedBall sierpinskiBarycenter D := by
      rw [Metric.mem_closedBall, dist_sierpinskiSim_zero_one_vertex_two_sierpinskiBarycenter]
      exact hDI.1
    have hex_dk : ∃ d_star ∈ discreteBarycentricSphericalCandidates k,
        d_star ≤ D + (1 / 2 : ℝ) ^ k ∧
        (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter D)).toReal ≤
          (sierpinskiApproxMeasure k (Metric.closedBall sierpinskiBarycenter d_star)).toReal := by
      by_cases hsubS : sierpinskiGasket ⊆ Metric.closedBall sierpinskiBarycenter D
      · have hD_ge_ub : Real.sqrt 3 / 3 ≤ D := by
          have h0 := Metric.mem_closedBall.mp (hsubS (sierpinskiVertex_mem_sierpinskiGasket 0))
          rwa [dist_sierpinskiVertex_sierpinskiBarycenter] at h0
        have hz0_A : sierpinskiVertex 0 ∈ sierpinskiApproxFinset k :=
          sierpinskiApproxSet_mono le_rfl (by omega : 1 ≤ k)
            (by rw [sierpinskiApproxSet_one]; exact ⟨0, rfl⟩)
        refine ⟨dist (sierpinskiVertex 0) sierpinskiBarycenter,
          Finset.mem_image.mpr ⟨sierpinskiVertex 0, hz0_A, rfl⟩, ?_, ?_⟩
        · rw [dist_sierpinskiVertex_sierpinskiBarycenter]
          linarith [hD_ge_ub, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
        · have hB_eq2 : Metric.closedBall sierpinskiBarycenter
              (dist (sierpinskiVertex 0) sierpinskiBarycenter) ∩ sierpinskiApproxSet k =
              sierpinskiApproxSet k :=
            Set.inter_eq_right.mpr fun y hyA ↦ Metric.mem_closedBall.mpr (by
              rw [dist_sierpinskiVertex_sierpinskiBarycenter]
              exact (dist_sierpinskiBarycenter_bounds y
                (sierpinskiApproxSet_subset_sierpinskiGasket (by omega : 1 ≤ k) hyA)).2)
          have hμ_le1 : (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter D)).toReal ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          have hAk_one : sierpinskiApproxMeasure k (sierpinskiApproxSet k) = 1 := by
            have h1 := sierpinskiApproxMeasure_inter_approxSet (by omega : 1 ≤ k) Set.univ
            rwa [Set.univ_inter, measure_univ] at h1
          have hμk_eq1 :
              (sierpinskiApproxMeasure k
                (Metric.closedBall sierpinskiBarycenter
                  (dist (sierpinskiVertex 0) sierpinskiBarycenter))).toReal = 1 := by
            rw [← sierpinskiApproxMeasure_inter_approxSet (by omega : 1 ≤ k), hB_eq2, hAk_one,
              ENNReal.toReal_one]
          linarith
      · obtain ⟨y_k, hykA, _, hdy_hi, hmeas_le⟩ :=
          exists_approxRadius_sierpinskiMeasure_closedBall_le (by omega : 1 ≤ k)
            sierpinskiBarycenter (by linarith [hDI.1]) hsubS ⟨x₀₁₂, hx₀₁₂_ball, hx₀₁₂_A⟩
        exact ⟨dist y_k sierpinskiBarycenter,
          Finset.mem_image.mpr ⟨y_k, Finset.mem_coe.mp hykA, rfl⟩, hdy_hi,
          ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le⟩
    obtain ⟨d_star, hd_star_mem, hd_star_hi, hmeas_le_r⟩ := hex_dk
    have hd_star_Icc := discreteBarycentricSphericalCandidates_subset_Icc (by omega : 1 ≤ k)
      d_star hd_star_mem
    have hd_star_pos : 0 < d_star := by linarith [hd_star_Icc.1]
    have hCsphk_ge :
        (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
          sierpinskiBarycenter d_star).toReal ≤
          discreteBarycentricSphericalMaxDensity k := by
      obtain ⟨x₀, hx₀A⟩ := sierpinskiApproxSet_nonempty (by omega : 1 ≤ k)
      have hne : (discreteBarycentricSphericalCandidates k).Nonempty :=
        ⟨dist x₀ sierpinskiBarycenter, Finset.mem_image.mpr ⟨x₀, hx₀A, rfl⟩⟩
      simp only [discreteBarycentricSphericalMaxDensity, dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.le_sup' (fun d ↦
        (closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim
          sierpinskiBarycenter d).toReal) hd_star_mem
    have hratio_le : d_star / D ≤ 1 + (1 / 2 : ℝ) ^ (k - 2) * Real.sqrt 3 := by
      have hpow_rel : (1 / 2 : ℝ) ^ k / (Real.sqrt 3 / 12) =
          (1 / 2 : ℝ) ^ (k - 2) * Real.sqrt 3 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
        have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        simp only [Nat.add_sub_cancel_left, pow_add]
        field_simp
        linarith
      calc d_star / D ≤ (D + (1 / 2 : ℝ) ^ k) / D :=
            div_le_div_of_nonneg_right hd_star_hi hD_pos.le
        _ = 1 + (1 / 2 : ℝ) ^ k / D := by field_simp
        _ ≤ 1 + (1 / 2 : ℝ) ^ k / (Real.sqrt 3 / 12) :=
            add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hDI.1) 1
        _ = 1 + (1 / 2 : ℝ) ^ (k - 2) * Real.sqrt 3 := by rw [hpow_rel]
    have hrpow_le : (d_star / D) ^ sierpinskiDim ≤ discreteBarycentricSphericalScaleFactor k := by
      dsimp [discreteBarycentricSphericalScaleFactor]
      exact Real.rpow_le_rpow (by positivity) hratio_le sierpinskiDim_pos.le
    have hpow_rewrite : (2 * d_star) ^ sierpinskiDim =
        (d_star / D) ^ sierpinskiDim * (2 * D) ^ sierpinskiDim := by
      have h2ds : 2 * d_star = (d_star / D) * (2 * D) := by field_simp
      rw [h2ds, Real.mul_rpow (by positivity) (by positivity)]
    have hd_star_rpow_pos : 0 < (2 * d_star) ^ sierpinskiDim :=
      Real.rpow_pos_of_pos (mul_pos zero_lt_two hd_star_pos) _
    have hnonneg_rhs : 0 ≤
        (sierpinskiApproxMeasure k (Metric.closedBall sierpinskiBarycenter d_star)).toReal /
          (2 * d_star) ^ sierpinskiDim :=
      div_nonneg ENNReal.toReal_nonneg hd_star_rpow_pos.le
    rw [hCsph_eq, closedBallDensity_sierpinskiMeasure_toReal_eq hD_pos]
    rw [closedBallDensity_sierpinskiApproxMeasure_toReal_eq sierpinskiBarycenter hd_star_pos]
      at hCsphk_ge
    calc (sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter D)).toReal /
            (2 * D) ^ sierpinskiDim
        ≤ (sierpinskiApproxMeasure k (Metric.closedBall sierpinskiBarycenter d_star)).toReal /
            (2 * D) ^ sierpinskiDim :=
          div_le_div_of_nonneg_right hmeas_le_r (by positivity)
      _ = (d_star / D) ^ sierpinskiDim *
            ((sierpinskiApproxMeasure k (Metric.closedBall sierpinskiBarycenter d_star)).toReal /
              (2 * d_star) ^ sierpinskiDim) := by
          rw [hpow_rewrite, ← mul_div_assoc, mul_div_mul_left _ _
            (Real.rpow_pos_of_pos (div_pos hd_star_pos hD_pos) _).ne']
      _ ≤ discreteBarycentricSphericalScaleFactor k * discreteBarycentricSphericalMaxDensity k :=
          mul_le_mul hrpow_le hCsphk_ge hnonneg_rhs (Real.rpow_nonneg (by positivity) _)

/-- Upper bound (Eq. (34)) on the spherical Hausdorff measure of the Sierpinski
gasket: $\mathcal{H}_{sph}^s(S) \le (C_{sph}(x_b))^{-1}$. -/
theorem sphericalHausdorffMeasure_sierpinskiGasket_le_inv_barycentric :
    sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket ≤
      ENNReal.ofReal (barycentricSphericalMaxDensity⁻¹) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨D, hDI, hD_max, hCsph_eq⟩ := exists_isMaxOn_barycentricSphericalMaxDensity
  have hD_pos : 0 < D := by linarith [hDI.1]
  have hCsph_pos : 0 < barycentricSphericalMaxDensity := by
    have h_ub_mem : Real.sqrt 3 / 3 ∈ Set.Icc (Real.sqrt 3 / 12) (Real.sqrt 3 / 3) :=
      ⟨by linarith, le_rfl⟩
    have hB_cov : sierpinskiGasket ⊆ Metric.closedBall sierpinskiBarycenter (Real.sqrt 3 / 3) :=
      fun y hyS ↦ Metric.mem_closedBall.mpr (dist_sierpinskiBarycenter_bounds y hyS).2
    have hμ_eq1 :
        sierpinskiMeasure (Metric.closedBall sierpinskiBarycenter (Real.sqrt 3 / 3)) = 1 :=
      le_antisymm prob_le_one (sierpinskiMeasure_sierpinskiGasket ▸ measure_mono hB_cov)
    have hdens_ub :
        (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter
          (Real.sqrt 3 / 3)).toReal = 1 / (2 * (Real.sqrt 3 / 3)) ^ sierpinskiDim := by
      rw [closedBallDensity_sierpinskiMeasure_toReal_eq (by positivity), hμ_eq1, ENNReal.toReal_one]
    rw [isMaxOn_iff] at hD_max
    have hle := hD_max _ h_ub_mem
    rw [← hCsph_eq, hdens_ub] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hdens_ne_top :
      closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter D ≠ ⊤ := by
    rw [closedBallDensity_def]
    exact ENNReal.div_ne_top (measure_ne_top _ _)
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hdens_ofReal :
      ENNReal.ofReal barycentricSphericalMaxDensity =
        closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter D := by
    rw [hCsph_eq, ENNReal.ofReal_toReal hdens_ne_top]
  calc sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket
      ≤ (closedBallDensity sierpinskiMeasure sierpinskiDim sierpinskiBarycenter D)⁻¹ := by
        rw [sphericalHausdorffMeasure_sierpinskiGasket_eq_iInf]
        exact (iInf₂_le D hD_pos).trans'
          (iInf_le (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⨅ r > (0 : ℝ),
            (closedBallDensity sierpinskiMeasure sierpinskiDim x r)⁻¹) sierpinskiBarycenter)
    _ = (ENNReal.ofReal barycentricSphericalMaxDensity)⁻¹ := by rw [hdens_ofReal]
    _ = ENNReal.ofReal (barycentricSphericalMaxDensity⁻¹) :=
        (ENNReal.ofReal_inv_of_pos hCsph_pos).symm

/-! ### Remark 15: Exact Scaling and Discrete Bounds for $C^s\lfloor_S(B(x, d))$ -/

/-- Remark 15 (Eq. (35)): for every ball $B(x, d)$,
$C^s\lfloor_S(B(x, d)) = C^s(S)\,\mu^*(B(x, d))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_eq
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    centeredHausdorffMeasure sierpinskiDim (sierpinskiGasket ∩ Metric.closedBall x d) =
      centeredHausdorffMeasure sierpinskiDim sierpinskiGasket *
        sierpinskiMeasure (Metric.closedBall x d) := by
  have hrest := restrict_centeredHausdorffMeasure_sierpinskiGasket
  have happ := Measure.ext_iff.mp hrest (Metric.closedBall x d)
    Metric.isClosed_closedBall.measurableSet
  simpa [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
    smul_apply, smul_eq_mul, Set.inter_comm] using happ

/-- Auxiliary upper bound $\mu^*(B(x, d)) \le \mu_k(B(x, d + 2^{-k}))$ valid for all $k \ge 1$,
$x \in \mathbb{R}^2$, and $d > 0$. -/
theorem sierpinskiMeasure_closedBall_le_approx_add {k : ℕ} (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : 0 < d) :
    sierpinskiMeasure (Metric.closedBall x d) ≤
      sierpinskiApproxMeasure k (Metric.closedBall x (d + (1 / 2 : ℝ) ^ k)) := by
  classical
  have hpos : 0 < d + (1 / 2 : ℝ) ^ k := add_pos_of_pos_of_nonneg hd (by positivity)
  let I_k : Finset (Fin k → Fin 3) := Finset.univ.filter fun f ↦
    (Metric.closedBall x d ∩ sierpinskiCylinder (List.ofFn f)).Nonempty
  have hB_sub : Metric.closedBall x d ⊆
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
  have hU_sub : (⋃ f ∈ I_k, sierpinskiCylinder (List.ofFn f)) ∩ sierpinskiApproxSet k ⊆
      Metric.closedBall x (d + (1 / 2 : ℝ) ^ k) := by
    rintro y ⟨hyU, _⟩
    rcases mem_iUnion₂.mp hyU with ⟨f, hfI, hyf⟩
    obtain ⟨z, hzb, hzf⟩ := (Finset.mem_filter.mp hfI).2
    rw [Metric.mem_closedBall] at hzb ⊢
    have hyz : dist y z ≤ (1 / 2 : ℝ) ^ k := by
      have h1 := dist_le_half_pow_of_mem_sierpinskiCylinder hzf hyf
      simpa using h1
    linarith [dist_triangle y z x, hpos]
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
    _ ≤ sierpinskiApproxMeasure k (Metric.closedBall x (d + (1 / 2 : ℝ) ^ k)) :=
        measure_mono hU_sub

/-- Remark 15 (Eq. (36)): for every $k \ge 4$, $x \in \mathbb{R}^2$, $d > 2^{-k}$, and
minimizer $(x_k, d_k)$ of $C_k$,
$C_k^{\inf}\,\mu_k(B(x, d - 2^{-k})) \le C^s\lfloor_S(B(x, d)) \le
C_k^{\sup}\,\mu_k(B(x, d + 2^{-k}))$. -/
theorem centeredHausdorffMeasure_restrict_closedBall_bounds {k : ℕ} (hk : 4 ≤ k)
    (x : EuclideanSpace ℝ (Fin 2)) {d : ℝ} (hd : (1 / 2 : ℝ) ^ k < d)
    {x_k : EuclideanSpace ℝ (Fin 2)} {d_k : ℝ}
    (hmin_mem : (x_k, d_k) ∈ discreteCenteredCandidates k)
    (hmin_val :
      ((closedBallDensity (sierpinskiApproxMeasure k) sierpinskiDim x_k d_k)⁻¹).toReal =
        discreteCenteredApprox k) :
    discreteCenteredLowerBound k *
        (sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k))).toReal ≤
      (centeredHausdorffMeasure sierpinskiDim (sierpinskiGasket ∩ Metric.closedBall x d)).toReal ∧
    (centeredHausdorffMeasure sierpinskiDim (sierpinskiGasket ∩ Metric.closedBall x d)).toReal ≤
      discreteCenteredUpperBound k x_k d_k *
        (sierpinskiApproxMeasure k (Metric.closedBall x (d + (1 / 2 : ℝ) ^ k))).toReal := by
  have hprob : IsProbabilityMeasure (sierpinskiApproxMeasure k) :=
    isProbabilityMeasure_sierpinskiApproxMeasure (by omega : 1 ≤ k)
  obtain ⟨hCs_lo, hCs_hi⟩ := discreteCentered_bounds hk hmin_mem hmin_val
  have heq_prod :
      (centeredHausdorffMeasure sierpinskiDim (sierpinskiGasket ∩ Metric.closedBall x d)).toReal =
        (centeredHausdorffMeasure sierpinskiDim sierpinskiGasket).toReal *
          (sierpinskiMeasure (Metric.closedBall x d)).toReal := by
    rw [centeredHausdorffMeasure_restrict_closedBall_eq, ENNReal.toReal_mul]
  rw [heq_prod]
  have hCk_nn : 0 ≤ discreteCenteredApprox k := by
    rw [← hmin_val]; exact ENNReal.toReal_nonneg
  have hCinf_nn : 0 ≤ discreteCenteredLowerBound k :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hCk_nn
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  have hμ_lo :
      (sierpinskiApproxMeasure k (Metric.closedBall x (d - (1 / 2 : ℝ) ^ k))).toReal ≤
        (sierpinskiMeasure (Metric.closedBall x d)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (sierpinskiMeasure_closedBall_ge_approx (by omega : 1 ≤ k) x hd)
  have hμ_hi :
      (sierpinskiMeasure (Metric.closedBall x d)).toReal ≤
        (sierpinskiApproxMeasure k (Metric.closedBall x (d + (1 / 2 : ℝ) ^ k))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (sierpinskiMeasure_closedBall_le_approx_add (by omega : 1 ≤ k) x hd_pos)
  exact ⟨mul_le_mul hCs_lo hμ_lo ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    mul_le_mul hCs_hi hμ_hi ENNReal.toReal_nonneg
      (ENNReal.toReal_nonneg.trans hCs_hi)⟩

end BarycentricSphericalSection

end Papers.arxiv_2301_08298
