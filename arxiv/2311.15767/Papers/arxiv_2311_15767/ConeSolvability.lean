module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.LinearOptimality
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Instances.ENat

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solvability of Problems on Cones (`lem:not-solvable`, `thm:solvable`, `rem:explicit-algorithms`)

Formalization of Section 4 core theory and the short version of Theorem 2 from David Krieg and
Peter Kritzer, *Homogeneous algorithms and solvable problems on cones* (`arXiv:2311.15767`),
without completeness assumptions on the auxiliary space `ℋ` or target space `𝒢`:

1. **Non-uniform solvability on cones (`lem:not-solvable`)**: Any finite-diameter information
   mapping on a cone can be rescaled to arbitrarily small diameter at the same measurement cost,
   so a homogeneous problem on a cone is uniformly solvable iff `minErr n S C Λ = 0` for some `n`.
2. **General cone assumption (`ass:general-cones`)**: `GeneralConeAss` and `GeneralConeAss.isCone`.
3. **Weak solvability on cones (`thm:solvable`, full and short versions)**: Lifting `T` into
   `UniformSpace.Completion ℋ` for the pilot step `Q_m` and linearly rescaling an optimal fixed
   algorithm `A_k` on `Metric.closedBall 0 1` for the second step yields an `ε`-approximating
   variable-cardinality algorithm `A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t)` with the exact cost
   bound, for arbitrary normed spaces `ℱ`, `𝒢`, `ℋ`.
4. **Ball cost bound (`L1085-1095`)**: `infoComp_closedBall_scale_two`,
   `varAlg_setCost_ball_bound`, and `exists_varAlg_ball_bound_of_tendsto`.
5. **Explicit algorithms (`rem:explicit-algorithms`)**: `varAlg_of_explicit_hom_algs`.
6. **Non-degenerate joint-hypothesis witness**: `coneSolvability_joint_witness` on `ℓ²(ℕ, ℝ)`
   with a compact diagonal operator, instantiating `thm_solvable_full` and
   `exists_varAlg_ball_bound_of_tendsto`.

## Main declarations

* `Papers.arxiv_2311_15767.exists_alg_same_cost_of_diam_lt_top_posHom`,
  `Papers.arxiv_2311_15767.exists_alg_same_cost_of_diam_lt_top`,
  `Papers.arxiv_2311_15767.lem_not_solvable_posHom`,
  `Papers.arxiv_2311_15767.lem_not_solvable`.
* `Papers.arxiv_2311_15767.GeneralConeAss`,
  `Papers.arxiv_2311_15767.GeneralConeAss.isCone`.
* `Papers.arxiv_2311_15767.thm_solvable_full`,
  `Papers.arxiv_2311_15767.thm_solvable_short`.
* `Papers.arxiv_2311_15767.infoComp_closedBall_scale_two`,
  `Papers.arxiv_2311_15767.varAlg_setCost_ball_bound`,
  `Papers.arxiv_2311_15767.exists_varAlg_ball_bound_of_tendsto`.
* `Papers.arxiv_2311_15767.varAlg_of_explicit_hom_algs`.
* `Papers.arxiv_2311_15767.coneSolvability_joint_witness`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 1.3 (`L391-397`): `thm_solvable_short`.
  - Section 4 (`L993-1010`): `exists_alg_same_cost_of_diam_lt_top`, `lem_not_solvable`.
  - Section 4 (`L1043-1051`): `GeneralConeAss`, `GeneralConeAss.isCone`.
  - Section 4 (`L1070-1141`): `thm_solvable_full`, `infoComp_closedBall_scale_two`,
    `varAlg_setCost_ball_bound`, `exists_varAlg_ball_bound_of_tendsto`.
  - Section 4 (`L1144-1146`): `varAlg_of_explicit_hom_algs`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal Topology

/-! ### 1. Non-Uniform Solvability on Cones (`lem:not-solvable`) -/

section NotSolvable

private def scaleInfoMapping {𝕂 ℱ : Type*} [RCLike 𝕂] {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (N : InfoMapping n 𝕂 ℱ Λ) (r : ℝ) : InfoMapping n 𝕂 ℱ Λ where
  selector j y := N.selector j ((r : 𝕂) • y)
  mem_pool j y := N.mem_pool j ((r : 𝕂) • y)

private lemma scaleInfoMapping_isNonAdaptive {𝕂 ℱ : Type*} [RCLike 𝕂] {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} {N : InfoMapping n 𝕂 ℱ Λ} {r : ℝ} (hN : N.IsNonAdaptive) :
    (scaleInfoMapping N r).IsNonAdaptive :=
  fun j y₁ y₂ ↦ hN j ((r : 𝕂) • y₁) ((r : 𝕂) • y₂)

private lemma scaleInfoMapping_eval {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    {n : ℕ} {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L)
    (N : InfoMapping n 𝕂 ℱ Λ) {r : ℝ} (hr : 0 ≤ r) (f : ℱ) :
    (r : 𝕂) • (scaleInfoMapping N r).eval f = N.eval ((r : 𝕂) • f) := by
  let N' := scaleInfoMapping N r
  have hcoord : ∀ m : ℕ, ∀ j : Fin n, j.1 = m →
      (r : 𝕂) * N'.eval f j = N.eval ((r : 𝕂) • f) j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro j hj
        have hprev : (r : 𝕂) • (fun i : Fin j.1 ↦ N'.eval f ⟨i.1, i.2.trans j.2⟩) =
            (fun i : Fin j.1 ↦ N.eval ((r : 𝕂) • f) ⟨i.1, i.2.trans j.2⟩) :=
          funext fun i ↦ ih i.1 (hj ▸ i.2) ⟨i.1, i.2.trans j.2⟩ rfl
        rw [N'.eval_apply f j, N.eval_apply ((r : 𝕂) • f) j]
        change (r : 𝕂) * N.selector j
          ((r : 𝕂) • fun i : Fin j.1 ↦ N'.eval f ⟨i.1, i.2.trans j.2⟩) f = _
        rw [hprev]
        exact (hΛ _ (N.mem_pool j _) r hr f).symm
  exact funext fun j ↦ hcoord j.1 j rfl

/-- Positively homogeneous rescaling bound for `lem:not-solvable`: any finite-diameter
information mapping `N` on a cone `C` can be rescaled (`N_r`) with the same cardinality `n`,
shrinking its diameter by `r` and yielding an algorithm `A_r` with error at most
`diamInfo N.eval S C / ENNReal.ofReal r + ENNReal.ofReal δ`. -/
theorem exists_alg_same_cost_of_diam_lt_top_posHom {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {C : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hS : IsPosHomogeneous 𝕂 S) (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L) (hC : IsCone 𝕂 C)
    {n : ℕ} (N : InfoMapping n 𝕂 ℱ Λ) (hdiam : diamInfo N.eval S C < ⊤)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (N_r : InfoMapping n 𝕂 ℱ Λ) (A_r : Alg n 𝕂 ℱ 𝒢 Λ),
      A_r.info = N_r ∧
      (N.IsNonAdaptive → N_r.IsNonAdaptive) ∧
      diamInfo N_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r ∧
      worstCaseErr A_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r + ENNReal.ofReal δ := by
  let N_r : InfoMapping n 𝕂 ℱ Λ := scaleInfoMapping N r
  have hdiam_r : diamInfo N_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r := by
    rw [diamInfo_eq_iSup_pairs]
    refine iSup₂_le fun f hf ↦ iSup₂_le fun g hg ↦ iSup_le fun hNfg ↦ ?_
    have hN_eq : N.eval ((r : 𝕂) • f) = N.eval ((r : 𝕂) • g) := by
      rw [← scaleInfoMapping_eval hΛ N hr.le f, ← scaleInfoMapping_eval hΛ N hr.le g, hNfg]
    have hbd_rf : (‖S ((r : 𝕂) • f) - S ((r : 𝕂) • g)‖₊ : ℝ≥0∞) ≤ diamInfo N.eval S C := by
      rw [diamInfo_eq_iSup_pairs]
      exact le_iSup₂_of_le ((r : 𝕂) • f) (hC hf r hr)
        (le_iSup₂_of_le ((r : 𝕂) • g) (hC hg r hr) (le_iSup_of_le hN_eq le_rfl))
    have hmul_eq : (‖S f - S g‖₊ : ℝ≥0∞) * ENNReal.ofReal r =
        (‖S ((r : 𝕂) • f) - S ((r : 𝕂) • g)‖₊ : ℝ≥0∞) := by
      simp only [ENNReal.coe_nnreal_eq, coe_nnNorm]
      rw [mul_comm, ← ENNReal.ofReal_mul hr.le, hS r hr.le f, hS r hr.le g, ← smul_sub,
        norm_smul, RCLike.norm_ofReal, abs_of_pos hr]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
      (Or.inl ENNReal.ofReal_lt_top.ne)).mpr ?_
    exact hmul_eq.symm ▸ hbd_rf
  have hdiv_lt_top : diamInfo N.eval S C / ENNReal.ofReal r < ⊤ :=
    ENNReal.div_lt_top hdiam.ne (ENNReal.ofReal_pos.mpr hr).ne'
  have hrad_le : radInfo N_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r :=
    (radInfo_le_diamInfo N_r.eval S C).trans hdiam_r
  have hrad_ne_top : radInfo N_r.eval S C ≠ ⊤ :=
    ne_top_of_le_ne_top hdiv_lt_top.ne hrad_le
  have hrad_lt : radInfo N_r.eval S C <
      diamInfo N.eval S C / ENNReal.ofReal r + ENNReal.ofReal δ :=
    (ENNReal.lt_add_right hrad_ne_top (ENNReal.ofReal_pos.mpr hδ).ne').trans_le
      (add_le_add hrad_le le_rfl)
  rw [radInfo_eq_iInf_worstCaseErr] at hrad_lt
  obtain ⟨φ, hφ⟩ := iInf_lt_iff.mp hrad_lt
  exact ⟨N_r, Alg.mk N_r φ, rfl, scaleInfoMapping_isNonAdaptive, hdiam_r, hφ.le⟩

/-- Proposition `lem:not-solvable` (quantitative form): any finite-diameter information mapping `N`
on a cone `C` can be rescaled to an information mapping `N_r` and algorithm `A_r` of the same
cardinality `n` with arbitrarily small diameter and error. -/
theorem exists_alg_same_cost_of_diam_lt_top {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {C : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hS : IsHomogeneous 𝕂 S) (hΛ : ∀ L ∈ Λ, IsHomogeneous 𝕂 L) (hC : IsCone 𝕂 C)
    {n : ℕ} (N : InfoMapping n 𝕂 ℱ Λ) (hdiam : diamInfo N.eval S C < ⊤)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (N_r : InfoMapping n 𝕂 ℱ Λ) (A_r : Alg n 𝕂 ℱ 𝒢 Λ),
      A_r.info = N_r ∧
      (N.IsNonAdaptive → N_r.IsNonAdaptive) ∧
      diamInfo N_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r ∧
      worstCaseErr A_r.eval S C ≤ diamInfo N.eval S C / ENNReal.ofReal r + ENNReal.ofReal δ :=
  exists_alg_same_cost_of_diam_lt_top_posHom hS.isPosHomogeneous
    (fun L hL ↦ (hΛ L hL).isPosHomogeneous) hC N hdiam hr hδ

/-- Positively homogeneous form of Proposition `lem:not-solvable`: on a cone `C`,
`(S, C, Λ)` is uniformly solvable iff `minErr n S C Λ = 0` for some `n : ℕ`. -/
theorem lem_not_solvable_posHom {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {C : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hS : IsPosHomogeneous 𝕂 S) (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L) (hC : IsCone 𝕂 C) :
    IsUniformlySolvable S C Λ ↔ ∃ n : ℕ, minErr n S C Λ = 0 := by
  constructor
  · intro hSolv
    obtain ⟨n, A, hA⟩ := hSolv 1 zero_lt_one
    have hA_le1 : worstCaseErr A.eval S C ≤ 1 := by simpa using hA
    have hdiam_le2 : diamInfo A.info.eval S C ≤ 2 := by
      have hrad : radInfo A.info.eval S C ≤ worstCaseErr A.eval S C := by
        rw [radInfo_eq_iInf_worstCaseErr]
        exact iInf_le (fun φ ↦ worstCaseErr (φ ∘ A.info.eval) S C) A.recovery
      exact (diamInfo_le_two_mul_radInfo A.info.eval S C).trans
        ((mul_le_mul_of_nonneg_left (hrad.trans hA_le1) (by norm_num : (0 : ℝ≥0∞) ≤ 2)).trans_eq
          (mul_one 2))
    have hdiam_lt_top : diamInfo A.info.eval S C < ⊤ := hdiam_le2.trans_lt (by norm_num)
    refine ⟨n, le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le⟩
    rw [zero_add]
    let δ : ℝ := (ε : ℝ) / 2
    have hδ : 0 < δ := half_pos hε
    let D : ℝ := (diamInfo A.info.eval S C).toReal
    have hD_eq : ENNReal.ofReal D = diamInfo A.info.eval S C :=
      ENNReal.ofReal_toReal hdiam_lt_top.ne
    let r : ℝ := (D + 1) / δ
    have hr : 0 < r := div_pos (by linarith [ENNReal.toReal_nonneg (a := diamInfo A.info.eval S C)])
      hδ
    obtain ⟨_, A_r, _, _, _, hAr_err⟩ :=
      exists_alg_same_cost_of_diam_lt_top_posHom hS hΛ hC A.info hdiam_lt_top hr hδ
    have hdiv_le : diamInfo A.info.eval S C / ENNReal.ofReal r ≤ ENNReal.ofReal δ := by
      refine ENNReal.div_le_of_le_mul' ?_
      rw [← hD_eq, ← ENNReal.ofReal_mul hr.le]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [r]; field_simp [hδ.ne']; linarith)
    have herr_le : worstCaseErr A_r.eval S C ≤ (ε : ℝ≥0∞) := by
      calc worstCaseErr A_r.eval S C
          ≤ diamInfo A.info.eval S C / ENNReal.ofReal r + ENNReal.ofReal δ := hAr_err
        _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hdiv_le le_rfl
        _ = (ε : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_add hδ.le hδ.le]
            simp [δ, ENNReal.ofReal_coe_nnreal]
    rw [minErr_def]
    exact (iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦ worstCaseErr B.eval S C) A_r).trans herr_le
  · rintro ⟨n, hn⟩ ε hε
    have hlt : minErr n S C Λ < ENNReal.ofReal ε := by
      rw [hn]; exact ENNReal.ofReal_pos.mpr hε
    rw [minErr_def] at hlt
    obtain ⟨A, hA⟩ := iInf_lt_iff.mp hlt
    exact ⟨n, A, hA.le⟩

/-- Proposition `lem:not-solvable`: for homogeneous `S` and `Λ` on a cone `C`, `(S, C, Λ)` is
uniformly solvable iff `minErr n S C Λ = 0` for some `n : ℕ`. -/
theorem lem_not_solvable {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {C : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hS : IsHomogeneous 𝕂 S) (hΛ : ∀ L ∈ Λ, IsHomogeneous 𝕂 L) (hC : IsCone 𝕂 C) :
    IsUniformlySolvable S C Λ ↔ ∃ n : ℕ, minErr n S C Λ = 0 :=
  lem_not_solvable_posHom hS.isPosHomogeneous (fun L hL ↦ (hΛ L hL).isPosHomogeneous) hC

end NotSolvable

/-! ### 2. General Cone Assumption (`ass:general-cones`) -/

section GeneralConeAssumption

/-- Assumption 1 (`ass:general-cones`, `L1043-1051`): `t > 0`, `S : ℱ → 𝒢` and `T : ℱ → ℋ` are
`𝕂`-linear operators between normed spaces, and `Λ` consists of `𝕂`-linear functionals on `ℱ`. -/
structure GeneralConeAss (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 ℋ : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    (S : ℱ → 𝒢) (T : ℱ → ℋ) (Λ : Set (ℱ → 𝕂)) (t : ℝ) : Prop where
  t_pos : 0 < t
  linear_sol : IsLinearMap 𝕂 S
  linear_aux : IsLinearMap 𝕂 T
  linear_meas : ∀ L ∈ Λ, IsLinearMap 𝕂 L

theorem generalConeAss_iff (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 ℋ : Type*}
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    (S : ℱ → 𝒢) (T : ℱ → ℋ) (Λ : Set (ℱ → 𝕂)) (t : ℝ) :
    GeneralConeAss 𝕂 S T Λ t ↔
      0 < t ∧ IsLinearMap 𝕂 S ∧ IsLinearMap 𝕂 T ∧ ∀ L ∈ Λ, IsLinearMap 𝕂 L :=
  ⟨fun h ↦ ⟨h.t_pos, h.linear_sol, h.linear_aux, h.linear_meas⟩,
    fun ⟨ht, hS, hT, hΛ⟩ ↦ ⟨ht, hS, hT, hΛ⟩⟩

/-- Under `GeneralConeAss`, `inflationCone T t` is a `𝕂`-cone. -/
theorem GeneralConeAss.isCone {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) :
    IsCone 𝕂 (inflationCone T t) :=
  isCone_inflationCone (fun r _ f ↦ hAss.linear_aux.map_smul (r : 𝕂) f) t

end GeneralConeAssumption

/-! ### 3. Two-Stage Adaptive-Cardinality Algorithm Engine -/

section TwoStageEngine

private lemma evalStream_getElem_of_lt {𝕂 ℱ : Type*} (nextMeas : List 𝕂 → ℱ → 𝕂) (f : ℱ) :
    ∀ {n i : ℕ} (hi : i < n),
      (evalStream nextMeas f n)[i]'(by simp [hi]) = nextMeas (evalStream nextMeas f i) f
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
      have hle : i ≤ n := Nat.lt_succ_iff.mp hi
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp [evalStream_succ]
      · have hlen : i < (evalStream nextMeas f n).length := by simpa using hlt
        simp only [evalStream_succ, List.getElem_append_left hlen]
        exact evalStream_getElem_of_lt nextMeas f hlt

private lemma selector_congr {𝕂 ℱ : Type*} {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (N : InfoMapping n 𝕂 ℱ Λ) {k j : ℕ} (hk : k < n) (hj : j < n) (hkj : k = j)
    (v : Fin k → 𝕂) (w : Fin j → 𝕂)
    (hvw : ∀ (i : ℕ) (hik : i < k) (hij : i < j), v ⟨i, hik⟩ = w ⟨i, hij⟩) :
    N.selector ⟨k, hk⟩ v = N.selector ⟨j, hj⟩ w := by
  subst hkj; congr 1; ext i; exact hvw i.1 i.2 i.2

private lemma stage2_selector_congr {𝕂 ℱ 𝒢 ℋ' : Type*} {kFn : ℋ' → ℕ} {Λ : Set (ℱ → 𝕂)}
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) {q₁ q₂ : ℋ'} (hq : q₁ = q₂)
    {k j : ℕ} (hk : k < kFn q₁) (hj : j < kFn q₂) (hkj : k = j)
    (v : Fin k → 𝕂) (w : Fin j → 𝕂)
    (hvw : ∀ (i : ℕ) (hik : i < k) (hij : i < j), v ⟨i, hik⟩ = w ⟨i, hij⟩) :
    (AFn q₁).info.selector ⟨k, hk⟩ v = (AFn q₂).info.selector ⟨j, hj⟩ w := by
  subst hq; subst hkj; congr 1; ext i; exact hvw i.1 i.2 i.2

private lemma recovery_congr {𝕂 ℱ 𝒢 ℋ' : Type*} {kFn : ℋ' → ℕ} {Λ : Set (ℱ → 𝕂)}
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) {q₁ q₂ : ℋ'} (hq : q₁ = q₂)
    (v : Fin (kFn q₁) → 𝕂) (w : Fin (kFn q₂) → 𝕂)
    (hvw : ∀ (i : ℕ) (hi₁ : i < kFn q₁) (hi₂ : i < kFn q₂), v ⟨i, hi₁⟩ = w ⟨i, hi₂⟩) :
    (AFn q₁).recovery v = (AFn q₂).recovery w := by
  subst hq; congr 1; ext i; exact hvw i.1 i.2 i.2

private def stage1Vec {𝕂 : Type*} (m : ℕ) (y : List 𝕂) (hm : m ≤ y.length) : Fin m → 𝕂 :=
  fun i ↦ y[i.1]'(Nat.lt_of_lt_of_le i.2 hm)

private def stage1Out {𝕂 ℱ ℋ' : Type*} {m : ℕ} {Λ : Set (ℱ → 𝕂)}
    (Q : Alg m 𝕂 ℱ ℋ' Λ) (y : List 𝕂) (hm : m ≤ y.length) : ℋ' :=
  Q.recovery (stage1Vec m y hm)

private def twoStageNextMeas {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (y : List 𝕂) : ℱ → 𝕂 :=
  if hlt : y.length < m then
    Q.info.selector ⟨y.length, hlt⟩ (fun i : Fin y.length ↦ y[i.1]'i.2)
  else
    let q : ℋ' := stage1Out Q y (not_lt.mp hlt)
    if q = 0 then hΛ_ne.some
    else if hr : y.length - m < kFn q then
      let R : ℝ := 2 * t * ‖q‖
      (AFn q).info.selector ⟨y.length - m, hr⟩
        (fun i : Fin (y.length - m) ↦
          ((R⁻¹ : ℝ) : 𝕂) * y[m + i.1]'(by have := i.2; omega))
    else hΛ_ne.some

private lemma twoStageNextMeas_mem {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (y : List 𝕂) :
    twoStageNextMeas Λ hΛ_ne t Q kFn AFn y ∈ Λ := by
  dsimp only [twoStageNextMeas]
  split_ifs
  · exact Q.info.mem_pool _ _
  · exact hΛ_ne.some_mem
  · exact (AFn _).info.mem_pool _ _
  · exact hΛ_ne.some_mem

private lemma twoStageNextMeas_lt {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) {y : List 𝕂} (hlt : y.length < m) :
    twoStageNextMeas Λ hΛ_ne t Q kFn AFn y =
      Q.info.selector ⟨y.length, hlt⟩ (fun i : Fin y.length ↦ y[i.1]'i.2) := by
  simp only [twoStageNextMeas, hlt, ↓reduceDIte]

private lemma twoStageNextMeas_stage2 {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) {y : List 𝕂}
    (hm : m ≤ y.length) (hq : stage1Out Q y hm ≠ 0)
    (hr : y.length - m < kFn (stage1Out Q y hm)) :
    twoStageNextMeas Λ hΛ_ne t Q kFn AFn y =
      (AFn (stage1Out Q y hm)).info.selector ⟨y.length - m, hr⟩
        (fun i : Fin (y.length - m) ↦
          (((2 * t * ‖stage1Out Q y hm‖)⁻¹ : ℝ) : 𝕂) * y[m + i.1]'(by have := i.2; omega)) := by
  have hnlt : ¬ y.length < m := not_lt.mpr hm
  simp only [twoStageNextMeas, hnlt, ↓reduceDIte, hq, ↓reduceIte, hr]

private def twoStageStop {𝕂 ℱ ℋ' : Type*} [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {m : ℕ} {Λ : Set (ℱ → 𝕂)} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ) (y : List 𝕂) : Bool :=
  if hlt : y.length < m then true
  else
    let q : ℋ' := stage1Out Q y (not_lt.mp hlt)
    if q = 0 then false else decide (y.length < m + kFn q)

private lemma twoStageStop_lt {𝕂 ℱ ℋ' : Type*} [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {m : ℕ} {Λ : Set (ℱ → 𝕂)} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    {y : List 𝕂} (hlt : y.length < m) :
    twoStageStop Q kFn y = true := by
  simp only [twoStageStop, hlt, ↓reduceDIte]

private lemma twoStageStop_ge {𝕂 ℱ ℋ' : Type*} [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {m : ℕ} {Λ : Set (ℱ → 𝕂)} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    {y : List 𝕂} (hm : m ≤ y.length) :
    twoStageStop Q kFn y =
      if stage1Out Q y hm = 0 then false else decide (y.length < m + kFn (stage1Out Q y hm)) := by
  have hnlt : ¬ y.length < m := not_lt.mpr hm
  simp only [twoStageStop, hnlt, ↓reduceDIte]

private def twoStageRecovery {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] [SMul 𝕂 𝒢] [Zero 𝒢] (t : ℝ) {m : ℕ} {Λ : Set (ℱ → 𝕂)}
    (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (y : List 𝕂) : 𝒢 :=
  if hm : m ≤ y.length then
    let q : ℋ' := stage1Out Q y hm
    if q = 0 then 0
    else if _ : m + kFn q ≤ y.length then
      let R : ℝ := 2 * t * ‖q‖
      (R : 𝕂) • (AFn q).recovery
        (fun i : Fin (kFn q) ↦ ((R⁻¹ : ℝ) : 𝕂) * y[m + i.1]'(by have := i.2; omega))
    else 0
  else 0

private lemma twoStageRecovery_zero {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] [SMul 𝕂 𝒢] [Zero 𝒢] (t : ℝ) {m : ℕ} {Λ : Set (ℱ → 𝕂)}
    (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ) (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ)
    {y : List 𝕂} (hm : m ≤ y.length) (hq : stage1Out Q y hm = 0) :
    twoStageRecovery t Q kFn AFn y = 0 := by
  simp only [twoStageRecovery, hm, ↓reduceDIte, hq, ↓reduceIte]

private lemma twoStageRecovery_ge {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] [SMul 𝕂 𝒢] [Zero 𝒢] (t : ℝ) {m : ℕ} {Λ : Set (ℱ → 𝕂)}
    (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ) (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ)
    {y : List 𝕂} (hm : m ≤ y.length) (hq : stage1Out Q y hm ≠ 0)
    (hmk : m + kFn (stage1Out Q y hm) ≤ y.length) :
    twoStageRecovery t Q kFn AFn y =
      ((2 * t * ‖stage1Out Q y hm‖ : ℝ) : 𝕂) • (AFn (stage1Out Q y hm)).recovery
        (fun i : Fin (kFn (stage1Out Q y hm)) ↦
          (((2 * t * ‖stage1Out Q y hm‖)⁻¹ : ℝ) : 𝕂) * y[m + i.1]'(by have := i.2; omega)) := by
  simp only [twoStageRecovery, hm, ↓reduceDIte, hq, ↓reduceIte, hmk]

private lemma twoStage_stage1_stream {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (f : ℱ) :
    ∀ j : ℕ, (hj : j < m) →
      twoStageNextMeas Λ hΛ_ne t Q kFn AFn
        (evalStream (twoStageNextMeas Λ hΛ_ne t Q kFn AFn) f j) f =
        Q.info.eval f ⟨j, hj⟩ := by
  let next := twoStageNextMeas Λ hΛ_ne t Q kFn AFn
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hj
      have hlen : (evalStream next f j).length = j := length_evalStream next f j
      have hlt : (evalStream next f j).length < m := by rw [hlen]; exact hj
      have hnext : next (evalStream next f j) f =
          Q.info.selector ⟨(evalStream next f j).length, hlt⟩
            (fun i : Fin (evalStream next f j).length ↦ (evalStream next f j)[i.1]'i.2) f :=
        congrFun (twoStageNextMeas_lt Λ hΛ_ne t Q kFn AFn hlt) f
      rw [show twoStageNextMeas Λ hΛ_ne t Q kFn AFn (evalStream next f j) f =
        next (evalStream next f j) f from rfl, hnext, Q.info.eval_apply f ⟨j, hj⟩]
      refine congrFun (selector_congr Q.info hlt hj hlen _ _ fun i hik hij ↦ ?_) f
      rw [evalStream_getElem_of_lt next f hij]
      exact ih i hij (hij.trans hj)

private lemma twoStage_stage1Out {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂] [NormedAddCommGroup ℋ']
    [DecidableEq ℋ'] (Λ : Set (ℱ → 𝕂)) (hΛ_ne : Λ.Nonempty) (t : ℝ)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (f : ℱ) {n : ℕ}
    (hn : m ≤ (evalStream (twoStageNextMeas Λ hΛ_ne t Q kFn AFn) f n).length) :
    stage1Out Q (evalStream (twoStageNextMeas Λ hΛ_ne t Q kFn AFn) f n) hn = Q.eval f := by
  let next := twoStageNextMeas Λ hΛ_ne t Q kFn AFn
  have hlen : (evalStream next f n).length = n := length_evalStream next f n
  have hmn : m ≤ n := by rw [← hlen]; exact hn
  have hvec : stage1Vec m (evalStream next f n) hn = Q.info.eval f := by
    ext i
    have hi : i.1 < n := lt_of_lt_of_le i.2 hmn
    rw [stage1Vec, evalStream_getElem_of_lt next f hi]
    exact twoStage_stage1_stream Λ hΛ_ne t Q kFn AFn f i.1 i.2
  rw [stage1Out, hvec, Alg.eval_apply]

private lemma twoStage_stage2_stream {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L) (hΛ_ne : Λ.Nonempty) {t : ℝ}
    (ht : 0 < t) {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) (f : ℱ) (hq : Q.eval f ≠ 0) :
    ∀ j : ℕ, (hj : j < kFn (Q.eval f)) →
      (((2 * t * ‖Q.eval f‖)⁻¹ : ℝ) : 𝕂) * twoStageNextMeas Λ hΛ_ne t Q kFn AFn
        (evalStream (twoStageNextMeas Λ hΛ_ne t Q kFn AFn) f (m + j)) f =
        (AFn (Q.eval f)).info.eval ((((2 * t * ‖Q.eval f‖)⁻¹ : ℝ) : 𝕂) • f) ⟨j, hj⟩ := by
  let next := twoStageNextMeas Λ hΛ_ne t Q kFn AFn
  let q := Q.eval f
  let R : ℝ := 2 * t * ‖q‖
  have hR : 0 < R := mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq)
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro hj
      have hlen : (evalStream next f (m + j)).length = m + j := length_evalStream next f (m + j)
      have hm : m ≤ (evalStream next f (m + j)).length := by omega
      have hr_eq : (evalStream next f (m + j)).length - m = j := by omega
      have hq_eq : stage1Out Q (evalStream next f (m + j)) hm = q :=
        twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm
      have hq_ne : stage1Out Q (evalStream next f (m + j)) hm ≠ 0 := by
        rw [hq_eq]; exact hq
      have hr : (evalStream next f (m + j)).length - m <
          kFn (stage1Out Q (evalStream next f (m + j)) hm) := by
        rw [hq_eq, hr_eq]; exact hj
      have hnext_eq : next (evalStream next f (m + j)) =
          (AFn q).info.selector ⟨j, hj⟩
            (fun i : Fin j ↦
              (AFn q).info.eval (((R⁻¹ : ℝ) : 𝕂) • f) ⟨i.1, i.2.trans hj⟩) := by
        rw [show next (evalStream next f (m + j)) =
          twoStageNextMeas Λ hΛ_ne t Q kFn AFn (evalStream next f (m + j)) from rfl,
          twoStageNextMeas_stage2 Λ hΛ_ne t Q kFn AFn hm hq_ne hr]
        refine stage2_selector_congr AFn hq_eq hr hj hr_eq _ _ fun i hik hij ↦ ?_
        have hmi : m + i < m + j := by omega
        rw [hq_eq, evalStream_getElem_of_lt next f hmi]
        exact ih i hij (hij.trans hj)
      change ((R⁻¹ : ℝ) : 𝕂) * next (evalStream next f (m + j)) f = _
      rw [hnext_eq, (AFn q).info.eval_apply (((R⁻¹ : ℝ) : 𝕂) • f) ⟨j, hj⟩]
      have hhom := hΛ _ ((AFn q).info.mem_pool ⟨j, hj⟩
        (fun i : Fin j ↦ (AFn q).info.eval (((R⁻¹ : ℝ) : 𝕂) • f) ⟨i.1, i.2.trans hj⟩))
        R⁻¹ (inv_nonneg.mpr hR.le) f
      simpa [smul_eq_mul] using hhom.symm

private lemma twoStageVarAlg_exists {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂]
    [AddCommGroup ℱ] [Module 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L) (hΛ_ne : Λ.Nonempty)
    (C : Set ℱ) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (kFn : ℋ' → ℕ)
    (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ) :
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C,
      (∀ f : ℱ, A.cost f = m + if Q.eval f = 0 then 0 else kFn (Q.eval f)) ∧
      (∀ f : ℱ, A.eval f =
        if Q.eval f = 0 then 0
        else ((2 * t * ‖Q.eval f‖ : ℝ) : 𝕂) •
          (AFn (Q.eval f)).eval ((((2 * t * ‖Q.eval f‖)⁻¹ : ℝ) : 𝕂) • f)) := by
  let next := twoStageNextMeas Λ hΛ_ne t Q kFn AFn
  have hstop_lt : ∀ f : ℱ, ∀ n < m, twoStageStop Q kFn (evalStream next f n) = true :=
    fun f n hn ↦ twoStageStop_lt Q kFn (by simpa using hn)
  have hstop_m : ∀ f : ℱ, Q.eval f = 0 → twoStageStop Q kFn (evalStream next f m) = false := by
    intro f hq
    have hm : m ≤ (evalStream next f m).length := by simp
    rw [twoStageStop_ge Q kFn hm, twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm, hq,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hstop_mk : ∀ f : ℱ, Q.eval f ≠ 0 →
      (∀ n, m ≤ n → n < m + kFn (Q.eval f) →
        twoStageStop Q kFn (evalStream next f n) = true) ∧
      twoStageStop Q kFn (evalStream next f (m + kFn (Q.eval f))) = false := by
    intro f hq
    refine ⟨fun n hmn hn ↦ ?_, ?_⟩
    · have hm : m ≤ (evalStream next f n).length := by simpa using hmn
      rw [twoStageStop_ge Q kFn hm, twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq), length_evalStream]
      exact decide_eq_true_eq.mpr hn
    · have hm : m ≤ (evalStream next f (m + kFn (Q.eval f))).length := by simp
      rw [twoStageStop_ge Q kFn hm, twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hq), length_evalStream]
      simp
  have hterm : ∀ f : ℱ, ∃ n : ℕ, twoStageStop Q kFn (evalStream next f n) = false := fun f ↦ by
    by_cases hq : Q.eval f = 0
    · exact ⟨m, hstop_m f hq⟩
    · exact ⟨m + kFn (Q.eval f), (hstop_mk f hq).2⟩
  let N : VarInfoMapping 𝕂 ℱ Λ C :=
    { nextMeas := next
      mem_pool := twoStageNextMeas_mem Λ hΛ_ne t Q kFn AFn
      stop := twoStageStop Q kFn
      terminates := fun f _ ↦ hterm f }
  let A : VarAlg 𝕂 ℱ 𝒢 Λ C := ⟨N, twoStageRecovery t Q kFn AFn⟩
  have hcost : ∀ f : ℱ, A.cost f = m + if Q.eval f = 0 then 0 else kFn (Q.eval f) := by
    intro f
    have hex : ∃ n : ℕ, N.stop (evalStream N.nextMeas f n) = false := hterm f
    have hex' : ∃ n : ℕ, A.info.stop (evalStream A.info.nextMeas f n) = false := hex
    have hcost_eq : A.cost f = Nat.find hex := by
      simp only [VarAlg.cost_def, VarInfoMapping.cost_def, hex', ↓reduceDIte]
    rw [hcost_eq]
    by_cases hq : Q.eval f = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h), add_zero]
      refine le_antisymm (Nat.find_min' hex (hstop_m f hq)) ?_
      by_contra hlt
      have hspec := Nat.find_spec hex
      rw [show N.stop (evalStream N.nextMeas f (Nat.find hex)) = true from
        hstop_lt f (Nat.find hex) (lt_of_not_ge hlt)] at hspec
      cases hspec
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
      refine le_antisymm (Nat.find_min' hex (hstop_mk f hq).2) ?_
      by_contra hlt
      have hlt' : Nat.find hex < m + kFn (Q.eval f) := lt_of_not_ge hlt
      have hspec := Nat.find_spec hex
      have htrue : N.stop (evalStream N.nextMeas f (Nat.find hex)) = true := by
        rcases lt_or_ge (Nat.find hex) m with hm | hm
        · exact hstop_lt f _ hm
        · exact (hstop_mk f hq).1 _ hm hlt'
      rw [htrue] at hspec
      cases hspec
  refine ⟨A, hcost, fun f ↦ ?_⟩
  rw [VarAlg.eval_def, VarInfoMapping.eval_def, ← VarAlg.cost_def, hcost f]
  by_cases hq : Q.eval f = 0
  · simp only [hq, ↓reduceIte, add_zero]
    have hm : m ≤ (evalStream next f m).length := by simp
    exact twoStageRecovery_zero t Q kFn AFn hm
      ((twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm).trans hq)
  · simp only [hq, ↓reduceIte]
    have hm : m ≤ (evalStream next f (m + kFn (Q.eval f))).length := by simp
    have hq_eq : stage1Out Q (evalStream next f (m + kFn (Q.eval f))) hm = Q.eval f :=
      twoStage_stage1Out Λ hΛ_ne t Q kFn AFn f hm
    have hq_ne : stage1Out Q (evalStream next f (m + kFn (Q.eval f))) hm ≠ 0 := by
      rw [hq_eq]; exact hq
    have hmk : m + kFn (stage1Out Q (evalStream next f (m + kFn (Q.eval f))) hm) ≤
        (evalStream next f (m + kFn (Q.eval f))).length := by
      rw [hq_eq, length_evalStream]
    rw [show A.recovery = twoStageRecovery t Q kFn AFn from rfl,
      show A.info.nextMeas = next from rfl,
      twoStageRecovery_ge t Q kFn AFn hm hq_ne hmk]
    congr 1
    · rw [hq_eq]
    · rw [(AFn (Q.eval f)).eval_apply]
      refine recovery_congr AFn hq_eq _ _ fun i hi₁ hi₂ ↦ ?_
      have hmi : m + i < m + kFn (Q.eval f) := by omega
      have hscal :
          (((2 * t * ‖stage1Out Q (evalStream next f (m + kFn (Q.eval f))) hm‖)⁻¹ : ℝ) : 𝕂) =
            (((2 * t * ‖Q.eval f‖)⁻¹ : ℝ) : 𝕂) := by rw [hq_eq]
      dsimp only
      rw [hscal, evalStream_getElem_of_lt next f hmi]
      exact twoStage_stage2_stream hΛ hΛ_ne ht Q kFn AFn f hq i hi₂

private lemma twoStageVarAlg_epsApprox {𝕂 ℱ 𝒢 ℋ' : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ'] [DecidableEq ℋ']
    {S : ℱ → 𝒢} (hS : IsLinearMap 𝕂 S) {Λ : Set (ℱ → 𝕂)}
    (hΛ : ∀ L ∈ Λ, IsLinearMap 𝕂 L) (hΛ_ne : Λ.Nonempty)
    (C : Set ℱ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ' Λ) (hQ_dom : ∀ f ∈ C, ‖f‖ ≤ 2 * t * ‖Q.eval f‖)
    (kFn : ℋ' → ℕ) (AFn : (q : ℋ') → Alg (kFn q) 𝕂 ℱ 𝒢 Λ)
    (hA_err : ∀ q : ℋ', q ≠ 0 →
      worstCaseErr (AFn q).eval S (Metric.closedBall (0 : ℱ) 1) ≤
        ENNReal.ofReal (ε / (2 * t * ‖q‖))) :
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ C,
      IsEpsApprox A S ε ∧
      (∀ f : ℱ, A.cost f = m + if Q.eval f = 0 then 0 else kFn (Q.eval f)) ∧
      (∀ f : ℱ, A.eval f =
        if Q.eval f = 0 then 0
        else ((2 * t * ‖Q.eval f‖ : ℝ) : 𝕂) •
          (AFn (Q.eval f)).eval ((((2 * t * ‖Q.eval f‖)⁻¹ : ℝ) : 𝕂) • f)) := by
  obtain ⟨A, hcost, heval⟩ := twoStageVarAlg_exists
    (fun L hL r _ f ↦ (hΛ L hL).map_smul (r : 𝕂) f) hΛ_ne C ht Q kFn AFn
  refine ⟨A, fun f hf ↦ ?_, hcost, heval⟩
  rw [heval f]
  by_cases hq : Q.eval f = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]
    have hle := hQ_dom f hf
    rw [hq, norm_zero, mul_zero] at hle
    have hf0 : f = 0 := norm_le_zero_iff.mp hle
    subst hf0
    simp [hS.map_zero, hε.le]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    let R : ℝ := 2 * t * ‖Q.eval f‖
    have hR : 0 < R := mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq)
    let g : ℱ := ((R⁻¹ : ℝ) : 𝕂) • f
    have hgB : g ∈ Metric.closedBall (0 : ℱ) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖f‖ ≤ R⁻¹ * R :=
            mul_le_mul_of_nonneg_left (hQ_dom f hf) (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have herr_g : ‖S g - (AFn (Q.eval f)).eval g‖ ≤ ε / R := by
      have henn : (‖S g - (AFn (Q.eval f)).eval g‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (ε / R) :=
        (by rw [worstCaseErr_def]; exact le_iSup₂_of_le g hgB le_rfl :
          _ ≤ worstCaseErr (AFn (Q.eval f)).eval S (Metric.closedBall (0 : ℱ) 1)).trans
          (hA_err (Q.eval f) hq)
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at henn
      exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hε.le hR.le)).mp henn
    have hdiff : S f - (R : 𝕂) • (AFn (Q.eval f)).eval g =
        (R : 𝕂) • (S g - (AFn (Q.eval f)).eval g) := by
      have hSf : S f = (R : 𝕂) • S g := by
        dsimp only [g]
        rw [hS.map_smul, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hR.ne',
          RCLike.ofReal_one, one_smul]
      rw [hSf, smul_sub]
    rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_pos hR]
    calc R * ‖S g - (AFn (Q.eval f)).eval g‖ ≤ R * (ε / R) :=
          mul_le_mul_of_nonneg_left herr_g hR.le
      _ = ε := mul_div_cancel₀ ε hR.ne'

end TwoStageEngine

/-! ### 4. Weak Solvability on General Cones (`thm:solvable`) -/

section SolvableOnCones

private lemma exists_varAlg_solvable_core {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) (hΛ_ne : Λ.Nonempty)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
      IsEpsApprox A S ε ∧
      (A.cost 0 : ℕ∞) ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ ∧
      ∀ f ∈ inflationCone T t, f ≠ 0 →
        (A.cost f : ℕ∞) ≤
          infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
            infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ := by
  classical
  have ht := hAss.t_pos
  have h5t : 0 < 1 / (5 * t) := by positivity
  obtain ⟨m, Q₀, hm_eq, hQ₀_err⟩ := exists_alg_of_infoComp_lt_top
    (infoComp_lt_top_of_uniformlySolvable hT h5t)
  let ι : ℋ →ₗᵢ[𝕂] UniformSpace.Completion ℋ := UniformSpace.Completion.toComplₗᵢ
  let T' : ℱ → UniformSpace.Completion ℋ := fun f ↦ ι (T f)
  have hT'_lin : IsLinearMap 𝕂 T' :=
    ⟨fun x y ↦ by simp only [T', hAss.linear_aux.map_add, ι.map_add],
     fun c x ↦ by simp only [T', hAss.linear_aux.map_smul, ι.map_smul]⟩
  let Q₀' : Alg m 𝕂 ℱ (UniformSpace.Completion ℋ) Λ := ⟨Q₀.info, fun y ↦ ι (Q₀.recovery y)⟩
  have hQ₀'_err :
      worstCaseErr Q₀'.eval T' (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal (1 / (5 * t)) := by
    have heq : worstCaseErr Q₀'.eval T' (Metric.closedBall (0 : ℱ) 1) =
        worstCaseErr Q₀.eval T (Metric.closedBall (0 : ℱ) 1) := by
      simp only [worstCaseErr_def]
      refine iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
      congr 1; apply NNReal.coe_injective
      change ‖ι (T f) - ι (Q₀.eval f)‖ = ‖T f - Q₀.eval f‖
      rw [← ι.map_sub, ι.norm_map]
    exact heq.symm ▸ hQ₀_err
  obtain ⟨Q_m, hQ_hom, hQ_err⟩ := exists_homNonAdap_alg_of_err_le
    (isLinearProblem_closedBall hT'_lin hAss.linear_meas) Q₀' hQ₀'_err
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hQ_err' :
      worstCaseErr Q_m.eval T' (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal (1 / (2 * t)) := by
    refine hQ_err.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; field_simp [ht.ne']; ring
  have hQ_full : ∀ f : ℱ, ‖T' f - Q_m.eval f‖ ≤ (1 / (2 * t)) * ‖f‖ :=
    norm_sub_le_worstCaseErr_mul_norm hT'_lin hQ_hom.2.isPosHomogeneous (by positivity) hQ_err'
  have hQ_dom : ∀ f ∈ inflationCone T t, ‖f‖ ≤ 2 * t * ‖Q_m.eval f‖ := by
    intro f hf
    rw [mem_inflationCone_iff] at hf
    have hTnorm : ‖T f‖ = ‖T' f‖ := (ι.norm_map (T f)).symm
    have htri : ‖T' f‖ ≤ ‖Q_m.eval f‖ + ‖T' f - Q_m.eval f‖ := by
      simpa using norm_add_le (Q_m.eval f) (T' f - Q_m.eval f)
    have h1 : ‖f‖ ≤ t * ‖Q_m.eval f‖ + (1 / 2) * ‖f‖ := calc
      ‖f‖ ≤ t * ‖T' f‖ := hTnorm ▸ hf
      _ ≤ t * (‖Q_m.eval f‖ + ‖T' f - Q_m.eval f‖) := mul_le_mul_of_nonneg_left htri ht.le
      _ ≤ t * (‖Q_m.eval f‖ + (1 / (2 * t)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hQ_full f)) ht.le
      _ = t * ‖Q_m.eval f‖ + (1 / 2) * ‖f‖ := by field_simp [ht.ne']
    linarith
  have hstep2 : ∀ q : UniformSpace.Completion ℋ,
      ∃ (k : ℕ) (Ak : Alg k 𝕂 ℱ 𝒢 Λ),
        (q ≠ 0 → (k : ℕ∞) = infoComp (ε / (2 * t * ‖q‖)) S (Metric.closedBall (0 : ℱ) 1) Λ ∧
          worstCaseErr Ak.eval S (Metric.closedBall (0 : ℱ) 1) ≤
            ENNReal.ofReal (ε / (2 * t * ‖q‖))) := by
    intro q
    by_cases hq : q = 0
    · exact ⟨0, ⟨nonempty_infoMapping_zero.some, fun _ ↦ 0⟩, fun h ↦ absurd hq h⟩
    · have hR : 0 < ε / (2 * t * ‖q‖) :=
        div_pos hε (mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq))
      obtain ⟨k, Ak, hk_eq, hAk_err⟩ := exists_alg_of_infoComp_lt_top
        (infoComp_lt_top_of_uniformlySolvable hS hR)
      exact ⟨k, Ak, fun _ ↦ ⟨hk_eq.symm, hAk_err⟩⟩
  let kFn : UniformSpace.Completion ℋ → ℕ := fun q ↦ (hstep2 q).choose
  let AFn : (q : UniformSpace.Completion ℋ) → Alg (kFn q) 𝕂 ℱ 𝒢 Λ :=
    fun q ↦ (hstep2 q).choose_spec.choose
  have hAFn_err : ∀ q ≠ 0, worstCaseErr (AFn q).eval S (Metric.closedBall (0 : ℱ) 1) ≤
      ENNReal.ofReal (ε / (2 * t * ‖q‖)) :=
    fun q hq ↦ ((hstep2 q).choose_spec.choose_spec hq).2
  obtain ⟨A, hA_eps, hA_cost, _⟩ := twoStageVarAlg_epsApprox hAss.linear_sol hAss.linear_meas
    hΛ_ne (inflationCone T t) ht hε Q_m hQ_dom kFn AFn hAFn_err
  refine ⟨A, hA_eps, ?_, ?_⟩
  · have hQ0 : Q_m.eval 0 = 0 := hQ_hom.2.map_zero
    rw [hA_cost 0, hQ0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero, hm_eq]
  · intro f hf hf0
    have hq0 : Q_m.eval f ≠ 0 := fun h0 ↦ by
      have hle := hQ_dom f hf
      rw [h0, norm_zero, mul_zero] at hle
      exact hf0 (norm_le_zero_iff.mp hle)
    have hT_pos : 0 < ‖T f‖ := by
      have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hle := mem_inflationCone_iff.mp hf
      nlinarith
    have hQ_upper : ‖Q_m.eval f‖ ≤ (3 / 2) * ‖T f‖ := by
      calc ‖Q_m.eval f‖ = ‖T' f - (T' f - Q_m.eval f)‖ := by
            rw [sub_sub_cancel]
        _ ≤ ‖T' f‖ + ‖T' f - Q_m.eval f‖ := norm_sub_le _ _
        _ ≤ ‖T f‖ + (1 / (2 * t)) * ‖f‖ := by
            rw [show ‖T' f‖ = ‖T f‖ from ι.norm_map (T f)]
            exact add_le_add le_rfl (hQ_full f)
        _ ≤ ‖T f‖ + (1 / (2 * t)) * (t * ‖T f‖) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (mem_inflationCone_iff.mp hf) (by positivity))
        _ = (3 / 2) * ‖T f‖ := by field_simp [ht.ne']; ring
    have hR_le : 2 * t * ‖Q_m.eval f‖ ≤ 7 * t * ‖T f‖ := by
      nlinarith [mul_pos two_pos ht, norm_nonneg (T f)]
    have harg_le : ε / (7 * t * ‖T f‖) ≤ ε / (2 * t * ‖Q_m.eval f‖) :=
      div_le_div_of_nonneg_left hε.le
        (mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq0)) hR_le
    rw [hA_cost f, ite_eq_right_iff.mpr (fun h ↦ absurd h hq0), Nat.cast_add, hm_eq]
    have hk_eq : (kFn (Q_m.eval f) : ℕ∞) =
        infoComp (ε / (2 * t * ‖Q_m.eval f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ :=
      ((hstep2 (Q_m.eval f)).choose_spec.choose_spec hq0).1
    rw [hk_eq]
    exact add_le_add le_rfl (infoComp_anti S (Metric.closedBall (0 : ℱ) 1) Λ harg_le)

/-- Theorem 2 (`thm:solvable`, full version, `L1070-1081`): under `GeneralConeAss 𝕂 S T Λ t`
and `Λ.Nonempty`, if `(S, B_ℱ, Λ)` and `(T, B_ℱ, Λ)` are uniformly solvable, then
`(S, inflationCone T t, Λ)` is weakly solvable, and for every `ε > 0` there is an
`ε`-approximating algorithm `A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t)` whose cost at every
nonzero `f ∈ inflationCone T t` is bounded by
`infoComp (1 / (5 * t)) T B_ℱ Λ + infoComp (ε / (7 * t * ‖T f‖)) S B_ℱ Λ`. -/
theorem thm_solvable_full {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) (hΛ_ne : Λ.Nonempty)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ) :
    IsWeaklySolvable S (inflationCone T t) Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
          IsEpsApprox A S ε ∧
          ∀ f ∈ inflationCone T t, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
                infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ := by
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨A, hA_eps, _, _⟩ := exists_varAlg_solvable_core hAss hΛ_ne hS hT hε
    exact ⟨A, hA_eps⟩
  · obtain ⟨A, hA_eps, _, hA_cost⟩ := exists_varAlg_solvable_core hAss hΛ_ne hS hT hε
    exact ⟨A, hA_eps, hA_cost⟩

/-- Theorem 2 (`thm:solvable`, short version, `L391-397`): stated directly for uniformly
solvable linear problems `(S, B_ℱ, Λ)` and `(T, B_ℱ, Λ)` and `t > 0`. -/
theorem thm_solvable_short {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)}
    (hPS : IsLinearProblem 𝕂 S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hPT : IsLinearProblem 𝕂 T (Metric.closedBall (0 : ℱ) 1) Λ)
    (hΛ_ne : Λ.Nonempty)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ)
    {t : ℝ} (ht : 0 < t) :
    IsWeaklySolvable S (inflationCone T t) Λ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
          IsEpsApprox A S ε ∧
          ∀ f ∈ inflationCone T t, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
                infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ :=
  thm_solvable_full ⟨ht, hPS.linear_sol, hPT.linear_sol, hPS.linear_meas⟩ hΛ_ne hS hT

end SolvableOnCones

/-! ### 5. Ball Cost Bound (`L1085-1095`) and Explicit Algorithms (`rem:explicit-algorithms`) -/

section BallBoundAndExplicit

/-- Doubled-ball complexity scaling (`L1088`): for any linear problem on the unit ball and `R > 0`,
`infoComp (ε / R) S (closedBall 0 1) Λ ≤ infoComp ε S (closedBall 0 (2 * R)) Λ`. -/
theorem infoComp_closedBall_scale_two {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ] [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    {S : ℱ → 𝒢} {Λ : Set (ℱ → 𝕂)} (hP : IsLinearProblem 𝕂 S (Metric.closedBall (0 : ℱ) 1) Λ)
    {ε R : ℝ} (hR : 0 < R) :
    infoComp (ε / R) S (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε S (Metric.closedBall (0 : ℱ) (2 * R)) Λ :=
  infoComp_closedBall_two_mul_scale hP hR

/-- Ball cost bound (`L1085-1095`, general bounded-operator version): if `‖T f‖ ≤ C_T * ‖f‖` and
`A` satisfies the two-step cost bounds on `inflationCone T t` with
`infoComp (1 / (5 * t)) T B_ℱ Λ ≤ infoComp ε S (closedBall 0 (14 * t * C_T * r)) Λ`, then
`A.setCost (inflationCone T t ∩ closedBall 0 r) ≤`
`2 * infoComp ε S (closedBall 0 (14 * t * C_T * r)) Λ`. -/
theorem varAlg_setCost_ball_bound_of_bound {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t C_T r ε : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) (hT_bd : ∀ f : ℱ, ‖T f‖ ≤ C_T * ‖f‖)
    (A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t))
    (hA0 : (A.cost 0 : ℕ∞) ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ)
    (hAf : ∀ f ∈ inflationCone T t, f ≠ 0 →
      (A.cost f : ℕ∞) ≤
        infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
          infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hcomp : infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ) :
    A.setCost (inflationCone T t ∩ Metric.closedBall (0 : ℱ) r) ≤
      2 * infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ := by
  rw [VarAlg.setCost_def]
  refine iSup₂_le fun f ⟨hfC, hfB⟩ ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0
    calc (A.cost 0 : ℕ∞)
        ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ := hA0
      _ ≤ infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ := hcomp
      _ ≤ 2 * infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ :=
          le_mul_of_one_le_left' (by norm_num)
  · have ht := hAss.t_pos
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    have hfr : ‖f‖ ≤ r := mem_closedBall_zero_iff.mp hfB
    have hT_pos : 0 < ‖T f‖ := by
      have hle := mem_inflationCone_iff.mp hfC
      nlinarith
    have hR : 0 < 7 * t * ‖T f‖ := mul_pos (mul_pos (by norm_num) ht) hT_pos
    have h2R_le : 2 * (7 * t * ‖T f‖) ≤ 14 * t * C_T * r := by
      have hCT0 : 0 ≤ C_T := nonneg_of_mul_nonneg_left (hT_pos.le.trans (hT_bd f)) hf_pos
      have hTf : ‖T f‖ ≤ C_T * r := (hT_bd f).trans (mul_le_mul_of_nonneg_left hfr hCT0)
      calc 2 * (7 * t * ‖T f‖) = 14 * t * ‖T f‖ := by ring
        _ ≤ 14 * t * (C_T * r) := mul_le_mul_of_nonneg_left hTf (by positivity)
        _ = 14 * t * C_T * r := by ring
    have hstep : infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ ≤
        infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ :=
      (infoComp_closedBall_scale_two
        (isLinearProblem_closedBall hAss.linear_sol hAss.linear_meas) hR).trans
        (infoComp_mono_set ε S (Metric.closedBall_subset_closedBall h2R_le) Λ)
    calc (A.cost f : ℕ∞)
        ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
            infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ := hAf f hfC hf0
      _ ≤ infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ +
            infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ :=
          add_le_add hcomp hstep
      _ = 2 * infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * C_T * r)) Λ := (two_mul _).symm

/-- Ball cost bound (`L1085-1095`) for a bounded linear operator `T : ℱ →L[𝕂] ℋ`, with
`c = 14 * t * ‖T‖`. -/
theorem varAlg_setCost_ball_bound {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} (T : ℱ →L[𝕂] ℋ) {Λ : Set (ℱ → 𝕂)} {t r ε : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t)
    (A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t))
    (hA0 : (A.cost 0 : ℕ∞) ≤ infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ)
    (hAf : ∀ f ∈ inflationCone T t, f ≠ 0 →
      (A.cost f : ℕ∞) ≤
        infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ +
          infoComp (ε / (7 * t * ‖T f‖)) S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hcomp : infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ ≤
      infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * ‖T‖ * r)) Λ) :
    A.setCost (inflationCone T t ∩ Metric.closedBall (0 : ℱ) r) ≤
      2 * infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * ‖T‖ * r)) Λ :=
  varAlg_setCost_ball_bound_of_bound hAss T.le_opNorm A hA0 hAf hcomp

/-- Asymptotic small-`ε` ball cost bound (`L1089-1094`): when `T ≠ 0`, `r > 0`, and
`infoComp δ S (closedBall 0 1) Λ → ⊤` in `ℕ∞` as `δ → 0⁺`, for all sufficiently small `ε > 0`
there is an `ε`-approximating algorithm `A` whose worst-case cost on
`inflationCone T t ∩ closedBall 0 r` is at most
`2 * infoComp ε S (closedBall 0 (14 * t * ‖T‖ * r)) Λ`. -/
theorem exists_varAlg_ball_bound_of_tendsto {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} (T : ℱ →L[𝕂] ℋ) {Λ : Set (ℱ → 𝕂)} {t r : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) (hΛ_ne : Λ.Nonempty)
    (hS : IsUniformlySolvable S (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT : IsUniformlySolvable T (Metric.closedBall (0 : ℱ) 1) Λ)
    (hT_ne : T ≠ 0) (hr : 0 < r)
    (htend : Filter.Tendsto (fun δ ↦ infoComp δ S (Metric.closedBall (0 : ℱ) 1) Λ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (⊤ : ℕ∞))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
        IsEpsApprox A S ε ∧
        A.setCost (inflationCone T t ∩ Metric.closedBall (0 : ℱ) r) ≤
          2 * infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * ‖T‖ * r)) Λ := by
  have ht := hAss.t_pos
  have hc : 0 < 14 * t * ‖T‖ * r :=
    mul_pos (mul_pos (mul_pos (by norm_num) ht) (norm_pos_iff.mpr hT_ne)) hr
  let m : ℕ∞ := infoComp (1 / (5 * t)) T (Metric.closedBall (0 : ℱ) 1) Λ
  have hm_lt : m < ⊤ := infoComp_lt_top_of_uniformlySolvable hT (by positivity)
  have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      m ≤ infoComp δ S (Metric.closedBall (0 : ℱ) 1) Λ :=
    (htend.eventually (Ioi_mem_nhds hm_lt)).mono fun _ h ↦ h.le
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hδ_bound⟩ := hev
  refine ⟨δ₀ * (14 * t * ‖T‖ * r), mul_pos hδ₀ hc, fun ε hε hεlt ↦ ?_⟩
  let δ : ℝ := ε / (14 * t * ‖T‖ * r)
  have hδ_pos : 0 < δ := div_pos hε hc
  have hδ_lt : δ < δ₀ := (div_lt_iff₀ hc).mpr hεlt
  have hm_le : m ≤ infoComp δ S (Metric.closedBall (0 : ℱ) 1) Λ :=
    hδ_bound (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt) hδ_pos
  have hcomp : m ≤ infoComp ε S (Metric.closedBall (0 : ℱ) (14 * t * ‖T‖ * r)) Λ :=
    hm_le.trans
      (infoComp_closedBall_scale (isLinearProblem_closedBall hAss.linear_sol hAss.linear_meas) hc)
  obtain ⟨A, hA_eps, hA0, hAf⟩ := exists_varAlg_solvable_core hAss hΛ_ne hS hT hε
  exact ⟨A, hA_eps, varAlg_setCost_ball_bound T hAss A hA0 hAf hcomp⟩

/-- Remark 8 (`rem:explicit-algorithms`, `L1144-1146`): given any positively homogeneous pilot
algorithm `Q : Alg m 𝕂 ℱ ℋ Λ` with `worstCaseErr Q.eval T B_ℱ ≤ ENNReal.ofReal (1 / (2 * t))`
and any family of positively homogeneous second-stage algorithms `AFn q : Alg (kFn q) 𝕂 ℱ 𝒢 Λ`
satisfying `worstCaseErr (AFn q).eval S B_ℱ ≤ ENNReal.ofReal (ε / (2 * t * ‖q‖))` whenever
`q ≠ 0`, their two-stage composition gives an explicit `ε`-approximating algorithm
`A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t)` returning `(AFn (Q.eval f)).eval f` (or `0` when
`Q.eval f = 0`) with cost `m` when `Q.eval f = 0` and `m + kFn (Q.eval f)` when `Q.eval f ≠ 0`. -/
theorem varAlg_of_explicit_hom_algs {𝕂 ℱ 𝒢 ℋ : Type*} [RCLike 𝕂]
    [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢]
    [NormedAddCommGroup ℋ] [NormedSpace 𝕂 ℋ]
    {S : ℱ → 𝒢} {T : ℱ → ℋ} {Λ : Set (ℱ → 𝕂)} {t ε : ℝ}
    (hAss : GeneralConeAss 𝕂 S T Λ t) (hΛ_ne : Λ.Nonempty) (hε : 0 < ε)
    {m : ℕ} (Q : Alg m 𝕂 ℱ ℋ Λ) (hQ_hom : IsPosHomogeneous 𝕂 Q.eval)
    (hQ_err : worstCaseErr Q.eval T (Metric.closedBall (0 : ℱ) 1) ≤ ENNReal.ofReal (1 / (2 * t)))
    (kFn : ℋ → ℕ) (AFn : (q : ℋ) → Alg (kFn q) 𝕂 ℱ 𝒢 Λ)
    (hA_hom : ∀ q ≠ 0, IsPosHomogeneous 𝕂 (AFn q).eval)
    (hA_err : ∀ q ≠ 0,
      worstCaseErr (AFn q).eval S (Metric.closedBall (0 : ℱ) 1) ≤
        ENNReal.ofReal (ε / (2 * t * ‖q‖))) :
    ∃ A : VarAlg 𝕂 ℱ 𝒢 Λ (inflationCone T t),
      IsEpsApprox A S ε ∧
      (∀ f ∈ inflationCone T t, Q.eval f = 0 → A.cost f = m) ∧
      (∀ f ∈ inflationCone T t, Q.eval f ≠ 0 → A.cost f = m + kFn (Q.eval f)) ∧
      (∀ f : ℱ, Q.eval f = 0 → A.eval f = 0) ∧
      (∀ f : ℱ, Q.eval f ≠ 0 → A.eval f = (AFn (Q.eval f)).eval f) := by
  classical
  have ht := hAss.t_pos
  have hQ_full : ∀ f : ℱ, ‖T f - Q.eval f‖ ≤ (1 / (2 * t)) * ‖f‖ :=
    norm_sub_le_worstCaseErr_mul_norm hAss.linear_aux hQ_hom (by positivity) hQ_err
  have hQ_dom : ∀ f ∈ inflationCone T t, ‖f‖ ≤ 2 * t * ‖Q.eval f‖ := by
    intro f hf
    rw [mem_inflationCone_iff] at hf
    have htri : ‖T f‖ ≤ ‖Q.eval f‖ + ‖T f - Q.eval f‖ := by
      simpa using norm_add_le (Q.eval f) (T f - Q.eval f)
    have h1 : ‖f‖ ≤ t * ‖Q.eval f‖ + (1 / 2) * ‖f‖ := calc
      ‖f‖ ≤ t * ‖T f‖ := hf
      _ ≤ t * (‖Q.eval f‖ + ‖T f - Q.eval f‖) := mul_le_mul_of_nonneg_left htri ht.le
      _ ≤ t * (‖Q.eval f‖ + (1 / (2 * t)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hQ_full f)) ht.le
      _ = t * ‖Q.eval f‖ + (1 / 2) * ‖f‖ := by field_simp [ht.ne']
    linarith
  obtain ⟨A, hA_eps, hA_cost, hA_eval⟩ := twoStageVarAlg_epsApprox hAss.linear_sol hAss.linear_meas
    hΛ_ne (inflationCone T t) ht hε Q hQ_dom kFn AFn hA_err
  refine ⟨A, hA_eps, fun f _ hq ↦ ?_, fun f _ hq ↦ ?_, fun f hq ↦ ?_, fun f hq ↦ ?_⟩
  · simp only [hA_cost f, hq, ↓reduceIte, add_zero]
  · simp only [hA_cost f, hq, ↓reduceIte]
  · simp only [hA_eval f, hq, ↓reduceIte]
  · rw [hA_eval f, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]
    have hR : 0 < 2 * t * ‖Q.eval f‖ := mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq)
    rw [hA_hom (Q.eval f) hq ((2 * t * ‖Q.eval f‖)⁻¹) (inv_nonneg.mpr hR.le) f,
      smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hR.ne', RCLike.ofReal_one, one_smul]

end BallBoundAndExplicit

/-! ### 6. Non-Degenerate Joint-Hypothesis Witness -/

section JointWitness

private abbrev SeqL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

private def diagScale (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

private lemma diagScale_pos (k : ℕ) : 0 < diagScale k := by
  dsimp only [diagScale]
  positivity

private lemma diagScale_le_one (k : ℕ) : diagScale k ≤ 1 := by
  dsimp only [diagScale]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma diagCompactOp_mem (f : SeqL2) :
    Memℓp (fun k : ℕ ↦ diagScale k * f k) 2 := by
  refine (memℓp_norm_iff.mpr f.2).mono fun k ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (diagScale_pos k).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (diagScale_le_one k)

private def diagCompactOp : SeqL2 →L[ℝ] SeqL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ diagScale k * f k, diagCompactOp_mem f⟩
      map_add' := fun f g ↦ by ext k; exact mul_add (diagScale k) (f k) (g k)
      map_smul' := fun c f ↦ by ext k; exact mul_left_comm (diagScale k) c (f k) }
    1
    fun f ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun k ↦ ?_
      change ‖diagScale k * f k‖ ≤ ‖f k‖
      rw [norm_mul, Real.norm_of_nonneg (diagScale_pos k).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (diagScale_le_one k)

private lemma diagCompactOp_apply (f : SeqL2) (k : ℕ) :
    diagCompactOp f k = ((k : ℝ) + 1)⁻¹ * f k :=
  rfl

private lemma diagCompactOp_ne_zero : diagCompactOp ≠ 0 := by
  intro h0
  have h1 : diagCompactOp (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 =
      (0 : SeqL2) 0 := by
    rw [h0]; rfl
  simp [diagCompactOp_apply] at h1

private lemma seqL2_not_finiteDimensional : ¬ FiniteDimensional ℝ SeqL2 := by
  intro hfd
  have hli :
      LinearIndependent ℝ (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hcoord : (∑ k ∈ s, g k • lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) i =
        (0 : SeqL2) i := by rw [hg]
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.single_apply,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at hcoord
    rw [Finset.sum_eq_single i (fun c _ hci ↦ by simp [Pi.single_eq_of_ne (Ne.symm hci)])
      (fun h ↦ absurd hi h), Pi.single_eq_same, mul_one] at hcoord
    exact hcoord
  exact @not_finite ℕ _ (LinearIndependent.finite hli)

private def continuousDualPool : Set (SeqL2 → ℝ) :=
  { L : SeqL2 → ℝ | ∃ φ : SeqL2 →L[ℝ] ℝ, L = φ }

private lemma continuousDualPool_linear :
    ∀ L ∈ continuousDualPool, IsLinearMap ℝ L := by
  rintro _ ⟨φ, rfl⟩
  exact φ.toLinearMap.isLinear

private lemma continuousDualPool_nonempty : continuousDualPool.Nonempty :=
  ⟨0, 0, rfl⟩

private lemma evalCLM_apply (i : ℕ) (f : SeqL2) :
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i f = f i :=
  rfl

private lemma diagCompactOp_uniformlySolvable :
    IsUniformlySolvable (diagCompactOp : SeqL2 → SeqL2)
      (Metric.closedBall (0 : SeqL2) 1) continuousDualPool := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hn' : ((n : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hn
  let L : Fin n → (SeqL2 → ℝ) :=
    fun j ↦ (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j.1 : SeqL2 → ℝ)
  have hL : ∀ j, L j ∈ continuousDualPool :=
    fun j ↦ ⟨lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j.1, rfl⟩
  let N : InfoMapping n ℝ SeqL2 continuousDualPool := InfoMapping.nonAdaptive L hL
  let φ : (Fin n → ℝ) → SeqL2 :=
    fun y ↦ ∑ j : Fin n, lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (diagScale j.1 * y j)
  refine ⟨n, ⟨N, φ⟩, ?_⟩
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hf_norm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  have hA_coord : ∀ k : ℕ,
      ((Alg.mk N φ).eval f) k = if k < n then diagScale k * f k else 0 := by
    intro k
    simp only [Alg.eval_apply, N, InfoMapping.nonAdaptive_eval, L, φ,
      lp.coeFn_sum, Finset.sum_apply, lp.single_apply, evalCLM_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        exact Pi.single_eq_of_ne (fun h ↦ hj (Fin.ext h.symm)) _
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      exact Pi.single_eq_of_ne (by omega) _
  have hn_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hpt : ∀ k : ℕ,
      ‖(diagCompactOp f - (Alg.mk N φ).eval f) k‖ ≤
        ‖(((n : ℝ) + 1)⁻¹ • f) k‖ := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    rw [lp.coeFn_sub, Pi.sub_apply, diagCompactOp_apply, hA_coord k,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [diagScale]
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg hn_nonneg]
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte, sub_self, abs_zero]
      positivity
    · simp only [hk, ↓reduceIte, sub_zero, abs_mul, abs_of_nonneg hk_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hnk : (n : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (not_lt.mp hk)
      exact inv_anti₀ (by positivity) hnk
  have hnorm : ‖diagCompactOp f - (Alg.mk N φ).eval f‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    calc ‖diagCompactOp f - (Alg.mk N φ).eval f‖
        ≤ ‖((n : ℝ) + 1)⁻¹ • f‖ := lp.norm_mono (by norm_num) hpt
      _ = ((n : ℝ) + 1)⁻¹ * ‖f‖ := by
          rw [norm_smul, Real.norm_of_nonneg hn_nonneg]
      _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hf_norm hn_nonneg
      _ = ((n : ℝ) + 1)⁻¹ := mul_one _
  rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal (hnorm.trans hn'.le)

private lemma seqL2_infoMapping_eval_eq_zero {n : ℕ}
    {Λ : Set (SeqL2 → ℝ)} (hΛ : ∀ L ∈ Λ, IsLinearMap ℝ L)
    (N : InfoMapping n ℝ SeqL2 Λ) {x : SeqL2}
    (hx : ∀ j : Fin n,
      N.selector j (fun i : Fin j.1 ↦ N.eval 0 ⟨i.1, i.2.trans j.2⟩) x = 0) :
    N.eval x = N.eval 0 := by
  have hcoord : ∀ m : ℕ, ∀ j : Fin n, j.1 = m → N.eval x j = N.eval 0 j := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro j hj
        have hprev : (fun i : Fin j.1 ↦ N.eval x ⟨i.1, i.2.trans j.2⟩) =
            (fun i : Fin j.1 ↦ N.eval 0 ⟨i.1, i.2.trans j.2⟩) :=
          funext fun i ↦ ih i.1 (hj ▸ i.2) ⟨i.1, i.2.trans j.2⟩ rfl
        rw [N.eval_apply x j, N.eval_apply 0 j, hprev, hx j]
        exact (hΛ _ (N.mem_pool j _)).map_zero.symm
  exact funext fun j ↦ hcoord j.1 j rfl

private lemma exists_unit_vec_ker_fin {n k : ℕ} (hk : k ≤ n)
    (φ : Fin k → (SeqL2 →L[ℝ] ℝ)) :
    ∃ v : SeqL2, ‖v‖ = 1 ∧ (∀ j : Fin k, φ j v = 0) ∧
      ((n : ℝ) + 1)⁻¹ ≤ ‖diagCompactOp v‖ := by
  let spanMap : (Fin (n + 1) → ℝ) →ₗ[ℝ] SeqL2 :=
    { toFun := fun c ↦
        ∑ i : Fin (n + 1), c i • lp.single (E := fun _ : ℕ ↦ ℝ) 2 i.1 (1 : ℝ)
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let evalMap : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun c j ↦ φ j (spanMap c)
      map_add' := fun c d ↦ by ext j; simp [spanMap.map_add]
      map_smul' := fun r c ↦ by ext j; simp [spanMap.map_smul] }
  have hlt : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (Fin (n + 1) → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact Nat.lt_succ_of_le hk
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := evalMap) hlt)
  rw [LinearMap.mem_ker] at hc_ker
  let w : SeqL2 := spanMap c
  have hw_coord : ∀ m : ℕ, w m = if h : m < n + 1 then c ⟨m, h⟩ else 0 := by
    intro m
    simp only [w, spanMap, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, lp.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hm
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hi
        have him : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
        simp [Pi.single_eq_of_ne him.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have him : m ≠ i.1 := fun h ↦ hm (h ▸ i.2)
      simp [Pi.single_eq_of_ne him]
  have hw_ne : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
    intro hw0
    have h0 : w i.1 = 0 := by rw [hw0]; rfl
    have hi2 : i.1 < n + 1 := i.2
    have hwi : w i.1 = c i := by simp [hw_coord i.1, hi2]
    rw [hwi] at h0
    exact hi h0
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : SeqL2 := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  refine ⟨v, hv_norm, ?_, ?_⟩
  · intro j
    have hj0 : φ j w = 0 := congr_fun hc_ker j
    simp only [v, map_smul, smul_eq_mul, hj0, mul_zero]
  · have hn_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hpt : ∀ m : ℕ, ‖(((n : ℝ) + 1)⁻¹ • v) m‖ ≤ ‖(diagCompactOp v) m‖ := by
      intro m
      have hm_nonneg : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, diagCompactOp_apply]
      simp_rw [Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_nonneg hn_nonneg, abs_of_nonneg hm_nonneg]
      by_cases hm : m < n + 1
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp hm)
        exact inv_anti₀ (by positivity) hmn
      · have hvm : v m = 0 := by
          simp [v, hw_coord m, hm]
        simp [hvm]
    have hnorm_v : ‖((n : ℝ) + 1)⁻¹ • v‖ = ((n : ℝ) + 1)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg hn_nonneg, hv_norm, mul_one]
    exact hnorm_v.symm.trans_le (lp.norm_mono (by norm_num) hpt)

private lemma natCast_lt_infoComp_diagCompactOp {n : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_lt : δ < ((n : ℝ) + 1)⁻¹) :
    (n : ℕ∞) < infoComp δ (diagCompactOp : SeqL2 → SeqL2)
      (Metric.closedBall (0 : SeqL2) 1) continuousDualPool := by
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤
      infoComp δ (diagCompactOp : SeqL2 → SeqL2)
        (Metric.closedBall (0 : SeqL2) 1) continuousDualPool := by
    rw [infoComp_def]
    refine le_iInf₂ fun k ⟨A, hA⟩ ↦ ?_
    by_contra hk_not
    have hk : k ≤ n :=
      Nat.lt_succ_iff.mp (not_le.mp (fun h ↦ hk_not (Nat.cast_le.mpr h)))
    let L : Fin k → (SeqL2 → ℝ) :=
      fun j ↦ A.info.selector j (fun i : Fin j.1 ↦ A.info.eval 0 ⟨i.1, i.2.trans j.2⟩)
    have hφ : ∀ j : Fin k, ∃ φ : SeqL2 →L[ℝ] ℝ, L j = φ :=
      fun j ↦ A.info.mem_pool j _
    choose φ hφ_eq using hφ
    obtain ⟨v, hv_norm, hv_ker, hv_S⟩ := exists_unit_vec_ker_fin hk φ
    have hvB : v ∈ Metric.closedBall (0 : SeqL2) 1 := by
      rw [mem_closedBall_zero_iff, hv_norm]
    have hnegvB : -v ∈ Metric.closedBall (0 : SeqL2) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg, hv_norm]
    have hLv : ∀ j : Fin k, L j v = 0 := fun j ↦ by rw [hφ_eq j]; exact hv_ker j
    have hLnegv : ∀ j : Fin k, L j (-v) = 0 := fun j ↦ by
      rw [hφ_eq j, map_neg, hv_ker j, neg_zero]
    have hAeq : A.eval v = A.eval (-v) := by
      simp only [Alg.eval_apply,
        seqL2_infoMapping_eval_eq_zero continuousDualPool_linear A.info hLv,
        seqL2_infoMapping_eval_eq_zero continuousDualPool_linear A.info hLnegv]
    have herr_v : ‖diagCompactOp v - A.eval v‖ ≤ δ := by
      have henn : (‖diagCompactOp v - A.eval v‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal δ :=
        (by rw [worstCaseErr_def]; exact le_iSup₂_of_le v hvB le_rfl :
          _ ≤ worstCaseErr A.eval diagCompactOp (Metric.closedBall (0 : SeqL2) 1)).trans hA
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at henn
      exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp henn
    have herr_negv : ‖diagCompactOp (-v) - A.eval (-v)‖ ≤ δ := by
      have henn : (‖diagCompactOp (-v) - A.eval (-v)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal δ :=
        (by rw [worstCaseErr_def]; exact le_iSup₂_of_le (-v) hnegvB le_rfl :
          _ ≤ worstCaseErr A.eval diagCompactOp (Metric.closedBall (0 : SeqL2) 1)).trans hA
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm] at henn
      exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp henn
    have h2S : 2 * ‖diagCompactOp v‖ ≤ 2 * δ := by
      have heq : 2 * ‖diagCompactOp v‖ =
          ‖(diagCompactOp v - A.eval v) - (diagCompactOp (-v) - A.eval (-v))‖ := by
        rw [hAeq, map_neg, sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ,
          norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    linarith
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hle

private lemma diagCompactOp_tendsto_top :
    Filter.Tendsto
      (fun δ ↦ infoComp δ (diagCompactOp : SeqL2 → SeqL2)
        (Metric.closedBall (0 : SeqL2) 1) continuousDualPool)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (⊤ : ℕ∞)) := by
  rw [ENat.tendsto_nhds_top_iff_natCast_lt]
  intro n
  have hmem : Set.Iio ((n : ℝ) + 1)⁻¹ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hmem, self_mem_nhdsWithin] with δ hδ_lt hδ_pos
  exact natCast_lt_infoComp_diagCompactOp hδ_pos hδ_lt

/-- Unconditional, non-degenerate joint-hypothesis witness instantiating both
`thm_solvable_full` and `exists_varAlg_ball_bound_of_tendsto` on the infinite-dimensional
Hilbert space `ℓ²(ℕ, ℝ)` with the compact diagonal operator `(S f) k = ((k : ℝ) + 1)⁻¹ * f k`,
`T = S`, continuous dual information pool `Λ`, `t = 1`, and `r = 1`. -/
theorem coneSolvability_joint_witness :
    ∃ (S : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (Λ : Set (lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ f : lp (fun _ : ℕ ↦ ℝ) 2, ∀ k : ℕ, S f k = ((k : ℝ) + 1)⁻¹ * f k) ∧
      Λ = { L : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ | ∃ φ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ, L = φ } ∧
      GeneralConeAss ℝ (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) S Λ 1 ∧
      Λ.Nonempty ∧
      IsUniformlySolvable (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
      S ≠ 0 ∧
      Filter.Tendsto
        (fun δ ↦ infoComp δ (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
          (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (⊤ : ℕ∞)) ∧
      (∃ f ∈ inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1, f ≠ 0) ∧
      (IsWeaklySolvable (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
          (inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ A : VarAlg ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) Λ
              (inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1),
            IsEpsApprox A (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) ε ∧
            ∀ f ∈ inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1, f ≠ 0 →
              (A.cost f : ℕ∞) ≤
                infoComp (1 / (5 * 1))
                  (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
                  (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ +
                infoComp (ε / (7 * 1 * ‖S f‖))
                  (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
                  (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) Λ) ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ A : VarAlg ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) Λ
            (inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1),
          IsEpsApprox A (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) ε ∧
          A.setCost (inflationCone (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) 1 ∩
            Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ≤
            2 * infoComp ε (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2)
              (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (14 * 1 * ‖S‖ * 1)) Λ) := by
  have hAss : GeneralConeAss ℝ (diagCompactOp : SeqL2 → SeqL2) diagCompactOp
      continuousDualPool 1 :=
    ⟨zero_lt_one, diagCompactOp.toLinearMap.isLinear, diagCompactOp.toLinearMap.isLinear,
      continuousDualPool_linear⟩
  have hΛ_ne : continuousDualPool.Nonempty := continuousDualPool_nonempty
  have hS : IsUniformlySolvable (diagCompactOp : SeqL2 → SeqL2)
      (Metric.closedBall (0 : SeqL2) 1) continuousDualPool :=
    diagCompactOp_uniformlySolvable
  have hS_ne : diagCompactOp ≠ 0 := diagCompactOp_ne_zero
  have htend : Filter.Tendsto
      (fun δ ↦ infoComp δ (diagCompactOp : SeqL2 → SeqL2)
        (Metric.closedBall (0 : SeqL2) 1) continuousDualPool)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (⊤ : ℕ∞)) :=
    diagCompactOp_tendsto_top
  have hcone_ne :
      ∃ f ∈ inflationCone (diagCompactOp : SeqL2 → SeqL2) 1, f ≠ 0 := by
    let e₀ : SeqL2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have hval : e₀ 0 = (0 : SeqL2) 0 := by rw [h0]
      simp [e₀] at hval
    have hSe₀ : diagCompactOp e₀ = e₀ := by
      ext k
      rw [diagCompactOp_apply]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [e₀]
      · simp [e₀, Pi.single_eq_of_ne hk]
    refine ⟨e₀, ?_, he₀_ne⟩
    rw [mem_inflationCone_iff, hSe₀, one_mul]
  exact ⟨diagCompactOp, continuousDualPool, seqL2_not_finiteDimensional,
    diagCompactOp_apply, rfl, hAss, hΛ_ne, hS, hS_ne, htend, hcone_ne,
    thm_solvable_full hAss hΛ_ne hS hS,
    exists_varAlg_ball_bound_of_tendsto diagCompactOp hAss hΛ_ne hS hS hS_ne zero_lt_one htend⟩

end JointWitness

end

end Papers.arxiv_2311_15767
