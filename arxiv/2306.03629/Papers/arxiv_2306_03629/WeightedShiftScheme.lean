module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Güven Aksoy, Daniel Akech Thiong,
   "Equality in Degrees of Compactness: Schauder's Theorem and s-numbers", arXiv:2306.03629,
   https://arxiv.org/abs/2306.03629. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03629.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Finite-Dimensional and Weighted-Shift Approximation Schemes for arXiv:2306.03629

Formalization of the classical finite-dimensional generalized approximation scheme, unilateral
weighted backward shifts on `c₀(ℕ)`, the `ℓ_n` approximation scheme on `c₀(ℕ)`, and the
construction of non-compact `Q`-compact weighted backward shifts, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2306_03629.finiteDimScheme`: generalized approximation scheme of submodules of
  rank at most `n`, matching `ContinuousLinearMap.kolmogorovNumber` and `IsCompactOperator`
  (`genKolmogorovOp_finiteDimScheme_eq`, `isQCompactOp_finiteDimScheme_iff`).
* `Papers.arxiv_2306_03629.weightedBackwardShift`,
  `Papers.arxiv_2306_03629.norm_weightedBackwardShift`,
  `Papers.arxiv_2306_03629.exists_continuousLinearMap_weightedBackwardShift_iff`:
  unilateral weighted backward shift on `C₀(ℕ, 𝕜)`, its norm formula, and boundedness
  characterization.
* `Papers.arxiv_2306_03629.lpSubmodule`, `Papers.arxiv_2306_03629.lpSubspaceScheme`:
  `ℓ_p` subspaces of `C₀(ℕ, 𝕜)` and the generalized approximation scheme `Q_0 = {{0}}`,
  `Q_{n+1} = ℓ_{n+1}(ℕ)`.
* `Papers.arxiv_2306_03629.genKolmogorovOp_lpSubspaceScheme_weightedBackwardShift_le`,
  `Papers.arxiv_2306_03629.weightedBackwardShift_isQCompact`: every bounded weighted backward
  shift satisfies `δ_m(B_w; Q) ≤ 2⁻¹ ^ m` for `m ≥ 1` and is `Q`-compact.
* `Papers.arxiv_2306_03629.isCompactOperator_weightedBackwardShift_iff`,
  `Papers.arxiv_2306_03629.weightedBackwardShift_qCompact_not_compact`,
  `Papers.arxiv_2306_03629.unitBackwardShift_qCompact_not_compact`: characterization of compact
  weighted backward shifts and concrete non-compact `Q`-compact operators.

## Source correspondence

From `main.tex` (`arXiv:2306.03629`):
* Example 3.2(1) (`main.tex:347`): `finiteDimScheme`, `genKolmogorovOp_finiteDimScheme_eq`,
  `isQCompactOp_finiteDimScheme_iff`.
* Example 3.7 (`main.tex:427-431`): `weightedBackwardShift`,
  `norm_weightedBackwardShift`, `exists_continuousLinearMap_weightedBackwardShift_iff`,
  `weightedBackwardShiftLinear`, `weightedBackwardShiftLinear_bounded_iff`.
* Proposition 3.8 (`main.tex:436-471`): `lpSubmodule`, `lpSubspaceScheme`,
  `genKolmogorovOp_lpSubspaceScheme_weightedBackwardShift_le`, `weightedBackwardShift_isQCompact`.
* Compactness criterion & Corollary 3.9 (`main.tex:473-477`):
  `isCompactOperator_weightedBackwardShift_iff`, `weightedBackwardShift_qCompact_not_compact`,
  `unitBackwardShift_qCompact_not_compact`.
-/

public section

namespace Papers.arxiv_2306_03629

open scoped ZeroAtInfty ENNReal NNReal Topology

/-! ### Classical Finite-Dimensional Approximation Scheme -/

/-- The classical generalized approximation scheme on a normed space `X` whose `n`-th level
consists of all submodules of `X` of rank at most `n`. -/
noncomputable def finiteDimScheme (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : GeneralizedApproximationScheme 𝕜 X where
  families n := {A : Set X | ∃ V : Submodule 𝕜 X, Module.rank 𝕜 V ≤ n ∧ A = (V : Set X)}
  zero_eq := by
    ext A
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero, Submodule.rank_eq_zero,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hV, hA⟩ ↦ hA.trans (hV ▸ Submodule.bot_coe),
      fun hA ↦ ⟨⊥, rfl, hA.trans Submodule.bot_coe.symm⟩⟩
  mono {_ _} hmn _ := fun ⟨V, hV, hA⟩ ↦ ⟨V, hV.trans (Nat.cast_le.mpr hmn), hA⟩
  smul_mem _ c _ := by
    rintro ⟨V, hV, rfl⟩
    by_cases hc : c = 0
    · subst hc; refine ⟨⊥, by simp, by ext x; simp⟩
    · refine ⟨V, hV, by ext x; simp only [Set.mem_smul_set, SetLike.mem_coe]; exact
        ⟨fun ⟨v, hv, h⟩ ↦ h ▸ V.smul_mem c hv,
          fun hx ↦ ⟨c⁻¹ • x, V.smul_mem c⁻¹ hx, by simp [hc]⟩⟩⟩
  add_mem _ _ _ _ := by
    rintro ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    refine ⟨V ⊔ W, ?_, by ext x; simp [Set.mem_add, Submodule.mem_sup]⟩
    have hle : Module.rank 𝕜 ↥(V ⊔ W) ≤ Module.rank 𝕜 V + Module.rank 𝕜 W :=
      le_self_add.trans (Submodule.rank_sup_add_rank_inf_eq V W).le
    exact hle.trans (by simpa [Nat.cast_add] using add_le_add hV hW)

/-- Membership characterization for `finiteDimScheme`. -/
@[simp]
theorem mem_finiteDimScheme_iff (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) (A : Set X) :
    A ∈ (finiteDimScheme 𝕜 X).families n ↔
      ∃ V : Submodule 𝕜 X, Module.rank 𝕜 V ≤ n ∧ A = (V : Set X) :=
  Iff.rfl

private lemma isBounded_image_closedBall_shift {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
  (Metric.isBounded_iff_subset_closedBall (0 : F)).mpr ⟨‖T‖, by
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    exact (T.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg T) hx)⟩

/-- For any bounded linear operator over a densely normed field, the generalized Kolmogorov
numbers with respect to the finite-dimensional approximation scheme agree with the classical
Kolmogorov numbers. -/
theorem genKolmogorovOp_finiteDimScheme_eq {𝕜 E F : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) (n : ℕ) :
    genKolmogorovOp (finiteDimScheme 𝕜 F) n T = (T.kolmogorovNumber n : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set r : ℝ := (T.kolmogorovNumber n : ℝ) + ε
    have hrpos : 0 < r := lt_of_le_of_lt (NNReal.coe_nonneg _) (lt_add_of_pos_right _ hε)
    have hlt : T.kolmogorovNumber n < ⟨r, hrpos.le⟩ := by
      exact_mod_cast lt_add_of_pos_right ((T.kolmogorovNumber n : ℝ)) hε
    obtain ⟨V, hV, hVnorm⟩ := T.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hlt
    rw [genKolmogorovOp_def]
    refine genKolmogorovSet_le (finiteDimScheme 𝕜 F) hrpos
      ((mem_finiteDimScheme_iff 𝕜 F n _).mpr ⟨V, hV, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hq : ‖V.mkQ (T x)‖ < r := by
      have hVnorm' : ‖V.mkQL ∘L T‖ < r := hVnorm
      calc ‖V.mkQ (T x)‖ = ‖(V.mkQL ∘L T) x‖ := rfl
        _ ≤ ‖V.mkQL ∘L T‖ * ‖x‖ := (V.mkQL ∘L T).le_opNorm x
        _ ≤ ‖V.mkQL ∘L T‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ < r := by simpa using hVnorm'
    obtain ⟨m, hm, hmnorm⟩ := Submodule.Quotient.norm_mk_lt (V.mkQ (T x)) (sub_pos.mpr hq)
    have hsub : T x - m ∈ V := by
      rw [← Submodule.Quotient.mk_eq_zero V]
      change V.mkQ (T x - m) = 0
      rw [map_sub, sub_eq_zero]
      exact hm.symm
    exact ⟨m, by rw [Metric.mem_closedBall, dist_zero_right]; linarith,
      T x - m, hsub, add_sub_cancel m (T x)⟩
  · rw [genKolmogorovOp_def]
    refine (le_genKolmogorovSet_iff (finiteDimScheme 𝕜 F) n
      (isBounded_image_closedBall_shift T)).mpr fun r hr A hA hsub ↦ ?_
    rcases (mem_finiteDimScheme_iff 𝕜 F n A).mp hA with ⟨V, hV, rfl⟩
    have hqnorm : ‖V.mkQL ∘L T‖ ≤ r := by
      rw [← (V.mkQL ∘L T).sSup_unitClosedBall_eq_norm]
      refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, v, hv, heq⟩ := hsub ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hvmk : V.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hv
      have huv : u + v = T x := heq
      calc ‖(V.mkQL ∘L T) x‖ = ‖V.mkQ (T x)‖ := rfl
        _ = ‖V.mkQ (u + v)‖ := by rw [← huv]
        _ = ‖V.mkQ u‖ := by rw [map_add, hvmk, add_zero]
        _ ≤ ‖u‖ := Submodule.Quotient.norm_mk_le V u
        _ ≤ r := hu
    exact (show (T.kolmogorovNumber n : ℝ) ≤ ‖V.mkQL ∘L T‖ from T.kolmogorovNumber_le hV).trans
      hqnorm

/-- A bounded operator into a Banach space over `ℝ` or `ℂ` is `Q`-compact with respect to the
finite-dimensional approximation scheme if and only if it is compact. -/
theorem isQCompactOp_finiteDimScheme_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    IsQCompactOp (finiteDimScheme 𝕜 F) T ↔ IsCompactOperator T := by
  rw [isQCompactOp_iff_isQCompactSet, isQCompactSet_iff,
    and_iff_right (isBounded_image_closedBall_shift T),
    ContinuousLinearMap.isCompactOperator_iff_forall_exists_finiteDimensional_quotient]
  simp_rw [← genKolmogorovOp_def, genKolmogorovOp_finiteDimScheme_eq]
  constructor
  · intro htend ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend ε hε
    have hlt : T.kolmogorovNumber n < ⟨ε, hε.le⟩ := by
      have h' : (T.kolmogorovNumber n : ℝ) < ε := by simpa [dist_zero_right] using hn n le_rfl
      exact_mod_cast h'
    obtain ⟨G, hGrank, hGnorm⟩ := T.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hlt
    exact ⟨G, Module.rank_lt_aleph0_iff.mp (hGrank.trans_lt Cardinal.natCast_lt_aleph0), hGnorm⟩
  · intro h
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨G, hGfd, hGnorm⟩ := h ε hε
    refine ⟨Module.finrank 𝕜 G, fun n hn ↦ ?_⟩
    have hrank : Module.rank 𝕜 G ≤ (n : Cardinal) := by
      rw [← Module.finrank_eq_rank 𝕜 G]
      exact Nat.cast_le.mpr hn
    have hle : (T.kolmogorovNumber n : ℝ) ≤ ‖G.mkQL ∘L T‖ := T.kolmogorovNumber_le hrank
    simpa [dist_zero_right, NNReal.coe_nonneg] using hle.trans_lt hGnorm

/-! ### Weighted Backward Shifts on `c₀(ℕ)` -/

/-- Boundedness of `fun n ↦ ‖w (n + 1)‖` is equivalent to boundedness of `fun n ↦ ‖w n‖`. -/
theorem bddAbove_range_norm_succ_iff {𝕜 : Type*} [SeminormedAddCommGroup 𝕜] (w : ℕ → 𝕜) :
    BddAbove (Set.range fun n ↦ ‖w (n + 1)‖) ↔ BddAbove (Set.range fun n ↦ ‖w n‖) := by
  have hrange : (Set.range fun n ↦ ‖w n‖) = insert ‖w 0‖ (Set.range fun n ↦ ‖w (n + 1)‖) := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff]
    refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun ⟨m, hm⟩ ↦ ⟨m + 1, hm⟩⟩
    rintro ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, rfl⟩
  rw [hrange, bddAbove_insert]

private lemma tendsto_weightedShift_cofinite {𝕜 : Type*} [NormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : C₀(ℕ, 𝕜)) :
    Filter.Tendsto (fun k ↦ w (k + 1) * x (k + 1)) Filter.cofinite (𝓝 0) := by
  obtain ⟨M, hM⟩ := hw
  have hx : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using ZeroAtInftyContinuousMap.tendsto_cofinite x
  have hlim : Filter.Tendsto (fun k ↦ M * ‖x (k + 1)‖) Filter.atTop (𝓝 0) := by
    simpa using (hx.comp (Filter.tendsto_add_atTop_nat 1)).norm.const_mul M
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm
    (fun k ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ⟨k + 1, rfl⟩) (norm_nonneg _))
    hlim

/-- The unilateral weighted backward shift `B_w : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)` associated to a
bounded weight sequence `w : ℕ → 𝕜`, given coordinatewise by `(B_w x) k = w (k + 1) * x (k + 1)`.
-/
noncomputable def weightedBackwardShift {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  let M : ℝ := max 0 (⨆ n : ℕ, ‖w (n + 1)‖)
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ w (k + 1) * x (k + 1))
          (tendsto_weightedShift_cofinite w hw x)
      map_add' := fun x y ↦ by ext k; simp [mul_add]
      map_smul' := fun c x ↦ by
        ext k
        simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, smul_eq_mul, RingHom.id_apply,
          FunLike.coe_smul, Pi.smul_apply]
        ring }
    M fun x ↦ by
      refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (le_max_left _ _)
        (norm_nonneg x))).mpr fun k ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, norm_mul]
      have hbdd := (bddAbove_range_norm_succ_iff w).mpr hw
      exact mul_le_mul ((le_ciSup hbdd k).trans (le_max_right _ _))
        (ZeroAtInftyContinuousMap.norm_coe_le_norm x (k + 1)) (norm_nonneg _) (le_max_left _ _)

/-- Coordinate formula for `weightedBackwardShift`. -/
@[simp]
theorem weightedBackwardShift_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    weightedBackwardShift w hw x k = w (k + 1) * x (k + 1) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) k

/-- `weightedBackwardShift` annihilates the zeroth standard coordinate vector `e₀`. -/
@[simp]
theorem weightedBackwardShift_single_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (c : 𝕜) :
    weightedBackwardShift w hw (ZeroAtInftyContinuousMap.single 0 c) = 0 := by
  ext k; simp [ZeroAtInftyContinuousMap.single_apply]

/-- `weightedBackwardShift` sends `e_{n+1}` to `w (n + 1) • e_n`. -/
@[simp]
theorem weightedBackwardShift_single_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (n : ℕ) (c : 𝕜) :
    weightedBackwardShift w hw (ZeroAtInftyContinuousMap.single (n + 1) c) =
      ZeroAtInftyContinuousMap.single n (w (n + 1) * c) := by
  ext k; by_cases hk : k = n <;> simp [ZeroAtInftyContinuousMap.single_apply, hk]

/-- Any continuous linear operator on `C₀(ℕ, 𝕜)` sending `e₀ ↦ 0` and `e_{n+1} ↦ w (n + 1) eₙ`
equals `weightedBackwardShift w hw`. -/
theorem weightedBackwardShift_eq_of_single {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) (T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))
    (h0 : T (ZeroAtInftyContinuousMap.single 0 1) = 0)
    (hsucc : ∀ n : ℕ, T (ZeroAtInftyContinuousMap.single (n + 1) 1) =
      ZeroAtInftyContinuousMap.single n (w (n + 1))) :
    T = weightedBackwardShift w hw := by
  refine ZeroAtInftyContinuousMap.continuousLinearMap_ext_single_one fun n ↦ ?_
  cases n with
  | zero => simp [h0]
  | succ n => simp [hsucc n]

/-- Operator norm of `weightedBackwardShift w hw` equals `⨆ n, ‖w (n + 1)‖`. -/
theorem norm_weightedBackwardShift {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    ‖weightedBackwardShift w hw‖ = ⨆ n : ℕ, ‖w (n + 1)‖ := by
  have hbdd := (bddAbove_range_norm_succ_iff w).mpr hw
  have hsup0 : 0 ≤ ⨆ n : ℕ, ‖w (n + 1)‖ := (norm_nonneg (w 1)).trans (le_ciSup hbdd 0)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hsup0 fun x ↦
      (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hsup0 (norm_nonneg x))).mpr fun k ↦ ?_
    rw [weightedBackwardShift_apply, norm_mul]
    exact mul_le_mul (le_ciSup hbdd k) (ZeroAtInftyContinuousMap.norm_coe_le_norm x (k + 1))
      (norm_nonneg _) hsup0
  · refine ciSup_le fun n ↦ ?_
    simpa [ZeroAtInftyContinuousMap.norm_single] using
      (weightedBackwardShift w hw).le_opNorm (ZeroAtInftyContinuousMap.single (n + 1) (1 : 𝕜))

/-- A weighted backward shift on the coordinate vectors extends to a continuous linear operator on
`C₀(ℕ, 𝕜)` if and only if the shifted weight sequence `n ↦ w (n + 1)` is bounded. -/
theorem exists_continuousLinearMap_weightedBackwardShift_iff {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜) :
    (∃ T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      T (ZeroAtInftyContinuousMap.single 0 1) = 0 ∧
        ∀ n : ℕ, T (ZeroAtInftyContinuousMap.single (n + 1) 1) =
          ZeroAtInftyContinuousMap.single n (w (n + 1))) ↔
      BddAbove (Set.range fun n ↦ ‖w (n + 1)‖) := by
  constructor
  · rintro ⟨T, _, hsucc⟩
    refine ⟨‖T‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := T.le_opNorm (ZeroAtInftyContinuousMap.single (n + 1) (1 : 𝕜))
    rw [hsucc n, ZeroAtInftyContinuousMap.norm_single, ZeroAtInftyContinuousMap.norm_single,
      norm_one, mul_one] at hle
    exact hle
  · intro hw'
    have hw := (bddAbove_range_norm_succ_iff w).mp hw'
    exact ⟨weightedBackwardShift w hw, weightedBackwardShift_single_zero w hw 1,
      fun n ↦ by simp⟩

/-! ### The `ℓ_n` Approximation Scheme and `Q`-Compactness of Weighted Backward Shifts -/

/-- The `ℓ_p` submodule of `C₀(ℕ, 𝕜)` consisting of sequences satisfying `Memℓp · p`. -/
def lpSubmodule (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) : Submodule 𝕜 C₀(ℕ, 𝕜) where
  carrier := {x : C₀(ℕ, 𝕜) | Memℓp (x : ℕ → 𝕜) p}
  zero_mem' := zero_memℓp
  add_mem' hx hy := hx.add hy
  smul_mem' c _ hx := hx.const_smul c

/-- Membership characterization for `lpSubmodule`. -/
@[simp]
theorem mem_lpSubmodule_iff (𝕜 : Type*) [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) (x : C₀(ℕ, 𝕜)) :
    x ∈ lpSubmodule 𝕜 p ↔ Memℓp (x : ℕ → 𝕜) p :=
  Iff.rfl

/-- Inclusion `ℓ_p(ℕ) ≤ ℓ_q(ℕ)` inside `C₀(ℕ, 𝕜)` for `p ≤ q`. -/
theorem lpSubmodule_mono (𝕜 : Type*) [NontriviallyNormedField 𝕜] {p q : ℝ≥0∞} (hpq : p ≤ q) :
    lpSubmodule 𝕜 p ≤ lpSubmodule 𝕜 q :=
  fun _ hx ↦ Memℓp.of_exponent_ge hx hpq

/-- For an arbitrary (not necessarily bounded) weight sequence `w`, the algebraic weighted
backward shift defines a linear map on the finitely supported sequences `lpSubmodule 𝕜 0` in
`C₀(ℕ, 𝕜)`. -/
noncomputable def weightedBackwardShiftLinear {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℕ → 𝕜) : lpSubmodule 𝕜 0 →ₗ[𝕜] C₀(ℕ, 𝕜) where
  toFun x :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ w (k + 1) * x.1 (k + 1)) <| by
      have hfin : {k : ℕ | x.1 (k + 1) ≠ 0}.Finite :=
        (memℓp_zero_iff.mp x.2).preimage Nat.succ_injective.injOn
      exact tendsto_const_nhds.congr'
        (Filter.eventually_cofinite.mpr (hfin.subset fun k hk hzero ↦ hk (by simp [hzero])))
  map_add' x y := by ext k; simp [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, mul_add]
  map_smul' c x := by
    ext k
    simp only [ZeroAtInftyContinuousMap.coe_mkOfDiscrete, RingHom.id_apply, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply, SetLike.val_smul]
    ring

/-- Coordinate formula for `weightedBackwardShiftLinear`. -/
@[simp]
theorem weightedBackwardShiftLinear_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] (w : ℕ → 𝕜)
    (x : lpSubmodule 𝕜 0) (k : ℕ) :
    weightedBackwardShiftLinear w x k = w (k + 1) * x.1 (k + 1) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) k

/-- `ZeroAtInftyContinuousMap.single k c` lies in `lpSubmodule 𝕜 0`. -/
theorem single_mem_lpSubmodule_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (k : ℕ) (c : 𝕜) : ZeroAtInftyContinuousMap.single k c ∈ lpSubmodule 𝕜 0 := by
  rw [mem_lpSubmodule_iff, memℓp_zero_iff]
  refine (Set.finite_singleton k).subset fun j hj ↦ ?_
  by_contra hne
  rw [Set.mem_singleton_iff] at hne
  exact hj (by simp [ZeroAtInftyContinuousMap.single_apply, hne])

/-- Boundedness of `weightedBackwardShiftLinear w` on `lpSubmodule 𝕜 0` is equivalent to
boundedness of `fun n ↦ ‖w (n + 1)‖`. -/
theorem weightedBackwardShiftLinear_bounded_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (w : ℕ → 𝕜) :
    (∃ C : ℝ, ∀ x : lpSubmodule 𝕜 0, ‖weightedBackwardShiftLinear w x‖ ≤ C * ‖x.1‖) ↔
      BddAbove (Set.range fun n ↦ ‖w (n + 1)‖) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := hC ⟨ZeroAtInftyContinuousMap.single (n + 1) 1,
      single_mem_lpSubmodule_zero (n + 1) 1⟩
    have hval : weightedBackwardShiftLinear w
        ⟨ZeroAtInftyContinuousMap.single (n + 1) 1, single_mem_lpSubmodule_zero (n + 1) 1⟩ =
        ZeroAtInftyContinuousMap.single n (w (n + 1)) := by
      ext k; by_cases hk : k = n <;> simp [ZeroAtInftyContinuousMap.single_apply, hk]
    rw [hval, ZeroAtInftyContinuousMap.norm_single, ZeroAtInftyContinuousMap.norm_single,
      norm_one, mul_one] at hle
    exact hle
  · intro hw'
    have hw := (bddAbove_range_norm_succ_iff w).mp hw'
    refine ⟨‖weightedBackwardShift w hw‖, fun x ↦ ?_⟩
    have heq : weightedBackwardShiftLinear w x = weightedBackwardShift w hw x.1 := by ext k; simp
    rw [heq]
    exact (weightedBackwardShift w hw).le_opNorm x.1

private def lpSubmoduleSeq (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    ℕ → Submodule 𝕜 C₀(ℕ, 𝕜)
  | 0 => ⊥
  | n + 1 => lpSubmodule 𝕜 (n + 1 : ℕ)

private theorem lpSubmoduleSeq_zero (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    lpSubmoduleSeq 𝕜 0 = ⊥ :=
  rfl

private theorem lpSubmoduleSeq_mono (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    Monotone (lpSubmoduleSeq 𝕜) := by
  intro m n hmn
  cases m with
  | zero => exact bot_le
  | succ m =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero m hmn)
    | succ n => exact lpSubmodule_mono 𝕜 (by exact_mod_cast hmn)

/-- The `ℓ_n` generalized approximation scheme on `C₀(ℕ, 𝕜)`, with `Q_0 = {{0}}` and `Q_{n+1}`
consisting of all subspaces of `ℓ_{n+1}(ℕ, 𝕜)`. -/
noncomputable def lpSubspaceScheme (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    GeneralizedApproximationScheme 𝕜 C₀(ℕ, 𝕜) :=
  GeneralizedApproximationScheme.ofSubmoduleSeq (lpSubmoduleSeq 𝕜)
    (lpSubmoduleSeq_zero 𝕜) (lpSubmoduleSeq_mono 𝕜)

/-- Membership characterization for `lpSubspaceScheme` at positive levels `n + 1`. -/
@[simp]
theorem mem_lpSubspaceScheme_succ_iff (𝕜 : Type*) [NontriviallyNormedField 𝕜] (n : ℕ)
    (A : Set C₀(ℕ, 𝕜)) :
    A ∈ (lpSubspaceScheme 𝕜).families (n + 1) ↔
      ∃ V : Submodule 𝕜 C₀(ℕ, 𝕜), V ≤ lpSubmodule 𝕜 (n + 1 : ℕ) ∧ A = (V : Set C₀(ℕ, 𝕜)) := by
  rw [lpSubspaceScheme, GeneralizedApproximationScheme.mem_ofSubmoduleSeq_iff]
  rfl

/-- For every `m ≥ 1` and every bounded weight sequence `w`, the `m`-th generalized Kolmogorov
number of `weightedBackwardShift w hw` with respect to `lpSubspaceScheme 𝕜` is at most
`(1 / 2) ^ m`. -/
theorem genKolmogorovOp_lpSubspaceScheme_weightedBackwardShift_le {𝕜 : Type*} [RCLike 𝕜]
    (w : ℕ → 𝕜) (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) {m : ℕ} (hm : 1 ≤ m) :
    genKolmogorovOp (lpSubspaceScheme 𝕜) m (weightedBackwardShift w hw) ≤ (1 / 2 : ℝ) ^ m := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ k =>
    set ε : ℝ := (1 / 2 : ℝ) ^ (k + 1)
    have hε : 0 < ε := by positivity
    rw [genKolmogorovOp_def]
    refine genKolmogorovSet_le (lpSubspaceScheme 𝕜) hε
      ((mem_lpSubspaceScheme_succ_iff 𝕜 k _).mpr ⟨lpSubmodule 𝕜 (k + 1 : ℕ), le_rfl, rfl⟩) ?_
    rintro _ ⟨x, _, rfl⟩
    let T := weightedBackwardShift w hw
    have hten := ZeroAtInftyContinuousMap.tendsto_cofinite (T x)
    have hfin : {j : ℕ | ε < ‖T x j‖}.Finite :=
      (Filter.eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp hten ε hε)).subset
        fun _ hj ↦ not_lt.mpr (le_of_lt hj)
    have hev : ∀ᶠ j in Filter.cofinite, ¬ ε < ‖T x j‖ :=
      Filter.eventually_cofinite.mpr (by simpa only [not_not] using hfin)
    let yFun : ℕ → 𝕜 := fun j ↦ if ε < ‖T x j‖ then 0 else (2 : 𝕜) ^ (k + 1) * T x j
    have hyTen : Filter.Tendsto yFun Filter.cofinite (𝓝 0) := by
      have hmul : Filter.Tendsto (fun j ↦ (2 : 𝕜) ^ (k + 1) * T x j) Filter.cofinite (𝓝 0) := by
        simpa using hten.const_mul ((2 : 𝕜) ^ (k + 1))
      exact hmul.congr' (hev.mono fun j hj ↦ by simp [yFun, hj])
    let y : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete yFun hyTen
    have hyNorm : ‖y‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      dsimp [yFun]
      split_ifs with hj
      · simp
      · have hle : ‖T x j‖ ≤ ε := not_lt.mp hj
        have htwo : ‖(2 : 𝕜) ^ (k + 1)‖ = (2 : ℝ) ^ (k + 1) := by
          rw [norm_pow, show ‖(2 : 𝕜)‖ = 2 by norm_num]
        calc ‖(2 : 𝕜) ^ (k + 1) * T x j‖ = ‖(2 : 𝕜) ^ (k + 1)‖ * ‖T x j‖ := norm_mul _ _
          _ ≤ (2 : ℝ) ^ (k + 1) * ε := by
              rw [htwo]; exact mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := by simp [ε]
    let zFun : ℕ → 𝕜 := fun j ↦ if ε < ‖T x j‖ then T x j else 0
    let z : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.mkOfDiscrete zFun
      (tendsto_const_nhds.congr' (hev.mono fun j hj ↦ by simp [zFun, hj]))
    have hzMem : z ∈ lpSubmodule 𝕜 (k + 1 : ℕ) := by
      rw [mem_lpSubmodule_iff]
      refine Memℓp.of_exponent_ge (memℓp_zero (hfin.subset fun j hj ↦ ?_)) (by positivity)
      have hne : z j ≠ 0 := hj
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete] at hne
      dsimp [zFun] at hne
      split_ifs at hne with h
      · exact h
      · exact False.elim (hne rfl)
    let c : 𝕜 := ((2 : 𝕜) ^ (k + 1))⁻¹
    have hcnorm : ‖c‖ = ε := by simp [c, ε, norm_inv, norm_pow]
    refine ⟨c • y, ?_, z, hzMem, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hcnorm]
      exact mul_le_of_le_one_right hε.le hyNorm
    · ext j
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        y, z, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      dsimp [yFun, zFun, c]
      split_ifs <;> simp [T]

/-- Every bounded weighted backward shift on `C₀(ℕ, 𝕜)` is `Q`-compact with respect to
`lpSubspaceScheme 𝕜`. -/
theorem weightedBackwardShift_isQCompact {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    IsQCompactOp (lpSubspaceScheme 𝕜) (weightedBackwardShift w hw) := by
  rw [isQCompactOp_iff_isQCompactSet, isQCompactSet_iff,
    and_iff_right (isBounded_image_closedBall_shift (weightedBackwardShift w hw))]
  simp_rw [← genKolmogorovOp_def]
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ genKolmogorovOp_nonneg _ _ _) ?_ hpow
  exact Filter.eventually_atTop.mpr ⟨1, fun m hm ↦
    genKolmogorovOp_lpSubspaceScheme_weightedBackwardShift_le w hw hm⟩

/-! ### Compactness Criterion and Non-Compact `Q`-Compact Shifts -/

/-- A bounded weighted backward shift on `C₀(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) is compact if and only if
its weight sequence converges to `0`. -/
theorem isCompactOperator_weightedBackwardShift_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖)) :
    IsCompactOperator (weightedBackwardShift w hw) ↔ Filter.Tendsto w Filter.atTop (𝓝 0) := by
  let T := weightedBackwardShift w hw
  constructor
  · intro hT
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hstep : ∀ M : ℕ, ∃ k ≥ M, ε ≤ ‖w (k + 1)‖ := by
      intro M
      obtain ⟨n, hn, hwn⟩ := hfreq (M + 1)
      have hkn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 M) hn)
      exact ⟨n - 1, Nat.le_sub_of_add_le hn, by simpa [hkn, dist_zero_right] using hwn⟩
    choose f hf using hstep
    let ψ : ℕ → ℕ := Nat.rec (f 0) (fun _ a ↦ f (a + 1))
    have hψmono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦ (hf (ψ j + 1)).1
    have hψbound : ∀ j : ℕ, ε ≤ ‖w (ψ j + 1)‖ := fun j ↦
      Nat.casesOn j (hf 0).2 fun m ↦ (hf (ψ m + 1)).2
    let u : ℕ → C₀(ℕ, 𝕜) := fun j ↦ ZeroAtInftyContinuousMap.single (ψ j + 1) 1
    have hu : ∀ j : ℕ, ‖u j‖ ≤ 1 := fun j ↦ by simp [u, ZeroAtInftyContinuousMap.norm_single]
    obtain ⟨i, j, hij, hdist⟩ :=
      (hT : IsCompactOperator T.toLinearMap).exists_dist_lt_of_norm_le hu hε
    have hcoord : (T (u i) - T (u j)) (ψ i) = w (ψ i + 1) := by
      have hi : T (u i) = ZeroAtInftyContinuousMap.single (ψ i) (w (ψ i + 1)) := by
        dsimp [u, T]; rw [weightedBackwardShift_single_succ, mul_one]
      have hj : T (u j) = ZeroAtInftyContinuousMap.single (ψ j) (w (ψ j + 1)) := by
        dsimp [u, T]; rw [weightedBackwardShift_single_succ, mul_one]
      simp [hi, hj, ZeroAtInftyContinuousMap.single_apply, (hψmono hij).ne]
    have hle : ε ≤ dist (T (u i)) (T (u j)) := by
      calc ε ≤ ‖w (ψ i + 1)‖ := hψbound i
        _ = ‖(T (u i) - T (u j)) (ψ i)‖ := by rw [hcoord]
        _ ≤ ‖T (u i) - T (u j)‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ _
        _ = dist (T (u i)) (T (u j)) := (dist_eq_norm _ _).symm
    exact absurd (hle.trans_lt hdist) (lt_irrefl ε)
  · intro htend
    let TN : ℕ → C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) := fun N ↦
      (ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range N : Set ℕ)).comp T
    have hcomp : ∀ N : ℕ, IsCompactOperator (TN N) := fun N ↦
      (LinearMap.HasFiniteRange.isCompactOperator
        ((ZeroAtInftyContinuousMap.isFiniteRank_indicatorCLM (I := ℕ) (R := 𝕜) (β := 𝕜)
          (Finset.range N)).hasFiniteRange)).comp_clm T
    have hlim : Filter.Tendsto TN Filter.atTop (𝓝 T) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_).trans_lt
        (half_lt_self hε)
      refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (half_pos hε).le
        (norm_nonneg x))).mpr fun k ↦ ?_
      by_cases hk : k < N
      · have hval : (T - TN N) x k = 0 := by simp [TN, hk]
        rw [hval, norm_zero]
        exact mul_nonneg (half_pos hε).le (norm_nonneg x)
      · have hkN : N₀ ≤ k + 1 := hN.trans (le_trans (not_lt.mp hk) (Nat.le_succ k))
        have hwk : ‖w (k + 1)‖ < ε / 2 := by simpa [dist_zero_right] using hN₀ (k + 1) hkN
        have hval : (T - TN N) x k = w (k + 1) * x (k + 1) := by simp [T, TN, hk]
        rw [hval, norm_mul]
        exact mul_le_mul hwk.le (ZeroAtInftyContinuousMap.norm_coe_le_norm x (k + 1))
          (norm_nonneg _) (half_pos hε).le
    exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall hcomp)

/-- Every bounded weighted backward shift whose weight sequence does not converge to `0` is
`Q`-compact for `lpSubspaceScheme 𝕜` yet not compact. -/
theorem weightedBackwardShift_qCompact_not_compact {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → 𝕜)
    (hw : BddAbove (Set.range fun n ↦ ‖w n‖))
    (hnot : ¬ Filter.Tendsto w Filter.atTop (𝓝 0)) :
    IsQCompactOp (lpSubspaceScheme 𝕜) (weightedBackwardShift w hw) ∧
      ¬ IsCompactOperator (weightedBackwardShift w hw) :=
  ⟨weightedBackwardShift_isQCompact w hw,
    fun h ↦ hnot ((isCompactOperator_weightedBackwardShift_iff w hw).mp h)⟩

/-- The unweighted backward shift (`w = fun _ ↦ (1 : ℝ)`) on `C₀(ℕ, ℝ)` is `Q`-compact for
`lpSubspaceScheme ℝ` and not compact. -/
theorem unitBackwardShift_qCompact_not_compact :
    let w : ℕ → ℝ := fun _ ↦ 1
    let hw : BddAbove (Set.range fun n ↦ ‖w n‖) := ⟨1, by rintro _ ⟨_, rfl⟩; simp [w]⟩
    IsQCompactOp (lpSubspaceScheme ℝ) (weightedBackwardShift w hw) ∧
      ¬ IsCompactOperator (weightedBackwardShift w hw) := by
  intro w hw
  refine weightedBackwardShift_qCompact_not_compact w hw fun h ↦ ?_
  have h10 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp h
  norm_num at h10

end Papers.arxiv_2306_03629
