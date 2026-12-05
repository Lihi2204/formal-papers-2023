module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11888.RigidityMatrix

/-!
# Angle-Displacement Equivalence, Congruence, and Global Rigidity

This module formalizes angle-displacement equivalence, congruency, local/global/infinitesimal
rigidity, Lemma 3, Theorem 3, and anchor-only rigidity under standard Lean axioms.

## Main declarations

- **Complete-graph extension**: `extendAngleWeights`, `extendDispWeights`,
  `angleDispFun_top_extend_eq_zero`, `completeRigidityMap`, `completeRigidityMap_top`,
  `ker_rigidityMap_top_le_ker_rigidityMap`, `ker_completeRigidityMap_le_ker_rigidityMap`.
- **Rigidity definitions**: `IsAngleDispEquivalent`, `IsAngleDispCongruent`, `IsAngleDispRigid`,
  `isAngleDispRigid_iff_piNorm`, `IsGloballyAngleDispRigid`, `IsInfinitesimallyAngleDispRigid`,
  `IsInfinitesimallyAnchorAngleDispRigid`.
- **Lemma 3 & Theorem 3**: `globallyAngleDispRigid_of_ker_eq`,
  `ker_completeRigidityMap_eq_trivialMotionSubspace`,
  `rigidityMap_top_eq_zero_of_infinitesimallyAngleDispRigid`,
  `globallyAngleDispRigid_of_infinitesimallyAngleDispRigid`,
  `angleDispRigid_of_infinitesimallyAngleDispRigid`,
  `ker_rigidityMap_le_ker_anchorRigidityMap`, `isInfinitesimallyAngleDispRigid_of_anchor`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section III.A: Definitions 4–6.
- Section III.B: Definition 7, Lemma 3, and Theorem 3.
- Section III.C: anchor-only rigidity reduction.
-/

@[expose] public section

namespace Papers.arxiv_2312_11888

section RigidityDefinitions

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)

omit μ in
/-- Canonical extension of graph angle weights `w` to `⊤` via `canonicalAnglePairWeights`. -/
noncomputable def extendAngleWeights (p : V → EuclideanSpace ℝ (Fin 3)) : V × V × V → ℝ × ℝ :=
  fun t => if t ∈ angleTripleFinset G then w t else canonicalAnglePairWeights p t.1 t.2.1 t.2.2

omit w in
/-- Canonical extension of graph displacement weights `μ` to `⊤` via `canonicalDispWeights`. -/
noncomputable def extendDispWeights (p : V → EuclideanSpace ℝ (Fin 3)) :
    V × V × V × V × V → Fin 4 → ℝ :=
  fun t => if t ∈ dispTupleFinset G then μ t
    else canonicalDispWeights p t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

omit μ in
/-- `extendAngleWeights` agrees with `w` on `angleTripleFinset G`. -/
theorem extendAngleWeights_of_mem (p : V → EuclideanSpace ℝ (Fin 3)) {t : V × V × V}
    (ht : t ∈ angleTripleFinset G) : extendAngleWeights G w p t = w t := by
  simp [extendAngleWeights, ht]

omit w in
/-- `extendDispWeights` agrees with `μ` on `dispTupleFinset G`. -/
theorem extendDispWeights_of_mem (p : V → EuclideanSpace ℝ (Fin 3)) {t : V × V × V × V × V}
    (ht : t ∈ dispTupleFinset G) : extendDispWeights G μ p t = μ t := by
  simp [extendDispWeights, ht]

/-- If `angleDispFun G w μ p = 0`, the canonical complete-graph extension vanishes at `p`. -/
theorem angleDispFun_top_extend_eq_zero [DecidableRel (⊤ : SimpleGraph V).Adj]
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : angleDispFun G w μ p = 0) :
    angleDispFun (⊤ : SimpleGraph V) (extendAngleWeights G w p)
      (extendDispWeights G μ p) p = 0 := by
  have hzero := (angleDispFun_eq_zero_iff G w μ p).mp hp
  have ha0 := (angleFunOn_eq_zero_iff _ _ _).mp hzero.1
  have hd0 := (dispFunOn_eq_zero_iff _ _ _).mp hzero.2
  rw [angleDispFun_eq_zero_iff, angleFun_def, dispFun_def, angleFunOn_eq_zero_iff,
    dispFunOn_eq_zero_iff]
  refine ⟨fun ⟨i, j, k⟩ _ => ?_, fun ⟨i, j, k, h, l⟩ _ => ?_⟩
  · dsimp only [extendAngleWeights]
    split_ifs with hmem
    · exact ha0 (i, j, k) hmem
    · exact (isAnglePairConstraint_canonicalAnglePairWeights p i j k).1
  · dsimp only [extendDispWeights]
    split_ifs with hmem
    · exact hd0 (i, j, k, h, l) hmem
    · exact (isDispConstraint_canonicalDispWeights p i j k h l).1

/-- Complete-graph rigidity map $R^{\kappa}(p)$ extending `(G, w, μ)` canonically outside `G`. -/
noncomputable def completeRigidityMap [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) : (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      EuclideanSpace ℝ (↥(angleTripleFinset (⊤ : SimpleGraph V)) ⊕
        ↥(dispTupleFinset (⊤ : SimpleGraph V)) × Fin 3) :=
  rigidityMap (⊤ : SimpleGraph V) (extendAngleWeights G w p) (extendDispWeights G μ p) p

/-- Definitional unfolding of `completeRigidityMap`. -/
theorem completeRigidityMap_def [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    completeRigidityMap G w μ p =
      rigidityMap (⊤ : SimpleGraph V) (extendAngleWeights G w p) (extendDispWeights G μ p) p :=
  rfl

/-- For `G = ⊤`, `completeRigidityMap` coincides with `rigidityMap`. -/
theorem completeRigidityMap_top [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    completeRigidityMap (⊤ : SimpleGraph V) w μ p = rigidityMap (⊤ : SimpleGraph V) w μ p := by
  refine LinearMap.ext fun dq => PiLp.ext fun x => ?_
  rcases x with ⟨t, ht⟩ | ⟨⟨t, ht⟩, a⟩
  · simp [completeRigidityMap, rigidityMap_def, rigidityMapOn_def,
      extendAngleWeights_of_mem _ _ _ ht]
  · simp [completeRigidityMap, rigidityMap_def, rigidityMapOn_def,
      extendDispWeights_of_mem _ _ _ ht]

/-- Every subgraph-extended complete rigidity kernel is contained in `ker (rigidityMap G w μ p)`. -/
theorem ker_rigidityMap_top_le_ker_rigidityMap [DecidableRel (⊤ : SimpleGraph V).Adj]
    (wκ : V × V × V → ℝ × ℝ) (μκ : V × V × V × V × V → Fin 4 → ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3)) (hw : ∀ t ∈ angleTripleFinset G, wκ t = w t)
    (hμ : ∀ t ∈ dispTupleFinset G, μκ t = μ t) :
    LinearMap.ker (rigidityMap (⊤ : SimpleGraph V) wκ μκ p) ≤
      LinearMap.ker (rigidityMap G w μ p) := by
  intro dq hdq
  rw [LinearMap.mem_ker] at hdq ⊢
  ext x
  rcases x with ⟨t, ht⟩ | ⟨⟨t, ht⟩, a⟩
  · simpa [rigidityMap_def, rigidityMapOn_def, hw t ht] using
      congrArg (· (Sum.inl ⟨t, angleTripleFinset_subset_top G ht⟩)) hdq
  · simpa [rigidityMap_def, rigidityMapOn_def, hμ t ht] using
      congrArg (· (Sum.inr (⟨t, dispTupleFinset_subset_top G ht⟩, a))) hdq

/-- `ker (completeRigidityMap G w μ p) ≤ ker (rigidityMap G w μ p)`. -/
theorem ker_completeRigidityMap_le_ker_rigidityMap [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    LinearMap.ker (completeRigidityMap G w μ p) ≤ LinearMap.ker (rigidityMap G w μ p) :=
  ker_rigidityMap_top_le_ker_rigidityMap G w μ (extendAngleWeights G w p)
    (extendDispWeights G μ p) p (fun _ ht => extendAngleWeights_of_mem G w p ht)
    (fun _ ht => extendDispWeights_of_mem G μ p ht)

/-- Angle-displacement Equivalency: $R(p) p' = 0$. -/
def IsAngleDispEquivalent (p p' : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  rigidityMap G w μ p p' = 0

/-- Characterization of `IsAngleDispEquivalent`. -/
@[simp, grind =]
theorem isAngleDispEquivalent_iff (p p' : V → EuclideanSpace ℝ (Fin 3)) :
    IsAngleDispEquivalent G w μ p p' ↔ rigidityMap G w μ p p' = 0 :=
  Iff.rfl

/-- Angle-displacement Congruency: $R^{\kappa}(p) p' = 0$. -/
def IsAngleDispCongruent [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p p' : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  completeRigidityMap G w μ p p' = 0

/-- Characterization of `IsAngleDispCongruent`. -/
@[simp, grind =]
theorem isAngleDispCongruent_iff [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p p' : V → EuclideanSpace ℝ (Fin 3)) :
    IsAngleDispCongruent G w μ p p' ↔ completeRigidityMap G w μ p p' = 0 :=
  Iff.rfl

/-- Angle-displacement Rigidity: every sufficiently close equivalent network is congruent. -/
def IsAngleDispRigid [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ ε > 0, ∀ p' : V → EuclideanSpace ℝ (Fin 3),
    IsAngleDispEquivalent G w μ p p' → ‖configToLp p - configToLp p'‖ < ε →
      IsAngleDispCongruent G w μ p p'

/-- Equivalence between Euclidean `configToLp` ball rigidity and product sup-norm ball rigidity. -/
theorem isAngleDispRigid_iff_piNorm [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsAngleDispRigid G w μ p ↔ ∃ ε > 0, ∀ p' : V → EuclideanSpace ℝ (Fin 3),
      IsAngleDispEquivalent G w μ p p' → ‖p - p'‖ < ε → IsAngleDispCongruent G w μ p p' := by
  constructor
  · rintro ⟨ε, hε, h⟩
    let c := Real.sqrt (Fintype.card V) + 1
    refine ⟨ε / c, div_pos hε (by positivity), fun p' heq hp' => h p' heq ?_⟩
    rw [← map_sub]
    calc
      ‖configToLp (p - p')‖ ≤ Real.sqrt (Fintype.card V) * ‖p - p'‖ :=
        configToLp_norm_le_sqrt_mul_pi_norm (p - p')
      _ ≤ Real.sqrt (Fintype.card V) * (ε / c) :=
        mul_le_mul_of_nonneg_left hp'.le (Real.sqrt_nonneg _)
      _ < ε := by
        calc
          Real.sqrt (Fintype.card V) * (ε / c) = (Real.sqrt (Fintype.card V) / c) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (lt_add_one _)) hε
          _ = ε := one_mul ε
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, fun p' heq hp' => h p' heq ?_⟩
    have h1 : ‖p - p'‖ ≤ ‖configToLp (p - p')‖ := pi_norm_le_configToLp_norm (p - p')
    rw [map_sub] at h1
    exact h1.trans_lt hp'

/-- Globally Angle-displacement Rigidity: every equivalent network is congruent to `(G, p)`. -/
def IsGloballyAngleDispRigid [DecidableRel (⊤ : SimpleGraph V).Adj]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ p' : V → EuclideanSpace ℝ (Fin 3),
    IsAngleDispEquivalent G w μ p p' → IsAngleDispCongruent G w μ p p'

/-- Infinitesimally Angle-displacement Rigidity: all infinitesimal motions in
`ker (rigidityMap G w μ p)` are trivial and `dim(Null(R(p))) = 7`. -/
def IsInfinitesimallyAngleDispRigid (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LinearMap.ker (rigidityMap G w μ p) = trivialMotionSubspace p ∧
    Module.finrank ℝ (LinearMap.ker (rigidityMap G w μ p)) = 7

/-- Anchor-only infinitesimal angle-displacement rigidity using `anchorRigidityMap`. -/
def IsInfinitesimallyAnchorAngleDispRigid (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  LinearMap.ker (anchorRigidityMap G w μ isAnchor p) = trivialMotionSubspace p ∧
    Module.finrank ℝ (LinearMap.ker (anchorRigidityMap G w μ isAnchor p)) = 7

/-- Characterization of `IsInfinitesimallyAnchorAngleDispRigid`. -/
theorem isInfinitesimallyAnchorAngleDispRigid_iff (isAnchor : V → Prop) [DecidablePred isAnchor]
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p ↔
      LinearMap.ker (anchorRigidityMap G w μ isAnchor p) = trivialMotionSubspace p ∧
        Module.finrank ℝ (LinearMap.ker (anchorRigidityMap G w μ isAnchor p)) = 7 :=
  Iff.rfl

/-- Infinitesimal angle-displacement rigidity automatically forces `angleDispFun G w μ p = 0`. -/
theorem angleDispFun_eq_zero_of_isInfinitesimallyAngleDispRigid {w} {μ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hrig : IsInfinitesimallyAngleDispRigid G w μ p) :
    angleDispFun G w μ p = 0 := by
  have hp_mem : p ∈ LinearMap.ker (rigidityMap G w μ p) := by
    rw [hrig.1]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))
  rw [angleDispFun_def]
  exact (rigidityMapOn_self_eq_zero_iff (angleTripleFinset G) (dispTupleFinset G) w μ p).mp
    (LinearMap.mem_ker.mp hp_mem)

/-- Anchor-only infinitesimal rigidity automatically forces `anchorAngleDispFun = 0`. -/
theorem anchorAngleDispFun_eq_zero_of_isInfinitesimallyAnchorAngleDispRigid
    {isAnchor : V → Prop} [DecidablePred isAnchor] {w} {μ} {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p) :
    anchorAngleDispFun G w μ isAnchor p = 0 := by
  have hp_mem : p ∈ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) := by
    rw [hrig.1]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))
  rw [anchorAngleDispFun_def]
  exact (rigidityMapOn_self_eq_zero_iff (anchorAngleTripleFinset G isAnchor)
    (dispTupleFinset G) w μ p).mp (LinearMap.mem_ker.mp hp_mem)

/-- Specialization of the dimension criterion to `IsInfinitesimallyAngleDispRigid`. -/
theorem isInfinitesimallyAngleDispRigid_iff_finrank_ker_eq_seven {w} {μ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hp : angleDispFun G w μ p = 0) {i j k : V}
    (hnc : ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsInfinitesimallyAngleDispRigid G w μ p ↔
      Module.finrank ℝ (LinearMap.ker (rigidityMap G w μ p)) = 7 := by
  rw [angleDispFun_def] at hp
  exact ker_rigidityMapOn_eq_trivialMotionSubspace_iff_finrank_eq_seven
    (angleTripleFinset G) (dispTupleFinset G) w μ hp hnc

/-- Generalized global rigidity criterion (Lemma 3): if `ker (completeRigidityMap G w μ p) =
ker (rigidityMap G w μ p)`, then `(G, w, μ, p)` is globally angle-displacement rigid. -/
theorem globallyAngleDispRigid_of_ker_eq [DecidableRel (⊤ : SimpleGraph V).Adj]
    (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3))
    (hker : LinearMap.ker (completeRigidityMap G w μ p) = LinearMap.ker (rigidityMap G w μ p)) :
    IsGloballyAngleDispRigid G w μ p := fun p' hp' => by
  rw [isAngleDispCongruent_iff, ← LinearMap.mem_ker, hker, LinearMap.mem_ker]
  exact hp'

/-- Under infinitesimal angle-displacement rigidity, `ker (completeRigidityMap G w μ p)` coincides
with `ker (rigidityMap G w μ p)` and equals `trivialMotionSubspace p`. -/
theorem ker_completeRigidityMap_eq_trivialMotionSubspace [DecidableRel (⊤ : SimpleGraph V).Adj]
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hrig : IsInfinitesimallyAngleDispRigid G w μ p) :
    LinearMap.ker (completeRigidityMap G w μ p) = trivialMotionSubspace p := by
  have hp0 := angleDispFun_eq_zero_of_isInfinitesimallyAngleDispRigid G hrig
  have htop0 := angleDispFun_top_extend_eq_zero G w μ hp0
  rw [angleDispFun_def] at htop0
  have hle_top := trivialMotionSubspace_le_ker_rigidityMapOn
    (angleTripleFinset (⊤ : SimpleGraph V)) (dispTupleFinset (⊤ : SimpleGraph V))
    (extendAngleWeights G w p) (extendDispWeights G μ p) htop0
  have hle_sub := ker_completeRigidityMap_le_ker_rigidityMap G w μ p
  rw [hrig.1] at hle_sub
  exact le_antisymm hle_sub hle_top

/-- Infinitesimal angle-displacement rigidity implies global angle-displacement rigidity
(Theorem 3), holding for any valid complete-graph weight extension `(wκ, μκ)` of `(w, μ)`. -/
theorem rigidityMap_top_eq_zero_of_infinitesimallyAngleDispRigid
    [DecidableRel (⊤ : SimpleGraph V).Adj]
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hrig : IsInfinitesimallyAngleDispRigid G w μ p)
    (wκ : V × V × V → ℝ × ℝ) (μκ : V × V × V × V × V → Fin 4 → ℝ)
    (hw : ∀ t ∈ angleTripleFinset G, wκ t = w t)
    (hμ : ∀ t ∈ dispTupleFinset G, μκ t = μ t)
    (hpκ : angleDispFun (⊤ : SimpleGraph V) wκ μκ p = 0)
    (p' : V → EuclideanSpace ℝ (Fin 3)) (heq : IsAngleDispEquivalent G w μ p p') :
    rigidityMap (⊤ : SimpleGraph V) wκ μκ p p' = 0 := by
  rw [angleDispFun_def] at hpκ
  have hle_top := trivialMotionSubspace_le_ker_rigidityMapOn
    (angleTripleFinset (⊤ : SimpleGraph V)) (dispTupleFinset (⊤ : SimpleGraph V))
    wκ μκ hpκ
  have hle_sub := ker_rigidityMap_top_le_ker_rigidityMap G w μ wκ μκ p hw hμ
  rw [hrig.1] at hle_sub
  have hker : LinearMap.ker (rigidityMap (⊤ : SimpleGraph V) wκ μκ p) =
      LinearMap.ker (rigidityMap G w μ p) := by
    rw [le_antisymm hle_sub hle_top, hrig.1]
  rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker]
  exact heq

/-- Infinitesimal angle-displacement rigidity implies global angle-displacement rigidity
(Theorem 3). -/
theorem globallyAngleDispRigid_of_infinitesimallyAngleDispRigid
    [DecidableRel (⊤ : SimpleGraph V).Adj]
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hrig : IsInfinitesimallyAngleDispRigid G w μ p) :
    IsGloballyAngleDispRigid G w μ p :=
  globallyAngleDispRigid_of_ker_eq G w μ p
    (by rw [ker_completeRigidityMap_eq_trivialMotionSubspace G hrig, hrig.1])

/-- Infinitesimal angle-displacement rigidity implies local angle-displacement rigidity. -/
theorem angleDispRigid_of_infinitesimallyAngleDispRigid [DecidableRel (⊤ : SimpleGraph V).Adj]
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)} (hrig : IsInfinitesimallyAngleDispRigid G w μ p) :
    IsAngleDispRigid G w μ p :=
  ⟨1, one_pos, fun p' heq _ =>
    globallyAngleDispRigid_of_infinitesimallyAngleDispRigid G hrig p' heq⟩

/-- Every vector in `ker (rigidityMap G w μ p)` also lies in
`ker (anchorRigidityMap G w μ isAnchor p)`. -/
theorem ker_rigidityMap_le_ker_anchorRigidityMap (isAnchor : V → Prop) [DecidablePred isAnchor]
    (w : V × V × V → ℝ × ℝ) (μ : V × V × V × V × V → Fin 4 → ℝ)
    (p : V → EuclideanSpace ℝ (Fin 3)) :
    LinearMap.ker (rigidityMap G w μ p) ≤ LinearMap.ker (anchorRigidityMap G w μ isAnchor p) := by
  intro dq hdq
  rw [LinearMap.mem_ker] at hdq ⊢
  ext x
  rcases x with ⟨t, ht⟩ | ⟨⟨t, ht⟩, a⟩
  · simpa [rigidityMap_def, anchorRigidityMap_def, rigidityMapOn_def] using
      congrArg (· (Sum.inl ⟨t, anchorAngleTripleFinset_subset G isAnchor ht⟩)) hdq
  · simpa [rigidityMap_def, anchorRigidityMap_def, rigidityMapOn_def] using
      congrArg (· (Sum.inr (⟨t, ht⟩, a))) hdq

/-- Anchor-only infinitesimal rigidity together with `angleDispFun G w μ p = 0` implies
full infinitesimal angle-displacement rigidity. -/
theorem isInfinitesimallyAngleDispRigid_of_anchor (isAnchor : V → Prop) [DecidablePred isAnchor]
    {w : V × V × V → ℝ × ℝ} {μ : V × V × V × V × V → Fin 4 → ℝ}
    {p : V → EuclideanSpace ℝ (Fin 3)}
    (hrig : IsInfinitesimallyAnchorAngleDispRigid G w μ isAnchor p)
    (hp0 : angleDispFun G w μ p = 0) : IsInfinitesimallyAngleDispRigid G w μ p := by
  rw [angleDispFun_def] at hp0
  have hle1 := trivialMotionSubspace_le_ker_rigidityMapOn (angleTripleFinset G) (dispTupleFinset G)
    w μ hp0
  have hle2 := ker_rigidityMap_le_ker_anchorRigidityMap G isAnchor w μ p
  rw [hrig.1] at hle2
  have hker : LinearMap.ker (rigidityMap G w μ p) = trivialMotionSubspace p := le_antisymm hle2 hle1
  refine ⟨hker, ?_⟩
  rw [hker, ← hrig.1]
  exact hrig.2

end RigidityDefinitions

end Papers.arxiv_2312_11888
