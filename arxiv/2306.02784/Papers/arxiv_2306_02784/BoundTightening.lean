module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvador Pineda, Juan Miguel Morales,
   Álvaro Porras, Concepción Domínguez, "Tight Big-Ms for Optimal Transmission Switching",
   arXiv:2306.02784, https://arxiv.org/abs/2306.02784v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02784.Model

/-!
# Cost-Driven Big-M and Line-Capacity Bound Tightening Operators

This module formalizes the bound-tightening operators `linBigM` (Eq. (6)), `ℬℳ` (`bmUpdate`,
Eqs. (7a)–(7b)), and `ℬℒ` (`blUpdate`, Eqs. (8a)–(8b)) from Pineda, Morales, Porras, and
Domínguez (`arXiv:2306.02784v2`, Section III-A and Section III-B), together with compactness,
attainment, monotonicity, cross-operator dominance over Fattahi et al.'s shortest-path bounds,
and cost-sublevel validity under standard Lean axioms.

## Main declarations

- `linBigM`, `bmUpdate`, `blUpdate`, `costSublevelMINLP`.
- `isCompact_relaxedSet_inter_switchOff`, `isCompact_relaxedSet_inter_switchOff_cost`,
  `isCompact_relaxedSet_inter_switchOn_cost`, `exists_attain_bmUpdate_fwd`,
  `exists_attain_bmUpdate_bwd`, `exists_attain_blUpdate_fwd`, `exists_attain_blUpdate_bwd`.
- `relaxedSet_mono`, `costSet_mono`, `optBigM_le_linBigM`, `isValidBigM_linBigM`,
  `bmUpdate_le_linBigM`, `bmUpdate_mono_at`, `bmUpdate_le_spBounds_at`,
  `bmUpdate_le_spBounds_of_nonneg`, `blUpdate_le_self_at`, `blUpdate_le_of_le`,
  `blUpdate_mono_at`, `bmUpdate_le_spBounds_blUpdate_at`.
- `mipFeasibleSet_subset_minlpFeasibleSet_of_le`, `satisfiesCoreConstraints_blUpdate_of_mem`,
  `costSublevelMINLP_subset_mip_blUpdate`, `isValidBigMOn_costSublevel_bmUpdate`,
  `isValidBigMOn_costSublevel_spBounds`, `costSublevelMINLP_subset_mip_of_core_valid`.

## Source correspondence

Compiled source `template.tex` (`arXiv:2306.02784v2`, Section III):
- `\label{eq:max_lin}` (6a)–(6b): `linBigM`, `optBigM_le_linBigM`, `isValidBigM_linBigM`.
- `\label{eq:max_cost}` (7a)–(7b): `bmUpdate`, `bmUpdate_le_linBigM`, `bmUpdate_mono_at`,
  `bmUpdate_le_spBounds_at`, `isValidBigMOn_costSublevel_bmUpdate`.
- `\label{eq:max_flow}` (8a)–(8b): `blUpdate`, `blUpdate_le_self_at`, `blUpdate_le_of_le`,
  `blUpdate_mono_at`, `bmUpdate_le_spBounds_blUpdate_at`, `costSublevelMINLP_subset_mip_blUpdate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_02784

open scoped BigOperators

section Definitions

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Linear-relaxation big-M bounding operator in Eqs. (6a)–(6b): maximizes
`b_{nm}(θ_n - θ_m)` and `b_{nm}(θ_m - θ_n)` over `ℛ(F, M) ∩ 𝒳^0_{nm}`. -/
noncomputable def linBigM (G : PowerGrid V E) (F M : DirectionalCap E) : DirectionalCap E where
  fwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOffSet G e))
  bwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOffSet G e))

@[simp]
lemma linBigM_fwd (G : PowerGrid V E) (F M : DirectionalCap E) (e : E) :
    (linBigM G F M).fwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
        (relaxedSet G F M ∩ switchOffSet G e)) := by
  simp only [linBigM]

@[simp]
lemma linBigM_bwd (G : PowerGrid V E) (F M : DirectionalCap E) (e : E) :
    (linBigM G F M).bwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
        (relaxedSet G F M ∩ switchOffSet G e)) := by
  simp only [linBigM]

/-- Cost-driven big-M tightening operator `ℬℳ(F, M, C̄)` in Eqs. (7a)–(7b): maximizes
`b_{nm}(θ_n - θ_m)` and `b_{nm}(θ_m - θ_n)` over `ℛ(F, M) ∩ 𝒳^0_{nm} ∩ 𝒞(C̄)`. -/
noncomputable def bmUpdate (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) :
    DirectionalCap E where
  fwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar))
  bwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar))

@[simp]
lemma bmUpdate_fwd (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e : E) :
    (bmUpdate G F M cBar).fwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
        (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar)) := by
  simp only [bmUpdate]

@[simp]
lemma bmUpdate_bwd (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e : E) :
    (bmUpdate G F M cBar).bwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
        (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar)) := by
  simp only [bmUpdate]

/-- Cost-driven line-capacity tightening operator `ℬℒ(F, M, C̄)` in Eqs. (8a)–(8b): maximizes
`b_{nm}(θ_n - θ_m)` and `b_{nm}(θ_m - θ_n)` over `ℛ(F, M) ∩ 𝒳^1_{nm} ∩ 𝒞(C̄)`. -/
noncomputable def blUpdate (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) :
    DirectionalCap E where
  fwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar))
  bwd e := G.susceptance e *
    sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar))

@[simp]
lemma blUpdate_fwd (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e : E) :
    (blUpdate G F M cBar).fwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
        (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar)) := by
  simp only [blUpdate]

@[simp]
lemma blUpdate_bwd (G : PowerGrid V E) (F M : DirectionalCap E) (cBar : ℝ) (e : E) :
    (blUpdate G F M cBar).bwd e = G.susceptance e *
      sSup ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
        (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar)) := by
  simp only [blUpdate]

/-- Cost-bounded MINLP DC-OTS feasible set `minlpFeasibleSet G G.cap ∩ 𝒞(C̄)` containing all
integer solutions whose generation cost does not exceed `C̄`. -/
def costSublevelMINLP (G : PowerGrid V E) (cBar : ℝ) : Set (SwitchingDispatch V E) :=
  minlpFeasibleSet G G.cap ∩ costSet G cBar

@[simp]
lemma mem_costSublevelMINLP_iff (G : PowerGrid V E) (cBar : ℝ) (pt : SwitchingDispatch V E) :
    pt ∈ costSublevelMINLP G cBar ↔ pt ∈ minlpFeasibleSet G G.cap ∧ genCost G pt ≤ cBar := by
  simp only [costSublevelMINLP, Set.mem_inter_iff, mem_costSet_iff]

end Definitions

section CompactnessAndAttainment

variable {V E : Type*} [Fintype V] [Fintype E]

private lemma isClosed_switchOffSet (G : PowerGrid V E) (e : E) :
    IsClosed (switchOffSet G e) := by
  rw [switchOffSet_eq]
  exact isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const

private lemma isClosed_switchOnSet (G : PowerGrid V E) (e : E) :
    IsClosed (switchOnSet G e) := by
  by_cases he : e ∈ G.switchable
  · have hset : switchOnSet G e = {pt : SwitchingDispatch V E | pt.x e = 1} := by
      ext pt
      simp [he]
    rw [hset]
    exact isClosed_eq (SwitchingDispatch.continuous_x e) continuous_const
  · have hset : switchOnSet G e = Set.univ := by
      ext pt
      simp [he]
    rw [hset]
    exact isClosed_univ

private lemma isClosed_costSet (G : PowerGrid V E) (cBar : ℝ) :
    IsClosed (costSet G cBar) := by
  have hset : costSet G cBar = {pt : SwitchingDispatch V E | genCost G pt ≤ cBar} := by
    ext pt
    simp
  rw [hset]
  exact isClosed_le (continuous_genCost G) continuous_const

/-- Under connected non-switchable lines, the off-state LP slice `ℛ(F, M) ∩ 𝒳^0_{nm}` is
compact for arbitrary directional bounds `F` and `M`. -/
theorem isCompact_relaxedSet_inter_switchOff [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) :
    IsCompact (relaxedSet G F M ∩ switchOffSet G e) :=
  (isCompact_relaxedSet hconn F M).inter_right (isClosed_switchOffSet G e)

/-- Under connected non-switchable lines, the cost-bounded off-state LP slice
`ℛ(F, M) ∩ 𝒳^0_{nm} ∩ 𝒞(C̄)` is compact. -/
theorem isCompact_relaxedSet_inter_switchOff_cost [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    IsCompact (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar) :=
  (isCompact_relaxedSet_inter_switchOff hconn F M e).inter_right (isClosed_costSet G cBar)

/-- Under connected non-switchable lines, the cost-bounded on-state LP slice
`ℛ(F, M) ∩ 𝒳^1_{nm} ∩ 𝒞(C̄)` is compact. -/
theorem isCompact_relaxedSet_inter_switchOn_cost [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    IsCompact (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar) :=
  ((isCompact_relaxedSet hconn F M).inter_right (isClosed_switchOnSet G e)).inter_right
    (isClosed_costSet G cBar)

omit [Fintype V] [Fintype E] in
private lemma bddAbove_theta_sub_image {S : Set (SwitchingDispatch V E)} (hS : IsCompact S)
    (u v : V) :
    BddAbove ((fun pt ↦ pt.theta u - pt.theta v) '' S) :=
  (hS.image ((SwitchingDispatch.continuous_theta u).sub
    (SwitchingDispatch.continuous_theta v))).bddAbove

omit [Fintype V] [Fintype E] in
private lemma exists_attain_theta_sub_mul {S : Set (SwitchingDispatch V E)} (hS : IsCompact S)
    (hne : S.Nonempty) (b : ℝ) (u v : V) :
    ∃ pt ∈ S, b * sSup ((fun q ↦ q.theta u - q.theta v) '' S) = b * (pt.theta u - pt.theta v) := by
  obtain ⟨pt, hpt, hmax⟩ := hS.exists_isMaxOn hne
    ((SwitchingDispatch.continuous_theta u).sub
      (SwitchingDispatch.continuous_theta v)).continuousOn
  refine ⟨pt, hpt, ?_⟩
  congr 1
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  · exact le_csSup (bddAbove_theta_sub_image hS u v) ⟨pt, hpt, rfl⟩

/-- Boundedness from above of the forward angle-difference objective in `linBigM`. -/
theorem bddAbove_linBigM_fwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) :
    BddAbove ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOffSet G e)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOff hconn F M e) _ _

/-- Boundedness from above of the backward angle-difference objective in `linBigM`. -/
theorem bddAbove_linBigM_bwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) :
    BddAbove ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOffSet G e)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOff hconn F M e) _ _

/-- Boundedness from above of the forward angle-difference objective in `bmUpdate`. -/
theorem bddAbove_bmUpdate_fwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    BddAbove ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOff_cost hconn F M e cBar) _ _

/-- Boundedness from above of the backward angle-difference objective in `bmUpdate`. -/
theorem bddAbove_bmUpdate_bwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    BddAbove ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOff_cost hconn F M e cBar) _ _

/-- Boundedness from above of the forward angle-difference objective in `blUpdate`. -/
theorem bddAbove_blUpdate_fwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    BddAbove ((fun pt ↦ pt.theta (G.src e) - pt.theta (G.dst e)) ''
      (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOn_cost hconn F M e cBar) _ _

/-- Boundedness from above of the backward angle-difference objective in `blUpdate`. -/
theorem bddAbove_blUpdate_bwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ) :
    BddAbove ((fun pt ↦ pt.theta (G.dst e) - pt.theta (G.src e)) ''
      (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar)) :=
  bddAbove_theta_sub_image (isCompact_relaxedSet_inter_switchOn_cost hconn F M e cBar) _ _

/-- Attainment of the forward `ℬℳ` bounding problem (Eq. (7a)) when the feasible slice is
nonempty. -/
theorem exists_attain_bmUpdate_fwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ)
    (hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty) :
    ∃ pt ∈ relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar,
      (bmUpdate G F M cBar).fwd e =
        G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
  simpa only [bmUpdate_fwd] using exists_attain_theta_sub_mul
    (isCompact_relaxedSet_inter_switchOff_cost hconn F M e cBar) hne (G.susceptance e) _ _

/-- Attainment of the backward `ℬℳ` bounding problem (Eq. (7b)) when the feasible slice is
nonempty. -/
theorem exists_attain_bmUpdate_bwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ)
    (hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty) :
    ∃ pt ∈ relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar,
      (bmUpdate G F M cBar).bwd e =
        G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) := by
  simpa only [bmUpdate_bwd] using exists_attain_theta_sub_mul
    (isCompact_relaxedSet_inter_switchOff_cost hconn F M e cBar) hne (G.susceptance e) _ _

/-- Attainment of the forward `ℬℒ` bounding problem (Eq. (8a)) when the feasible slice is
nonempty. -/
theorem exists_attain_blUpdate_fwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ)
    (hne : (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar).Nonempty) :
    ∃ pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar,
      (blUpdate G F M cBar).fwd e =
        G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
  simpa only [blUpdate_fwd] using exists_attain_theta_sub_mul
    (isCompact_relaxedSet_inter_switchOn_cost hconn F M e cBar) hne (G.susceptance e) _ _

/-- Attainment of the backward `ℬℒ` bounding problem (Eq. (8b)) when the feasible slice is
nonempty. -/
theorem exists_attain_blUpdate_bwd [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (e : E) (cBar : ℝ)
    (hne : (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar).Nonempty) :
    ∃ pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar,
      (blUpdate G F M cBar).bwd e =
        G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) := by
  simpa only [blUpdate_bwd] using exists_attain_theta_sub_mul
    (isCompact_relaxedSet_inter_switchOn_cost hconn F M e cBar) hne (G.susceptance e) _ _

end CompactnessAndAttainment

section MonotonicityAndComparison

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Increasing directional line capacities `F₁ ≤ F₂` and big-M bounds `M₁ ≤ M₂` enlarges the
continuous LP relaxation feasible region `ℛ(F, M)`. -/
theorem relaxedSet_mono [DecidableEq V] {G : PowerGrid V E} {F₁ F₂ M₁ M₂ : DirectionalCap E}
    (hF : F₁ ≤ F₂) (hM : M₁ ≤ M₂) :
    relaxedSet G F₁ M₁ ⊆ relaxedSet G F₂ M₂ := by
  intro pt hpt
  rw [mem_relaxedSet_iff] at hpt ⊢
  rcases hpt with ⟨hcore, hbm, hrx⟩
  rw [satisfiesCoreConstraints_def] at hcore ⊢
  rw [satisfiesBigM_def] at hbm ⊢
  rw [isRelaxedSwitch_def] at hrx
  refine ⟨⟨hcore.1, hcore.2.1, hcore.2.2.1, fun e he ↦ ?_, fun e he ↦ ?_, hcore.2.2.2.2.2⟩,
    fun e he ↦ ?_, (isRelaxedSwitch_def G pt.x).mpr hrx⟩
  · have hfl := hcore.2.2.2.1 e he
    have hx := (hrx.1 e he).1
    have hfb := hF.2 e
    have hff := hF.1 e
    exact ⟨by nlinarith, by nlinarith⟩
  · have hfl := hcore.2.2.2.2.1 e he
    have hfb := hF.2 e
    have hff := hF.1 e
    exact ⟨by linarith, by linarith⟩
  · have hbme := hbm e he
    have hx1 := (hrx.1 e he).2
    have hmb := hM.2 e
    have hmf := hM.1 e
    exact ⟨by nlinarith, by nlinarith⟩

/-- Increasing the generation cost threshold `c₁ ≤ c₂` enlarges the cost sublevel `𝒞(C̄)`. -/
theorem costSet_mono (G : PowerGrid V E) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    costSet G c₁ ⊆ costSet G c₂ := by
  intro pt hpt
  simp only [mem_costSet_iff] at hpt ⊢
  exact hpt.trans hc

omit [Fintype V] [Fintype E] in
private lemma sSup_theta_sub_mono {S₁ S₂ : Set (SwitchingDispatch V E)} {b : ℝ} (hb : 0 ≤ b)
    (hne : S₁.Nonempty) (hsub : S₁ ⊆ S₂) (u v : V)
    (hbd : BddAbove ((fun pt ↦ pt.theta u - pt.theta v) '' S₂)) :
    b * sSup ((fun pt ↦ pt.theta u - pt.theta v) '' S₁) ≤
      b * sSup ((fun pt ↦ pt.theta u - pt.theta v) '' S₂) :=
  mul_le_mul_of_nonneg_left (csSup_le_csSup hbd (hne.image _) (Set.image_mono hsub)) hb

/-- Optimal big-M values `M^{OPT}` (Eq. (4)) are bounded above by the linear-relaxation big-M
values `linBigM` (Eq. (6)) whenever `M` is valid on `minlpFeasibleSet G F`. -/
theorem optBigM_le_linBigM [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E}
    (hM : IsValidBigM G F M) (e : E)
    (hne : (minlpFeasibleSet G F ∩ switchOffSet G e).Nonempty) :
    (optBigM G F).fwd e ≤ (linBigM G F M).fwd e ∧
    (optBigM G F).bwd e ≤ (linBigM G F M).bwd e := by
  have hsub : minlpFeasibleSet G F ∩ switchOffSet G e ⊆ relaxedSet G F M ∩ switchOffSet G e :=
    Set.inter_subset_inter_left _ (minlpFeasibleSet_subset_relaxedSet hM)
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [optBigM_fwd, optBigM_bwd, linBigM_fwd, linBigM_bwd]
  exact ⟨sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_linBigM_fwd hconn F M e),
    sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_linBigM_bwd hconn F M e)⟩

/-- When `M` is valid on `minlpFeasibleSet G F`, the linear-relaxation update `linBigM G F M`
remains valid on `minlpFeasibleSet G F`. -/
theorem isValidBigM_linBigM [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E}
    (hM : IsValidBigM G F M) :
    IsValidBigM G F (linBigM G F M) := by
  rw [isValidBigM_def, isValidBigMOn_def]
  intro pt hpt e _ hx0
  have hmem : pt ∈ relaxedSet G F M ∩ switchOffSet G e :=
    ⟨minlpFeasibleSet_subset_relaxedSet hM hpt, (mem_switchOffSet_iff G e pt).mpr hx0⟩
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [linBigM_fwd, linBigM_bwd]
  exact ⟨mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_linBigM_fwd hconn F M e) ⟨pt, hmem, rfl⟩) hb,
    mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_linBigM_bwd hconn F M e) ⟨pt, hmem, rfl⟩) hb⟩

/-- Adding the cost bound `𝒞(C̄)` makes `ℬℳ(F, M, C̄)` (Eq. (7)) at least as tight as the
cost-free linear-relaxation big-M (Eq. (6)). -/
theorem bmUpdate_le_linBigM [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (cBar : ℝ) (e : E)
    (hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty) :
    (bmUpdate G F M cBar).fwd e ≤ (linBigM G F M).fwd e ∧
    (bmUpdate G F M cBar).bwd e ≤ (linBigM G F M).bwd e := by
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [bmUpdate_fwd, bmUpdate_bwd, linBigM_fwd, linBigM_bwd]
  exact ⟨sSup_theta_sub_mono hb hne Set.inter_subset_left _ _ (bddAbove_linBigM_fwd hconn F M e),
    sSup_theta_sub_mono hb hne Set.inter_subset_left _ _ (bddAbove_linBigM_bwd hconn F M e)⟩

/-- Monotonicity of `ℬℳ(F, M, C̄)` in `(F, M, C̄)` on any line with a nonempty feasible slice. -/
theorem bmUpdate_mono_at [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected)
    {F₁ F₂ M₁ M₂ : DirectionalCap E} {c₁ c₂ : ℝ}
    (hF : F₁ ≤ F₂) (hM : M₁ ≤ M₂) (hc : c₁ ≤ c₂) (e : E)
    (hne : (relaxedSet G F₁ M₁ ∩ switchOffSet G e ∩ costSet G c₁).Nonempty) :
    (bmUpdate G F₁ M₁ c₁).fwd e ≤ (bmUpdate G F₂ M₂ c₂).fwd e ∧
    (bmUpdate G F₁ M₁ c₁).bwd e ≤ (bmUpdate G F₂ M₂ c₂).bwd e := by
  have hsub : relaxedSet G F₁ M₁ ∩ switchOffSet G e ∩ costSet G c₁ ⊆
      relaxedSet G F₂ M₂ ∩ switchOffSet G e ∩ costSet G c₂ :=
    Set.inter_subset_inter
      (Set.inter_subset_inter_left _ (relaxedSet_mono hF hM)) (costSet_mono G hc)
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [bmUpdate_fwd, bmUpdate_bwd]
  exact ⟨sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_bmUpdate_fwd hconn F₂ M₂ e c₂),
    sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_bmUpdate_bwd hconn F₂ M₂ e c₂)⟩

/-- Pointwise dominance `ℬℳ(F, M, C̄) ≤ 𝒮𝒫(F)` on every line whose cost-bounded off-state slice is
nonempty. -/
theorem bmUpdate_le_spBounds_at [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (cBar : ℝ) (e : E)
    (hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty) :
    (bmUpdate G F M cBar).fwd e ≤ (spBounds G F).fwd e ∧
    (bmUpdate G F M cBar).bwd e ≤ (spBounds G F).bwd e := by
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [bmUpdate_fwd, bmUpdate_bwd, spBounds_fwd, spBounds_bwd]
  refine ⟨mul_le_mul_of_nonneg_left (csSup_le (hne.image _) ?_) hb,
    mul_le_mul_of_nonneg_left (csSup_le (hne.image _) ?_) hb⟩
  · rintro _ ⟨pt, hpt, rfl⟩
    exact theta_sub_le_shortestPathDist hconn ((mem_relaxedSet_iff G F M pt).mp hpt.1.1).1 _ _
  · rintro _ ⟨pt, hpt, rfl⟩
    exact theta_sub_le_shortestPathDist hconn ((mem_relaxedSet_iff G F M pt).mp hpt.1.1).1 _ _

/-- Global dominance `ℬℳ(F, M, C̄) ≤ 𝒮𝒫(F)` for nonnegative line capacities `0 ≤ F`. -/
theorem bmUpdate_le_spBounds_of_nonneg [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F : DirectionalCap E} (hF : 0 ≤ F)
    (M : DirectionalCap E) (cBar : ℝ) :
    bmUpdate G F M cBar ≤ spBounds G F := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty
    · exact (bmUpdate_le_spBounds_at hconn F M cBar e hne).1
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [bmUpdate_fwd, spBounds_fwd, hne, Set.image_empty, Real.sSup_empty, mul_zero]
      exact mul_nonneg (le_of_lt (G.susceptance_pos e)) (shortestPathDist_nonneg hconn hF _ _)
  · by_cases hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty
    · exact (bmUpdate_le_spBounds_at hconn F M cBar e hne).2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [bmUpdate_bwd, spBounds_bwd, hne, Set.image_empty, Real.sSup_empty, mul_zero]
      exact mul_nonneg (le_of_lt (G.susceptance_pos e)) (shortestPathDist_nonneg hconn hF _ _)

private lemma flow_le_of_mem_switchOn_slice [DecidableEq V] {G : PowerGrid V E}
    {F M : DirectionalCap E} {cBar : ℝ} {e : E} {pt : SwitchingDispatch V E}
    (hpt : pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar) :
    G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) ≤ F.fwd e ∧
    G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) ≤ F.bwd e := by
  have hrel := (mem_relaxedSet_iff G F M pt).mp hpt.1.1
  have hon := (mem_switchOnSet_iff G e pt).mp hpt.1.2
  have hcore := (satisfiesCoreConstraints_def G F pt).mp hrel.1
  have hbm := (satisfiesBigM_def G M pt).mp hrel.2.1
  by_cases he : e ∈ G.switchable
  · have hx1 : pt.x e = 1 := hon he
    have hfl := hcore.2.2.2.1 e he
    have hbme := hbm e he
    rw [hx1] at hfl hbme
    exact ⟨by linarith [hfl.2, hbme.1], by linarith [hfl.1, hbme.2]⟩
  · have hfl := hcore.1 e he
    have hcap := hcore.2.2.2.2.1 e he
    exact ⟨by linarith [hfl, hcap.2], by linarith [hfl, hcap.1]⟩

omit [Fintype V] [Fintype E] in
private lemma bddAbove_theta_sub_mul_le {S : Set (SwitchingDispatch V E)}
    {b r : ℝ} {u v : V} (hb : 0 < b) (hne : S.Nonempty)
    (h : ∀ pt ∈ S, b * (pt.theta u - pt.theta v) ≤ r) :
    b * sSup ((fun pt ↦ pt.theta u - pt.theta v) '' S) ≤ r := by
  rw [mul_comm, ← le_div_iff₀ hb]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨pt, hpt, rfl⟩
  rw [le_div_iff₀ hb, mul_comm]
  exact h pt hpt

/-- The tightened line capacities `ℬℒ(F, M, C̄)` (Eqs. (8a)–(8b)) never exceed `F` on any line
with a nonempty cost-bounded on-state slice. -/
theorem blUpdate_le_self_at [DecidableEq V] {G : PowerGrid V E} (F M : DirectionalCap E)
    (cBar : ℝ) (e : E)
    (hne : (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar).Nonempty) :
    (blUpdate G F M cBar).fwd e ≤ F.fwd e ∧ (blUpdate G F M cBar).bwd e ≤ F.bwd e := by
  have hb := G.susceptance_pos e
  simp only [blUpdate_fwd, blUpdate_bwd]
  exact ⟨bddAbove_theta_sub_mul_le hb hne fun _ hpt ↦ (flow_le_of_mem_switchOn_slice hpt).1,
    bddAbove_theta_sub_mul_le hb hne fun _ hpt ↦ (flow_le_of_mem_switchOn_slice hpt).2⟩

/-- Whenever `F ≤ F₀` and `0 ≤ F₀`, the updated capacities `ℬℒ(F, M, C̄)` satisfy
`ℬℒ(F, M, C̄) ≤ F₀` globally without any nonemptiness assumption. -/
theorem blUpdate_le_of_le [DecidableEq V] {G : PowerGrid V E} {F F₀ : DirectionalCap E}
    (hF : F ≤ F₀) (hF₀ : 0 ≤ F₀) (M : DirectionalCap E) (cBar : ℝ) :
    blUpdate G F M cBar ≤ F₀ := by
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases hne : (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar).Nonempty
    · exact ((blUpdate_le_self_at F M cBar e hne).1).trans (hF.1 e)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [blUpdate_fwd, hne, Set.image_empty, Real.sSup_empty, mul_zero]
      exact hF₀.1 e
  · by_cases hne : (relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar).Nonempty
    · exact ((blUpdate_le_self_at F M cBar e hne).2).trans (hF.2 e)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [blUpdate_bwd, hne, Set.image_empty, Real.sSup_empty, mul_zero]
      exact hF₀.2 e

/-- Monotonicity of `ℬℒ(F, M, C̄)` in `(F, M, C̄)` on any line with a nonempty feasible slice. -/
theorem blUpdate_mono_at [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected)
    {F₁ F₂ M₁ M₂ : DirectionalCap E} {c₁ c₂ : ℝ}
    (hF : F₁ ≤ F₂) (hM : M₁ ≤ M₂) (hc : c₁ ≤ c₂) (e : E)
    (hne : (relaxedSet G F₁ M₁ ∩ switchOnSet G e ∩ costSet G c₁).Nonempty) :
    (blUpdate G F₁ M₁ c₁).fwd e ≤ (blUpdate G F₂ M₂ c₂).fwd e ∧
    (blUpdate G F₁ M₁ c₁).bwd e ≤ (blUpdate G F₂ M₂ c₂).bwd e := by
  have hsub : relaxedSet G F₁ M₁ ∩ switchOnSet G e ∩ costSet G c₁ ⊆
      relaxedSet G F₂ M₂ ∩ switchOnSet G e ∩ costSet G c₂ :=
    Set.inter_subset_inter
      (Set.inter_subset_inter_left _ (relaxedSet_mono hF hM)) (costSet_mono G hc)
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [blUpdate_fwd, blUpdate_bwd]
  exact ⟨sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_blUpdate_fwd hconn F₂ M₂ e c₂),
    sSup_theta_sub_mono hb hne hsub _ _ (bddAbove_blUpdate_bwd hconn F₂ M₂ e c₂)⟩

private lemma theta_sub_le_walkCost_of_nonSwitchable {G : PowerGrid V E} {F' : DirectionalCap E}
    {pt : SwitchingDispatch V E}
    (hfl : ∀ e ∉ G.switchable,
      pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)))
    (hcap : ∀ e ∉ G.switchable, -F'.bwd e ≤ pt.f e ∧ pt.f e ≤ F'.fwd e) :
    ∀ {u v : V} (w : DirectedLineWalk G u v), pt.theta u - pt.theta v ≤ walkCost G F' w
  | _, _, .nil _ => by simp
  | u, _, .consFwd e he hsrc hdst tail => by
      have hb := G.susceptance_pos e
      have hstep : pt.theta u - pt.theta (G.dst e) ≤ F'.fwd e / G.susceptance e := by
        rw [le_div_iff₀ hb]
        have h1 : G.susceptance e * (pt.theta u - pt.theta (G.dst e)) ≤ F'.fwd e := by
          rw [← hsrc, ← hfl e he]
          exact (hcap e he).2
        linarith [mul_comm (G.susceptance e) (pt.theta u - pt.theta (G.dst e))]
      have htail := theta_sub_le_walkCost_of_nonSwitchable hfl hcap tail
      rw [hdst] at hstep
      simp only [walkCost_consFwd]
      linarith
  | u, _, .consBwd e he hdst hsrc tail => by
      have hb := G.susceptance_pos e
      have hstep : pt.theta u - pt.theta (G.src e) ≤ F'.bwd e / G.susceptance e := by
        rw [le_div_iff₀ hb]
        have h1 : G.susceptance e * (pt.theta u - pt.theta (G.src e)) ≤ F'.bwd e := by
          rw [← hdst]
          linarith [hfl e he, (hcap e he).1]
        linarith [mul_comm (G.susceptance e) (pt.theta u - pt.theta (G.src e))]
      have htail := theta_sub_le_walkCost_of_nonSwitchable hfl hcap tail
      rw [hsrc] at hstep
      simp only [walkCost_consBwd]
      linarith

private lemma flow_mem_blUpdate_bounds [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    {pt : SwitchingDispatch V E} {e : E}
    (hmem : pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar)
    (hfl : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e))) :
    -(blUpdate G F M cBar).bwd e ≤ pt.f e ∧ pt.f e ≤ (blUpdate G F M cBar).fwd e := by
  have hb := le_of_lt (G.susceptance_pos e)
  have hneg : -pt.f e = G.susceptance e * (pt.theta (G.dst e) - pt.theta (G.src e)) := by
    linarith
  have hle : -pt.f e ≤ (blUpdate G F M cBar).bwd e := by
    rw [hneg, blUpdate_bwd]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_blUpdate_bwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) hb
  refine ⟨by linarith, ?_⟩
  rw [hfl, blUpdate_fwd]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_blUpdate_fwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) hb

/-- Cross-operator dominance (Section III-B): on any line with a nonempty cost-bounded off-state
slice, `ℬℳ(F, M, C̄)` produces big-M values no larger than Fattahi et al.'s shortest-path bounds
`𝒮𝒫(ℬℒ(F, M, C̄))` evaluated at the tightened capacities `ℬℒ(F, M, C̄)`. -/
theorem bmUpdate_le_spBounds_blUpdate_at [DecidableEq V] {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) (F M : DirectionalCap E) (cBar : ℝ) (e : E)
    (hne : (relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar).Nonempty) :
    (bmUpdate G F M cBar).fwd e ≤ (spBounds G (blUpdate G F M cBar)).fwd e ∧
    (bmUpdate G F M cBar).bwd e ≤ (spBounds G (blUpdate G F M cBar)).bwd e := by
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [bmUpdate_fwd, bmUpdate_bwd, spBounds_fwd, spBounds_bwd]
  have hpoint : ∀ pt ∈ relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar,
      ∀ u v : V, pt.theta u - pt.theta v ≤ shortestPathDist G (blUpdate G F M cBar) u v := by
    intro pt hpt u v
    have hcore := (satisfiesCoreConstraints_def G F pt).mp
      ((mem_relaxedSet_iff G F M pt).mp hpt.1.1).1
    refine le_shortestPathDist hconn (blUpdate G F M cBar) fun w ↦
      theta_sub_le_walkCost_of_nonSwitchable hcore.1 (fun e' he' ↦ ?_) w
    have hmem' : pt ∈ relaxedSet G F M ∩ switchOnSet G e' ∩ costSet G cBar :=
      ⟨⟨hpt.1.1, (mem_switchOnSet_iff G e' pt).mpr fun h ↦ False.elim (he' h)⟩, hpt.2⟩
    exact flow_mem_blUpdate_bounds hconn hmem' (hcore.1 e' he')
  exact ⟨mul_le_mul_of_nonneg_left
      (csSup_le (hne.image _) (by rintro _ ⟨pt, hpt, rfl⟩; exact hpoint pt hpt _ _)) hb,
    mul_le_mul_of_nonneg_left
      (csSup_le (hne.image _) (by rintro _ ⟨pt, hpt, rfl⟩; exact hpoint pt hpt _ _)) hb⟩

end MonotonicityAndComparison

section CostSublevelValidity

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Whenever `F ≤ G.cap`, every MILP feasible point in `mipFeasibleSet G F M` is a genuine
nonconvex MINLP DC-OTS feasible solution in `minlpFeasibleSet G G.cap`, regardless of `M`. -/
theorem mipFeasibleSet_subset_minlpFeasibleSet_of_le {G : PowerGrid V E}
    {F : DirectionalCap E} (hF : F ≤ G.cap) (M : DirectionalCap E) :
    mipFeasibleSet G F M ⊆ minlpFeasibleSet G G.cap := by
  intro pt hpt
  rw [mem_mipFeasibleSet_iff, mem_relaxedSet_iff] at hpt
  rw [mem_minlpFeasibleSet_iff]
  rcases hpt with ⟨⟨hcore, hbm, hrx⟩, hbin⟩
  rw [satisfiesCoreConstraints_def] at hcore ⊢
  rw [satisfiesBigM_def] at hbm
  rw [isRelaxedSwitch_def] at hrx
  refine ⟨⟨hcore.1, hcore.2.1, hcore.2.2.1, fun e he ↦ ?_, fun e he ↦ ?_, hcore.2.2.2.2.2⟩,
    fun e he ↦ ?_, hbin⟩
  · have hfl := hcore.2.2.2.1 e he
    have hx := (hrx.1 e he).1
    have hcb := hF.2 e
    have hcf := hF.1 e
    exact ⟨by nlinarith, by nlinarith⟩
  · have hfl := hcore.2.2.2.2.1 e he
    have hcb := hF.2 e
    have hcf := hF.1 e
    exact ⟨by linarith, by linarith⟩
  · rw [isBinarySwitch_def] at hbin
    rcases hbin.1 e he with hx0 | hx1
    · have hfl := hcore.2.2.2.1 e he
      rw [hx0] at hfl ⊢
      have hf0 : pt.f e = 0 := by linarith [hfl.1, hfl.2]
      simp [hf0]
    · have hbme := hbm e he
      rw [hx1] at hbme ⊢
      have hf1 : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
        linarith [hbme.1, hbme.2]
      simp [hf1]

/-- Any cost-bounded MINLP solution contained in `mipFeasibleSet G F M` satisfies the core
constraints with the tightened capacities `ℬℒ(F, M, C̄)`. -/
theorem satisfiesCoreConstraints_blUpdate_of_mem {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    {pt : SwitchingDispatch V E}
    (hsub : pt ∈ costSublevelMINLP G cBar) (hmip : pt ∈ mipFeasibleSet G F M) :
    SatisfiesCoreConstraints G (blUpdate G F M cBar) pt := by
  rw [mem_costSublevelMINLP_iff, mem_minlpFeasibleSet_iff] at hsub
  rw [mem_mipFeasibleSet_iff] at hmip
  rcases hsub with ⟨⟨hcoreCap, hflowS, hbin⟩, hcost⟩
  have hcoreCap' := (satisfiesCoreConstraints_def G G.cap pt).mp hcoreCap
  rw [satisfiesCoreConstraints_def]
  refine ⟨hcoreCap'.1, hcoreCap'.2.1, hcoreCap'.2.2.1, fun e he ↦ ?_, fun e he ↦ ?_,
    hcoreCap'.2.2.2.2.2⟩
  · rw [isBinarySwitch_def] at hbin
    rcases hbin.1 e he with hx0 | hx1
    · have hf0 : pt.f e = 0 := by simp [hflowS e he, hx0]
      simp [hx0, hf0]
    · have hmem : pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar :=
        ⟨⟨hmip.1, (mem_switchOnSet_iff G e pt).mpr (fun _ ↦ hx1)⟩,
          (mem_costSet_iff G cBar pt).mpr hcost⟩
      have hf1 : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
        simp [hflowS e he, hx1]
      rw [hx1, one_mul, neg_one_mul]
      exact flow_mem_blUpdate_bounds hconn hmem hf1
  · have hmem : pt ∈ relaxedSet G F M ∩ switchOnSet G e ∩ costSet G cBar :=
      ⟨⟨hmip.1, (mem_switchOnSet_iff G e pt).mpr (fun h ↦ False.elim (he h))⟩,
        (mem_costSet_iff G cBar pt).mpr hcost⟩
    exact flow_mem_blUpdate_bounds hconn hmem (hcoreCap'.1 e he)

/-- If `costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M`, replacing `F` by `ℬℒ(F, M, C̄)` preserves
every cost-bounded MINLP solution. -/
theorem costSublevelMINLP_subset_mip_blUpdate {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    (hinv : costSublevelMINLP G cBar ⊆ mipFeasibleSet G F M) :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G (blUpdate G F M cBar) M := by
  intro pt hpt
  have hmip := hinv hpt
  rw [mem_mipFeasibleSet_iff, mem_relaxedSet_iff] at hmip ⊢
  exact ⟨⟨satisfiesCoreConstraints_blUpdate_of_mem hconn hpt (hinv hpt),
    hmip.1.2.1, hmip.1.2.2⟩, hmip.2⟩

/-- If `costSublevelMINLP G cBar ⊆ ℛ(F, M)`, the big-M constants `ℬℳ(F, M, C̄)` are valid on
`costSublevelMINLP G cBar`. -/
theorem isValidBigMOn_costSublevel_bmUpdate {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F M : DirectionalCap E} {cBar : ℝ}
    (hrel : costSublevelMINLP G cBar ⊆ relaxedSet G F M) :
    IsValidBigMOn G (costSublevelMINLP G cBar) (bmUpdate G F M cBar) := by
  rw [isValidBigMOn_def]
  intro pt hpt e _ hx0
  have hcost := ((mem_costSublevelMINLP_iff G cBar pt).mp hpt).2
  have hmem : pt ∈ relaxedSet G F M ∩ switchOffSet G e ∩ costSet G cBar :=
    ⟨⟨hrel hpt, (mem_switchOffSet_iff G e pt).mpr hx0⟩,
      (mem_costSet_iff G cBar pt).mpr hcost⟩
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [bmUpdate_fwd, bmUpdate_bwd]
  exact ⟨mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_bmUpdate_fwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) hb,
    mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_bmUpdate_bwd hconn F M e cBar) ⟨pt, hmem, rfl⟩) hb⟩

/-- Whenever every point of `costSublevelMINLP G cBar` satisfies the core constraints with `F'`,
Fattahi et al.'s shortest-path bounds `𝒮𝒫(F')` are valid big-M constants on
`costSublevelMINLP G cBar`. -/
theorem isValidBigMOn_costSublevel_spBounds {G : PowerGrid V E}
    (hconn : G.nonSwitchableGraph.Connected) {F' : DirectionalCap E} {cBar : ℝ}
    (hcore : ∀ pt ∈ costSublevelMINLP G cBar, SatisfiesCoreConstraints G F' pt) :
    IsValidBigMOn G (costSublevelMINLP G cBar) (spBounds G F') := by
  rw [isValidBigMOn_def]
  intro pt hpt e _ _
  have hc := hcore pt hpt
  have hb := le_of_lt (G.susceptance_pos e)
  simp only [spBounds_fwd, spBounds_bwd]
  exact ⟨mul_le_mul_of_nonneg_left (theta_sub_le_shortestPathDist hconn hc _ _) hb,
    mul_le_mul_of_nonneg_left (theta_sub_le_shortestPathDist hconn hc _ _) hb⟩

/-- If every point of `costSublevelMINLP G cBar` satisfies the core constraints with `F'` and `M'`
is a valid big-M on `costSublevelMINLP G cBar`, then `costSublevelMINLP G cBar` is contained in
`mipFeasibleSet G F' M'`. -/
theorem costSublevelMINLP_subset_mip_of_core_valid {G : PowerGrid V E}
    {F' M' : DirectionalCap E} {cBar : ℝ}
    (hcore : ∀ pt ∈ costSublevelMINLP G cBar, SatisfiesCoreConstraints G F' pt)
    (hvalid : IsValidBigMOn G (costSublevelMINLP G cBar) M') :
    costSublevelMINLP G cBar ⊆ mipFeasibleSet G F' M' := by
  rw [isValidBigMOn_def] at hvalid
  intro pt hpt
  have hminlp := ((mem_costSublevelMINLP_iff G cBar pt).mp hpt).1
  rw [mem_minlpFeasibleSet_iff] at hminlp
  rw [mem_mipFeasibleSet_iff, mem_relaxedSet_iff]
  rcases hminlp with ⟨_, hflowS, hbin⟩
  refine ⟨⟨hcore pt hpt, (satisfiesBigM_def G M' pt).mpr fun e he ↦ ?_, hbin.toIsRelaxedSwitch⟩,
    hbin⟩
  rw [isBinarySwitch_def] at hbin
  rcases hbin.1 e he with hx0 | hx1
  · have hbound := hvalid pt hpt e he hx0
    have hf0 : pt.f e = 0 := by simp [hflowS e he, hx0]
    rw [hx0, hf0]
    exact ⟨by linarith [hbound.1], by linarith [hbound.2]⟩
  · have hf1 : pt.f e = G.susceptance e * (pt.theta (G.src e) - pt.theta (G.dst e)) := by
      simp [hflowS e he, hx1]
    rw [hx1, hf1]
    simp

end CostSublevelValidity

end Papers.arxiv_2306_02784
