module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles K. Assaad, Emilie Devijver, Eric
   Gaussier, Gregor Gössler, Anouar Meynaoui, "Identifiability of total effects from
   abstractions of time series causal graphs", arXiv:2310.14691,
   https://arxiv.org/abs/2310.14691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14691.ProblemSetup

/-!
# Identifiability of Total Effects in Extended Summary Causal Graphs

Formalizes ESCG total-effect identifiability from Assaad, Devijver, Gaussier, Gössler, and Meynaoui
(`arXiv:2310.14691`, UAI 2024 camera-ready source `Identification_Summary_UAI24_Camera_Ready.tex`
and `supplement_Camera_Ready.tex`) under standard Lean axioms.

## Main declarations

- `interventional_eq_backdoorAdjustmentSum_self`, `isBackDoorSet_of_inNeighborSet_subset`,
  `isValidAdjustmentSetOver_of_isBackdoorOverCandidates`.
- `adjustmentSetB`, `escg_adjustmentSetB_isBackdoorOverCandidates`, `escg_identifiable`,
  `escg_nonAncestor_notMem_descendantSet`, `escg_nonAncestor_interventional_eq`.
- `densestCandidateFTCG`, `densestCandidateFTCG_isCandidate`, `graph_le_densestCandidateFTCG`,
  `escg_backdoor_of_densest_sound`, `adjustmentSetB_isBackDoorSet_densest`.
- `exampleTwoSeriesESCG_identifiability_witness`.

## Source correspondence

- `\label{sec:ESCG}` (`Identification_Summary_UAI24_Camera_Ready.tex:334-368`): ESCG
  identifiability results.
- Theorem `\label{Identification_Ges}` (`Identification_Summary_UAI24_Camera_Ready.tex:339-346`,
  `supplement_Camera_Ready.tex:2-23`): `adjustmentSetB`,
  `escg_adjustmentSetB_isBackdoorOverCandidates`, `escg_identifiable`,
  `escg_nonAncestor_notMem_descendantSet`, `escg_nonAncestor_interventional_eq`.
- Proposition `\label{backdoor_Ges}` (`Identification_Summary_UAI24_Camera_Ready.tex:357-363`,
  `supplement_Camera_Ready.tex:25-29`): `densestCandidateFTCG`,
  `densestCandidateFTCG_isCandidate`, `graph_le_densestCandidateFTCG`,
  `escg_backdoor_of_densest_sound`, `adjustmentSetB_isBackDoorSet_densest`.

## Formalization Notes

None.
-/

public section

open Function Relation ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2310_14691

section SelfAndGeneralSoundness

universe u

private lemma fintype_sum_eq_escg {β : Type*} (i₁ i₂ : Fintype β) (f : β → ℝ) :
    @Finset.sum β ℝ _ (@Finset.univ β i₁) f = @Finset.sum β ℝ _ (@Finset.univ β i₂) f :=
  congrArg (fun i ↦ @Finset.sum β ℝ _ (@Finset.univ β i) f) (Subsingleton.elim i₁ i₂)

/-- Self-intervention adjustment identity (`x₀ = y₀` edge case): when `x₀ ∉ Z`, the
interventional marginal at `{x₀}` under `do(x₀ := a₀)` equals `backdoorAdjustmentSum` (both
equal `if b₀ = a₀ then 1 else 0`). -/
theorem interventional_eq_backdoorAdjustmentSum_self
    {U : Type*} [Fintype U] {α : U → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph U} (hD : D.IsAcyclic)
    {K : ∀ v : U, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (hpos : ∀ ω, 0 < bayesianJointDist D K ω)
    {x₀ y₀ : U} (hxy : x₀ = y₀) {Z : Set U} (hxZ : x₀ ∉ Z) (a₀ : α x₀) (b₀ : α y₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (singletonConfig y₀ b₀) =
      backdoorAdjustmentSum (bayesianJointDist D K) x₀ a₀ y₀ b₀ Z := by
  subst hxy
  classical
  have hanc : (D.deleteInEdges {x₀}).IsAncestral ({x₀} : Set U) := by
    rw [Digraph.isAncestral_iff]
    intro u v huv hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact (((Digraph.deleteInEdges_adj D {v} u v).mp huv).1 rfl).elim
  have hlhs : cylinderMarginal (interventionalJointDist D K x₀ a₀) {x₀} (singletonConfig x₀ b₀) =
      if b₀ = a₀ then 1 else 0 := by
    rw [interventionalJointDist_def,
      cylinderMarginal_bayesianJointDist_of_isAncestral (hD.deleteInEdges {x₀})
        (isCondProbTableFamily_interveneCPT hK x₀ a₀) hanc (singletonConfig x₀ b₀)]
    let e : ({x₀} : Set U) ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ ⟨x₀, rfl⟩,
      fun ⟨v, hv⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hv).symm, fun _ ↦ rfl⟩
    have hprod : (∏ v : ({x₀} : Set U),
          interveneCPT D K x₀ a₀ v.1 (fun w ↦ singletonConfig x₀ b₀ w.1)
            (singletonConfig x₀ b₀ v.1)) =
        ∏ _ : Unit, interveneCPT D K x₀ a₀ x₀ (fun w ↦ singletonConfig x₀ b₀ w.1) b₀ := by
      refine Fintype.prod_equiv e _ _ fun v ↦ ?_
      obtain ⟨v', hv'⟩ := v
      rw [Set.mem_singleton_iff] at hv'
      subst hv'
      simp only [singletonConfig_self]
    rw [hprod, Fintype.prod_unique]
    by_cases hba : b₀ = a₀
    · subst hba; simp
    · simp [hba]
  have hrhs : backdoorAdjustmentSum (bayesianJointDist D K) x₀ a₀ x₀ b₀ Z =
      if b₀ = a₀ then 1 else 0 := by
    let p := bayesianJointDist D K
    rw [backdoorAdjustmentSum_eq]
    by_cases hba : b₀ = a₀
    · subst hba
      rw [ite_eq_left rfl]
      have hterm : ∀ z : (∀ w : Z, α w.1),
          ((∑ ω : (∀ v, α v),
              if ω x₀ = b₀ ∧ ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
            (∑ ω : (∀ v, α v), if ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
            (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0) =
            ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0 := by
        intro z
        let ω₀ : ∀ v : U, α v := fun v ↦
          if hx : v = x₀ then hx ▸ b₀
          else if hz : v ∈ Z then z ⟨v, hz⟩
          else Classical.arbitrary (α v)
        have hω₀_x : ω₀ x₀ = b₀ := by simp [ω₀]
        have hω₀_Z : ∀ w : Z, ω₀ w.1 = z w := fun w ↦ by
          have hwx : w.1 ≠ x₀ := fun h ↦ hxZ (h ▸ w.2)
          simp [ω₀, hwx, w.2]
        have hden_pos : 0 < ∑ ω : (∀ v, α v),
            if ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 := by
          refine Finset.sum_pos' (fun ω _ ↦ by split_ifs; exacts [(hpos ω).le, le_rfl])
            ⟨ω₀, Finset.mem_univ _, ?_⟩
          rw [ite_eq_left ⟨hω₀_x, hω₀_Z⟩]
          exact hpos ω₀
        have hnum : (∑ ω : (∀ v, α v),
              if ω x₀ = b₀ ∧ ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) =
            ∑ ω : (∀ v, α v), if ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0 :=
          Finset.sum_congr rfl fun ω _ ↦
            ite_congr (propext ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1, h.2⟩⟩)
              (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hnum, div_self hden_pos.ne', one_mul]
      calc (∑ z : (∀ w : Z, α w.1),
            ((∑ ω : (∀ v, α v),
                if ω x₀ = b₀ ∧ ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) /
              (∑ ω : (∀ v, α v), if ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0)) *
              (∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0))
        _ = ∑ z : (∀ w : Z, α w.1),
              ∑ ω : (∀ v, α v), if ∀ w : Z, ω w.1 = z w then p ω else 0 :=
            (fintype_sum_eq_escg _ Pi.instFintype _).trans
              (Finset.sum_congr rfl fun z _ ↦ hterm z)
        _ = ∑ ω : (∀ v, α v), ∑ z : (∀ w : Z, α w.1),
              if ∀ w : Z, ω w.1 = z w then p ω else 0 := Finset.sum_comm
        _ = ∑ ω : (∀ v, α v), p ω := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [Finset.sum_eq_single (fun w : Z ↦ ω w.1)]
            · simp
            · intro z _ hne
              exact ite_eq_right_iff.mpr fun h ↦ (hne (funext fun w ↦ (h w).symm)).elim
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        _ = 1 := (isProbDist_bayesianJointDist hD hK).sum_eq_one
    · rw [ite_eq_right hba]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnum : (∑ ω : (∀ v, α v),
            if ω x₀ = a₀ ∧ ω x₀ = b₀ ∧ ∀ w : Z, ω w.1 = z w then p ω else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hba (h.2.1.symm.trans h.1)).elim
      rw [hnum, zero_div, zero_mul]
  exact hlhs.trans hrhs.symm

/-- In any digraph `D` (in particular, any acyclic causal DAG), if `x₀ ≠ y₀`, all parents
`D.inNeighborSet x₀` belong to `Z`, and `Z` is disjoint from `D.descendantSet {x₀}`, then `Z`
satisfies Pearl's graphical back-door criterion `D.IsBackDoorSet {x₀} {y₀} Z`. -/
theorem isBackDoorSet_of_inNeighborSet_subset {U : Type*} {D : Digraph U}
    {x₀ y₀ : U} (hne : x₀ ≠ y₀) {Z : Set U} (hin : D.inNeighborSet x₀ ⊆ Z)
    (hdisj : Disjoint Z (D.descendantSet {x₀})) : D.IsBackDoorSet {x₀} {y₀} Z := by
  refine ⟨hdisj, ?_⟩
  rintro ⟨a, ha, b, hb, w, hw⟩
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  cases w with
  | nil => exact hne rfl
  | consFwd h _ => exact ((Digraph.deleteOutEdges_adj D {a} a _).mp h).1 rfl
  | consBwd h rest =>
    have hadj : D.Adj _ a := ((Digraph.deleteOutEdges_adj D {a} _ a).mp h).2
    exact hw.2.start_notMem (hin (Digraph.mem_inNeighborSet_iff.mpr hadj))

/-- Soundness of the backdoor criterion over candidate FTCGs for any finite set `Z` avoiding
`(x, t - γ)` (covering both `(x, t - γ) ≠ (y, t)` and the self-intervention case `x = y`,
`γ = 0`). -/
theorem isValidAdjustmentSetOver_of_isBackdoorOverCandidates {V : Type*}
    {P_cand : FTCG V → Prop} {x y : V} {t : ℤ} {γ : ℕ} {Z : Finset (V × ℤ)}
    (hbd : IsBackdoorOverCandidates P_cand x y t γ (Z : Set (V × ℤ)))
    (hxZ : (x, t - (γ : ℤ)) ∉ Z) :
    IsValidAdjustmentSetOver.{u} P_cand x y t γ Z ∧ IsDoFreeIdentifiable.{u} P_cand x y t γ := by
  classical
  by_cases hne : (x, t - (γ : ℤ)) ≠ (y, t)
  · exact backdoor_over_candidates_sound hne hbd
  · push Not at hne
    have hval : IsValidAdjustmentSetOver.{u} P_cand x y t γ Z := by
      rw [isValidAdjustmentSetOver_def]
      intro α _ _ a₀ b₀ S _ _ _ Gf hGf K hK hpos hxS hyS
      obtain ⟨hxy, ht⟩ := Prod.ext_iff.mp hne
      subst hxy
      have hγ : γ = 0 := by omega
      subst hγ
      have hxZ_S : (⟨(x, t - (0 : ℕ)), hxS⟩ : S) ∉ Subtype.val ⁻¹' (Z : Set (V × ℤ)) := hxZ
      have hxy_S : (⟨(x, t - (0 : ℕ)), hxS⟩ : S) = ⟨((x, t - (0 : ℕ)).1, t), hyS⟩ :=
        Subtype.ext (Prod.ext rfl (sub_zero t))
      exact interventional_eq_backdoorAdjustmentSum_self (Gf.acyclic.induce _) hK hpos
        (hxy := hxy_S) hxZ_S a₀ b₀
    exact ⟨hval, isDoFreeIdentifiable_of_isValidAdjustmentSetOver hval⟩

end SelfAndGeneralSoundness

section ESCGAdjustmentSet

variable {V : Type*} [Fintype V]

/-- The explicit ESCG backdoor adjustment set $\mathcal{B}_\gamma$: all lagged variables
`(z, t - γ - ℓ)` for `1 ≤ ℓ ≤ γmax` where `(z, false) → (x, true)` in `Ge`, together with all
instantaneous parents `(z, t - γ)` where `(z, true) → (x, true)` in `Ge`. -/
noncomputable def adjustmentSetB (Ge : Digraph (V × Bool)) (γmax : ℕ) (x : V) (t : ℤ)
    (γ : ℕ) : Finset (V × ℤ) := by
  classical
  exact ((Finset.univ.filter fun z : V ↦ Ge.Adj (z, false) (x, true)).biUnion fun z ↦
      (Finset.Icc (1 : ℕ) γmax).image fun ℓ : ℕ ↦ (z, t - (γ : ℤ) - (ℓ : ℤ))) ∪
    ((Finset.univ.filter fun z : V ↦ Ge.Adj (z, true) (x, true)).image fun z ↦
      (z, t - (γ : ℤ)))

/-- Definitional unfolding of `adjustmentSetB`. -/
theorem adjustmentSetB_def (Ge : Digraph (V × Bool)) (γmax : ℕ) (x : V) (t : ℤ) (γ : ℕ) :
    adjustmentSetB Ge γmax x t γ = by
      classical
      exact ((Finset.univ.filter fun z : V ↦ Ge.Adj (z, false) (x, true)).biUnion fun z ↦
          (Finset.Icc (1 : ℕ) γmax).image fun ℓ : ℕ ↦ (z, t - (γ : ℤ) - (ℓ : ℤ))) ∪
        ((Finset.univ.filter fun z : V ↦ Ge.Adj (z, true) (x, true)).image fun z ↦
          (z, t - (γ : ℤ))) := by rfl

/-- Membership characterization for `adjustmentSetB`. -/
@[simp, grind =] theorem mem_adjustmentSetB_iff {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {x : V} {t : ℤ} {γ : ℕ} {p : V × ℤ} :
    p ∈ adjustmentSetB Ge γmax x t γ ↔
      (Ge.Adj (p.1, false) (x, true) ∧
        ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ γmax ∧ p.2 = t - (γ : ℤ) - (ℓ : ℤ)) ∨
      (Ge.Adj (p.1, true) (x, true) ∧ p.2 = t - (γ : ℤ)) := by
  classical
  rw [adjustmentSetB_def]
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro (⟨z, hz, ℓ, h12, hpeq⟩ | ⟨z, hz, hpeq⟩)
    · rw [Finset.mem_Icc] at h12
      have hp1 : p.1 = z := by rw [← hpeq]
      have hp2 : p.2 = t - (γ : ℤ) - (ℓ : ℤ) := by rw [← hpeq]
      exact .inl ⟨hp1 ▸ hz, ℓ, h12.1, h12.2, hp2⟩
    · have hp1 : p.1 = z := by rw [← hpeq]
      have hp2 : p.2 = t - (γ : ℤ) := by rw [← hpeq]
      exact .inr ⟨hp1 ▸ hz, hp2⟩
  · rintro (⟨hz, ℓ, h1, h2, hp2⟩ | ⟨hz, hp2⟩)
    · exact .inl ⟨p.1, hz, ℓ, Finset.mem_Icc.mpr ⟨h1, h2⟩, Prod.ext rfl hp2.symm⟩
    · exact .inr ⟨p.1, hz, Prod.ext rfl hp2.symm⟩

/-- Whenever `(x, true)` has no self-loop in `Ge`, `(x, t - γ)` is not in `adjustmentSetB`. -/
theorem notMem_adjustmentSetB_self {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {x : V} {t : ℤ} {γ : ℕ} (hloop : ¬ Ge.Adj (x, true) (x, true)) :
    (x, t - (γ : ℤ)) ∉ adjustmentSetB Ge γmax x t γ := by
  rw [mem_adjustmentSetB_iff]
  rintro (⟨_, ℓ, h1, _, h2⟩ | ⟨hself, _⟩)
  · omega
  · exact hloop hself

/-- In any candidate FTCG `Gf` for `(Ge, γmax)`, every parent of `(x, t - γ)` lies in
`adjustmentSetB Ge γmax x t γ`. -/
theorem inNeighborSet_subset_adjustmentSetB {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {Gf : FTCG V} (hGf : IsCandidateFTCGOfESCG Ge γmax Gf) (x : V) (t : ℤ) (γ : ℕ) :
    Gf.graph.inNeighborSet (x, t - (γ : ℤ)) ⊆ (adjustmentSetB Ge γmax x t γ : Set (V × ℤ)) := by
  intro p hp
  rw [isCandidateFTCGOfESCG_iff] at hGf
  rcases hGf with ⟨rfl, rfl⟩
  obtain ⟨ℓ, hℓ_le, htime, hadj⟩ := Gf.exists_lag_of_adj (Digraph.mem_inNeighborSet_iff.mp hp)
  rw [Finset.mem_coe, mem_adjustmentSetB_iff]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · refine .inr ⟨(derivedESCG_adj_true_true Gf p.1 x).mpr (by simpa using hadj), ?_⟩
    omega
  · refine .inl ⟨(derivedESCG_adj_false_true Gf p.1 x).mpr ⟨ℓ, hpos, hℓ_le, hadj⟩,
      ℓ, hpos, hℓ_le, ?_⟩
    omega

/-- In any candidate FTCG `Gf` for `(Ge, γmax)`, `adjustmentSetB Ge γmax x t γ` contains no
descendant of `(x, t - γ)`. -/
theorem disjoint_adjustmentSetB_descendantSet {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {Gf : FTCG V} (hGf : IsCandidateFTCGOfESCG Ge γmax Gf) (x : V) (t : ℤ) (γ : ℕ) :
    Disjoint (adjustmentSetB Ge γmax x t γ : Set (V × ℤ))
      (Gf.graph.descendantSet {(x, t - (γ : ℤ))}) := by
  rw [isCandidateFTCGOfESCG_iff] at hGf
  rcases hGf with ⟨rfl, rfl⟩
  rw [Set.disjoint_left]
  rintro ⟨z, s⟩ hz ⟨w, hw, hreach⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  have hle : t - (γ : ℤ) ≤ s := Gf.reachable_temporal hreach
  rw [Finset.mem_coe, mem_adjustmentSetB_iff] at hz
  rcases hz with ⟨_, ℓ, h1, _, hs⟩ | ⟨hadj, hs⟩
  · dsimp only at hs; omega
  · dsimp only at hs; subst hs
    have h0 : Gf.graph.Adj (z, 0) (x, 0) := (derivedESCG_adj_true_true Gf z x).mp hadj
    have hshift : Gf.graph.Adj (z, t - (γ : ℤ)) (x, t - (γ : ℤ)) := by
      simpa using (Gf.time_consistent (u := z) (v := x) (t₁ := 0) (t₂ := 0)
        (δ := t - (γ : ℤ))).mp h0
    exact Gf.acyclic (x, t - (γ : ℤ)) (TransGen.tail' hreach hshift)

end ESCGAdjustmentSet

section ESCGIdentifiabilityTheorems

universe u

/-- When `(x, t - γ) ≠ (y, t)`, `adjustmentSetB Ge γmax x t γ` satisfies the backdoor criterion
over all candidate FTCGs of `(Ge, γmax)`. -/
theorem escg_adjustmentSetB_isBackdoorOverCandidates {V : Type*} [Fintype V]
    {Ge : Digraph (V × Bool)} {γmax : ℕ} {x y : V} {t : ℤ} {γ : ℕ}
    (hne : (x, t - (γ : ℤ)) ≠ (y, t)) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfESCG Ge γmax) x y t γ
      (adjustmentSetB Ge γmax x t γ : Set (V × ℤ)) := by
  rw [isBackdoorOverCandidates_iff]
  exact fun _ hGf ↦ isBackDoorSet_of_inNeighborSet_subset hne
    (inNeighborSet_subset_adjustmentSetB hGf x t γ)
    (disjoint_adjustmentSetB_descendantSet hGf x t γ)

/-- Universal identifiability in ESCGs: for any extended summary causal graph `Ge`, maximal lag
`γmax`, series `x, y : V`, time `t : ℤ`, and lag `γ : ℕ`, `adjustmentSetB Ge γmax x t γ` is a
valid adjustment set over all candidate FTCGs and the total effect `P(y_t | do(x_{t-γ}))` is
do-free identifiable. -/
theorem escg_identifiable {V : Type*} [Fintype V] (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (x y : V) (t : ℤ) (γ : ℕ) :
    IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ
        (adjustmentSetB Ge γmax x t γ) ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ := by
  by_cases hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf
  · obtain ⟨Gf, hGf⟩ := hcand
    have hGf' := isCandidateFTCGOfESCG_iff.mp hGf
    have hloop : ¬ Ge.Adj (x, true) (x, true) := by
      intro h
      exact Gf.acyclic.isLoopless (x, 0) ((derivedESCG_adj_true_true Gf x x).mp (hGf'.2 ▸ h))
    have hxZ : (x, t - (γ : ℤ)) ∉ adjustmentSetB Ge γmax x t γ :=
      notMem_adjustmentSetB_self hloop
    by_cases hne : (x, t - (γ : ℤ)) ≠ (y, t)
    · exact isValidAdjustmentSetOver_of_isBackdoorOverCandidates
        (escg_adjustmentSetB_isBackdoorOverCandidates hne) hxZ
    · push Not at hne
      have hval : IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ
          (adjustmentSetB Ge γmax x t γ) := by
        rw [isValidAdjustmentSetOver_def]
        intro α _ _ a₀ b₀ S _ _ _ Gf' hGf' K hK hpos hxS hyS
        obtain ⟨hxy, ht⟩ := Prod.ext_iff.mp hne
        subst hxy
        have hγ : γ = 0 := by omega
        subst hγ
        have hxZ_S : (⟨(x, t - (0 : ℕ)), hxS⟩ : S) ∉
            Subtype.val ⁻¹' (adjustmentSetB Ge γmax x t 0 : Set (V × ℤ)) := hxZ
        have hxy_S : (⟨(x, t - (0 : ℕ)), hxS⟩ : S) = ⟨((x, t - (0 : ℕ)).1, t), hyS⟩ :=
          Subtype.ext (Prod.ext rfl (sub_zero t))
        exact interventional_eq_backdoorAdjustmentSum_self
          (Gf'.acyclic.induce _) hK hpos (hxy := hxy_S) hxZ_S a₀ b₀
      exact ⟨hval, isDoFreeIdentifiable_of_isValidAdjustmentSetOver hval⟩
  · have hval : IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ
        (adjustmentSetB Ge γmax x t γ) := by
      rw [isValidAdjustmentSetOver_def]
      exact fun _ _ _ _ _ _ _ _ _ Gf hGf ↦ (hcand ⟨Gf, hGf⟩).elim
    exact ⟨hval, isDoFreeIdentifiable_of_isValidAdjustmentSetOver hval⟩

/-- If `x` is not an ancestor of `y` in `derivedSCGOfESCG Ge`, then `(y, t)` is not a descendant
of `(x, t - γ)` in any candidate FTCG `Gf` for `(Ge, γmax)`. -/
theorem escg_nonAncestor_notMem_descendantSet {V : Type*} {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {x y : V} (hnanc : ¬ ReflTransGen (derivedSCGOfESCG Ge).Adj x y) (t : ℤ) (γ : ℕ) :
    ∀ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf →
      (y, t) ∉ Gf.graph.descendantSet {(x, t - (γ : ℤ))} := by
  intro Gf hGf ⟨z, hz, hreach⟩
  rw [isCandidateFTCGOfESCG_iff] at hGf
  rcases hGf with ⟨_, rfl⟩
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have hscg := Gf.descendant_proj hreach
  rw [← derivedSCGOfESCG_derivedESCG Gf] at hscg
  exact hnanc hscg

/-- If `x` is not an ancestor of `y` in `derivedSCGOfESCG Ge`, then in every candidate FTCG `Gf`,
the interventional marginal of `y_t` under `do(x_{t-γ} = a₀)` equals its observational marginal
and the total effect is do-free identifiable. -/
theorem escg_nonAncestor_interventional_eq {V : Type*} {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {x y : V} (hnanc : ¬ ReflTransGen (derivedSCGOfESCG Ge).Adj x y) (t : ℤ) (γ : ℕ)
    (α : V → Type u) [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    (a₀ : α x) (b₀ : α y) (S : Finset (V × ℤ))
    (Gf : FTCG V) (hGf : IsCandidateFTCGOfESCG Ge γmax Gf)
    (K : ∀ s : S,
        (∀ w : (Gf.graph.induce (S : Set (V × ℤ))).inNeighborSet s, α w.1.1.1) → α s.1.1 → ℝ)
    (hK : IsCondProbTableFamily (α := fun s : S ↦ α s.1.1)
      (Gf.graph.induce (S : Set (V × ℤ))) K)
    (hxS : (x, t - (γ : ℤ)) ∈ S) (hyS : (y, t) ∈ S) :
    cylinderMarginal
        (interventionalJointDist (α := fun s : S ↦ α s.1.1)
          (Gf.graph.induce (S : Set (V × ℤ))) K ⟨(x, t - (γ : ℤ)), hxS⟩ a₀)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) =
      cylinderMarginal
        (bayesianJointDist (α := fun s : S ↦ α s.1.1) (Gf.graph.induce (S : Set (V × ℤ))) K)
        {⟨(y, t), hyS⟩} (singletonConfig ⟨(y, t), hyS⟩ b₀) :=
  interventional_eq_observational_of_forall_nonDescendant
    (escg_nonAncestor_notMem_descendantSet hnanc t γ) α a₀ b₀ S Gf hGf K hK hxS hyS

/-- If `x` is not an ancestor of `y` in `derivedSCGOfESCG Ge`, the total effect is do-free
identifiable over all candidate FTCGs of `(Ge, γmax)`. -/
theorem escg_nonAncestor_isDoFreeIdentifiable {V : Type*} {Ge : Digraph (V × Bool)} {γmax : ℕ}
    {x y : V} (hnanc : ¬ ReflTransGen (derivedSCGOfESCG Ge).Adj x y) (t : ℤ) (γ : ℕ) :
    IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ :=
  nonDescendant_isDoFreeIdentifiable (escg_nonAncestor_notMem_descendantSet hnanc t γ)

end ESCGIdentifiabilityTheorems

section DensestCandidateFTCG

universe u

variable {V : Type*}

private lemma densest_transGen_dichotomy {Ge : Digraph (V × Bool)} {γmax : ℕ} :
    ∀ {a b : V × ℤ},
      TransGen (fun p q : V × ℤ ↦
        (p.2 = q.2 ∧ Ge.Adj (p.1, true) (q.1, true)) ∨
          (p.2 < q.2 ∧ q.2 - p.2 ≤ (γmax : ℤ) ∧ Ge.Adj (p.1, false) (q.1, true))) a b →
      a.2 < b.2 ∨ (a.2 = b.2 ∧ TransGen Ge.Adj (a.1, true) (b.1, true)) := by
  intro a b h
  induction h with
  | single hstep =>
    rcases hstep with ⟨heq, hadj⟩ | ⟨hlt, _⟩
    exacts [.inr ⟨heq, .single hadj⟩, .inl hlt]
  | tail _ hstep ih =>
    rcases ih with hlt | ⟨heq, htr⟩
    · rcases hstep with ⟨heq', _⟩ | ⟨hlt', _⟩
      exacts [.inl (heq' ▸ hlt), .inl (hlt.trans hlt')]
    · rcases hstep with ⟨heq', hadj'⟩ | ⟨hlt', _⟩
      exacts [.inr ⟨heq.trans heq', htr.tail hadj'⟩, .inl (heq ▸ hlt')]

/-- The densest candidate full-time causal graph associated to a realizable `(Ge, γmax)`:
`(u, t₁) → (v, t₂)` holds iff either `t₁ = t₂` and `Ge.Adj (u, true) (v, true)` or
`t₁ < t₂`, `t₂ - t₁ ≤ γmax`, and `Ge.Adj (u, false) (v, true)`. -/
def densestCandidateFTCG (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) : FTCG V where
  graph := ⟨fun a b ↦ (a.2 = b.2 ∧ Ge.Adj (a.1, true) (b.1, true)) ∨
    (a.2 < b.2 ∧ b.2 - a.2 ≤ (γmax : ℤ) ∧ Ge.Adj (a.1, false) (b.1, true))⟩
  maxLag := γmax
  acyclic := by
    intro v hv
    rcases densest_transGen_dichotomy hv with hlt | ⟨_, htr⟩
    · exact lt_irrefl _ hlt
    · obtain ⟨Gf, hGf⟩ := hcand
      rw [isCandidateFTCGOfESCG_iff] at hGf
      rcases hGf with ⟨_, rfl⟩
      exact derivedESCG_isAcyclic Gf (v.1, true) htr
  temporal_priority := by
    rintro u v t₁ t₂ (⟨h, _⟩ | ⟨h, _⟩)
    exacts [h.le, h.le]
  lag_le := by
    rintro u v t₁ t₂ (⟨h, _⟩ | ⟨_, h, _⟩)
    · omega
    · exact h
  time_consistent := by
    intro u v t₁ t₂ δ
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact .inl ⟨by omega, h2⟩
    · exact .inr ⟨by omega, by omega, h3⟩
    · exact .inl ⟨by omega, h2⟩
    · exact .inr ⟨by omega, by omega, h3⟩

/-- Definitional unfolding of `densestCandidateFTCG`. -/
theorem densestCandidateFTCG_def (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) :
    (densestCandidateFTCG Ge γmax hcand).graph =
      ⟨fun a b ↦ (a.2 = b.2 ∧ Ge.Adj (a.1, true) (b.1, true)) ∨
        (a.2 < b.2 ∧ b.2 - a.2 ≤ (γmax : ℤ) ∧ Ge.Adj (a.1, false) (b.1, true))⟩ := by rfl

/-- Adjacency characterization for `densestCandidateFTCG`. -/
@[simp, grind =] theorem densestCandidateFTCG_adj (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) (a b : V × ℤ) :
    (densestCandidateFTCG Ge γmax hcand).graph.Adj a b ↔
      (a.2 = b.2 ∧ Ge.Adj (a.1, true) (b.1, true)) ∨
        (a.2 < b.2 ∧ b.2 - a.2 ≤ (γmax : ℤ) ∧ Ge.Adj (a.1, false) (b.1, true)) := by rfl

/-- Maximal lag of `densestCandidateFTCG` is `γmax`. -/
@[simp, grind =] theorem densestCandidateFTCG_maxLag (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) :
    (densestCandidateFTCG Ge γmax hcand).maxLag = γmax := by rfl

/-- `densestCandidateFTCG Ge γmax hcand` is itself a candidate FTCG for `(Ge, γmax)`. -/
theorem densestCandidateFTCG_isCandidate (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) :
    IsCandidateFTCGOfESCG Ge γmax (densestCandidateFTCG Ge γmax hcand) := by
  rw [isCandidateFTCGOfESCG_iff]
  refine ⟨densestCandidateFTCG_maxLag Ge γmax hcand, ?_⟩
  obtain ⟨Gf, hGf⟩ := hcand
  rw [isCandidateFTCGOfESCG_iff] at hGf
  rcases hGf with ⟨rfl, rfl⟩
  ext a b
  rw [derivedESCG_adj]
  constructor
  · rintro (⟨ha, hb, hadj⟩ | ⟨ha, hb, ℓ, hpos, hle, hadj⟩)
    · rw [densestCandidateFTCG_adj] at hadj
      rcases hadj with ⟨_, h⟩ | ⟨hlt, _⟩
      · exact (derivedESCG_adj _ a b).mpr (.inl ⟨ha, hb, (derivedESCG_adj_true_true _ _ _).mp h⟩)
      · exact absurd hlt (lt_irrefl _)
    · rw [densestCandidateFTCG_adj] at hadj
      rcases hadj with ⟨heq, _⟩ | ⟨_, _, h⟩
      · omega
      · obtain ⟨ℓ', hpos', hle', hadj'⟩ := (derivedESCG_adj_false_true Gf a.1 b.1).mp h
        exact (derivedESCG_adj _ a b).mpr (.inr ⟨ha, hb, ℓ', hpos', hle', hadj'⟩)
  · intro hab
    rcases (derivedESCG_adj Gf a b).mp hab with
      ⟨ha, hb, hadj⟩ | ⟨ha, hb, ℓ, hpos, hle, hadj⟩
    · refine .inl ⟨ha, hb, (densestCandidateFTCG_adj _ _ _ _ _).mpr (.inl ⟨rfl, ?_⟩)⟩
      exact (derivedESCG_adj_true_true Gf a.1 b.1).mpr hadj
    · refine .inr ⟨ha, hb, ℓ, hpos, hle, (densestCandidateFTCG_adj _ _ _ _ _).mpr (.inr ?_)⟩
      refine ⟨by omega, by omega, (derivedESCG_adj_false_true Gf a.1 b.1).mpr ⟨ℓ, hpos, hle, hadj⟩⟩

/-- Every candidate FTCG for `(Ge, γmax)` is a spanning subdigraph of
`densestCandidateFTCG Ge γmax hcand`. -/
theorem graph_le_densestCandidateFTCG (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf) :
    ∀ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf →
      Gf.graph ≤ (densestCandidateFTCG Ge γmax hcand).graph := by
  intro Gf hGf a b hab
  rw [isCandidateFTCGOfESCG_iff] at hGf
  rcases hGf with ⟨rfl, rfl⟩
  obtain ⟨ℓ, hℓ_le, htime, hadj⟩ := Gf.exists_lag_of_adj hab
  rw [densestCandidateFTCG_adj]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · exact .inl ⟨by omega, (derivedESCG_adj_true_true Gf a.1 b.1).mpr (by simpa using hadj)⟩
  · exact .inr ⟨by omega, by omega, (derivedESCG_adj_false_true Gf a.1 b.1).mpr
      ⟨ℓ, hpos, hℓ_le, hadj⟩⟩

/-- Backdoor soundness on the densest candidate FTCG: any finite set `Z` satisfying
`IsBackDoorSet {(x, t - γ)} {(y, t)} (Z : Set (V × ℤ))` in `densestCandidateFTCG Ge γmax hcand`
(with `(x, t - γ) ≠ (y, t)`) satisfies the backdoor criterion over all candidate FTCGs, is a
valid adjustment set, and yields do-free identifiability. -/
theorem escg_backdoor_of_densest_sound (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf)
    {x y : V} {t : ℤ} {γ : ℕ} (hne : (x, t - (γ : ℤ)) ≠ (y, t)) {Z : Finset (V × ℤ)}
    (hbd : (densestCandidateFTCG Ge γmax hcand).graph.IsBackDoorSet
      {(x, t - (γ : ℤ))} {(y, t)} (Z : Set (V × ℤ))) :
    IsBackdoorOverCandidates (IsCandidateFTCGOfESCG Ge γmax) x y t γ (Z : Set (V × ℤ)) ∧
      IsValidAdjustmentSetOver.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ Z ∧
      IsDoFreeIdentifiable.{u} (IsCandidateFTCGOfESCG Ge γmax) x y t γ := by
  have hcand_bd : IsBackdoorOverCandidates (IsCandidateFTCGOfESCG Ge γmax) x y t γ
      (Z : Set (V × ℤ)) :=
    isBackdoorOverCandidates_iff.mpr fun Gf hGf ↦
      hbd.anti (graph_le_densestCandidateFTCG Ge γmax hcand Gf hGf)
  exact ⟨hcand_bd, backdoor_over_candidates_sound hne hcand_bd⟩

/-- When `(x, t - γ) ≠ (y, t)`, `adjustmentSetB Ge γmax x t γ` satisfies the standard backdoor
criterion on `densestCandidateFTCG Ge γmax hcand`. -/
theorem adjustmentSetB_isBackDoorSet_densest [Fintype V] (Ge : Digraph (V × Bool)) (γmax : ℕ)
    (hcand : ∃ Gf : FTCG V, IsCandidateFTCGOfESCG Ge γmax Gf)
    {x y : V} {t : ℤ} {γ : ℕ} (hne : (x, t - (γ : ℤ)) ≠ (y, t)) :
    (densestCandidateFTCG Ge γmax hcand).graph.IsBackDoorSet
      {(x, t - (γ : ℤ))} {(y, t)} (adjustmentSetB Ge γmax x t γ : Set (V × ℤ)) :=
  (isBackdoorOverCandidates_iff.mp (escg_adjustmentSetB_isBackdoorOverCandidates hne))
    (densestCandidateFTCG Ge γmax hcand) (densestCandidateFTCG_isCandidate Ge γmax hcand)

end DensestCandidateFTCG

section Witness

/-- Non-vacuity witness on `derivedESCG exampleTwoSeriesFTCG`: for `P(1_0 | do(0_0))`,
`adjustmentSetB` equals `{(1, -1)}`, the densest candidate FTCG is realized by
`exampleTwoSeriesFTCG`, and both `{(1, -1)}` and the smaller set `∅` are backdoor admissible on
the densest candidate FTCG and valid do-free adjustment sets over all candidate FTCGs. -/
theorem exampleTwoSeriesESCG_identifiability_witness :
    let Ge := derivedESCG exampleTwoSeriesFTCG
    let hcand : ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfESCG Ge 1 Gf :=
      ⟨exampleTwoSeriesFTCG, isCandidateFTCGOfESCG_iff.mpr ⟨exampleTwoSeriesFTCG_maxLag, rfl⟩⟩
    adjustmentSetB Ge 1 0 0 0 = {(1, -1)} ∧
      IsCandidateFTCGOfESCG Ge 1 (densestCandidateFTCG Ge 1 hcand) ∧
      (densestCandidateFTCG Ge 1 hcand).graph.IsBackDoorSet {(0, 0)} {(1, 0)}
        (adjustmentSetB Ge 1 0 0 0 : Set (Fin 2 × ℤ)) ∧
      (densestCandidateFTCG Ge 1 hcand).graph.IsBackDoorSet {(0, 0)} {(1, 0)} ∅ ∧
      IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfESCG Ge 1) 0 1 0 0 {(1, -1)} ∧
      IsValidAdjustmentSetOver.{0} (IsCandidateFTCGOfESCG Ge 1) 0 1 0 0 ∅ ∧
      IsDoFreeIdentifiable.{0} (IsCandidateFTCGOfESCG Ge 1) 0 1 0 0 := by
  let Ge := derivedESCG exampleTwoSeriesFTCG
  let hcand : ∃ Gf : FTCG (Fin 2), IsCandidateFTCGOfESCG Ge 1 Gf :=
    ⟨exampleTwoSeriesFTCG, isCandidateFTCGOfESCG_iff.mpr ⟨exampleTwoSeriesFTCG_maxLag, rfl⟩⟩
  have hB_eq : adjustmentSetB Ge 1 0 0 0 = {(1, -1)} := by
    ext ⟨z, s⟩
    simp only [mem_adjustmentSetB_iff, Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro (⟨hadj, ℓ, h1, h2, hs⟩ | ⟨hadj, _⟩)
      · have hℓ : ℓ = 1 := by omega
        subst hℓ
        obtain ⟨ℓ', _, _, hex⟩ := (derivedESCG_adj_false_true exampleTwoSeriesFTCG z 0).mp hadj
        rw [exampleTwoSeriesFTCG_adj] at hex
        rcases hex with ⟨_, h01, _⟩ | ⟨hz1, _, _⟩
        · exact absurd h01 (by decide)
        · exact ⟨hz1, by omega⟩
      · have hex := (derivedESCG_adj_true_true exampleTwoSeriesFTCG z 0).mp hadj
        rw [exampleTwoSeriesFTCG_adj] at hex
        rcases hex with ⟨_, h01, _⟩ | ⟨_, _, ht⟩
        · exact absurd h01 (by decide)
        · omega
    · rintro ⟨rfl, rfl⟩
      refine .inl ⟨(derivedESCG_adj_false_true exampleTwoSeriesFTCG 1 0).mpr
        ⟨1, Nat.zero_lt_one, exampleTwoSeriesFTCG_maxLag ▸ le_rfl,
          (exampleTwoSeriesFTCG_adj _ _).mpr (.inr ⟨rfl, rfl, by simp⟩)⟩,
        1, le_rfl, le_rfl, by omega⟩
  have hdens_eq : (densestCandidateFTCG Ge 1 hcand).graph = exampleTwoSeriesFTCG.graph := by
    ext ⟨u, t₁⟩ ⟨v, t₂⟩
    rw [densestCandidateFTCG_adj, exampleTwoSeriesFTCG_adj]
    constructor
    · rintro (⟨rfl, hadj⟩ | ⟨hlt, hle, hadj⟩)
      · have hex := (derivedESCG_adj_true_true exampleTwoSeriesFTCG u v).mp hadj
        rw [exampleTwoSeriesFTCG_adj] at hex
        rcases hex with ⟨hu, hv, _⟩ | ⟨_, _, ht⟩
        · exact .inl ⟨hu, hv, rfl⟩
        · omega
      · obtain ⟨ℓ, hpos, hℓ1, hex⟩ := (derivedESCG_adj_false_true exampleTwoSeriesFTCG u v).mp hadj
        rw [exampleTwoSeriesFTCG_maxLag] at hℓ1
        have hℓ : ℓ = 1 := by omega
        subst hℓ
        rw [exampleTwoSeriesFTCG_adj] at hex
        rcases hex with ⟨_, _, ht⟩ | ⟨hu, hv, _⟩
        · omega
        · exact .inr ⟨hu, hv, by omega⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact .inl ⟨rfl, (derivedESCG_adj_true_true exampleTwoSeriesFTCG 0 1).mpr
          ((exampleTwoSeriesFTCG_adj _ _).mpr (.inl ⟨rfl, rfl, rfl⟩))⟩
      · exact .inr ⟨by omega, by omega, (derivedESCG_adj_false_true exampleTwoSeriesFTCG 1 0).mpr
          ⟨1, Nat.zero_lt_one, exampleTwoSeriesFTCG_maxLag ▸ le_rfl,
            (exampleTwoSeriesFTCG_adj _ _).mpr (.inr ⟨rfl, rfl, by simp⟩)⟩⟩
  have hbd_empty_orig : exampleTwoSeriesFTCG.graph.IsBackDoorSet {(0, 0)} {(1, 0)} ∅ :=
    (isBackdoorOverCandidates_iff.mp exampleTwoSeriesFTCG_backdoor_witness.1)
      exampleTwoSeriesFTCG rfl
  have hbd_empty_dens :
      (densestCandidateFTCG Ge 1 hcand).graph.IsBackDoorSet {(0, 0)} {(1, 0)} ∅ := by
    simpa [hdens_eq] using hbd_empty_orig
  have hbd_B := adjustmentSetB_isBackDoorSet_densest Ge 1 hcand (x := 0) (y := 1) (t := 0) (γ := 0)
    (by decide)
  obtain ⟨_, hval_B, hid⟩ := escg_backdoor_of_densest_sound Ge 1 hcand (by decide) hbd_B
  obtain ⟨_, hval_0, _⟩ := escg_backdoor_of_densest_sound Ge 1 hcand
    (x := 0) (y := 1) (t := 0) (γ := 0) (Z := (∅ : Finset (Fin 2 × ℤ)))
    (by decide) (by simpa using hbd_empty_dens)
  rw [hB_eq] at hval_B
  exact ⟨hB_eq, densestCandidateFTCG_isCandidate Ge 1 hcand, by simpa using hbd_B, hbd_empty_dens,
    hval_B, hval_0, hid⟩

end Witness

end Papers.arxiv_2310_14691
