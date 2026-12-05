module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "View-Based
   Axiomatic Reasoning for PSO (Extended Version)", arXiv:2301.07967,
   https://arxiv.org/abs/2301.07967. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07967.Defs

/-!
# Axiomatic Reasoning Lemmas

This module proves the core properties of view-preserving simulations (`β`), `β`-stability of the
view-based assertions (Definition `def:assertions` and Section 5), the paper's three axiomatic
stability lemmas (`lem:overapprox`, `lem:fencestable`, `lem:readstable`), the local register
substitution rule (`eq:subs-rd`), and derived view-based Hoare reasoning rules used in Section 5 of
Lara Bargmann and Heike Wehrheim, *View-Based Axiomatic Reasoning for PSO (Extended Version)*
(`arXiv:2301.07967`).

## Main results

- `vps_isVpsCandidate`, `le_vps_of_isVpsCandidate`, `vps_refl`, `vps_trans`: characterization of
  the greatest view-preserving simulation `β` (Definition `def:beta`).
- `betaStable_impossibleVal`, `betaStable_definiteVal`, `betaStable_maxView`,
  `betaStable_syncedVal`, `betaStable_condObs`: `β`-stability of all view-based assertions
  (`main.tex:451,735`).
- `wlp_T_of_wlp_interf`: Lemma `lem:overapprox` (`main.tex:453-456`).
- `wlp_T_fence_of_betaStable`: Lemma `lem:fencestable` (`main.tex:508-510`).
- `wlp_T_rd_of_betaStable`: Lemma `lem:readstable` (`main.tex:514-516`).
- `local_subs_rd`: local register substitution rule `eq:subs-rd` (`main.tex:553`).
-/

public section

namespace Papers.arxiv_2301_07967

universe u v w z

section VpsProperties

variable {Tid : Type u} {ActT : Type v} {State : Type w}
  {ts : TransitionSystem Tid ActT State} {vmax : Tid → ActT → Set State}

/-- `β = vps ts vmax` itself satisfies both conditions of Definition `def:beta` (`eqn:vps1`,
`eqn:vps2`). -/
theorem vps_isVpsCandidate : IsVpsCandidate ts vmax (vps ts vmax) where
  semiComm t a := by
    rintro σ σ₂ ⟨σ₁, hβ, hT⟩
    obtain ⟨R, hR, hR1⟩ := (vps_iff ts vmax σ σ₁).mp hβ
    obtain ⟨τ, hT', hR2⟩ := hR.semiComm t a σ σ₂ ⟨σ₁, hR1, hT⟩
    exact ⟨τ, hT', (vps_iff ts vmax τ σ₂).mpr ⟨R, hR, hR2⟩⟩
  preservesVmax t a := by
    intro σ hσ
    rw [mem_wlp_iff]
    intro σ' hβ
    obtain ⟨R, hR, hR1⟩ := (vps_iff ts vmax σ σ').mp hβ
    exact (mem_wlp_iff.mp (hR.preservesVmax t a hσ)) σ' hR1

/-- Every relation satisfying Definition `def:beta` is contained in `vps ts vmax` (maximality /
weakness of `β`, `main.tex:407`). -/
theorem le_vps_of_isVpsCandidate {R : State → State → Prop} (hR : IsVpsCandidate ts vmax R) :
    R ≤ vps ts vmax :=
  fun σ σ' h ↦ (vps_iff ts vmax σ σ').mpr ⟨R, hR, h⟩

/-- Semi-commutation (`eqn:vps1`) for `β`. -/
theorem vps_semiComm (t : Tid) (a : ActT) :
    Relation.Comp (vps ts vmax) (ts.T t a) ≤ Relation.Comp (ts.T t a) (vps ts vmax) :=
  vps_isVpsCandidate.semiComm t a

/-- View maximality preservation (`eqn:vps2`) for `β`. -/
theorem vps_preserves_vmax (t : Tid) (a : ActT) :
    vmax t a ⊆ wlp (vps ts vmax) (vmax t a) :=
  vps_isVpsCandidate.preservesVmax t a

/-- The identity relation is a view-preserving simulation candidate. -/
theorem eq_isVpsCandidate : IsVpsCandidate ts vmax Eq where
  semiComm t a := by
    rintro σ σ₂ ⟨σ₁, rfl, hT⟩
    exact ⟨σ₂, hT, rfl⟩
  preservesVmax t a := by
    intro σ hσ
    rw [mem_wlp_iff]
    intro σ' hEq
    exact hEq ▸ hσ

/-- `β` is reflexive (`Eq ≤ vps ts vmax`). -/
theorem vps_refl (σ : State) : vps ts vmax σ σ :=
  le_vps_of_isVpsCandidate eq_isVpsCandidate σ σ rfl

/-- Composition of two view-preserving simulation candidates is a candidate. -/
theorem comp_isVpsCandidate {R₁ R₂ : State → State → Prop}
    (h₁ : IsVpsCandidate ts vmax R₁) (h₂ : IsVpsCandidate ts vmax R₂) :
    IsVpsCandidate ts vmax (Relation.Comp R₁ R₂) where
  semiComm t a := by
    rintro σ σ₃ ⟨σ₂, ⟨σ₁, hR1, hR2⟩, hT⟩
    obtain ⟨τ₁, hT1, hR2'⟩ := h₂.semiComm t a σ₁ σ₃ ⟨σ₂, hR2, hT⟩
    obtain ⟨τ₀, hT0, hR1'⟩ := h₁.semiComm t a σ τ₁ ⟨σ₁, hR1, hT1⟩
    exact ⟨τ₀, hT0, ⟨τ₁, hR1', hR2'⟩⟩
  preservesVmax t a := by
    intro σ hσ
    rw [mem_wlp_iff]
    rintro σ₂ ⟨σ₁, hR1, hR2⟩
    have h1 := mem_wlp_iff.mp (h₁.preservesVmax t a hσ) σ₁ hR1
    exact mem_wlp_iff.mp (h₂.preservesVmax t a h1) σ₂ hR2

/-- `β` is transitive. -/
theorem vps_trans {σ₁ σ₂ σ₃ : State}
    (h₁ : vps ts vmax σ₁ σ₂) (h₂ : vps ts vmax σ₂ σ₃) :
    vps ts vmax σ₁ σ₃ :=
  le_vps_of_isVpsCandidate (comp_isVpsCandidate vps_isVpsCandidate vps_isVpsCandidate)
    σ₁ σ₃ ⟨σ₂, h₁, h₂⟩

end VpsProperties

section BetaStability

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
  {ts : TransitionSystem Tid (Act VarG VarL Val) State}
  {vmax : Tid → Act VarG VarL Val → Set State}

/-- `Set.univ` (`true`) is `β`-stable. -/
theorem betaStable_univ : BetaStable ts vmax Set.univ := by
  rw [betaStable_iff, wlp_univ]

/-- Binary intersection preserves `β`-stability. -/
theorem betaStable_inter {P Q : Set State}
    (hP : BetaStable ts vmax P) (hQ : BetaStable ts vmax Q) :
    BetaStable ts vmax (P ∩ Q) := by
  rw [betaStable_iff] at hP hQ ⊢
  rw [← wlp_inter]
  exact Set.inter_subset_inter hP hQ

/-- Indexed intersection preserves `β`-stability. -/
theorem betaStable_iInter {ι : Sort*} {P : ι → Set State}
    (hP : ∀ i, BetaStable ts vmax (P i)) :
    BetaStable ts vmax (⋂ i, P i) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hβ
  rw [Set.mem_iInter] at hσ ⊢
  intro i
  exact mem_wlp_iff.mp ((betaStable_iff ts vmax (P i)).mp (hP i) (hσ i)) σ' hβ

/-- Binary union preserves `β`-stability. -/
theorem betaStable_union {P Q : Set State}
    (hP : BetaStable ts vmax P) (hQ : BetaStable ts vmax Q) :
    BetaStable ts vmax (P ∪ Q) := by
  rw [betaStable_iff] at hP hQ ⊢
  exact (Set.union_subset_union hP hQ).trans (wlp_union_subset _ P Q)

/-- `vmax t a` is `β`-stable (directly from `eqn:vps2`). -/
theorem betaStable_vmax (t : Tid) (a : Act VarG VarL Val) :
    BetaStable ts vmax (vmax t a) :=
  (betaStable_iff ts vmax (vmax t a)).mpr (vps_preserves_vmax t a)

/-- `wlp (ts.T t a) P` is `β`-stable whenever `P` is `β`-stable (by semi-commutation `eqn:vps1`). -/
theorem betaStable_wlp_T {P : Set State} (hP : BetaStable ts vmax P)
    (t : Tid) (a : Act VarG VarL Val) :
    BetaStable ts vmax (wlp (ts.T t a) P) := by
  rw [betaStable_iff] at hP ⊢
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ₁ hβ
  rw [mem_wlp_iff]
  intro σ₂ hT
  obtain ⟨τ, hT', hβ'⟩ := vps_semiComm (ts := ts) (vmax := vmax) t a σ σ₂ ⟨σ₁, hβ, hT⟩
  exact mem_wlp_iff.mp (hP (mem_wlp_iff.mp hσ τ hT')) σ₂ hβ'

/-- `dis (ts.T t a)` is `β`-stable. -/
theorem betaStable_dis_T (t : Tid) (a : Act VarG VarL Val) :
    BetaStable ts vmax (dis (ts.T t a)) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ₁ hβ
  rw [mem_dis_iff] at hσ ⊢
  intro σ₂ hT
  obtain ⟨τ, hT', _⟩ := vps_semiComm (ts := ts) (vmax := vmax) t a σ σ₂ ⟨σ₁, hβ, hT⟩
  exact hσ τ hT'

/-- The impossible-value assertion `[x ≉ v]_t` is `β`-stable (`main.tex:451`). -/
theorem betaStable_impossibleVal (t : Tid) (x : VarG) (v : Val) :
    BetaStable ts vmax (impossibleVal ts t x v) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ₁ hβ
  rw [mem_impossibleVal_iff] at hσ ⊢
  intro r σ₂ hT
  obtain ⟨τ, hT', _⟩ := vps_semiComm (ts := ts) (vmax := vmax) t (.rd x r v) σ σ₂ ⟨σ₁, hβ, hT⟩
  exact hσ r τ hT'

/-- The definite-value assertion `[x ≡ v]_t` is `β`-stable (`main.tex:451`). -/
theorem betaStable_definiteVal (t : Tid) (x : VarG) (v : Val) :
    BetaStable ts vmax (definiteVal ts t x v) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hβ
  rw [mem_definiteVal_iff] at hσ ⊢
  intro u hu
  exact mem_wlp_iff.mp
    ((betaStable_iff ts vmax _).mp (betaStable_impossibleVal t x u) (hσ u hu)) σ' hβ

/-- The maximal-view assertion `x_{↑ t}` is `β`-stable (`main.tex:451`). -/
theorem betaStable_maxView (t : Tid) (x : VarG) :
    BetaStable ts vmax (maxView vmax t x) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hβ
  rw [mem_maxView_iff] at hσ ⊢
  intro a ha
  exact mem_wlp_iff.mp (vps_preserves_vmax t a (hσ a ha)) σ' hβ

/-- The synced-value assertion `[x = v]_t` is `β`-stable (`main.tex:451`). -/
theorem betaStable_syncedVal (t : Tid) (x : VarG) (v : Val) :
    BetaStable ts vmax (syncedVal ts vmax t x v) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hβ
  rw [mem_syncedVal_iff] at hσ ⊢
  exact ⟨mem_wlp_iff.mp ((betaStable_iff ts vmax _).mp (betaStable_definiteVal t x v) hσ.1) σ' hβ,
    mem_wlp_iff.mp ((betaStable_iff ts vmax _).mp (betaStable_maxView t x) hσ.2) σ' hβ⟩

/-- The conditional observation assertion `⟨y = u⟩[x = v]_t` is `β`-stable (`main.tex:735`). -/
theorem betaStable_condObs (t : Tid) (y : VarG) (r : VarL) (u : Val) (x : VarG) (v : Val) :
    BetaStable ts vmax (condObs ts vmax t y r u x v) := by
  rw [betaStable_iff]
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ₁ hβ
  rw [mem_condObs_iff] at hσ ⊢
  intro σ₂ hT
  obtain ⟨τ, hT', hβ'⟩ := vps_semiComm (ts := ts) (vmax := vmax) t (.rd y r u) σ σ₂ ⟨σ₁, hβ, hT⟩
  exact mem_wlp_iff.mp
    ((betaStable_iff ts vmax _).mp (betaStable_syncedVal t x v) (hσ τ hT')) σ₂ hβ'

end BetaStability

section CoreAndSharedVarsLemmas

variable {Tid : Type u} {VarG : Type v} {VarL : Type w} {Val : Type z} {State : Type*}
  {ts : TransitionSystem Tid (Act VarG VarL Val) State}
  {vmax : Tid → Act VarG VarL Val → Set State}
  {interf : Tid → Act VarG VarL Val → State → State → Prop}

/-- **Lemma `lem:overapprox`** (`main.tex:453-456`):
Under axiom **C3**, for any action `a`, thread `t`, and `β`-stable predicate `P`, if
`P ⊆ wlp(interf(t, a), P)`, then `P ⊆ wlp(T(t, a), P)`. -/
theorem wlp_T_of_wlp_interf
    (hc3 : ∀ t a, ts.T t a ≤
      Relation.Comp (vps ts vmax) (Relation.Comp (interf t a) (vps ts vmax)))
    {t : Tid} {a : Act VarG VarL Val} {P : Set State}
    (hβ : BetaStable ts vmax P) (hI : P ⊆ wlp (interf t a) P) :
    P ⊆ wlp (ts.T t a) P := by
  rw [betaStable_iff] at hβ
  calc
    P ⊆ wlp (vps ts vmax) P := hβ
    _ ⊆ wlp (vps ts vmax) (wlp (interf t a) P) := wlp_anti_mono le_rfl hI
    _ ⊆ wlp (vps ts vmax) (wlp (interf t a) (wlp (vps ts vmax) P)) :=
      wlp_anti_mono le_rfl (wlp_anti_mono le_rfl hβ)
    _ = wlp (Relation.Comp (vps ts vmax) (Relation.Comp (interf t a) (vps ts vmax))) P := by
      rw [wlp_comp (interf t a) (vps ts vmax) P, wlp_comp]
    _ ⊆ wlp (ts.T t a) P := wlp_anti_mono (hc3 t a) Set.Subset.rfl

/-- Under **SV1** and **SV2**, fence interference `interf(t, fence)` is contained in `β`. -/
theorem interf_fence_le_vps
    (hsv1 : ∀ a b t t', a.disjointVar b →
      Relation.Comp (interf t' b) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' b))
    (hsv2 : ∀ a b t t', a.disjointVar b → vmax t a ⊆ wlp (interf t' b) (vmax t a))
    (t : Tid) :
    interf t .fence ≤ vps ts vmax :=
  le_vps_of_isVpsCandidate
    { semiComm := fun t' a ↦ hsv1 a .fence t' t (Act.disjointVar_fence_right a)
      preservesVmax := fun t' a ↦ hsv2 a .fence t' t (Act.disjointVar_fence_right a) }

/-- **Lemma `lem:fencestable`** (`main.tex:508-510`):
When **C3**, **SV1**, and **SV2** hold, every `β`-stable predicate `P` satisfies
`P ⊆ wlp(T(t, fence), P)`. -/
theorem wlp_T_fence_of_betaStable
    (hc3 : ∀ t a, ts.T t a ≤
      Relation.Comp (vps ts vmax) (Relation.Comp (interf t a) (vps ts vmax)))
    (hsv1 : ∀ a b t t', a.disjointVar b →
      Relation.Comp (interf t' b) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' b))
    (hsv2 : ∀ a b t t', a.disjointVar b → vmax t a ⊆ wlp (interf t' b) (vmax t a))
    {P : Set State} (t : Tid) (hβ : BetaStable ts vmax P) :
    P ⊆ wlp (ts.T t .fence) P := by
  apply wlp_T_of_wlp_interf hc3 hβ
  have hβ' : P ⊆ wlp (vps ts vmax) P := (betaStable_iff ts vmax P).mp hβ
  exact hβ'.trans (wlp_anti_mono (interf_fence_le_vps hsv1 hsv2 t) Set.Subset.rfl)

/-- Under **SV1**, **SV2**, **RW2**, and **RW3**, read interference `interf(t, a_r)` for
`a_r ∈ Rd` is contained in `β`. -/
theorem interf_rd_le_vps
    (hsv1 : ∀ a b t t', a.disjointVar b →
      Relation.Comp (interf t' b) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' b))
    (hsv2 : ∀ a b t t', a.disjointVar b → vmax t a ⊆ wlp (interf t' b) (vmax t a))
    (hrw2 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
      Relation.Comp (interf t' a_r) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' a_r))
    (hrw3 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
      vmax t a ⊆ wlp (interf t' a_r) (vmax t a))
    (t : Tid) {a_r : Act VarG VarL Val} (hrd : a_r.isRd) :
    interf t a_r ≤ vps ts vmax := by
  obtain ⟨x, r, v, rfl⟩ := (Act.isRd_iff a_r).mp hrd
  refine le_vps_of_isVpsCandidate ⟨?_, ?_⟩
  · intro t' a
    by_cases hvar : a.var = some x
    · exact hrw2 a t' t (.rd x r v) (Act.isRd_rd x r v) ((Act.var_rd x r v).trans hvar.symm)
    · refine hsv1 a (.rd x r v) t' t ?_
      rw [Act.disjointVar_iff]
      intro y hy hEq
      simp only [Act.var_rd, Option.some.injEq] at hEq
      exact hvar (hEq ▸ hy)
  · intro t' a
    by_cases hvar : a.var = some x
    · exact hrw3 a t' t (.rd x r v) (Act.isRd_rd x r v) ((Act.var_rd x r v).trans hvar.symm)
    · refine hsv2 a (.rd x r v) t' t ?_
      rw [Act.disjointVar_iff]
      intro y hy hEq
      simp only [Act.var_rd, Option.some.injEq] at hEq
      exact hvar (hEq ▸ hy)

/-- **Lemma `lem:readstable`** (`main.tex:514-516`):
When **C3**, **SV1**, **SV2**, **RW2**, and **RW3** hold, every `β`-stable predicate `P`
satisfies `P ⊆ wlp(T(t, a_r), P)` for every read action `a_r ∈ Rd`. -/
theorem wlp_T_rd_of_betaStable
    (hc3 : ∀ t a, ts.T t a ≤
      Relation.Comp (vps ts vmax) (Relation.Comp (interf t a) (vps ts vmax)))
    (hsv1 : ∀ a b t t', a.disjointVar b →
      Relation.Comp (interf t' b) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' b))
    (hsv2 : ∀ a b t t', a.disjointVar b → vmax t a ⊆ wlp (interf t' b) (vmax t a))
    (hrw2 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
      Relation.Comp (interf t' a_r) (ts.T t a) ≤ Relation.Comp (ts.T t a) (interf t' a_r))
    (hrw3 : ∀ a t t' a_r, a_r.isRd → a_r.var = a.var →
      vmax t a ⊆ wlp (interf t' a_r) (vmax t a))
    {P : Set State} (t : Tid) {a_r : Act VarG VarL Val}
    (hrd : a_r.isRd) (hβ : BetaStable ts vmax P) :
    P ⊆ wlp (ts.T t a_r) P := by
  apply wlp_T_of_wlp_interf hc3 hβ
  have hβ' : P ⊆ wlp (vps ts vmax) P := (betaStable_iff ts vmax P).mp hβ
  exact hβ'.trans (wlp_anti_mono (interf_rd_le_vps hsv1 hsv2 hrw2 hrw3 t hrd) Set.Subset.rfl)

/-! ### Derived View-Based Reasoning Rules (Section 5) -/

/-- Under **RW4**, a state cannot satisfy `[x ≡ u]_t` and `[x ≡ v]_t` for distinct `u ≠ v`. -/
theorem eq_of_mem_definiteVal_inter (hSV : SatisfiesSharedVars ts vmax interf)
    {t : Tid} {x : VarG} {u v : Val} {σ : State}
    (hu : σ ∈ definiteVal ts t x u) (hv : σ ∈ definiteVal ts t x v) :
    u = v := by
  by_contra hne
  obtain ⟨σ', hTSet⟩ := Relation.mem_dom.mp (hSV.rw4 x t (Set.mem_univ σ))
  obtain ⟨a, ha, hT⟩ := (ts.TSet_iff t (Act.rdOn x) σ σ').mp hTSet
  obtain ⟨r, w, rfl⟩ := Act.mem_rdOn_iff.mp ha
  by_cases hwu : w = u
  · subst hwu
    exact (mem_impossibleVal_iff ts t x w σ).mp ((mem_definiteVal_iff ts t x v σ).mp hv w hne)
      r σ' hT
  · exact (mem_impossibleVal_iff ts t x w σ).mp ((mem_definiteVal_iff ts t x u σ).mp hu w hwu)
      r σ' hT

/-- Under `SharedVars`, writing `v` to `x` by a view-maximal thread `t` establishes `[x = v]_t`. -/
theorem maxView_write_establishes_syncedVal (hSV : SatisfiesSharedVars ts vmax interf)
    (t : Tid) (x : VarG) (v : Val) :
    maxView vmax t x ⊆ wlp (ts.T t (.wr x v)) (syncedVal ts vmax t x v) := by
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hT
  -- Step 1: `σ' ∈ maxView vmax t x` via C4 + C3 (`lem:overapprox`).
  have hmax : σ' ∈ maxView vmax t x := by
    rw [mem_maxView_iff]
    intro a ha
    have hstep : vmax t a ⊆ wlp (ts.T t (.wr x v)) (vmax t a) :=
      wlp_T_of_wlp_interf hSV.c3 (betaStable_vmax t a) (hSV.c4 t a (.wr x v))
    exact mem_wlp_iff.mp (hstep ((mem_maxView_iff vmax t x σ).mp hσ a ha)) σ' hT
  -- Step 2: `σ' ∈ definiteVal ts t x v` via RW5 + RW6.
  have hdef : σ' ∈ definiteVal ts t x v := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hSV.rw6 x t hmax)
    have hdom : σ' ∈ Relation.dom (ts.TSet t (Act.rdOnVal x v)) :=
      mem_wlp_iff.mp (hSV.rw5 x t (.wr x v) v (Act.wr_mem_wrOnVal x v) (Set.mem_univ σ)) σ' hT
    obtain ⟨σ'', hTSet⟩ := Relation.mem_dom.mp hdom
    obtain ⟨a_r, ha_r, hTr⟩ := (ts.TSet_iff t (Act.rdOnVal x v) σ' σ'').mp hTSet
    obtain ⟨r, rfl⟩ := Act.mem_rdOnVal_iff.mp ha_r
    have hvw : v = w := by
      by_contra hne
      exact (mem_impossibleVal_iff ts t x v σ').mp
        ((mem_definiteVal_iff ts t x w σ').mp hw v hne) r σ'' hTr
    exact hvw ▸ hw
  exact (mem_syncedVal_iff ts vmax t x v σ').mpr ⟨hdef, hmax⟩

/-- Under `SharedVars`, a write to a disjoint variable `y ≠ x` preserves `[x ≉ v]_t`. -/
theorem impossibleVal_preserved_disjoint_write (hSV : SatisfiesSharedVars ts vmax interf)
    {t t' : Tid} {x y : VarG} {u v : Val} (hxy : x ≠ y) :
    impossibleVal ts t x v ⊆ wlp (ts.T t' (.wr y u)) (impossibleVal ts t x v) := by
  apply wlp_T_of_wlp_interf hSV.c3 (betaStable_impossibleVal t x v)
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ₁ hI
  rw [mem_impossibleVal_iff] at hσ ⊢
  intro r σ₂ hT
  have hdisj : (Act.rd x r v).disjointVar (.wr y u) := by
    rw [Act.disjointVar_iff]
    intro z hz hEq
    simp only [Act.var_rd, Act.var_wr, Option.some.injEq] at hz hEq
    exact hxy (hz.trans hEq.symm)
  obtain ⟨τ, hT', _⟩ := hSV.sv1 (.rd x r v) (.wr y u) t t' hdisj σ σ₂ ⟨σ₁, hI, hT⟩
  exact hσ r τ hT'

/-- Under `SharedVars`, a write to a disjoint variable `y ≠ x` preserves `[x ≡ v]_t`. -/
theorem definiteVal_preserved_disjoint_write (hSV : SatisfiesSharedVars ts vmax interf)
    {t t' : Tid} {x y : VarG} {u v : Val} (hxy : x ≠ y) :
    definiteVal ts t x v ⊆ wlp (ts.T t' (.wr y u)) (definiteVal ts t x v) := by
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hT
  rw [mem_definiteVal_iff] at hσ ⊢
  intro w hw
  exact mem_wlp_iff.mp (impossibleVal_preserved_disjoint_write hSV hxy (hσ w hw)) σ' hT

/-- Under `SharedVars`, a write to a disjoint variable `y ≠ x` preserves `x_{↑ t}`. -/
theorem maxView_preserved_disjoint_write (hSV : SatisfiesSharedVars ts vmax interf)
    {t t' : Tid} {x y : VarG} {u : Val} (hxy : x ≠ y) :
    maxView vmax t x ⊆ wlp (ts.T t' (.wr y u)) (maxView vmax t x) := by
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hT
  rw [mem_maxView_iff] at hσ ⊢
  intro a ha
  have hdisj : a.disjointVar (.wr y u) := by
    rw [Act.disjointVar_iff]
    intro z hz hEq
    rw [ha, Option.some.injEq] at hz
    simp only [Act.var_wr, Option.some.injEq] at hEq
    exact hxy (hz.trans hEq.symm)
  have hstep : vmax t a ⊆ wlp (ts.T t' (.wr y u)) (vmax t a) :=
    wlp_T_of_wlp_interf hSV.c3 (betaStable_vmax t a) (hSV.sv2 a (.wr y u) t t' hdisj)
  exact mem_wlp_iff.mp (hstep (hσ a ha)) σ' hT

/-- Under `SharedVars`, a write to a disjoint variable `y ≠ x` preserves `[x = v]_t`. -/
theorem syncedVal_preserved_disjoint_write (hSV : SatisfiesSharedVars ts vmax interf)
    {t t' : Tid} {x y : VarG} {u v : Val} (hxy : x ≠ y) :
    syncedVal ts vmax t x v ⊆ wlp (ts.T t' (.wr y u)) (syncedVal ts vmax t x v) := by
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hT
  rw [mem_syncedVal_iff] at hσ ⊢
  exact ⟨mem_wlp_iff.mp (definiteVal_preserved_disjoint_write hSV hxy hσ.1) σ' hT,
    mem_wlp_iff.mp (maxView_preserved_disjoint_write hSV hxy hσ.2) σ' hT⟩

/-- Under `SharedVars`, if `t₁` has definite value `v` for `x` and `t₂` has maximal view on `x`,
then `t₂` also has definite value `v` for `x` (via **C2**, **RW4**, and **RW6**). -/
theorem definiteVal_of_maxView_of_definiteVal (hSV : SatisfiesSharedVars ts vmax interf)
    {t₁ t₂ : Tid} {x : VarG} {v : Val} {σ : State}
    (hdef₁ : σ ∈ definiteVal ts t₁ x v) (hmax₂ : σ ∈ maxView vmax t₂ x) :
    σ ∈ definiteVal ts t₂ x v := by
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hSV.rw6 x t₂ hmax₂)
  obtain ⟨σ', hTSet⟩ := Relation.mem_dom.mp (hSV.rw4 x t₂ (Set.mem_univ σ))
  obtain ⟨a_r, ha_r, hT⟩ := (ts.TSet_iff t₂ (Act.rdOn x) σ σ').mp hTSet
  obtain ⟨r, u, rfl⟩ := Act.mem_rdOn_iff.mp ha_r
  have huw : u = w := by
    by_contra hne
    exact (mem_impossibleVal_iff ts t₂ x u σ).mp
      ((mem_definiteVal_iff ts t₂ x w σ).mp hw u hne) r σ' hT
  have hvm : σ ∈ vmax t₂ (.rd x r u) :=
    (mem_maxView_iff vmax t₂ x σ).mp hmax₂ (.rd x r u) (Act.var_rd x r u)
  obtain ⟨τ, _, σ₁, hT₁, _⟩ := hSV.c2 σ σ' t₂ t₁ (.rd x r u) hvm hT
  have huv : u = v := by
    by_contra hne
    exact (mem_impossibleVal_iff ts t₁ x u σ).mp
      ((mem_definiteVal_iff ts t₁ x v σ).mp hdef₁ u hne) r σ₁ hT₁
  exact (huw.symm.trans huv) ▸ hw

/-- Under `Fences`, a fence by thread `t₁` transfers `[x = v]_{t₁}` to `[x = v]_{t₂}` for any
thread `t₂`. -/
theorem syncedVal_fence_transfer (hF : SatisfiesFences ts vmax interf)
    (t₁ t₂ : Tid) (x : VarG) (v : Val) :
    syncedVal ts vmax t₁ x v ⊆ wlp (ts.T t₁ .fence) (syncedVal ts vmax t₂ x v) := by
  intro σ hσ
  rw [mem_wlp_iff]
  intro σ' hT
  have hσ'_t1 : σ' ∈ syncedVal ts vmax t₁ x v :=
    mem_wlp_iff.mp (wlp_T_fence_of_betaStable hF.c3 hF.sv1 hF.sv2 t₁
      (betaStable_syncedVal t₁ x v) hσ) σ' hT
  have hmax₂ : σ' ∈ maxView vmax t₂ x := by
    rw [mem_maxView_iff]
    intro a ha
    have hσ_max := ((mem_syncedVal_iff ts vmax t₁ x v σ).mp hσ).2
    have hfnc := (satisfiesFNC_iff ts vmax).mp hF.fnc a t₁ t₂
    exact mem_wlp_iff.mp (hfnc ((mem_maxView_iff vmax t₁ x σ).mp hσ_max a ha)) σ' hT
  have hdef₁ := ((mem_syncedVal_iff ts vmax t₁ x v σ').mp hσ'_t1).1
  have hdef₂ : σ' ∈ definiteVal ts t₂ x v :=
    definiteVal_of_maxView_of_definiteVal hF.toSatisfiesSharedVars hdef₁ hmax₂
  exact (mem_syncedVal_iff ts vmax t₂ x v σ').mpr ⟨hdef₂, hmax₂⟩

/-- Local register substitution wlp rule (`eq:subs-rd`, `main.tex:553`):
for a local register predicate `e` on thread `t`'s registers, substituting `r := v` in `e` implies
`wlp (LiftedMemStep ts t (rd x r v)) e`. -/
theorem local_subs_rd [DecidableEq Tid] [DecidableEq VarL]
    (ts : TransitionSystem Tid (Act VarG VarL Val) State)
    (t : Tid) (x : VarG) (r : VarL) (v : Val) (e : (VarL → Val) → Prop) :
    {st : (Tid → VarL → Val) × State | e (Function.update (st.1 t) r v)} ⊆
      wlp (LiftedMemStep ts t (.rd x r v)) {st | e (st.1 t)} := by
  rintro ⟨lst, σ⟩ he
  rw [mem_wlp_iff]
  rintro ⟨lst', σ'⟩ hstep
  obtain ⟨_, hlst'⟩ := (liftedMemStep_rd_iff ts t x r v lst lst' σ σ').mp hstep
  simp only [Set.mem_ofPred_eq] at he ⊢
  rw [hlst', Function.update_self]
  exact he

end CoreAndSharedVarsLemmas

end Papers.arxiv_2301_07967
