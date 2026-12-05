module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2302_05792.Stratified

/-!
# Naive Non-Termination and Reformulation of the Retraction Theory

Formalizes the divergence of naive RHL evaluation on `retractTheory` starting from `A = {a₀}, B = ∅`
(`main.tex:398-416`) and the 1-step naive termination of the equivalent reformulation
`altRetractTheory` (`main.tex:419`) from Martin E. Bidlingmaier, *An Evaluation Algorithm for
Datalog with Equality* (`arXiv:2302.05792`).

## Main definitions

* `Papers.arxiv_2302_05792.altRetractAx`, `altRetractTheory`: equivalent reformulation replacing
  `f`-totality and retraction with `x : A ⟹ ∃ y : B, f(x, y) ∧ g(y, x)` (`main.tex:419`).

## Main results

* `naiveRHL_retract_nonterminating`: `naiveRHLRun` never terminates on `retractTheory` starting
  from `retractInit` (`main.tex:398-416`).
* `altRetractTheory_equiv_retractTheory`: `altRetractTheory` and `retractTheory` have the same
  models (`main.tex:419`).
* `altRetractTheory_naive_terminates`: naive evaluation of `altRetractTheory` on `retractInit`
  terminates after 1 step (`main.tex:419`).
-/

public section

namespace Papers.arxiv_2302_05792

private theorem retract_wf_of_pairs {st : FinRHLState retractSig}
    (hf : ∀ t ∈ st.rels .f,
      t ⟨0, by decide⟩ < (st.uf .A).size ∧ t ⟨1, by decide⟩ < (st.uf .B).size)
    (hg : ∀ t ∈ st.rels .g,
      t ⟨0, by decide⟩ < (st.uf .B).size ∧ t ⟨1, by decide⟩ < (st.uf .A).size) :
    st.WellFormed := by
  rw [FinRHLState.wellFormed_iff]
  intro r t ht i
  cases r
  · rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact (hf t ht).1
    | 1 => exact (hf t ht).2
  · rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact (hg t ht).1
    | 1 => exact (hg t ht).2

private theorem toList_eq_singleton {α : Type*} {s : Finset α} {x : α}
    (hs : s = {x}) : s.toList = [x] := by
  subst hs
  exact Finset.toList_singleton x

private theorem toList_eq_pair {α : Type*} [DecidableEq α] {s : Finset α} {x y : α}
    (hxy : x ≠ y) (hs : s = {x, y}) : s.toList = [x, y] ∨ s.toList = [y, x] := by
  have hlen : s.toList.length = 2 := by
    rw [Finset.length_toList, hs, Finset.card_pair hxy]
  have hnodup := s.nodup_toList
  rcases List.length_eq_two.mp hlen with ⟨u, v, huv⟩
  have hu : u ∈ s := Finset.mem_toList.mp (huv ▸ List.mem_cons_self)
  have hv : v ∈ s := Finset.mem_toList.mp (huv ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hne : u ≠ v := by
    rw [huv, List.nodup_cons] at hnodup
    exact fun h ↦ hnodup.1 (h ▸ List.mem_cons_self)
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (hne rfl)
  · exact .inl huv
  · exact .inr huv
  · exact False.elim (hne rfl)


private def IsStep1RetractState (st : FinRHLState retractSig) : Prop :=
  st.IsCanonical ∧ ∃ a₀ b₀ : ℕ,
    ufRoots (st.uf .A) = {a₀} ∧ ufRoots (st.uf .B) = {b₀} ∧
    st.rels .f = {pair2 a₀ b₀} ∧ st.rels .g = ∅

private def IsEvenRetractState (st : FinRHLState retractSig) : Prop :=
  st.IsCanonical ∧ ∃ a₀ a₁ b₀ : ℕ, a₀ ≠ a₁ ∧
    ufRoots (st.uf .A) = {a₀, a₁} ∧ ufRoots (st.uf .B) = {b₀} ∧
    st.rels .f = {pair2 a₀ b₀} ∧ st.rels .g = {pair2 b₀ a₀, pair2 b₀ a₁}

private def IsOddRetractState (st : FinRHLState retractSig) : Prop :=
  st.IsCanonical ∧ ∃ a₀ b₀ b₁ : ℕ, b₀ ≠ b₁ ∧
    ufRoots (st.uf .A) = {a₀} ∧ ufRoots (st.uf .B) = {b₀, b₁} ∧
    st.rels .f = {pair2 a₀ b₀, pair2 a₀ b₁} ∧ st.rels .g = {pair2 b₀ a₀}

private theorem eqOnly_foldl_merge {s : RetractSort} {seq : RHLSequent retractSig}
    (hsurj : seq.nExt = 0)
    (hconc : ∃ (u v : Fin seq.nPrem) (huv : seq.premSort u = s) (hvv : seq.premSort v = s),
      seq.conclusion = [.eq (.inl u) (.inl v) (huv.trans hvv.symm)])
    (ms : List (Fin seq.nPrem → ℕ)) (st : FinRHLState retractSig) (b : Bool)
    (hbound : ∀ ρ ∈ ms, ∀ i, ρ i < (st.uf (seq.premSort i)).size) :
    let res := ms.foldl (fun (acc' : FinRHLState retractSig × Bool) (ρ : Fin seq.nPrem → ℕ) ↦
      let m := applyConclusionMatch acc'.1 seq ρ; (m.1, acc'.2 || m.2)) (st, b)
    res.1.rels = st.rels ∧ (∀ s', s' ≠ s → res.1.uf s' = st.uf s') ∧
    (res.1.uf s).size = (st.uf s).size ∧ Evolves st res.1 ∧
    (b = true → res.2 = true) ∧
    ∀ ρ ∈ ms, ∀ u v (huv : seq.premSort u = s) (hvv : seq.premSort v = s),
      seq.conclusion = [.eq (.inl u) (.inl v) (huv.trans hvv.symm)] →
      (res.1.uf s).Equiv (ρ u) (ρ v) := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hceq⟩ := hconc
  induction ms generalizing st b with
  | nil =>
    refine ⟨rfl, fun _ _ ↦ rfl, rfl, Evolves.refl st, id,
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons ρ rest ih =>
    simp only [List.foldl_cons]
    have hρb := hbound ρ List.mem_cons_self
    have hpush0 : (pushFreshVars st.uf seq.nExt seq.extSort).1 = st.uf := by
      cases seq with
      | mk nP pS prem nE eS conc =>
        dsimp only at hsurj ⊢; subst hsurj; rfl
    have hm_spec : (applyConclusionMatch st seq ρ).1.rels = st.rels ∧
        (∀ s', s' ≠ s → (applyConclusionMatch st seq ρ).1.uf s' = st.uf s') ∧
        ((applyConclusionMatch st seq ρ).1.uf s).size = (st.uf s).size ∧
        Evolves st (applyConclusionMatch st seq ρ).1 ∧
        ((applyConclusionMatch st seq ρ).1.uf s).Equiv (ρ u₀) (ρ v₀) := by
      by_cases hex : HasCanonExtension st seq ρ
      · rw [applyConclusionMatch_of_hasCanonExtension hex]
        obtain ⟨τ, _, hτ⟩ := (hasCanonExtension_iff _ _ _).mp hex
        have ha := (matchesAtomNat_eq_iff _ _ _ _ _).mp
          (hτ _ (by rw [hceq]; exact List.mem_cons_self))
        dsimp only [Sum.elim] at ha
        rw [hu₀] at ha
        exact ⟨rfl, fun _ _ ↦ rfl, rfl, Evolves.refl st, ha⟩
      · rw [applyConclusionMatch_of_not_hasCanonExtension hex]
        have hst₁ : ({ st with uf := (pushFreshVars st.uf seq.nExt seq.extSort).1 } :
            FinRHLState retractSig) = st := by cases st; simp [hpush0]
        rw [hst₁, hceq, applyConclusionAtoms_cons (sig := retractSig),
          applyConclusionAtoms_nil (sig := retractSig)]
        have hca : applyConclusionAtom st (Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2)
            (.eq (.inl u₀) (.inl v₀) (hu₀.trans hv₀.symm)) =
            { st with uf := fun s' ↦
                if s' = seq.premSort u₀ then ufUnionD (st.uf s') (ρ u₀) (ρ v₀) else st.uf s' } :=
          applyConclusionAtom_eq (varSort := Sum.elim seq.premSort seq.extSort) st
            (Sum.elim ρ (pushFreshVars st.uf seq.nExt seq.extSort).2)
            (Sum.inl u₀) (Sum.inl v₀) (hu₀.trans hv₀.symm)
        rw [hca]
        have hu' : ρ u₀ < (st.uf s).size := hu₀ ▸ hρb u₀
        have hv' : ρ v₀ < (st.uf s).size := hv₀ ▸ hρb v₀
        refine ⟨rfl, fun s' hs' ↦ by simp [hu₀, hs'],
          by simp only [hu₀, ↓reduceIte, ufUnionD_size],
          { size_le := fun s' ↦ by
              by_cases hs' : s' = seq.premSort u₀
              · subst hs'; simp [ufUnionD_size]
              · simp [hs']
            equiv_mono := fun s' x y hxy ↦ by
              by_cases hs' : s' = seq.premSort u₀
              · subst hs'
                simp only [↓reduceIte]
                rw [hu₀] at hxy ⊢
                exact (ufUnionD_equiv hu' hv').mpr (.inl hxy)
              · simp [hs', hxy]
            rels_mono := fun r t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩ }, ?_⟩
        simp only [hu₀, ↓reduceIte]
        exact (ufUnionD_equiv hu' hv').mpr
          (.inr (.inl ⟨Batteries.UnionFind.Equiv.rfl, Batteries.UnionFind.Equiv.rfl⟩))
    set m := applyConclusionMatch st seq ρ
    have hrest_b : ∀ ρ' ∈ rest, ∀ i, ρ' i < (m.1.uf (seq.premSort i)).size := by
      intro ρ' hρ' i
      have hb' := hbound ρ' (List.mem_cons_of_mem _ hρ') i
      by_cases hs' : seq.premSort i = s
      · rw [hs', hm_spec.2.2.1]; rwa [hs'] at hb'
      · rw [hm_spec.2.1 _ hs']; exact hb'
    have hih := ih m.1 (b || m.2) hrest_b
    refine ⟨hih.1.trans hm_spec.1, fun s' hs' ↦ (hih.2.1 s' hs').trans (hm_spec.2.1 s' hs'),
      hih.2.2.1.trans hm_spec.2.2.1, hm_spec.2.2.2.1.trans hih.2.2.2.1,
      fun hb ↦ hih.2.2.2.2.1 (by simp [hb]), fun ρ' hρ' u v huv hvv hceq' ↦ ?_⟩
    rcases List.mem_cons.mp hρ' with rfl | hρ'
    · rw [hceq] at hceq'
      injection hceq' with ha'
      injection ha' with hu_eq hv_eq
      injection hu_eq with hu_eq
      injection hv_eq with hv_eq
      subst hu_eq; subst hv_eq
      exact hih.2.2.2.1.equiv_mono s _ _ hm_spec.2.2.2.2
    · exact hih.2.2.2.2.2 ρ' hρ' u v huv hvv hceq'

private theorem ufRoots_singleton_of_pair_equiv {uf₁ uf₂ : Batteries.UnionFind} {a₀ a₁ : ℕ}
    (hroots : ufRoots uf₁ = {a₀, a₁}) (hsz : uf₂.size = uf₁.size)
    (hmono : ∀ x y, uf₁.Equiv x y → uf₂.Equiv x y) (heq : uf₂.Equiv a₀ a₁) :
    ufRoots uf₂ = {uf₂.rootD a₀} := by
  have ha₀_lt : a₀ < uf₁.size := (mem_ufRoots.mp (hroots ▸ Finset.mem_insert_self a₀ {a₁})).1
  ext x
  rw [mem_ufRoots, Finset.mem_singleton]
  constructor
  · rintro ⟨hxlt, hxroot⟩
    have hxlt₁ : x < uf₁.size := hsz ▸ hxlt
    have hr1 : uf₁.rootD x ∈ ufRoots uf₁ :=
      mem_ufRoots.mpr ⟨Batteries.UnionFind.rootD_lt.mpr hxlt₁, Batteries.UnionFind.rootD_rootD⟩
    rw [hroots, Finset.mem_insert, Finset.mem_singleton] at hr1
    have hxeq : uf₂.Equiv x (uf₁.rootD x) :=
      hmono x (uf₁.rootD x) Batteries.UnionFind.equiv_rootD.symm
    have hxa₀ : uf₂.Equiv x a₀ := by
      rcases hr1 with h1 | h1
      · rwa [h1] at hxeq
      · rw [h1] at hxeq; exact hxeq.trans heq.symm
    exact hxroot.symm.trans hxa₀
  · rintro rfl
    exact ⟨Batteries.UnionFind.rootD_lt.mpr (hsz.symm ▸ ha₀_lt), Batteries.UnionFind.rootD_rootD⟩


private theorem findMatches_retractFFunc_singleton {st : FinRHLState retractSig}
    (hcan : st.IsCanonical) {a₀ b₀ : ℕ}
    (ha₀ : a₀ ∈ ufRoots (st.uf .A)) (hb₀ : b₀ ∈ ufRoots (st.uf .B))
    (hrelF : st.rels .f = {pair2 a₀ b₀}) :
    (findMatches st retractFFunc).toList = [fun i ↦ if i.1 = 0 then a₀ else b₀] := by
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  have he : findMatches st retractFFunc = {fun i ↦ if i.1 = 0 then a₀ else b₀} := by
    ext ρ; rw [mem_findMatches_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hroots, hprem⟩
      have h1 := hprem _ List.mem_cons_self
      have h2 := hprem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [matchesAtomNat_rel_iff, hnorm, hrelF, Finset.mem_singleton] at h1 h2
      have hp1 := pair2_ext (by
        convert h1 using 1; funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact (mem_ufRoots.mp (hroots ⟨0, by decide⟩)).2.symm
        | 1 => exact (mem_ufRoots.mp (hroots ⟨1, by decide⟩)).2.symm)
      have hp2 := pair2_ext (by
        convert h2 using 1; funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact (mem_ufRoots.mp (hroots ⟨0, by decide⟩)).2.symm
        | 1 => exact (mem_ufRoots.mp (hroots ⟨2, by decide⟩)).2.symm)
      funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => exact hp1.1 | 1 => exact hp1.2 | 2 => exact hp2.2
    · rintro rfl
      refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
      · rcases v with ⟨k, hk⟩
        match k with | 0 => exact ha₀ | 1 => exact hb₀ | 2 => exact hb₀
      · rcases (mem_retractFFunc_premise_iff a).mp ha with rfl | rfl <;>
        · rw [matchesAtomNat_rel_iff, hnorm, hrelF, Finset.mem_singleton]
          funext i; rcases i with ⟨k, hk⟩
          match k with | 0 => exact (mem_ufRoots.mp ha₀).2 | 1 => exact (mem_ufRoots.mp hb₀).2
  exact toList_eq_singleton he

private theorem findMatches_retractGFunc_singleton {st : FinRHLState retractSig}
    (hcan : st.IsCanonical) {b₀ a₀ : ℕ}
    (hb₀ : b₀ ∈ ufRoots (st.uf .B)) (ha₀ : a₀ ∈ ufRoots (st.uf .A))
    (hrelG : st.rels .g = {pair2 b₀ a₀}) :
    (findMatches st retractGFunc).toList = [fun i ↦ if i.1 = 0 then b₀ else a₀] := by
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  have he : findMatches st retractGFunc = {fun i ↦ if i.1 = 0 then b₀ else a₀} := by
    ext ρ; rw [mem_findMatches_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hroots, hprem⟩
      have h1 := hprem _ List.mem_cons_self
      have h2 := hprem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [matchesAtomNat_rel_iff, hnorm, hrelG, Finset.mem_singleton] at h1 h2
      have hp1 := pair2_ext (by
        convert h1 using 1; funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact (mem_ufRoots.mp (hroots ⟨0, by decide⟩)).2.symm
        | 1 => exact (mem_ufRoots.mp (hroots ⟨1, by decide⟩)).2.symm)
      have hp2 := pair2_ext (by
        convert h2 using 1; funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact (mem_ufRoots.mp (hroots ⟨0, by decide⟩)).2.symm
        | 1 => exact (mem_ufRoots.mp (hroots ⟨2, by decide⟩)).2.symm)
      funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => exact hp1.1 | 1 => exact hp1.2 | 2 => exact hp2.2
    · rintro rfl
      refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
      · rcases v with ⟨k, hk⟩
        match k with | 0 => exact hb₀ | 1 => exact ha₀ | 2 => exact ha₀
      · rcases (mem_retractGFunc_premise_iff a).mp ha with rfl | rfl <;>
        · rw [matchesAtomNat_rel_iff, hnorm, hrelG, Finset.mem_singleton]
          funext i; rcases i with ⟨k, hk⟩
          match k with | 0 => exact (mem_ufRoots.mp hb₀).2 | 1 => exact (mem_ufRoots.mp ha₀).2
  exact toList_eq_singleton he

private theorem naiveRHLStep_retract_init :
    IsStep1RetractState (naiveRHLStep retractTheory retractInit).1 ∧
    (naiveRHLStep retractTheory retractInit).2 = true := by
  have hrootsA : ufRoots (retractInit.uf .A) = {0} := by
    have he : ufRoots Batteries.UnionFind.empty = ∅ := by
      ext x; simp [mem_ufRoots]
    rw [retractInit_uf_A]
    simpa [he] using ufRoots_push_insert Batteries.UnionFind.empty
  have hrootsB : ufRoots (retractInit.uf .B) = ∅ := by
    rw [retractInit_uf_B]
    ext x; simp [mem_ufRoots]
  have hcan0 : retractInit.IsCanonical := by
    rw [FinRHLState.isCanonical_iff]
    exact ⟨retractInit_wellFormed, fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  have hm1 : (findMatches retractInit retractFTotal).toList = [fun _ ↦ 0] := by
    rw [findMatches_retractFTotal, hrootsA, Finset.image_singleton]
    exact toList_eq_singleton rfl
  have hm2 : (findMatches retractInit retractGTotal).toList = [] := by
    rw [findMatches_retractGTotal, hrootsB, Finset.image_empty]; exact Finset.toList_empty
  have hm3 : (findMatches retractInit retractAx).toList = [] := by
    rw [findMatches_retractAx hcan0]; exact Finset.toList_empty
  have hm4 : (findMatches retractInit retractFFunc).toList = [] := by
    have he : findMatches retractInit retractFFunc = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hp := ((mem_findMatches_iff _ _ _).mp hmem).2
      have h0 := hp _ List.mem_cons_self
      rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hcan0] at h0
      exact Finset.notMem_empty _ h0
    rw [he]; exact Finset.toList_empty
  have hm5 : (findMatches retractInit retractGFunc).toList = [] := by
    have he : findMatches retractInit retractGFunc = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hp := ((mem_findMatches_iff _ _ _).mp hmem).2
      have h0 := hp _ List.mem_cons_self
      rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hcan0] at h0
      exact Finset.notMem_empty _ h0
    rw [he]; exact Finset.toList_empty
  have hnoext : ¬ HasCanonExtension retractInit retractFTotal (fun _ ↦ 0) := by
    rw [hasCanonExtension_iff]
    rintro ⟨τ, hτ, _⟩
    have h0 := hτ 0
    rw [hrootsB] at h0
    exact Finset.notMem_empty _ h0
  set st1 : FinRHLState retractSig :=
    { uf := fun s ↦ match s with
        | .A => Batteries.UnionFind.empty.push
        | .B => Batteries.UnionFind.empty.push
      rels := fun r ↦ match r with
        | .f => {pair2 0 0}
        | .g => ∅ }
  have hcm1 : applyConclusionMatch retractInit retractFTotal (fun _ ↦ 0) = (st1, true) := by
    rw [applyConclusionMatch_retractFTotal_of_not_ext hnoext]
    congr 1; congr 1
    funext s; cases s <;> rfl
  have hstep : naiveRHLStep retractTheory retractInit = (st1.normalize, true) := by
    refine Prod.ext ?_ ?_
    · rw [naiveRHLStep_fst retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hm2, hm3, hm4, hm5, hcm1]
    · rw [naiveRHLStep_snd retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hm2, hm3, hm4, hm5, hcm1, Bool.false_or]
  rw [hstep]
  refine ⟨?_, rfl⟩
  have hwf1 : st1.WellFormed := by
    rw [FinRHLState.wellFormed_iff]
    intro r t ht i
    cases r
    · rcases Finset.mem_singleton.mp ht with rfl
      rcases i with ⟨k, hk⟩
      match k with
      | 0 => rw [pair2_zero]; simp [st1, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
      | 1 => rw [pair2_one]; simp [st1, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
    · exact False.elim (Finset.notMem_empty _ ht)
  refine ⟨FinRHLState.normalize_isCanonical hwf1, 0, 0, hrootsA, hrootsA, ?_, ?_⟩
  · rw [FinRHLState.normalize_rels]
    simp only [st1, Finset.image_singleton, pair2_normTuple_f]
    have hr0 : Batteries.UnionFind.empty.push.rootD 0 = 0 :=
      rootD_push_size Batteries.UnionFind.empty
    simp [hr0]
  · rw [FinRHLState.normalize_rels]
    simp [st1]

private theorem naiveRHLStep_retract_step1 {st : FinRHLState retractSig}
    (h : IsStep1RetractState st) :
    IsEvenRetractState (naiveRHLStep retractTheory st).1 ∧
    (naiveRHLStep retractTheory st).2 = true := by
  obtain ⟨hcan, a₀, b₀, hrootsA, hrootsB, hrelF, hrelG⟩ := h
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  have ha₀_m : a₀ < (st.uf .A).size ∧ (st.uf .A).rootD a₀ = a₀ :=
    mem_ufRoots.mp (hrootsA ▸ Finset.mem_singleton_self a₀)
  have hb₀_m : b₀ < (st.uf .B).size ∧ (st.uf .B).rootD b₀ = b₀ :=
    mem_ufRoots.mp (hrootsB ▸ Finset.mem_singleton_self b₀)
  have hm1 : (findMatches st retractFTotal).toList = [fun _ ↦ a₀] := by
    rw [findMatches_retractFTotal, hrootsA, Finset.image_singleton]
    exact toList_eq_singleton rfl
  have hm2 : (findMatches st retractGTotal).toList = [fun _ ↦ b₀] := by
    rw [findMatches_retractGTotal, hrootsB, Finset.image_singleton]
    exact toList_eq_singleton rfl
  have hm3 : (findMatches st retractAx).toList = [pair2 a₀ b₀] := by
    rw [findMatches_retractAx hcan, hrelF]; exact toList_eq_singleton rfl
  have hm4 : (findMatches st retractFFunc).toList = [fun i ↦ if i.1 = 0 then a₀ else b₀] :=
    findMatches_retractFFunc_singleton hcan (hrootsA ▸ Finset.mem_singleton_self a₀)
      (hrootsB ▸ Finset.mem_singleton_self b₀) hrelF
  have hm5 : (findMatches st retractGFunc).toList = [] := by
    have he : findMatches st retractGFunc = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hp := ((mem_findMatches_iff _ _ _).mp hmem).2
      have h0 := hp _ List.mem_cons_self
      rw [matchesAtomNat_rel_iff, hnorm, hrelG] at h0
      exact Finset.notMem_empty _ h0
    rw [he]; exact Finset.toList_empty
  -- Step 1a: `retractFTotal` on `a₀` is a no-op (`b₀` already witnesses `f(a₀, b₀)`).
  have hex1 : HasCanonExtension st retractFTotal (fun _ ↦ a₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ b₀, fun _ ↦ hrootsB ▸ Finset.mem_singleton_self b₀, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff, hnorm, hrelF, Finset.mem_singleton]
    funext i; rcases i with ⟨k, hk⟩
    match k with
    | 0 => exact ha₀_m.2
    | 1 => exact hb₀_m.2
  have hcm1 : applyConclusionMatch st retractFTotal (fun _ ↦ a₀) = (st, false) :=
    applyConclusionMatch_of_hasCanonExtension hex1
  -- Step 1b: `retractGTotal` on `b₀` has no extension (`g = ∅`), pushes fresh `a₁ = (st.uf
  -- .A).size`.
  have hno2 : ¬ HasCanonExtension st retractGTotal (fun _ ↦ b₀) := by
    rw [hasCanonExtension_iff]
    rintro ⟨τ, _, hτ⟩
    have h0 := hτ _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm, hrelG] at h0
    exact Finset.notMem_empty _ h0
  set a₁ := (st.uf .A).size
  have ha₀₁ : a₀ ≠ a₁ := Nat.ne_of_lt ha₀_m.1
  set st₁ : FinRHLState retractSig :=
    { uf := fun s ↦ if s = .A then (st.uf .A).push else st.uf s
      rels := fun r ↦ match r with | .f => {pair2 a₀ b₀} | .g => {pair2 b₀ a₁} }
  have hcm2 : applyConclusionMatch st retractGTotal (fun _ ↦ b₀) = (st₁, true) := by
    rw [applyConclusionMatch_retractGTotal_of_not_ext hno2]
    congr 1; congr 1
    funext r; cases r
    · exact hrelF
    · rw [hrelG]; rfl
  -- Step 1c: `retractAx` on `(a₀, b₀)` does not hold in `st₁` (`a₀ ≠ a₁`), inserts `(b₀, a₀)` into
  -- `g`.
  have hnorm_st₁_g : st₁.normalize.rels .g = {pair2 b₀ a₁} := by
    rw [FinRHLState.normalize_rels]
    simp only [st₁, Finset.image_singleton, pair2_normTuple_g, ↓reduceIte, reduceCtorEq]
    rw [hb₀_m.2, rootD_push_size]
  have hno3 : ¬ HasCanonExtension st₁ retractAx (pair2 a₀ b₀) := by
    rw [hasCanonExtension_iff]
    rintro ⟨τ, _, hτ⟩
    have h0 := hτ _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm_st₁_g, Finset.mem_singleton] at h0
    have hpair := pair2_ext (by
      convert h0 using 1
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact hb₀_m.2.symm
      | 1 =>
        change a₀ = (st.uf .A).push.rootD a₀
        exact ((Batteries.UnionFind.root_push).trans ha₀_m.2).symm)
    exact ha₀₁ hpair.2
  set st₂ : FinRHLState retractSig :=
    { uf := st₁.uf
      rels := fun r ↦ match r with | .f => {pair2 a₀ b₀} | .g => {pair2 b₀ a₀, pair2 b₀ a₁} }
  have hcm3 : applyConclusionMatch st₁ retractAx (pair2 a₀ b₀) = (st₂, true) := by
    rw [applyConclusionMatch_retractAx_of_not_ext hno3]
    congr 1
  -- Step 1d: `retractFFunc` on `(a₀, b₀, b₀)` already holds (`b₀ = b₀`), no-op.
  have hex4 : HasCanonExtension st₂ retractFFunc (fun i ↦ if i.1 = 0 then a₀ else b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr Batteries.UnionFind.Equiv.rfl
  have hcm4 : applyConclusionMatch st₂ retractFFunc (fun i ↦ if i.1 = 0 then a₀ else b₀) =
      (st₂, false) :=
    applyConclusionMatch_of_hasCanonExtension hex4
  have hstep : naiveRHLStep retractTheory st = (st₂.normalize, true) := by
    refine Prod.ext ?_ ?_
    · rw [naiveRHLStep_fst retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hm2, hm3, hm4, hm5, hcm1, hcm2, hcm3, hcm4]
    · rw [naiveRHLStep_snd retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hm2, hm3, hm4, hm5, hcm1, hcm2, hcm3, hcm4,
        Bool.false_or, Bool.or_false, Bool.true_or]
  rw [hstep]
  refine ⟨?_, rfl⟩
  have hwf2 : st₂.WellFormed := retract_wf_of_pairs
    (fun t ht ↦ by
      rcases Finset.mem_singleton.mp ht with rfl
      exact ⟨by
        change a₀ < (st.uf .A).push.size
        rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]
        exact Nat.lt_succ_of_lt ha₀_m.1, hb₀_m.1⟩)
    (fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hb₀_m.1, by
          change a₀ < (st.uf .A).push.size
          rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]
          exact Nat.lt_succ_of_lt ha₀_m.1⟩
      · rcases Finset.mem_singleton.mp ht with rfl
        exact ⟨hb₀_m.1, by
          change a₁ < (st.uf .A).push.size
          rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]
          exact Nat.lt_succ_self _⟩)
  refine ⟨FinRHLState.normalize_isCanonical hwf2, a₀, a₁, b₀, ha₀₁, ?_, hrootsB, ?_, ?_⟩
  · change ufRoots (st.uf .A).push = {a₀, a₁}
    rw [ufRoots_push_insert, hrootsA, Finset.pair_comm]
  · rw [FinRHLState.normalize_rels]
    simp only [st₂, st₁, Finset.image_singleton, pair2_normTuple_f, ↓reduceIte, reduceCtorEq]
    rw [Batteries.UnionFind.root_push, ha₀_m.2, hb₀_m.2]
  · rw [FinRHLState.normalize_rels]
    simp only [st₂, st₁, Finset.image_insert, Finset.image_singleton, pair2_normTuple_g, ↓reduceIte,
      reduceCtorEq]
    rw [hb₀_m.2, Batteries.UnionFind.root_push, ha₀_m.2, rootD_push_size]

private theorem naiveRHLStep_retract_even {st : FinRHLState retractSig}
    (h : IsEvenRetractState st) :
    IsOddRetractState (naiveRHLStep retractTheory st).1 ∧
    (naiveRHLStep retractTheory st).2 = true := by
  obtain ⟨hcan, a₀, a₁, b₀, ha₀₁, hrootsA, hrootsB, hrelF, hrelG⟩ := h
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  have ha₀_m : a₀ < (st.uf .A).size ∧ (st.uf .A).rootD a₀ = a₀ :=
    mem_ufRoots.mp (hrootsA ▸ Finset.mem_insert_self a₀ {a₁})
  have ha₁_m : a₁ < (st.uf .A).size ∧ (st.uf .A).rootD a₁ = a₁ :=
    mem_ufRoots.mp (hrootsA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁))
  have hb₀_m : b₀ < (st.uf .B).size ∧ (st.uf .B).rootD b₀ = b₀ :=
    mem_ufRoots.mp (hrootsB ▸ Finset.mem_singleton_self b₀)
  have hm1_set : findMatches st retractFTotal = {fun _ ↦ a₀, fun _ ↦ a₁} := by
    rw [findMatches_retractFTotal, hrootsA, Finset.image_insert, Finset.image_singleton]
  have hne_f : (fun _ : Fin 1 ↦ a₀) ≠ (fun _ : Fin 1 ↦ a₁) := fun h ↦ ha₀₁ (congrFun h 0)
  have hm1_cases := toList_eq_pair hne_f hm1_set
  have hm2 : (findMatches st retractGTotal).toList = [fun _ ↦ b₀] := by
    rw [findMatches_retractGTotal, hrootsB, Finset.image_singleton]
    exact toList_eq_singleton rfl
  have hm3 : (findMatches st retractAx).toList = [pair2 a₀ b₀] := by
    rw [findMatches_retractAx hcan, hrelF]; exact toList_eq_singleton rfl
  have hm4 : (findMatches st retractFFunc).toList = [fun i ↦ if i.1 = 0 then a₀ else b₀] :=
    findMatches_retractFFunc_singleton hcan (hrootsA ▸ Finset.mem_insert_self a₀ {a₁})
      (hrootsB ▸ Finset.mem_singleton_self b₀) hrelF
  -- Step 1 (`retractFTotal`): regardless of `[a₀, a₁]` vs `[a₁, a₀]`, results in `(st₁, true)`.
  set b₁ := (st.uf .B).size
  have hb₀₁ : b₀ ≠ b₁ := Nat.ne_of_lt hb₀_m.1
  set st₁ : FinRHLState retractSig :=
    { uf := fun s ↦ if s = .B then (st.uf .B).push else st.uf s
      rels := fun r ↦ match r with
        | .f => {pair2 a₁ b₁, pair2 a₀ b₀}
        | .g => {pair2 b₀ a₀, pair2 b₀ a₁} }
  have hex_a₀ : HasCanonExtension st retractFTotal (fun _ ↦ a₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ b₀, fun _ ↦ hrootsB ▸ Finset.mem_singleton_self b₀, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff, hnorm, hrelF, Finset.mem_singleton]
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => exact ha₀_m.2 | 1 => exact hb₀_m.2
  have hno_a₁ : ¬ HasCanonExtension st retractFTotal (fun _ ↦ a₁) := by
    rw [hasCanonExtension_iff]
    rintro ⟨τ, hτ, ha⟩
    have h0 := ha _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm, hrelF, Finset.mem_singleton] at h0
    have h0' := congrFun h0 ⟨0, by decide⟩
    change (st.uf .A).rootD a₁ = a₀ at h0'
    rw [ha₁_m.2] at h0'
    exact ha₀₁ h0'.symm
  have hcm_a₀ : applyConclusionMatch st retractFTotal (fun _ ↦ a₀) = (st, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_a₀
  have hcm_a₁ : applyConclusionMatch st retractFTotal (fun _ ↦ a₁) = (st₁, true) := by
    rw [applyConclusionMatch_retractFTotal_of_not_ext hno_a₁]
    congr 1; congr 1
    funext r; cases r
    · rw [hrelF]
    · exact hrelG
  have hex_a₀_st₁ : HasCanonExtension st₁ retractFTotal (fun _ ↦ a₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ b₀, fun _ ↦ ?_, fun a ha ↦ ?_⟩
    · change b₀ ∈ ufRoots (st.uf .B).push
      rw [ufRoots_push_insert,
        hrootsB]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rcases List.mem_singleton.mp ha with rfl
      rw [matchesAtomNat_rel_iff]
      refine Finset.mem_image.mpr ⟨pair2 a₀ b₀,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        ?_⟩
      funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => rfl | 1 => rfl
  have hcm_a₀_st₁ : applyConclusionMatch st₁ retractFTotal (fun _ ↦ a₀) = (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_a₀_st₁
  have hfold1 : (findMatches st retractFTotal).toList.foldl
      (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
        let m := applyConclusionMatch acc'.1 retractFTotal ρ; (m.1, acc'.2 || m.2)) (st, false) =
      (st₁, true) := by
    rcases hm1_cases with h1 | h1 <;> rw [h1] <;>
      simp [List.foldl_cons, List.foldl_nil, hcm_a₀, hcm_a₁, hcm_a₀_st₁]
  -- Steps 2, 3, 4 on `st₁` are all no-ops!
  have hex2 : HasCanonExtension st₁ retractGTotal (fun _ ↦ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ a₀, fun _ ↦ hrootsA ▸ Finset.mem_insert_self a₀ {a₁}, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff]
    refine Finset.mem_image.mpr ⟨pair2 b₀ a₀, Finset.mem_insert_self _ _, ?_⟩
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  have hex3 : HasCanonExtension st₁ retractAx (pair2 a₀ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff]
    refine Finset.mem_image.mpr ⟨pair2 b₀ a₀, Finset.mem_insert_self _ _, ?_⟩
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  have hex4 : HasCanonExtension st₁ retractFFunc (fun i ↦ if i.1 = 0 then a₀ else b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr Batteries.UnionFind.Equiv.rfl
  have hcm2 : applyConclusionMatch st₁ retractGTotal (fun _ ↦ b₀) = (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex2
  have hcm3 : applyConclusionMatch st₁ retractAx (pair2 a₀ b₀) = (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex3
  have hcm4 : applyConclusionMatch st₁ retractFFunc (fun i ↦ if i.1 = 0 then a₀ else b₀) =
      (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex4
  -- Step 5 (`retractGFunc`): equality-only fold on `.A`, merges `a₀` and `a₁`!
  set ms₅ := (findMatches st retractGFunc).toList
  have hρ_witness : (fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => a₀ | ⟨2, _⟩ => a₁) ∈
      ms₅ := by
    rw [Finset.mem_toList, mem_findMatches_iff]
    refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
    · rcases v with ⟨k, hk⟩
      match k with
      | 0 => exact hrootsB ▸ Finset.mem_singleton_self b₀
      | 1 => exact hrootsA ▸ Finset.mem_insert_self a₀ {a₁}
      | 2 => exact hrootsA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
    · rcases (mem_retractGFunc_premise_iff a).mp ha with rfl | rfl
      · rw [matchesAtomNat_rel_iff, hnorm, hrelG]
        convert Finset.mem_insert_self (pair2 b₀ a₀) {pair2 b₀ a₁} using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with | 0 => exact hb₀_m.2 | 1 => exact ha₀_m.2
      · rw [matchesAtomNat_rel_iff, hnorm, hrelG]
        convert Finset.mem_insert_of_mem (Finset.mem_singleton_self (pair2 b₀ a₁)) using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with | 0 => exact hb₀_m.2 | 1 => exact ha₁_m.2
  have hbound₅ : ∀ ρ ∈ ms₅, ∀ i, ρ i < (st₁.uf (retractGFunc.premSort i)).size := by
    intro ρ hρ i
    have hlt := (mem_ufRoots.mp (((mem_findMatches_iff st retractGFunc ρ).mp
      (Finset.mem_toList.mp hρ)).1 i)).1
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      change ρ ⟨0, _⟩ < (st.uf .B).push.size
      rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]
      exact Nat.lt_succ_of_lt hlt
    | 1 => exact hlt
    | 2 => exact hlt
  have hf5 := eqOnly_foldl_merge (s := .A) (seq := retractGFunc) rfl
    ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩ ms₅ st₁ true hbound₅
  set st₂ := ms₅.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
    let m := applyConclusionMatch acc'.1 retractGFunc ρ; (m.1, acc'.2 || m.2)) (st₁, true)
  have hstep : naiveRHLStep retractTheory st = (st₂.1.normalize, st₂.2) := by
    refine Prod.ext ?_ ?_
    · rw [naiveRHLStep_fst retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hfold1, hm2, hm3, hm4, hcm2, hcm3, hcm4,
        Bool.or_false, st₂, ms₅]
    · rw [naiveRHLStep_snd retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hfold1, hm2, hm3, hm4, hcm2, hcm3, hcm4,
        Bool.or_false, st₂, ms₅]
  rw [hstep]
  refine ⟨?_, hf5.2.2.2.2.1 rfl⟩
  have hufB₂ : st₂.1.uf .B = (st.uf .B).push := hf5.2.1 .B (by decide)
  have hszA₂ : (st₂.1.uf .A).size = (st.uf .A).size := hf5.2.2.1
  have hwf₂ : st₂.1.WellFormed := retract_wf_of_pairs
    (fun t ht ↦ by
      rw [hf5.1] at ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨by rw [hszA₂]; exact ha₁_m.1,
          by rw [hufB₂, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
             exact Nat.lt_succ_self _⟩
      · rcases Finset.mem_singleton.mp ht with rfl
        exact ⟨by rw [hszA₂]; exact ha₀_m.1,
          by rw [hufB₂, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
             exact Nat.lt_succ_of_lt hb₀_m.1⟩)
    (fun t ht ↦ by
      rw [hf5.1] at ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨by rw [hufB₂, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
                  exact Nat.lt_succ_of_lt hb₀_m.1,
          by rw [hszA₂]; exact ha₀_m.1⟩
      · rcases Finset.mem_singleton.mp ht with rfl
        exact ⟨by rw [hufB₂, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
                  exact Nat.lt_succ_of_lt hb₀_m.1,
          by rw [hszA₂]; exact ha₁_m.1⟩)
  have heq_a : (st₂.1.uf .A).Equiv a₀ a₁ :=
    hf5.2.2.2.2.2 _ hρ_witness ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl rfl
  have hrootsA₂ : ufRoots (st₂.1.uf .A) = {(st₂.1.uf .A).rootD a₀} :=
    ufRoots_singleton_of_pair_equiv hrootsA hf5.2.2.1 (hf5.2.2.2.1.equiv_mono .A) heq_a
  have hrootsB₂ : ufRoots (st₂.1.uf .B) = {b₀, b₁} := by
    rw [hufB₂, ufRoots_push_insert, hrootsB, Finset.pair_comm]
  refine ⟨FinRHLState.normalize_isCanonical hwf₂, (st₂.1.uf .A).rootD a₀, b₀, b₁, hb₀₁,
    hrootsA₂, hrootsB₂, ?_, ?_⟩
  · rw [FinRHLState.normalize_rels]
    simp only [hf5.1, st₁, Finset.image_insert, Finset.image_singleton, pair2_normTuple_f, hufB₂]
    have ha_eq : (st₂.1.uf .A).rootD a₁ = (st₂.1.uf .A).rootD a₀ := heq_a.symm
    rw [ha_eq, rootD_push_size, Batteries.UnionFind.root_push, hb₀_m.2, Finset.pair_comm]
  · rw [FinRHLState.normalize_rels]
    simp only [hf5.1, st₁, Finset.image_insert, Finset.image_singleton, pair2_normTuple_g, hufB₂]
    have ha_eq : (st₂.1.uf .A).rootD a₁ = (st₂.1.uf .A).rootD a₀ := heq_a.symm
    rw [ha_eq, Batteries.UnionFind.root_push, hb₀_m.2,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]

private theorem naiveRHLStep_retract_odd {st : FinRHLState retractSig}
    (h : IsOddRetractState st) :
    IsEvenRetractState (naiveRHLStep retractTheory st).1 ∧
    (naiveRHLStep retractTheory st).2 = true := by
  obtain ⟨hcan, a₀, b₀, b₁, hb₀₁, hrootsA, hrootsB, hrelF, hrelG⟩ := h
  have hnorm : st.normalize = st := FinRHLState.normalize_eq_self_of_isCanonical hcan
  have ha₀_m : a₀ < (st.uf .A).size ∧ (st.uf .A).rootD a₀ = a₀ :=
    mem_ufRoots.mp (hrootsA ▸ Finset.mem_singleton_self a₀)
  have hb₀_m : b₀ < (st.uf .B).size ∧ (st.uf .B).rootD b₀ = b₀ :=
    mem_ufRoots.mp (hrootsB ▸ Finset.mem_insert_self b₀ {b₁})
  have hb₁_m : b₁ < (st.uf .B).size ∧ (st.uf .B).rootD b₁ = b₁ :=
    mem_ufRoots.mp (hrootsB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
  have hm1 : (findMatches st retractFTotal).toList = [fun _ ↦ a₀] := by
    rw [findMatches_retractFTotal, hrootsA, Finset.image_singleton]
    exact toList_eq_singleton rfl
  have hm2_set : findMatches st retractGTotal = {fun _ ↦ b₀, fun _ ↦ b₁} := by
    rw [findMatches_retractGTotal, hrootsB, Finset.image_insert, Finset.image_singleton]
  have hne_g : (fun _ : Fin 1 ↦ b₀) ≠ (fun _ : Fin 1 ↦ b₁) := fun h ↦ hb₀₁ (congrFun h 0)
  have hm2_cases := toList_eq_pair hne_g hm2_set
  have hne_ax : pair2 a₀ b₀ ≠ pair2 a₀ b₁ := fun h ↦ hb₀₁ (pair2_ext h).2
  have hm3_set : findMatches st retractAx = {pair2 a₀ b₀, pair2 a₀ b₁} :=
    (findMatches_retractAx hcan).trans hrelF
  have hm3_cases := toList_eq_pair hne_ax hm3_set
  have hm5 : (findMatches st retractGFunc).toList = [fun i ↦ if i.1 = 0 then b₀ else a₀] :=
    findMatches_retractGFunc_singleton hcan (hrootsB ▸ Finset.mem_insert_self b₀ {b₁})
      (hrootsA ▸ Finset.mem_singleton_self a₀) hrelG
  -- Step 1 (`retractFTotal`): no-op on `a₀`.
  have hex1 : HasCanonExtension st retractFTotal (fun _ ↦ a₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ b₀, fun _ ↦ hrootsB ▸ Finset.mem_insert_self b₀ {b₁}, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff, hnorm, hrelF]
    convert Finset.mem_insert_self (pair2 a₀ b₀) {pair2 a₀ b₁} using 1
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => exact ha₀_m.2 | 1 => exact hb₀_m.2
  have hcm1 : applyConclusionMatch st retractFTotal (fun _ ↦ a₀) = (st, false) :=
    applyConclusionMatch_of_hasCanonExtension hex1
  -- Step 2 (`retractGTotal`): `b₀` no-op, `b₁` pushes fresh `a₁` and inserts `g(b₁, a₁)`.
  set a₁ := (st.uf .A).size
  have ha₀₁ : a₀ ≠ a₁ := Nat.ne_of_lt ha₀_m.1
  set st₁ : FinRHLState retractSig :=
    { uf := fun s ↦ if s = .A then (st.uf .A).push else st.uf s
      rels := fun r ↦ match r with
        | .f => {pair2 a₀ b₀, pair2 a₀ b₁}
        | .g => {pair2 b₁ a₁, pair2 b₀ a₀} }
  have hex_b₀ : HasCanonExtension st retractGTotal (fun _ ↦ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ a₀, fun _ ↦ hrootsA ▸ Finset.mem_singleton_self a₀, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff, hnorm, hrelG, Finset.mem_singleton]
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => exact hb₀_m.2 | 1 => exact ha₀_m.2
  have hno_b₁ : ¬ HasCanonExtension st retractGTotal (fun _ ↦ b₁) := by
    rw [hasCanonExtension_iff]
    rintro ⟨τ, _, ha⟩
    have h0 := ha _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm, hrelG, Finset.mem_singleton] at h0
    have h0' := congrFun h0 ⟨0, by decide⟩
    change (st.uf .B).rootD b₁ = b₀ at h0'
    rw [hb₁_m.2] at h0'
    exact hb₀₁ h0'.symm
  have hcm_b₀ : applyConclusionMatch st retractGTotal (fun _ ↦ b₀) = (st, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_b₀
  have hcm_b₁ : applyConclusionMatch st retractGTotal (fun _ ↦ b₁) = (st₁, true) := by
    rw [applyConclusionMatch_retractGTotal_of_not_ext hno_b₁]
    congr 1; congr 1
    funext r; cases r
    · exact hrelF
    · rw [hrelG]
  have hex_b₀_st₁ : HasCanonExtension st₁ retractGTotal (fun _ ↦ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨fun _ ↦ a₀, fun _ ↦ ?_, fun a ha ↦ ?_⟩
    · change a₀ ∈ ufRoots (st.uf .A).push
      rw [ufRoots_push_insert,
        hrootsA]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rcases List.mem_singleton.mp ha with rfl
      rw [matchesAtomNat_rel_iff]
      refine Finset.mem_image.mpr ⟨pair2 b₀ a₀,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        ?_⟩
      funext i; rcases i with ⟨k, hk⟩
      match k with | 0 => rfl | 1 => rfl
  have hcm_b₀_st₁ : applyConclusionMatch st₁ retractGTotal (fun _ ↦ b₀) = (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_b₀_st₁
  have hfold2 : (findMatches st retractGTotal).toList.foldl
      (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
        let m := applyConclusionMatch acc'.1 retractGTotal ρ; (m.1, acc'.2 || m.2)) (st, false) =
      (st₁, true) := by
    rcases hm2_cases with h2 | h2 <;> rw [h2] <;>
      simp [List.foldl_cons, List.foldl_nil, hcm_b₀, hcm_b₁, hcm_b₀_st₁]
  -- Step 3 (`retractAx`): `(a₀, b₀)` no-op, `(a₀, b₁)` inserts `(b₁, a₀)` into `g`.
  set st₂ : FinRHLState retractSig :=
    { uf := st₁.uf
      rels := fun r ↦ match r with
        | .f => {pair2 a₀ b₀, pair2 a₀ b₁}
        | .g => {pair2 b₁ a₀, pair2 b₁ a₁, pair2 b₀ a₀} }
  have hex_ax0 : HasCanonExtension st₁ retractAx (pair2 a₀ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff]
    refine Finset.mem_image.mpr ⟨pair2 b₀ a₀,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      ?_⟩
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  have hnorm_st₁_g : st₁.normalize.rels .g = {pair2 b₁ a₁, pair2 b₀ a₀} := by
    rw [FinRHLState.normalize_rels]
    simp only [st₁, Finset.image_insert, Finset.image_singleton, pair2_normTuple_g, ↓reduceIte,
      reduceCtorEq]
    rw [hb₁_m.2, hb₀_m.2, rootD_push_size, Batteries.UnionFind.root_push, ha₀_m.2]
  have hno_ax1 : ¬ HasCanonExtension st₁ retractAx (pair2 a₀ b₁) := by
    rw [hasCanonExtension_iff]
    rintro ⟨_, _, ha⟩
    have h0 := ha _ List.mem_cons_self
    rw [matchesAtomNat_rel_iff, hnorm_st₁_g, Finset.mem_insert, Finset.mem_singleton] at h0
    have h0' : pair2 b₁ a₀ = pair2 b₁ a₁ ∨ pair2 b₁ a₀ = pair2 b₀ a₀ := by
      convert h0 using 2 <;>
      · funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => exact hb₁_m.2.symm
        | 1 =>
          change a₀ = (st.uf .A).push.rootD a₀
          exact ((Batteries.UnionFind.root_push).trans ha₀_m.2).symm
    rcases h0' with h0 | h0
    · exact ha₀₁ (pair2_ext h0).2
    · exact hb₀₁ (pair2_ext h0).1.symm
  have hcm_ax0 : applyConclusionMatch st₁ retractAx (pair2 a₀ b₀) = (st₁, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_ax0
  have hcm_ax1 : applyConclusionMatch st₁ retractAx (pair2 a₀ b₁) = (st₂, true) := by
    rw [applyConclusionMatch_retractAx_of_not_ext hno_ax1]
    congr 1
  have hex_ax0_st₂ : HasCanonExtension st₂ retractAx (pair2 a₀ b₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    rw [matchesAtomNat_rel_iff]
    refine Finset.mem_image.mpr ⟨pair2 b₀ a₀,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
    funext i; rcases i with ⟨k, hk⟩
    match k with | 0 => rfl | 1 => rfl
  have hcm_ax0_st₂ : applyConclusionMatch st₂ retractAx (pair2 a₀ b₀) = (st₂, false) :=
    applyConclusionMatch_of_hasCanonExtension hex_ax0_st₂
  have hfold3 : (findMatches st retractAx).toList.foldl
      (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
        let m := applyConclusionMatch acc'.1 retractAx ρ; (m.1, acc'.2 || m.2)) (st₁, true) =
      (st₂, true) := by
    rcases hm3_cases with h3 | h3 <;> rw [h3] <;>
      simp [List.foldl_cons, List.foldl_nil, hcm_ax0, hcm_ax1, hcm_ax0_st₂]
  -- Step 4 (`retractFFunc`): equality-only fold on `.B`, merges `b₀` and `b₁`!
  set ms₄ := (findMatches st retractFFunc).toList
  have hρ_witness : (fun i : Fin 3 ↦ match i with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => b₀ | ⟨2, _⟩ => b₁) ∈
      ms₄ := by
    rw [Finset.mem_toList, mem_findMatches_iff]
    refine ⟨fun v ↦ ?_, fun a ha ↦ ?_⟩
    · rcases v with ⟨k, hk⟩
      match k with
      | 0 => exact hrootsA ▸ Finset.mem_singleton_self a₀
      | 1 => exact hrootsB ▸ Finset.mem_insert_self b₀ {b₁}
      | 2 => exact hrootsB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    · rcases (mem_retractFFunc_premise_iff a).mp ha with rfl | rfl
      · rw [matchesAtomNat_rel_iff, hnorm, hrelF]
        convert Finset.mem_insert_self (pair2 a₀ b₀) {pair2 a₀ b₁} using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with | 0 => exact ha₀_m.2 | 1 => exact hb₀_m.2
      · rw [matchesAtomNat_rel_iff, hnorm, hrelF]
        convert Finset.mem_insert_of_mem (Finset.mem_singleton_self (pair2 a₀ b₁)) using 1
        funext i; rcases i with ⟨k, hk⟩
        match k with | 0 => exact ha₀_m.2 | 1 => exact hb₁_m.2
  have hbound₄ : ∀ ρ ∈ ms₄, ∀ i, ρ i < (st₂.uf (retractFFunc.premSort i)).size := by
    intro ρ hρ i
    have hlt := (mem_ufRoots.mp (((mem_findMatches_iff st retractFFunc ρ).mp
      (Finset.mem_toList.mp hρ)).1 i)).1
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      change ρ ⟨0, _⟩ < (st.uf .A).push.size
      rw [Cslib.DataStructure.DisjointSet.UnionFind.size_push]
      exact Nat.lt_succ_of_lt hlt
    | 1 => exact hlt
    | 2 => exact hlt
  have hf4 := eqOnly_foldl_merge (s := .B) (seq := retractFFunc) rfl
    ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩ ms₄ st₂ true hbound₄
  set st₃ := ms₄.foldl (fun (acc' : FinRHLState retractSig × Bool) ρ ↦
    let m := applyConclusionMatch acc'.1 retractFFunc ρ; (m.1, acc'.2 || m.2)) (st₂, true)
  -- Step 5 (`retractGFunc`): single match `(b₀, a₀, a₀)` is already reflexive (`a₀ = a₀`)!
  have hex5 : HasCanonExtension st₃.1 retractGFunc (fun i ↦ if i.1 = 0 then b₀ else a₀) := by
    rw [hasCanonExtension_iff]
    refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
    rcases List.mem_singleton.mp ha with rfl
    exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr Batteries.UnionFind.Equiv.rfl
  have hcm5 : applyConclusionMatch st₃.1 retractGFunc (fun i ↦ if i.1 = 0 then b₀ else a₀) =
      (st₃.1, false) :=
    applyConclusionMatch_of_hasCanonExtension hex5
  have hstep : naiveRHLStep retractTheory st = (st₃.1.normalize, st₃.2) := by
    refine Prod.ext ?_ ?_
    · rw [naiveRHLStep_fst retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hcm1, hfold2, hfold3, hm5, hcm5,
        Bool.or_false, st₃, ms₄]
    · rw [naiveRHLStep_snd retractTheory, retractTheory_map]
      simp only [List.foldl_cons, List.foldl_nil, hm1, hcm1, hfold2, hfold3, hm5, hcm5,
        Bool.or_false, st₃, ms₄]
  rw [hstep]
  refine ⟨?_, hf4.2.2.2.2.1 rfl⟩
  have hufA₃ : st₃.1.uf .A = (st.uf .A).push := hf4.2.1 .A (by decide)
  have hszB₃ : (st₃.1.uf .B).size = (st.uf .B).size := hf4.2.2.1
  have hwf₃ : st₃.1.WellFormed := retract_wf_of_pairs
    (fun t ht ↦ by
      rw [hf4.1] at ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨by rw [hufA₃, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
                  exact Nat.lt_succ_of_lt ha₀_m.1,
          by rw [hszB₃]; exact hb₀_m.1⟩
      · rcases Finset.mem_singleton.mp ht with rfl
        exact ⟨by rw [hufA₃, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
                  exact Nat.lt_succ_of_lt ha₀_m.1,
          by rw [hszB₃]; exact hb₁_m.1⟩)
    (fun t ht ↦ by
      rw [hf4.1] at ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨by rw [hszB₃]; exact hb₁_m.1,
          by rw [hufA₃, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
             exact Nat.lt_succ_of_lt ha₀_m.1⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨by rw [hszB₃]; exact hb₁_m.1,
            by rw [hufA₃, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
               exact Nat.lt_succ_self _⟩
        · rcases Finset.mem_singleton.mp ht with rfl
          exact ⟨by rw [hszB₃]; exact hb₀_m.1,
            by rw [hufA₃, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
               exact Nat.lt_succ_of_lt ha₀_m.1⟩)
  have heq_b : (st₃.1.uf .B).Equiv b₀ b₁ :=
    hf4.2.2.2.2.2 _ hρ_witness ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl rfl
  have hrootsB₃ : ufRoots (st₃.1.uf .B) = {(st₃.1.uf .B).rootD b₀} :=
    ufRoots_singleton_of_pair_equiv hrootsB hf4.2.2.1 (hf4.2.2.2.1.equiv_mono .B) heq_b
  have hrootsA₃ : ufRoots (st₃.1.uf .A) = {a₀, a₁} := by
    rw [hufA₃, ufRoots_push_insert, hrootsA, Finset.pair_comm]
  refine ⟨FinRHLState.normalize_isCanonical hwf₃, a₀, a₁, (st₃.1.uf .B).rootD b₀, ha₀₁,
    hrootsA₃, hrootsB₃, ?_, ?_⟩
  · rw [FinRHLState.normalize_rels]
    simp only [hf4.1, st₂, Finset.image_insert, Finset.image_singleton, pair2_normTuple_f, hufA₃]
    have hb_eq : (st₃.1.uf .B).rootD b₁ = (st₃.1.uf .B).rootD b₀ := heq_b.symm
    rw [hb_eq, Batteries.UnionFind.root_push, ha₀_m.2,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  · rw [FinRHLState.normalize_rels]
    simp only [hf4.1, st₂, Finset.image_insert, Finset.image_singleton, pair2_normTuple_g, hufA₃]
    have hb_eq : (st₃.1.uf .B).rootD b₁ = (st₃.1.uf .B).rootD b₀ := heq_b.symm
    rw [hb_eq, Batteries.UnionFind.root_push, ha₀_m.2, rootD_push_size]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton, a₁]; tauto

/-- Non-termination of naive RHL evaluation on `retractTheory` starting from `A = {a₀}, B = ∅`:
every iteration `n` strictly modifies the state (`changed = true`), alternating indefinitely
between the `f`-adjoining and `g`-adjoining states (`main.tex:398-416`). -/
theorem naiveRHL_retract_nonterminating :
    ∀ n : ℕ, (naiveRHLStep retractTheory (naiveRHLRun retractTheory retractInit n)).2 = true := by
  have hinv : ∀ k : ℕ,
      IsEvenRetractState (naiveRHLRun retractTheory retractInit (2 * k + 2)) ∧
      IsOddRetractState (naiveRHLRun retractTheory retractInit (2 * k + 3)) := by
    intro k
    induction k with
    | zero =>
      have h1 := naiveRHLStep_retract_init
      have h2 := naiveRHLStep_retract_step1 h1.1
      have h3 := naiveRHLStep_retract_even h2.1
      exact ⟨h2.1, h3.1⟩
    | succ k ih =>
      have hev := naiveRHLStep_retract_odd ih.2
      have hodd := naiveRHLStep_retract_even hev.1
      exact ⟨hev.1, hodd.1⟩
  intro n
  match n with
  | 0 => exact naiveRHLStep_retract_init.2
  | 1 => exact (naiveRHLStep_retract_step1 naiveRHLStep_retract_init.1).2
  | n + 2 =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have heq : n + 2 = 2 * (n / 2) + 2 := by omega
      rw [heq]
      exact (naiveRHLStep_retract_even (hinv (n / 2)).1).2
    · have heq : n + 2 = 2 * (n / 2) + 3 := by omega
      rw [heq]
      exact (naiveRHLStep_retract_odd (hinv (n / 2)).2).2

/-! ### Reformulated retraction theory terminates in 1 step (`main.tex:419`) -/

/-- Combined axiom `x : A ⟹ ∃ y : B, f(x, y) ∧ g(y, x)` (the RHL lowering of `x : A ⟹ g(f(x)) = x`,
`main.tex:419`). -/
abbrev altRetractAx : RHLSequent retractSig where
  nPrem := 1
  premSort _ := .A
  premise := [.sort 0]
  nExt := 1
  extSort _ := .B
  conclusion :=
    [.rel .f (fun i ↦ if i.1 = 0 then .inl 0 else .inr 0)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl),
     .rel .g (fun i ↦ if i.1 = 0 then .inr 0 else .inl 0)
      (fun i ↦ by rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl)]

/-- Alternative axiomatization of `retractTheory` replacing axioms 1 and 3 with `altRetractAx`
(`main.tex:419`). -/
@[expose]
def altRetractTheory : List (RHLSequent retractSig) :=
  [altRetractAx, retractGTotal, retractFFunc, retractGFunc]

/-- `altRetractTheory` and `retractTheory` have the exact same models (`main.tex:419`). -/
theorem altRetractTheory_equiv_retractTheory (M : RHLStructure.{0, 0, 0} retractSig) :
    SatisfiesTheory M altRetractTheory ↔ SatisfiesTheory M retractTheory := by
  simp only [satisfiesTheory_iff, altRetractTheory, mem_retractTheory_iff, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · intro h seq hseq
    rcases hseq with rfl | rfl | rfl | rfl | rfl
    · rw [satisfiesSequent_iff]
      intro ρ _
      have ha := (satisfiesSequent_iff _ _).mp (h altRetractAx (.inl rfl)) ρ
        ((satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
          rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_sort]; trivial)
      obtain ⟨τ, hτ⟩ := ha
      exact ⟨τ, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
        rcases List.mem_singleton.mp ha with rfl
        exact (satisfiesFormula_iff _ _ _).mp hτ _ List.mem_cons_self⟩
    · exact h retractGTotal (.inr (.inl rfl))
    · rw [satisfiesSequent_iff]
      intro ρ hρ
      have hfab := (satisfiesFormula_iff _ _ _).mp hρ _ List.mem_cons_self
      rw [satisfiesAtom_rel] at hfab
      obtain ⟨τ, hτ⟩ := (satisfiesSequent_iff _ _).mp (h altRetractAx (.inl rfl))
        (fun _ ↦ ρ ⟨0, by decide⟩)
        ((satisfiesFormula_iff _ _ _).mpr fun a ha ↦ by
          rcases List.mem_singleton.mp ha with rfl; rw [satisfiesAtom_sort]; trivial)
      have hfaτ := (satisfiesFormula_iff _ _ _).mp hτ _ List.mem_cons_self
      have hgτa := (satisfiesFormula_iff _ _ _).mp hτ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [satisfiesAtom_rel] at hfaτ hgτa
      -- Use `retractFFunc` to prove `ρ 1 = τ 0`!
      let ρf : ∀ i : Fin 3, M.carrier (retractFFunc.premSort i) := fun i ↦
        match i with | ⟨0, _⟩ => ρ ⟨0, by decide⟩ | ⟨1, _⟩ => ρ ⟨1, by decide⟩ | ⟨2, _⟩ => τ 0
      have hpf : SatisfiesFormula M ρf retractFFunc.premise := by
        rw [satisfiesFormula_iff]; intro a ha
        rcases (mem_retractFFunc_premise_iff a).mp ha with rfl | rfl
        · rw [satisfiesAtom_rel]; convert hfab using 1
          funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
        · rw [satisfiesAtom_rel]; convert hfaτ using 1
          funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      obtain ⟨_, hconc⟩ := (satisfiesSequent_iff _ _).mp (h retractFFunc (.inr (.inr (.inl rfl))))
        ρf hpf
      have heq := (satisfiesFormula_iff _ _ _).mp hconc _ List.mem_cons_self
      have hbeq : ρ ⟨1, by decide⟩ = τ 0 := (satisfiesAtom_eq M (combineAssign ρf _) _ _ _).mp heq
      refine ⟨fun w ↦ Fin.elim0 w, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      rw [satisfiesAtom_rel]
      convert hgτa using 1
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 => exact hbeq
      | 1 => rfl
    · exact h retractFFunc (.inr (.inr (.inl rfl)))
    · exact h retractGFunc (.inr (.inr (.inr rfl)))
  · intro h seq hseq
    rcases hseq with rfl | rfl | rfl | rfl
    · rw [satisfiesSequent_iff]
      intro ρ hρ
      obtain ⟨τ, hτ⟩ := (satisfiesSequent_iff _ _).mp (h retractFTotal (.inl rfl)) ρ hρ
      have hfaτ := (satisfiesFormula_iff _ _ _).mp hτ _ List.mem_cons_self
      rw [satisfiesAtom_rel] at hfaτ
      let ρr : ∀ i : Fin 2, M.carrier (retractAx.premSort i) := fun i ↦
        match i with | ⟨0, _⟩ => ρ 0 | ⟨1, _⟩ => τ 0
      have hpr : SatisfiesFormula M ρr retractAx.premise := by
        rw [satisfiesFormula_iff]; intro a ha
        rcases List.mem_singleton.mp ha with rfl
        rw [satisfiesAtom_rel]; convert hfaτ using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
      obtain ⟨_, hgr⟩ := (satisfiesSequent_iff _ _).mp (h retractAx (.inr (.inr (.inl rfl)))) ρr hpr
      have hgτa := (satisfiesFormula_iff _ _ _).mp hgr _ List.mem_cons_self
      rw [satisfiesAtom_rel] at hgτa
      refine ⟨τ, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
      simp only [altRetractAx, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [satisfiesAtom_rel]; exact hfaτ
      · rw [satisfiesAtom_rel]; convert hgτa using 1
        funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    · exact h retractGTotal (.inr (.inl rfl))
    · exact h retractFFunc (.inr (.inr (.inr (.inl rfl))))
    · exact h retractGFunc (.inr (.inr (.inr (.inr rfl))))

/-- Under `altRetractTheory`, naive RHL evaluation on `retractInit` (`A = {a₀}, B = ∅`)
terminates after 1 step (`changed = false` at step 1, `main.tex:419`). -/
theorem altRetractTheory_naive_terminates :
    (naiveRHLStep altRetractTheory (naiveRHLRun altRetractTheory retractInit 1)).2 = false := by
  have hrootsA0 : ufRoots (retractInit.uf .A) = {0} := by
    have he : ufRoots Batteries.UnionFind.empty = ∅ := by ext x; simp [mem_ufRoots]
    rw [retractInit_uf_A]
    simpa [he] using ufRoots_push_insert Batteries.UnionFind.empty
  have hrootsB0 : ufRoots (retractInit.uf .B) = ∅ := by
    rw [retractInit_uf_B]
    ext x; simp [mem_ufRoots]
  have hcan0 : retractInit.IsCanonical := by
    rw [FinRHLState.isCanonical_iff]
    exact ⟨retractInit_wellFormed, fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  have hm1 : (findMatches retractInit altRetractAx).toList = [fun _ ↦ 0] := by
    have he : findMatches retractInit altRetractAx = {fun _ ↦ 0} := by
      ext ρ; rw [mem_findMatches_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, _⟩
        funext v; rw [Subsingleton.elim v 0]
        exact Finset.mem_singleton.mp (hrootsA0 ▸ hr 0)
      · rintro rfl
        refine ⟨fun _ ↦ hrootsA0 ▸ Finset.mem_singleton_self 0, fun a ha ↦ ?_⟩
        rcases List.mem_singleton.mp ha with rfl
        rw [matchesAtomNat_sort_iff]
        exact (mem_ufRoots.mp (hrootsA0 ▸ Finset.mem_singleton_self 0)).1
    exact toList_eq_singleton he
  have hm2 : (findMatches retractInit retractGTotal).toList = [] := by
    rw [findMatches_retractGTotal, hrootsB0, Finset.image_empty]; exact Finset.toList_empty
  have hm3 : (findMatches retractInit retractFFunc).toList = [] := by
    have he : findMatches retractInit retractFFunc = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hp := ((mem_findMatches_iff _ _ _).mp hmem).2
      have h0 := hp _ List.mem_cons_self
      rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hcan0] at h0
      exact Finset.notMem_empty _ h0
    rw [he]; exact Finset.toList_empty
  have hm4 : (findMatches retractInit retractGFunc).toList = [] := by
    have he : findMatches retractInit retractGFunc = ∅ := by
      ext ρ; simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hp := ((mem_findMatches_iff _ _ _).mp hmem).2
      have h0 := hp _ List.mem_cons_self
      rw [matchesAtomNat_rel_iff, FinRHLState.normalize_eq_self_of_isCanonical hcan0] at h0
      exact Finset.notMem_empty _ h0
    rw [he]; exact Finset.toList_empty
  have hno0 : ¬ HasCanonExtension retractInit altRetractAx (fun _ ↦ 0) := by
    rw [hasCanonExtension_iff]; rintro ⟨τ, hτ, _⟩
    exact Finset.notMem_empty _ (hrootsB0 ▸ hτ 0)
  set st₁ : FinRHLState retractSig :=
    { uf := fun _ ↦ Batteries.UnionFind.empty.push
      rels := fun r ↦ match r with | .f => {pair2 0 0} | .g => {pair2 0 0} }
  have hr0 : Batteries.UnionFind.empty.push.rootD 0 = 0 := rootD_push_size Batteries.UnionFind.empty
  have hnorm1 : st₁.normalize = st₁ := by
    refine FinRHLState.normalize_eq_self_of_isCanonical ((FinRHLState.isCanonical_iff _).mpr ⟨?_,
      ?_⟩)
    · rw [FinRHLState.wellFormed_iff]
      intro r t ht i
      cases r <;> rcases Finset.mem_singleton.mp ht with rfl <;>
        (rcases i with ⟨k, hk⟩; match k with
          | 0 => rw [pair2_zero]; simp [st₁, Cslib.DataStructure.DisjointSet.UnionFind.size_push]
          | 1 => rw [pair2_one]; simp [st₁, Cslib.DataStructure.DisjointSet.UnionFind.size_push])
    · intro r t ht i
      cases r <;> rcases Finset.mem_singleton.mp ht with rfl <;>
        (rcases i with ⟨k, hk⟩; match k with
          | 0 => rw [pair2_zero]; exact hr0
          | 1 => rw [pair2_one]; exact hr0)
  have hrun1 : naiveRHLRun altRetractTheory retractInit 1 = st₁ := by
    have hcm : (applyConclusionMatch retractInit altRetractAx (fun _ ↦ 0)).1 = st₁ := by
      rw [applyConclusionMatch_of_not_hasCanonExtension hno0]
      simp only [pushFreshVars_one, altRetractAx, applyConclusionAtoms_cons,
        applyConclusionAtoms_nil, applyConclusionAtom_rel, st₁]
      congr 1
      · funext s; cases s <;> rfl
      · funext r; cases r
        · simp only [↓reduceDIte, reduceCtorEq]
          rw [retractInit_rels]
          change insert _ ∅ = insert (pair2 0 0) ∅
          congr 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
        · simp only [↓reduceDIte, reduceCtorEq]
          rw [retractInit_rels]
          change insert _ ∅ = insert (pair2 0 0) ∅
          congr 1; funext i; rcases i with ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
    rw [naiveRHLRun_succ altRetractTheory, naiveRHLRun_zero altRetractTheory,
      naiveRHLStep_fst altRetractTheory]
    simp only [altRetractTheory, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      hm1, hm2, hm3, hm4, hcm, hnorm1]
  rw [hrun1]
  have hroots1 : ∀ s, ufRoots (st₁.uf s) = {0} := fun s ↦ by
    have he : ufRoots Batteries.UnionFind.empty = ∅ := by ext x; simp [mem_ufRoots]
    simpa [st₁, he] using ufRoots_push_insert Batteries.UnionFind.empty
  -- Every match in `st₁` for any sequent in `altRetractTheory` already has a canonical extension!
  have hall_ext : ∀ seq ∈ altRetractTheory, ∀ ρ ∈ findMatches st₁ seq,
      HasCanonExtension st₁ seq ρ := by
    intro seq hseq ρ hρ
    have hm := (mem_findMatches_iff st₁ seq ρ).mp hρ
    have hρ0 : ∀ v, ρ v = 0 := fun v ↦ Finset.mem_singleton.mp (hroots1 _ ▸ hm.1 v)
    simp only [altRetractTheory, List.mem_cons, List.not_mem_nil, or_false] at hseq
    rw [hasCanonExtension_iff]
    rcases hseq with rfl | rfl | rfl | rfl
    · refine ⟨fun _ ↦ 0, fun _ ↦ hroots1 .B ▸ Finset.mem_singleton_self 0, fun a ha ↦ ?_⟩
      simp only [altRetractAx, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
      · rw [matchesAtomNat_rel_iff, hnorm1]
        simp only [st₁]
        rw [Finset.mem_singleton]
        funext i; rcases i with ⟨k, hk⟩
        match k with
        | 0 => rw [FinRHLState.normTuple_eval, pair2_zero]; simp [hρ0, hr0]
        | 1 => rw [FinRHLState.normTuple_eval, pair2_one]; simp [hρ0, hr0]
    · refine ⟨fun _ ↦ 0, fun _ ↦ hroots1 .A ▸ Finset.mem_singleton_self 0, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      rw [matchesAtomNat_rel_iff, hnorm1]
      simp only [st₁]
      rw [Finset.mem_singleton]
      funext i; rcases i with ⟨k, hk⟩
      match k with
      | 0 => rw [FinRHLState.normTuple_eval, pair2_zero]; simp [hρ0, hr0]
      | 1 => rw [FinRHLState.normTuple_eval, pair2_one]; simp [hr0]
    · refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr
        (by simp only [Sum.elim_inl, hρ0]; exact Batteries.UnionFind.Equiv.rfl)
    · refine ⟨Fin.elim0, fun w ↦ Fin.elim0 w, fun a ha ↦ ?_⟩
      rcases List.mem_singleton.mp ha with rfl
      exact (matchesAtomNat_eq_iff _ _ _ _ _).mpr
        (by simp only [Sum.elim_inl, hρ0]; exact Batteries.UnionFind.Equiv.rfl)
  have hfold_false : ∀ (items : List (Σ seq : RHLSequent retractSig, List (Fin seq.nPrem → ℕ))),
      (∀ it ∈ items, ∀ ρ ∈ it.2, HasCanonExtension st₁ it.1 ρ) →
      items.foldl (fun (acc : FinRHLState retractSig × Bool)
          (item : Σ seq : RHLSequent retractSig, List (Fin seq.nPrem → ℕ)) ↦
        item.2.foldl (fun (acc' : FinRHLState retractSig × Bool) (ρ : Fin item.1.nPrem → ℕ) ↦
          let m := applyConclusionMatch acc'.1 item.1 ρ; (m.1, acc'.2 || m.2)) acc) (st₁, false) =
        (st₁, false) := by
    intro items
    induction items with
    | nil => intro _; rfl
    | cons it rest ih =>
      intro hitems
      simp only [List.foldl_cons]
      have hinner : ∀ (ms : List (Fin it.1.nPrem → ℕ)),
          (∀ ρ ∈ ms, HasCanonExtension st₁ it.1 ρ) →
          ms.foldl (fun (acc' : FinRHLState retractSig × Bool) (ρ : Fin it.1.nPrem → ℕ) ↦
            let m := applyConclusionMatch acc'.1 it.1 ρ; (m.1, acc'.2 || m.2)) (st₁, false) =
            (st₁, false) := by
        intro ms
        induction ms with
        | nil => intro _; rfl
        | cons ρ r ih' =>
          intro hms
          simp only [List.foldl_cons]
          have hcm : applyConclusionMatch st₁ it.1 ρ = (st₁, false) :=
            applyConclusionMatch_of_hasCanonExtension (hms ρ List.mem_cons_self)
          rw [hcm]
          exact ih' (fun ρ' hρ' ↦ hms ρ' (List.mem_cons_of_mem _ hρ'))
      rw [hinner it.2 (hitems it List.mem_cons_self)]
      exact ih (fun it' hit' ↦ hitems it' (List.mem_cons_of_mem _ hit'))
  have heq := hfold_false
    (altRetractTheory.map fun seq ↦ ⟨seq, (findMatches st₁ seq).toList⟩)
    (fun it hit ρ hρ ↦ by
      rcases List.mem_map.mp hit with ⟨seq, hseq, rfl⟩
      exact hall_ext seq hseq ρ (Finset.mem_toList.mp hρ))
  rw [naiveRHLStep_snd altRetractTheory, heq]


end Papers.arxiv_2302_05792
