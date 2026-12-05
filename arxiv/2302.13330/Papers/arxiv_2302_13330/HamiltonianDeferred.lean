module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.HamiltonianStrategy

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real

/-!
# Section 5.1 Deferred-Decision Filtration, Fiber Bijection, and Uniform Conditional Law

Deferred-decision equivalence `hamDeferredEquiv` masking only outside endpoints `z = (hist s).2`
of surviving red vertices `st.redEdge y = some (z, s)`, quotient filtration
`hamDeferredFiltration`, fiber bijection `hamFiberEquiv`, PMF constancy on equivalence classes,
and conditional uniform fiber law `hamFiber_integral_eq_sum` under standard Lean axioms for
*Power of $k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `hamRedFinset`, `hamOutFinset`, `hamDeferredSkeleton`, `hamDeferredEquiv`, `hamDeferredSetoid`,
  `hamDeferredKey`, `hamDeferredFiltration`, `hamVec`, `stronglyAdapted_hamVec`: deferred-decision
  filtration and adapted `(X, Y, R)` state process.
* `hamFiberEquiv`, `hamFiberEquiv_symm_redEdge_fst`, `hamFiberEquiv_symm_redEdge_none`,
  `hamFiberEquiv_symm_redLoad`, `historyPMF_hamAdaptiveStrategy_const_of_equiv`,
  `hamFiber_integral_eq_sum`: exact fiber bijection, PMF constancy, and uniform conditional law.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 589--606): deferred information exposure `H_t`
  and conditional uniform distribution of surviving red targets outside `P_t`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Deferred-Decision Skeleton, Filtration, and Unified Step Preservation -/

section DeferredFiltration

/-- Active red vertices `Red(t)` on `st.path`. -/
def hamRedFinset {n : ℕ} (st : HamState n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ st.isRed y = true

@[simp, grind =]
theorem mem_hamRedFinset {n : ℕ} (st : HamState n) (y : Fin n) :
    y ∈ hamRedFinset st ↔ st.isRed y = true := by
  simp [hamRedFinset]

/-- Outside vertices `Out(t) = [n] \ V(P_t)`. -/
def hamOutFinset {n : ℕ} (st : HamState n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ !(v ∈ st.path)

@[simp, grind =]
theorem mem_hamOutFinset {n : ℕ} (st : HamState n) (v : Fin n) :
    v ∈ hamOutFinset st ↔ v ∉ st.path := by
  simp [hamOutFinset]

/-- Exact cardinality `|hamOutFinset st| = n - st.path.length` when `st.path.Nodup`. -/
theorem card_hamOutFinset {n : ℕ} {st : HamState n} (hnd : st.path.Nodup) :
    (hamOutFinset st).card = n - st.path.length := by
  have heq : hamOutFinset st = st.path.toFinsetᶜ := by ext v; simp [hamOutFinset]
  rw [heq, Finset.card_compl, Fintype.card_fin, List.toFinset_card_of_nodup hnd]

/-- Exact cardinality `|hamRedFinset st| = st.numRed` on valid histories. -/
theorem card_hamRedFinset {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    (hamRedFinset (hamStateOfHist hist)).card = (hamStateOfHist hist).numRed :=
  (hamValidHist_color_counts hvalid).2.1

/-- `hamX hist + hamY hist ≤ n` on every legal history. -/
theorem hamX_add_hamY_le {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) : hamX hist + hamY hist ≤ n := by
  have hsp := hamValidHist_state_spec hvalid
  have hdisj : Disjoint (hamStateOfHist hist).path.toFinset
      (hamStateOfHist hist).matchedList.toFinset :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      hsp.2.2.2.1 v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hcard : (hamStateOfHist hist).path.length +
      2 * (hamStateOfHist hist).pairs.length ≤ n := by
    rw [← HamState.matchedList_length, ← List.toFinset_card_of_nodup hsp.2.1,
      ← List.toFinset_card_of_nodup hsp.2.2.1, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [hamX_def, hamY_def]; exact_mod_cast hcard

/-- Masked history projection hiding ONLY outside endpoints `z = (hist s).2` of surviving red
vertices `(st.redEdge (hist s).1).map Prod.snd = some s.1` (when `hamValidHist hist`). -/
def hamDeferredSkeleton {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) :
    Fin t → Fin n × Option (Fin n) :=
  let st := hamStateOfHist hist
  fun s ↦
    if (st.redEdge (hist s).1).map Prod.snd = some s.1 ∧ hamValidHist hist then
      ((hist s).1, none)
    else ((hist s).1, some (hist s).2)

theorem hamDeferredSkeleton_def {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n) (s : Fin t) :
    hamDeferredSkeleton hist s =
      if ((hamStateOfHist hist).redEdge (hist s).1).map Prod.snd = some s.1 ∧
          hamValidHist hist then
        ((hist s).1, none)
      else ((hist s).1, some (hist s).2) := (rfl)

/-- Deferred-decision equivalence `hamDeferredEquiv t h₁ h₂`: `h₁` and `h₂` agree on everything
except outside endpoints of surviving red edges at round `t`. -/
def hamDeferredEquiv {n : ℕ} [NeZero n] (t : ℕ) (h₁ h₂ : Fin t → Fin n × Fin n) : Prop :=
  hamDeferredSkeleton h₁ = hamDeferredSkeleton h₂

theorem hamDeferredEquiv_def {n : ℕ} [NeZero n] (t : ℕ) (h₁ h₂ : Fin t → Fin n × Fin n) :
    hamDeferredEquiv t h₁ h₂ ↔ hamDeferredSkeleton h₁ = hamDeferredSkeleton h₂ := (Iff.rfl)

/-- Setoid induced by `hamDeferredEquiv t` on `Fin t → Fin n × Fin n`. -/
def hamDeferredSetoid (n t : ℕ) [NeZero n] : Setoid (Fin t → Fin n × Fin n) where
  r := hamDeferredEquiv t
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem hamDeferredSetoid_r {n t : ℕ} [NeZero n] (h₁ h₂ : Fin t → Fin n × Fin n) :
    (hamDeferredSetoid n t).r h₁ h₂ ↔ hamDeferredEquiv t h₁ h₂ := (Iff.rfl)

/-- Quotient projection of a trajectory onto its `t`-round deferred-decision class. -/
def hamDeferredKey {n k : ℕ} [NeZero n] (t : ℕ) (ω : ℕ → StepSample n k) :
    Quotient (hamDeferredSetoid n t) :=
  Quotient.mk (hamDeferredSetoid n t) (SemiRandomStrategy.trajEdgePrefix t ω)

theorem hamDeferredKey_apply {n k : ℕ} [NeZero n] (t : ℕ) (ω : ℕ → StepSample n k) :
    hamDeferredKey t ω =
      Quotient.mk (hamDeferredSetoid n t) (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)

private lemma mem_splicePair_iff {n : ℕ} {L ins : List (Fin n)} {u y : Fin n}
    (hndL : L.Nodup) (hndI : ins.Nodup) (hins_ne : ins ≠ []) (hdisj : ∀ w ∈ ins, w ∉ L)
    (hadj : ∃ i : ℕ, ∃ hi : i + 1 < L.length,
      (L[i] = u ∧ L[i + 1] = y) ∨ (L[i] = y ∧ L[i + 1] = u)) :
    ∀ w : Fin n, w ∈ splicePair L u y ins ↔ w ∈ L ∨ w ∈ ins := by
  have htriv : ∀ M : List (Fin n), M.IsChain (fun _ _ ↦ True) := fun M ↦ by
    induction M with
    | nil => exact List.IsChain.nil
    | cons a t ih => cases t with
      | nil => exact List.IsChain.singleton a
      | cons b r => exact List.isChain_cons_cons.mpr ⟨trivial, ih⟩
  exact (splicePair_spec hndL hndI hins_ne hdisj hadj (fun _ _ _ ↦ trivial)
    (htriv L) (htriv ins) trivial trivial).2.2.1

private lemma caseC_splice_mem {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u y z : Fin n} {s₀ : ℕ}
    (hG : (hamStateOfHist hist).isGreen u = true)
    (hrn : (hamStateOfHist hist).redNeighbor u = some y)
    (hre : (hamStateOfHist hist).redEdge y = some (z, s₀)) :
    let st := hamStateOfHist hist
    (st.isUnsat z = true → ∀ w, w ∈ splicePair st.path u y [z] ↔ w ∈ st.path ∨ w = z) ∧
    (st.isUnsat z = false → ∃ q, findPartner st.pairs z = some q ∧
      ∀ w, w ∈ splicePair st.path u y [q, z] ↔ w ∈ st.path ∨ w = q ∨ w = z) := by
  set st := hamStateOfHist hist
  have hsp := hamValidHist_state_spec hvalid
  have hadj : ∃ i : ℕ, ∃ hi : i + 1 < st.path.length,
      (st.path[i] = u ∧ st.path[i + 1] = y) ∨ (st.path[i] = y ∧ st.path[i + 1] = u) := by
    obtain ⟨y', hy', _, h⟩ := redNeighbor_some_of_isGreen hG
    obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hrn); exact h
  have hz_np : z ∉ st.path := (hsp.2.2.2.2.1 y z s₀ hre).2.1
  refine ⟨fun _ w ↦ ?_, fun hzU ↦ ?_⟩
  · simpa only [List.mem_singleton] using mem_splicePair_iff hsp.2.1 (List.nodup_singleton z)
      (List.cons_ne_nil _ _) (fun a ha ↦ by simp only [List.mem_singleton] at ha; exact ha ▸ hz_np)
      hadj w
  · have hz_m : z ∈ st.pairs.map Prod.fst ++ st.pairs.map Prod.snd := by
      by_contra hm; simp [HamState.isUnsat_def, HamState.isMatched_def, HamState.matchedList_def,
        hz_np, hm] at hzU
    obtain ⟨q, hfp, hqz, _, hq_m⟩ := findPartner_some_of_mem
      (by simpa only [HamState.matchedList_def] using hsp.2.2.1) hz_m
    have hq_np : q ∉ st.path := fun h ↦
      hsp.2.2.2.1 q h (by simpa only [HamState.matchedList_def] using hq_m)
    refine ⟨q, hfp, fun w ↦ ?_⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using mem_splicePair_iff hsp.2.1
      (List.nodup_cons.mpr ⟨by simpa using hqz, List.nodup_singleton z⟩) (List.cons_ne_nil q [z])
      (fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl; exacts [hq_np, hz_np]) hadj w

private lemma mem_path_stepHamState {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) {u v x : Fin n} (hx : x ∈ (hamStateOfHist hist).path) :
    x ∈ (stepHamState t (hamStateOfHist hist) u v).path := by
  set st := hamStateOfHist hist
  rw [stepHamState_def]
  by_cases hU : st.isUnsat u = true
  · simp only [hU, ↓reduceIte]; split_ifs <;> exact hx
  · simp only [hU, Bool.false_eq_true, ↓reduceIte]
    by_cases hM : st.isMatched u = true
    · simp only [hM, ↓reduceIte]; cases findPartner st.pairs u with
      | none => exact hx
      | some w => simp [hx]
    · simp only [hM, Bool.false_eq_true, ↓reduceIte]
      by_cases hG : st.isGreen u = true
      · simp only [hG, ↓reduceIte]
        cases hrn : st.redNeighbor u with
        | none => exact hx
        | some y =>
          dsimp only; cases hre : st.redEdge y with
          | none => exact hx
          | some zs =>
            rcases zs with ⟨z, s₀⟩; dsimp only
            have hcs := caseC_splice_mem hvalid hG hrn hre
            by_cases hzU : st.isUnsat z = true
            · simp only [hzU, ↓reduceIte]; exact (hcs.1 hzU x).mpr (Or.inl hx)
            · simp only [hzU, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨q, hfp, hmem⟩ := hcs.2 (Bool.eq_false_iff.mpr hzU)
              rw [hfp]; exact (hmem x).mpr (Or.inl hx)
      · simp only [hG, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> exact hx

private lemma mem_path_castLE {n t₁ t₂ : ℕ} [NeZero n] (hle : t₁ ≤ t₂)
    {hist : Fin t₂ → Fin n × Fin n} (hvalid : hamValidHist hist) {x : Fin n}
    (hx : x ∈ (hamStateOfHist (hist ∘ Fin.castLE hle)).path) :
    x ∈ (hamStateOfHist hist).path := by
  induction t₂, hle using Nat.le_induction with
  | base => simpa using hx
  | succ m hm ih =>
    have hv_cs := hamValidHist_castSucc hvalid
    rw [hamStateOfHist_succ]
    exact mem_path_stepHamState hv_cs (ih hv_cs hx)

private lemma redEdge_stepHamState_some_imp {n : ℕ} (r : ℕ) (st : HamState n) (u v x z : Fin n)
    (s : ℕ) (h : (stepHamState r st u v).redEdge x = some (z, s)) :
    st.redEdge x = some (z, s) ∨
      (s = r ∧ x = u ∧ st.isUnsat u = false ∧ st.isMatched u = false ∧
        st.isGreen u = false ∧ (st.isPermissible u && decide (st.path.length < n)) = true) := by
  have hfilt : ∀ {p : Fin n → Prop} [DecidablePred p],
      (match st.redEdge x with
        | none => none
        | some (z', s') => if p z' then none else some (z', s')) = some (z, s) →
      st.redEdge x = some (z, s) := by
    intro p _ h0; cases hrx : st.redEdge x with
    | none => simp [hrx] at h0
    | some zs =>
      rcases zs with ⟨z', s'⟩; rw [hrx] at h0; dsimp only at h0; split_ifs at h0; exact h0
  rw [stepHamState_def] at h
  by_cases hU : st.isUnsat u = true
  · simp only [hU, ↓reduceIte] at h; split_ifs at h <;> exact Or.inl h
  · have hUf := Bool.eq_false_iff.mpr hU; simp only [hU, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hM : st.isMatched u = true
    · simp only [hM, ↓reduceIte] at h; cases hfp : findPartner st.pairs u with
      | none => rw [hfp] at h; exact Or.inl h
      | some w => rw [hfp] at h; exact Or.inl (hfilt h)
    · have hMf := Bool.eq_false_iff.mpr hM; simp only [hM, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hG : st.isGreen u = true
      · simp only [hG, ↓reduceIte] at h; cases hrn : st.redNeighbor u with
        | none => rw [hrn] at h; exact Or.inl h
        | some y =>
          rw [hrn] at h; dsimp only at h; cases hry : st.redEdge y with
          | none => rw [hry] at h; exact Or.inl h
          | some zs =>
            rw [hry] at h; dsimp only at h; by_cases hzU : st.isUnsat zs.1 = true
            · simp only [hzU, ↓reduceIte] at h; split_ifs at h; exact Or.inl (hfilt h)
            · simp only [hzU, Bool.false_eq_true, ↓reduceIte] at h
              cases hfp : findPartner st.pairs zs.1 with
              | none => rw [hfp] at h; exact Or.inl h
              | some q => rw [hfp] at h; dsimp only at h; split_ifs at h; exact Or.inl (hfilt h)
      · have hGf := Bool.eq_false_iff.mpr hG; simp only [hG, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hP : (st.isPermissible u && decide (st.path.length < n)) = true
        · simp only [hP, ↓reduceIte] at h; split_ifs at h with hxu
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact Or.inr ⟨rfl, hxu, hUf, hMf, hGf, hP⟩
          · exact Or.inl h
        · simp only [hP, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inl h

private lemma redEdge_castSucc_eq_some_of_lt {n t : ℕ} [NeZero n]
    {hist : Fin (t + 1) → Fin n × Fin n} {x z : Fin n} {s : ℕ} (hst : s < t)
    (hr : (hamStateOfHist hist).redEdge x = some (z, s)) :
    (hamStateOfHist (hist ∘ Fin.castSucc)).redEdge x = some (z, s) := by
  rw [hamStateOfHist_succ] at hr
  rcases redEdge_stepHamState_some_imp _ _ _ _ _ _ _ hr with h | ⟨rfl, _⟩
  · exact h
  · exact absurd hst (lt_irrefl _)

private lemma redEdge_castLE_eq_some_of_lt {n t₁ t₂ : ℕ} [NeZero n] (hle : t₁ ≤ t₂)
    {hist : Fin t₂ → Fin n × Fin n} {x z : Fin n} {s : ℕ} (hst : s < t₁)
    (hr : (hamStateOfHist hist).redEdge x = some (z, s)) :
    (hamStateOfHist (hist ∘ Fin.castLE hle)).redEdge x = some (z, s) := by
  induction t₂, hle using Nat.le_induction with
  | base => simpa using hr
  | succ m hm ih => exact ih (redEdge_castSucc_eq_some_of_lt (lt_of_lt_of_le hst hm) hr)

private lemma surviving_red_caseD_at_round {n t : ℕ} [NeZero n]
    {hist : Fin t → Fin n × Fin n} (hvalid : hamValidHist hist) (s : Fin t)
    (hs : ((hamStateOfHist hist).redEdge (hist s).1).map Prod.snd = some s.1) :
    let st_s := hamStateOfHist (hist ∘ Fin.castLE s.2.le)
    let u := (hist s).1
    let v := (hist s).2
    st_s.isUnsat u = false ∧ st_s.isMatched u = false ∧ st_s.isGreen u = false ∧
      (st_s.isPermissible u && decide (st_s.path.length < n)) = true ∧
      !(v ∈ st_s.path) = true := by
  obtain ⟨⟨z, s₀⟩, hre, hmap⟩ := Option.map_eq_some_iff.mp hs
  obtain rfl : s₀ = s.1 := hmap
  have hm := Nat.succ_le_of_lt s.2
  have hre_s1 := redEdge_castLE_eq_some_of_lt hm (Nat.lt_succ_self s.1) hre
  have hsnoc : hist ∘ Fin.castLE hm =
      Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist ∘ Fin.castLE s.2.le) (hist s) :=
    funext <| Fin.lastCases (by simp [Fin.castLE]) fun _ ↦ by simp [Fin.castLE]
  rw [hsnoc, hamStateOfHist_snoc] at hre_s1
  have hv_s := hamValidHist_castLE s.2.le hvalid
  have hv_s1 := hamValidHist_castLE hm hvalid; rw [hsnoc, hamValidHist_snoc] at hv_s1
  rcases redEdge_stepHamState_some_imp _ _ _ _ _ _ _ hre_s1 with h_old | ⟨_, _, hU, hM, hG, hP⟩
  · exact absurd ((hamValidHist_state_spec hv_s).2.2.2.2.1 _ _ _ h_old).2.2.1 (lt_irrefl _)
  · have hleg := hv_s1.2
    rw [HamState.isLegalEdge_def, hU, hM, hG, hP] at hleg
    simp only [Bool.false_eq_true, ↓reduceIte] at hleg
    exact ⟨hU, hM, hG, hP, hleg⟩

private lemma caseC_red_not_surviving {n t r : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) (hr : r + 1 ≤ t) {y z : Fin n} {s₀ : ℕ}
    (hU : (hamStateOfHist (hist ∘ Fin.castLE (Nat.le_of_succ_le hr))).isUnsat
      (hist ⟨r, hr⟩).1 = false)
    (hM : (hamStateOfHist (hist ∘ Fin.castLE (Nat.le_of_succ_le hr))).isMatched
      (hist ⟨r, hr⟩).1 = false)
    (hG : (hamStateOfHist (hist ∘ Fin.castLE (Nat.le_of_succ_le hr))).isGreen
      (hist ⟨r, hr⟩).1 = true)
    (hrn : (hamStateOfHist (hist ∘ Fin.castLE (Nat.le_of_succ_le hr))).redNeighbor
      (hist ⟨r, hr⟩).1 = some y)
    (hre : (hamStateOfHist (hist ∘ Fin.castLE (Nat.le_of_succ_le hr))).redEdge y = some (z, s₀)) :
    ((hamStateOfHist hist).redEdge y).map Prod.snd ≠ some s₀ := by
  intro hf; obtain ⟨⟨z', s₀'⟩, hre', hm'⟩ := Option.map_eq_some_iff.mp hf
  have hs_eq : s₀' = s₀ := hm'; subst s₀'
  have hr_le := Nat.le_of_succ_le hr; have hv_prev := hamValidHist_castLE hr_le hvalid
  have hlt := ((hamValidHist_state_spec hv_prev).2.2.2.2.1 y z s₀ hre).2.2.1
  have hr1 := redEdge_castLE_eq_some_of_lt hr (Nat.lt_succ_of_lt hlt) hre'
  have hsnoc : hist ∘ Fin.castLE hr =
      Fin.snoc (α := fun _ ↦ Fin n × Fin n) (hist ∘ Fin.castLE hr_le) (hist ⟨r, hr⟩) :=
    funext <| Fin.lastCases (by simp [Fin.castLE]) fun _ ↦ by simp [Fin.castLE]
  rw [hsnoc, hamStateOfHist_snoc, stepHamState_def] at hr1
  simp only [hU, hM, hG, hrn, hre, Bool.false_eq_true, ↓reduceIte] at hr1
  by_cases hzU : (hamStateOfHist (hist ∘ Fin.castLE hr_le)).isUnsat z = true
  · simp [hzU] at hr1
  · simp only [hzU, Bool.false_eq_true, ↓reduceIte] at hr1
    obtain ⟨q, hfp, _⟩ := (caseC_splice_mem hv_prev hG hrn hre).2 (Bool.eq_false_iff.mpr hzU)
    simp [hfp] at hr1

theorem hamState_predicates_congr {n : ℕ} {st₁ st₂ : HamState n}
    (hp : st₁.path = st₂.path) (hpr : st₁.pairs = st₂.pairs)
    (hred : ∀ x, st₁.isRed x = st₂.isRed x) :
    (∀ i, st₁.isRedAt i = st₂.isRedAt i) ∧ (∀ i, st₁.isGreenAt i = st₂.isGreenAt i) ∧
      (∀ i, st₁.isDist2At i = st₂.isDist2At i) ∧ st₁.numRed = st₂.numRed ∧
      (∀ v, st₁.isGreen v = st₂.isGreen v) ∧ (∀ v, st₁.isDist2 v = st₂.isDist2 v) ∧
      st₁.nonRGList = st₂.nonRGList ∧ st₁.uselessList = st₂.uselessList ∧
      (∀ v, st₁.isUseless v = st₂.isUseless v) ∧ (∀ v, st₁.isPermissible v = st₂.isPermissible v) ∧
      (∀ v, st₁.isMatched v = st₂.isMatched v) ∧ (∀ v, st₁.isUnsat v = st₂.isUnsat v) ∧
      (∀ v, st₁.redNeighbor v = st₂.redNeighbor v) := by
  have hre : st₁.isRed = st₂.isRed := funext hred
  have hrat : st₁.isRedAt = st₂.isRedAt := funext fun i ↦ by
    simp only [HamState.isRedAt_def, hp, hre]
  have hgat : st₁.isGreenAt = st₂.isGreenAt := funext fun i ↦ by
    simp only [HamState.isGreenAt_def, hp, hrat]
  have hdat : st₁.isDist2At = st₂.isDist2At := funext fun i ↦ by
    simp only [HamState.isDist2At_def, hp, hrat, hgat]
  have hnr : st₁.numRed = st₂.numRed := by simp only [HamState.numRed_def, hp, hre]
  have hg : st₁.isGreen = st₂.isGreen := funext fun v ↦ by
    simp only [HamState.isGreen_def, hp, hgat]
  have hd : st₁.isDist2 = st₂.isDist2 := funext fun v ↦ by
    simp only [HamState.isDist2_def, hp, hdat]
  have hnrg : st₁.nonRGList = st₂.nonRGList := by simp only [HamState.nonRGList_def, hp, hre, hg]
  have husl : st₁.uselessList = st₂.uselessList := by
    simp only [HamState.uselessList_def, hp, hd, hnrg, hnr]
  have hus : ∀ v, st₁.isUseless v = st₂.isUseless v := fun v ↦ by
    simp only [HamState.isUseless_def, husl]
  have hperm : ∀ v, st₁.isPermissible v = st₂.isPermissible v := fun v ↦ by
    simp only [HamState.isPermissible_def, hp, hre, hg, hus]
  have hm : ∀ v, st₁.isMatched v = st₂.isMatched v := fun v ↦ by
    simp only [HamState.isMatched_def, HamState.matchedList_def, hpr]
  have hu : ∀ v, st₁.isUnsat v = st₂.isUnsat v := fun v ↦ by
    simp only [HamState.isUnsat_def, hp, hm]
  have hrn : ∀ v, st₁.redNeighbor v = st₂.redNeighbor v := fun v ↦ by
    simp only [HamState.redNeighbor_def, hp, hrat]
  exact ⟨congrFun hrat, congrFun hgat, congrFun hdat, hnr, congrFun hg, congrFun hd, hnrg, husl,
    hus, hperm, hm, hu, hrn⟩

private lemma hamValidHist_iff_of_skeleton_eq {n t : ℕ} [NeZero n]
    {h₁ h₂ : Fin t → Fin n × Fin n} (hskel : hamDeferredSkeleton h₁ = hamDeferredSkeleton h₂) :
    (hamValidHist h₁ ↔ hamValidHist h₂) ∧ (¬ hamValidHist h₁ → h₁ = h₂) := by
  have hinv : ∀ a b : Fin t → Fin n × Fin n, hamDeferredSkeleton a = hamDeferredSkeleton b →
      ¬ hamValidHist a → ¬ hamValidHist b ∧ a = b := fun a b hab hna ↦ by
    have hna' : ∀ s, hamDeferredSkeleton a s = ((a s).1, some (a s).2) := fun s ↦ by
      rw [hamDeferredSkeleton_def]; simp [hna]
    have hnb : ¬ hamValidHist b := fun hvb ↦ by
      have heq : a = b := funext fun s ↦ by
        have hs := (hna' s).symm.trans (congrFun hab s); rw [hamDeferredSkeleton_def] at hs
        split_ifs at hs
        · cases (Prod.mk.inj hs).2
        · exact Prod.ext (Prod.mk.inj hs).1 (Option.some.inj (Prod.mk.inj hs).2)
      exact hna (heq ▸ hvb)
    exact ⟨hnb, funext fun s ↦ by
      have hs := (hna' s).symm.trans (congrFun hab s); rw [hamDeferredSkeleton_def] at hs
      simp only [hnb, and_false, ↓reduceIte] at hs
      exact Prod.ext (Prod.mk.inj hs).1 (Option.some.inj (Prod.mk.inj hs).2)⟩
  exact ⟨⟨fun hv1 ↦ by_contra fun hn2 ↦ (hinv h₂ h₁ hskel.symm hn2).1 hv1,
    fun hv2 ↦ by_contra fun hn1 ↦ (hinv h₁ h₂ hskel hn1).1 hv2⟩, fun hn1 ↦ (hinv h₁ h₂ hskel hn1).2⟩

/-- Unified prefix-preservation theorem for masked histories: covers both arbitrary equivalent pairs
`hamDeferredEquiv t h₁ h₂` and reconstructed histories `h₂ = hamRecon h₁ f`. -/
private lemma hamState_rel_of_masked {n t : ℕ} [NeZero n]
    {h₁ h₂ : Fin t → Fin n × Fin n} (hv₁ : hamValidHist h₁)
    (hnon : ∀ s : Fin t,
      ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd ≠ some s.1 → h₂ s = h₁ s)
    (hsurv : ∀ s : Fin t,
      ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd = some s.1 → (h₂ s).1 = (h₁ s).1)
    (hmode : (∀ s : Fin t, ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd = some s.1 →
        (h₂ s).2 ∉ (hamStateOfHist h₁).path) ∨
      (hamValidHist h₂ ∧ ∀ s : Fin t,
        ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd = some s.1 →
        ((hamStateOfHist h₂).redEdge (h₂ s).1).map Prod.snd = some s.1)) :
    ∀ (r : ℕ) (hr : r ≤ t),
      let st₁ := hamStateOfHist (h₁ ∘ Fin.castLE hr)
      let st₂ := hamStateOfHist (h₂ ∘ Fin.castLE hr)
      hamValidHist (h₂ ∘ Fin.castLE hr) ∧
      st₂.path = st₁.path ∧ st₂.pairs = st₁.pairs ∧
      (∀ x : Fin n, (st₂.redEdge x).map Prod.snd = (st₁.redEdge x).map Prod.snd) ∧
      (∀ (x : Fin n) (s : Fin t), (st₁.redEdge x).map Prod.snd = some s.1 →
        ((hamStateOfHist h₁).redEdge x).map Prod.snd = some s.1 →
        st₂.redEdge x = some ((h₂ s).2, s.1)) ∧
      (∀ (x z : Fin n) (s : ℕ), ((hamStateOfHist h₁).redEdge x).map Prod.snd ≠ some s →
        (st₂.redEdge x = some (z, s) ↔ st₁.redEdge x = some (z, s))) := by
  have hsp₀ := hamValidHist_state_spec hv₁
  intro r; induction r with
  | zero =>
    intro _
    exact ⟨hamValidHist_zero n _, by simp [hamStateOfHist_zero], by simp [hamStateOfHist_zero],
      fun _ ↦ by simp [hamStateOfHist_zero], fun _ _ h _ ↦ by simp [hamStateOfHist_zero] at h,
      fun _ _ _ _ ↦ by simp [hamStateOfHist_zero]⟩
  | succ r ih =>
    intro hr; have hr_le := Nat.le_of_succ_le hr
    obtain ⟨hv₂_prev, hp_prev, hpr_prev, hrm_prev, hre_surv, hre_other⟩ := ih hr_le
    set st₁ := hamStateOfHist (h₁ ∘ Fin.castLE hr_le)
    set st₂ := hamStateOfHist (h₂ ∘ Fin.castLE hr_le)
    have hv₁_prev := hamValidHist_castLE hr_le hv₁; have hv₁_next := hamValidHist_castLE hr hv₁
    have hred_eq : ∀ x, st₂.isRed x = st₁.isRed x := fun x ↦ by
      rw [HamState.isRed_def, HamState.isRed_def, ← Option.isSome_map (f := Prod.snd),
        ← Option.isSome_map (f := Prod.snd), hrm_prev]
    have hpred := hamState_predicates_congr hp_prev hpr_prev hred_eq
    let sr : Fin t := ⟨r, hr⟩
    have hcs : ∀ h : Fin t → Fin n × Fin n, h ∘ Fin.castLE hr =
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) (h ∘ Fin.castLE hr_le) (h sr) := fun h ↦
      funext <| Fin.lastCases (by simp [sr, Fin.castLE]) fun _ ↦ by simp [Fin.castLE]
    have hsn₁ : hamStateOfHist (h₁ ∘ Fin.castLE hr) = stepHamState r st₁ (h₁ sr).1 (h₁ sr).2 := by
      rw [hcs h₁, hamStateOfHist_snoc]
    have hsn₂ : hamStateOfHist (h₂ ∘ Fin.castLE hr) = stepHamState r st₂ (h₂ sr).1 (h₂ sr).2 := by
      rw [hcs h₂, hamStateOfHist_snoc]
    have hleg₁ : st₁.isLegalEdge (h₁ sr).1 (h₁ sr).2 = true := by
      rw [hcs h₁, hamValidHist_snoc] at hv₁_next; exact hv₁_next.2
    have hU_eq : ∀ v, st₂.isUnsat v = st₁.isUnsat v := hpred.2.2.2.2.2.2.2.2.2.2.2.1
    have hM_eq : ∀ v, st₂.isMatched v = st₁.isMatched v := hpred.2.2.2.2.2.2.2.2.2.2.1
    have hG_eq : ∀ v, st₂.isGreen v = st₁.isGreen v := hpred.2.2.2.2.1
    have hP_eq : ∀ v, st₂.isPermissible v = st₁.isPermissible v := hpred.2.2.2.2.2.2.2.2.2.1
    have hrn_eq : ∀ v, st₂.redNeighbor v = st₁.redNeighbor v := hpred.2.2.2.2.2.2.2.2.2.2.2.2
    have hlen_eq : st₂.path.length = st₁.path.length := congrArg List.length hp_prev
    dsimp only
    rw [hcs h₂, hamValidHist_snoc, ← hcs h₂, hsn₁, hsn₂]
    by_cases hsr : ((hamStateOfHist h₁).redEdge (h₁ sr).1).map Prod.snd = some sr.1
    · have hc := surviving_red_caseD_at_round hv₁ sr hsr
      change st₁.isUnsat (h₁ sr).1 = false ∧ st₁.isMatched (h₁ sr).1 = false ∧
        st₁.isGreen (h₁ sr).1 = false ∧
        (st₁.isPermissible (h₁ sr).1 && decide (st₁.path.length < n)) = true ∧ _ at hc
      have hfst := hsurv sr hsr
      have hleg₂ : st₂.isLegalEdge (h₂ sr).1 (h₂ sr).2 = true := by
        rcases hmode with hnout | ⟨hv₂, _⟩
        · have hv2_np : (h₂ sr).2 ∉ st₁.path := fun hm ↦
            hnout sr hsr (mem_path_castLE hr_le hv₁ hm)
          rw [HamState.isLegalEdge_def, hfst, hU_eq, hM_eq, hG_eq, hP_eq, hlen_eq, hp_prev]
          simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, Bool.false_eq_true, ↓reduceIte, hv2_np,
            decide_false, Bool.not_false]
        · have h2 := hamValidHist_castLE hr hv₂; rw [hcs h₂, hamValidHist_snoc] at h2; exact h2.2
      rw [stepHamState_def, stepHamState_def, hfst, hU_eq, hM_eq, hG_eq, hP_eq, hlen_eq]
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨hv₂_prev, hfst ▸ hleg₂⟩, hp_prev, hpr_prev, fun x ↦ ?_, fun x s hsm hfin ↦ ?_,
        fun x z s hns ↦ ?_⟩
      · by_cases hx : x = (h₁ sr).1 <;> simp [hx, hrm_prev]
      · by_cases hx : x = (h₁ sr).1
        · subst hx; simp only [↓reduceIte] at hsm ⊢
          have hs_eq : s = sr := Fin.ext (Option.some.inj hsm).symm; rw [hs_eq]
        · simp only [hx, ↓reduceIte] at hsm ⊢; exact hre_surv x s hsm hfin
      · by_cases hx : x = (h₁ sr).1
        · subst hx; simp only [↓reduceIte]; constructor <;> intro h
          all_goals obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact (hns hsr).elim
        · simp only [hx, ↓reduceIte]; exact hre_other x z s hns
    · have h2_eq := hnon sr hsr; rw [h2_eq] at hsn₂ ⊢
      set u := (h₁ sr).1; set v := (h₁ sr).2
      have hfilt : ∀ (bad : Fin n → Prop) [DecidablePred bad],
          (∀ z, bad z → z ∈ (hamStateOfHist (h₁ ∘ Fin.castLE hr)).path) →
          (hamStateOfHist (h₂ ∘ Fin.castLE hr)).path =
            (hamStateOfHist (h₁ ∘ Fin.castLE hr)).path →
          ∀ (extra : Fin n → Prop) [DecidablePred extra],
          let e₂ : Fin n → Option (Fin n × ℕ) := fun x ↦ if extra x then none else
            match st₂.redEdge x with
            | none => none
            | some (z, s) => if bad z then none else some (z, s)
          let e₁ : Fin n → Option (Fin n × ℕ) := fun x ↦ if extra x then none else
            match st₁.redEdge x with
            | none => none
            | some (z, s) => if bad z then none else some (z, s)
          (∀ x, (e₂ x).map Prod.snd = (e₁ x).map Prod.snd) ∧
          (∀ (x : Fin n) (s : Fin t), (e₁ x).map Prod.snd = some s.1 →
            ((hamStateOfHist h₁).redEdge x).map Prod.snd = some s.1 →
            e₂ x = some ((h₂ s).2, s.1)) ∧
          (∀ x z s, ((hamStateOfHist h₁).redEdge x).map Prod.snd ≠ some s →
            (e₂ x = some (z, s) ↔ e₁ x = some (z, s))) := by
        intro bad _ hm₁ hp_next extra _
        have hnbad₁ : ∀ x z s, st₁.redEdge x = some (z, s) → bad z →
            ((hamStateOfHist h₁).redEdge x).map Prod.snd ≠ some s := fun x z s hrx hbz hf ↦ by
          obtain ⟨⟨z', s₀⟩, hre', rfl⟩ := Option.map_eq_some_iff.mp hf
          have hre_r := redEdge_castLE_eq_some_of_lt hr_le
            ((hamValidHist_state_spec hv₁_prev).2.2.2.2.1 x z s₀ hrx).2.2.1 hre'
          rw [hrx] at hre_r; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hre_r)
          exact (hsp₀.2.2.2.2.1 x z s₀ hre').2.1 (mem_path_castLE hr hv₁ (hm₁ z hbz))
        have hnbad₂ : ∀ (x : Fin n) (s : Fin t), ((hamStateOfHist h₁).redEdge x).map Prod.snd =
            some s.1 → ¬ bad (h₂ s).2 := fun x s hfin hbz ↦ by
          obtain ⟨⟨z', s'⟩, hre', hs'⟩ := Option.map_eq_some_iff.mp hfin
          have hs_eq : s' = s.1 := hs'; subst s'
          have hx1 : (h₁ s).1 = x := by
            obtain ⟨_, _, hlt, heq⟩ := hsp₀.2.2.2.2.1 x z' s.1 hre'
            have hidx : (⟨s.1, hlt⟩ : Fin t) = s := Fin.ext rfl
            rw [hidx] at heq; exact congrArg Prod.fst heq
          have hfin_s : ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd = some s.1 :=
            hx1.symm ▸ hfin
          rcases hmode with hnout | ⟨hv₂, hsurv₂⟩
          · exact hnout s hfin_s (mem_path_castLE hr hv₁ (hm₁ _ hbz))
          · obtain ⟨⟨z₂, s₂⟩, hre₂, hs₂⟩ := Option.map_eq_some_iff.mp (hsurv₂ s hfin_s)
            have hs_eq2 : s₂ = s.1 := hs₂; subst s₂
            obtain ⟨_, hnp₂, hlt₂, heq₂⟩ :=
              (hamValidHist_state_spec hv₂).2.2.2.2.1 (h₂ s).1 z₂ s.1 hre₂
            have hidx : (⟨s.1, hlt₂⟩ : Fin t) = s := Fin.ext rfl; rw [hidx] at heq₂
            have hz₂ : (h₂ s).2 = z₂ := congrArg Prod.snd heq₂
            exact hnp₂ (mem_path_castLE hr hv₂ (hz₂ ▸ hp_next.symm ▸ hm₁ _ hbz))
        refine ⟨fun x ↦ ?_, fun x s hsm hfin ↦ ?_, fun x z s hns ↦ ?_⟩
        · by_cases hex : extra x; · simp [hex]
          simp only [hex, ↓reduceIte]
          cases hrx : st₁.redEdge x with
          | none =>
            have hrx' : st₂.redEdge x = none :=
              (Option.map_eq_none_iff (f := Prod.snd)).mp (by rw [hrm_prev x, hrx]; rfl)
            simp [hrx']
          | some zs =>
            rcases zs with ⟨z, s⟩
            by_cases hfin : ((hamStateOfHist h₁).redEdge x).map Prod.snd = some s
            · have hlt := (((hamValidHist_state_spec hv₁_prev).2.2.2.2.1 x z s hrx).2.2.1).trans hr
              have hbz₁ : ¬ bad z := fun hb ↦ hnbad₁ x z s hrx hb hfin
              have hbz₂ : ¬ bad (h₂ ⟨s, hlt⟩).2 := hnbad₂ x ⟨s, hlt⟩ hfin
              rw [hre_surv x ⟨s, hlt⟩ (by simp [hrx]) hfin]; simp [hbz₁, hbz₂]
            · rw [(hre_other x z s hfin).mpr hrx]
        · by_cases hex : extra x; · simp [hex] at hsm
          simp only [hex, ↓reduceIte] at hsm ⊢
          cases hrx : st₁.redEdge x with
          | none => simp [hrx] at hsm
          | some zs =>
            rcases zs with ⟨z, s'⟩; rw [hrx] at hsm; dsimp only at hsm
            by_cases hbz : bad z
            · simp [hbz] at hsm
            · simp only [hbz, ↓reduceIte, Option.map_some] at hsm
              have hs' : s' = s.1 := Option.some.inj hsm; subst s'
              rw [hre_surv x s (by simp [hrx]) hfin]; simp [hnbad₂ x s hfin]
        · by_cases hex : extra x; · simp [hex]
          simp only [hex, ↓reduceIte]
          cases hrx : st₁.redEdge x with
          | none =>
            have hrx' : st₂.redEdge x = none :=
              (Option.map_eq_none_iff (f := Prod.snd)).mp (by rw [hrm_prev x, hrx]; rfl)
            simp [hrx']
          | some zs =>
            rcases zs with ⟨z', s'⟩
            by_cases hfin : ((hamStateOfHist h₁).redEdge x).map Prod.snd = some s'
            · have hlt :=
                (((hamValidHist_state_spec hv₁_prev).2.2.2.2.1 x z' s' hrx).2.2.1).trans hr
              rw [hre_surv x ⟨s', hlt⟩ (by simp [hrx]) hfin]
              constructor <;> intro h
              · dsimp only at h; split_ifs at h
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact (hns hfin).elim
              · dsimp only at h; split_ifs at h
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact (hns hfin).elim
            · rw [(hre_other x z' s' hfin).mpr hrx]
      have hleg_nonG : st₁.isGreen u = false → st₂.isLegalEdge u v = true := fun hGf ↦ by
        rw [HamState.isLegalEdge_def, hU_eq, hM_eq, hG_eq, hP_eq, hlen_eq, hp_prev]
        have h := hleg₁; rw [HamState.isLegalEdge_def] at h
        by_cases hU : st₁.isUnsat u = true
        · simp only [hU, ↓reduceIte] at h ⊢; rw [hU_eq v]; exact h
        · simp only [hU, hGf, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
      rw [stepHamState_def, stepHamState_def, hU_eq, hM_eq, hG_eq, hP_eq, hlen_eq]
      by_cases hU : st₁.isUnsat u = true
      · have hGf : st₁.isGreen u = false := Bool.eq_false_iff.mpr fun hg ↦ by
          have hmem : u ∈ st₁.path :=
            ((hamValidHist_color_counts hv₁_prev).2.2.2.2.2.2.2.2.2.1 u hg).1
          simp [HamState.isUnsat_def, hmem] at hU
        have hleg₂ := hleg_nonG hGf
        simp only [hU, ↓reduceIte]; by_cases huv : u = v
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h huv).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h huv).elim)]
          exact ⟨⟨hv₂_prev, hleg₂⟩, hp_prev, hpr_prev, hrm_prev, hre_surv, hre_other⟩
        · simp only [huv, ↓reduceIte]
          exact ⟨⟨hv₂_prev, hleg₂⟩, hp_prev, by simp [hpr_prev], hrm_prev, hre_surv, hre_other⟩
      · simp only [hU, Bool.false_eq_true, ↓reduceIte]
        by_cases hM : st₁.isMatched u = true
        · have hGf : st₁.isGreen u = false := Bool.eq_false_iff.mpr fun hg ↦
            (hamValidHist_state_spec hv₁_prev).2.2.2.1 u
              ((hamValidHist_color_counts hv₁_prev).2.2.2.2.2.2.2.2.2.1 u hg).1
              (by simpa [HamState.isMatched_def] using hM)
          simp only [hM, ↓reduceIte, hpr_prev]
          cases hfp : findPartner st₁.pairs u with
          | none =>
            exact ⟨⟨hv₂_prev, hleg_nonG hGf⟩, hp_prev, hpr_prev, hrm_prev, hre_surv, hre_other⟩
          | some w =>
            dsimp only
            have hp_next : (hamStateOfHist (h₂ ∘ Fin.castLE hr)).path =
                (hamStateOfHist (h₁ ∘ Fin.castLE hr)).path := by
              rw [hsn₁, hsn₂, stepHamState_def, stepHamState_def, hU_eq, hM_eq, hpr_prev]
              simp [hU, hM, hfp, hp_prev]
            have hfe := @hfilt (fun z ↦ z = u ∨ z = w) (fun _ ↦ inferInstance)
              (fun z hz ↦ by
                rw [hsn₁, stepHamState_def]; simp only [hU, hM, hfp, Bool.false_eq_true, ↓reduceIte]
                rcases hz with rfl | rfl
                exacts [List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self])
              hp_next (fun _ ↦ False) (fun _ ↦ inferInstance)
            simp only [ite_false] at hfe
            exact ⟨⟨hv₂_prev, hleg_nonG hGf⟩, by simp [hp_prev], by simp, hfe.1, hfe.2.1, hfe.2.2⟩
        · simp only [hM, Bool.false_eq_true, ↓reduceIte]
          by_cases hG : st₁.isGreen u = true
          · simp only [hG, ↓reduceIte, hrn_eq]
            cases hrn : st₁.redNeighbor u with
            | none =>
              obtain ⟨y', hy', _⟩ := redNeighbor_some_of_isGreen hG; rw [hy'] at hrn; cases hrn
            | some y =>
              dsimp only; cases hre₁ : st₁.redEdge y with
              | none =>
                obtain ⟨y', hy', hr', _⟩ := redNeighbor_some_of_isGreen hG
                obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hrn)
                simp [HamState.isRed_def, hre₁] at hr'
              | some zs =>
                rcases zs with ⟨z, s₀⟩
                have hs₀_nf := caseC_red_not_surviving hv₁ hr
                  (Bool.eq_false_iff.mpr hU) (Bool.eq_false_iff.mpr hM) hG hrn hre₁
                have hre₂ : st₂.redEdge y = some (z, s₀) := (hre_other y z s₀ hs₀_nf).mpr hre₁
                have hlegG : st₂.isLegalEdge u v = true := by
                  rw [HamState.isLegalEdge_def, hU_eq, hM_eq, hG_eq]
                  simp only [hU, hM, hG, Bool.false_eq_true, ↓reduceIte]
                  rw [HamState.caseCTarget_def, hrn_eq, hrn]; dsimp only
                  rw [hre₂]; dsimp only; rw [hU_eq, hpr_prev]
                  have h := hleg₁; rw [HamState.isLegalEdge_def] at h
                  simp only [hU, hM, hG, Bool.false_eq_true, ↓reduceIte] at h
                  simpa [HamState.caseCTarget_def, hrn, hre₁] using h
                have hcs_mem := caseC_splice_mem hv₁_prev hG hrn hre₁
                rw [hre₂]; dsimp only; rw [hU_eq z]
                by_cases hzU : st₁.isUnsat z = true
                · simp only [hzU, ↓reduceIte]
                  have hp_next : (hamStateOfHist (h₂ ∘ Fin.castLE hr)).path =
                      (hamStateOfHist (h₁ ∘ Fin.castLE hr)).path := by
                    rw [hsn₁, hsn₂, stepHamState_def, stepHamState_def, hU_eq, hM_eq, hG_eq, hrn_eq]
                    simp only [hU, hM, hG, hrn, hre₁, hre₂, hU_eq z, hzU, hp_prev,
                      Bool.false_eq_true, ↓reduceIte]
                  have hfe := @hfilt (fun z' ↦ z' = z) (fun _ ↦ inferInstance)
                    (fun z' hz' ↦ by
                      rw [hz', hsn₁, stepHamState_def]
                      simp only [hU, hM, hG, hrn, hre₁, hzU, Bool.false_eq_true, ↓reduceIte]
                      exact (hcs_mem.1 hzU z).mpr (Or.inr rfl))
                    hp_next (fun x ↦ x = y) (fun _ ↦ inferInstance)
                  exact ⟨⟨hv₂_prev, hlegG⟩, by simp [hp_prev], hpr_prev, hfe.1, hfe.2.1, hfe.2.2⟩
                · simp only [hzU, Bool.false_eq_true, ↓reduceIte, hpr_prev]
                  obtain ⟨q, hfp, hq_mem⟩ := hcs_mem.2 (Bool.eq_false_iff.mpr hzU)
                  change findPartner st₁.pairs z = some q at hfp
                  rw [hfp]; dsimp only
                  have hp_next : (hamStateOfHist (h₂ ∘ Fin.castLE hr)).path =
                      (hamStateOfHist (h₁ ∘ Fin.castLE hr)).path := by
                    rw [hsn₁, hsn₂, stepHamState_def, stepHamState_def, hU_eq, hM_eq, hG_eq, hrn_eq]
                    simp only [hU, hM, hG, hrn, hre₁, hre₂, hU_eq z, hzU, hpr_prev, hfp, hp_prev,
                      Bool.false_eq_true, ↓reduceIte]
                  have hfe := @hfilt (fun z' ↦ z' = z ∨ z' = q) (fun _ ↦ inferInstance)
                    (fun z' hz' ↦ by
                      rw [hsn₁, stepHamState_def]
                      simp only [hU, hM, hG, hrn, hre₁, hzU, hfp, Bool.false_eq_true, ↓reduceIte]
                      exact (hq_mem z').mpr (by tauto))
                    hp_next (fun x ↦ x = y) (fun _ ↦ inferInstance)
                  exact ⟨⟨hv₂_prev, hlegG⟩, by simp [hp_prev], by simp, hfe.1, hfe.2.1, hfe.2.2⟩
          · have hGf := Bool.eq_false_iff.mpr hG; simp only [hG, Bool.false_eq_true, ↓reduceIte]
            by_cases hP : (st₁.isPermissible u && decide (st₁.path.length < n)) = true
            · simp only [hP, ↓reduceIte]
              refine ⟨⟨hv₂_prev, hleg_nonG hGf⟩, hp_prev, hpr_prev, fun x ↦ ?_,
                fun x s hsm hfin ↦ ?_, fun x z s hns ↦ ?_⟩
              · split_ifs <;> simp [hrm_prev]
              · by_cases hxu : x = u
                · subst hxu; simp only [↓reduceIte] at hsm
                  have hs_eq : s.1 = r := Option.some.inj hsm.symm
                  exact (hsr (by simpa [u, sr, hs_eq] using hfin)).elim
                · simp only [hxu, ↓reduceIte] at hsm ⊢; exact hre_surv x s hsm hfin
              · split_ifs <;> simp [hre_other x z s hns]
            · simp only [hP, Bool.false_eq_true, ↓reduceIte]
              exact ⟨⟨hv₂_prev, hleg_nonG hGf⟩, hp_prev, hpr_prev, hrm_prev, hre_surv, hre_other⟩

private lemma hamDeferredSkeleton_eq_rel {n t : ℕ} [NeZero n]
    {h₁ h₂ : Fin t → Fin n × Fin n} (hv₁ : hamValidHist h₁)
    (heq : hamDeferredEquiv t h₁ h₂) :
    hamValidHist h₂ ∧
    ∀ (r : ℕ) (hr : r ≤ t),
      let st₁ := hamStateOfHist (h₁ ∘ Fin.castLE hr)
      let st₂ := hamStateOfHist (h₂ ∘ Fin.castLE hr)
      st₂.path = st₁.path ∧ st₂.pairs = st₁.pairs ∧
      (∀ x : Fin n, (st₂.redEdge x).map Prod.snd = (st₁.redEdge x).map Prod.snd) ∧
      (∀ (x z : Fin n) (s : ℕ), ((hamStateOfHist h₁).redEdge x).map Prod.snd ≠ some s →
        (st₂.redEdge x = some (z, s) ↔ st₁.redEdge x = some (z, s))) := by
  have hv₂ := (hamValidHist_iff_of_skeleton_eq heq).1.mp hv₁
  have hfst : ∀ s : Fin t, (h₂ s).1 = (h₁ s).1 := fun s ↦ by
    have hs := congrFun heq s; rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hs
    split_ifs at hs <;> exact (Prod.mk.inj hs).1.symm
  have hsurv₂ : ∀ s : Fin t, ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd = some s.1 →
      ((hamStateOfHist h₂).redEdge (h₂ s).1).map Prod.snd = some s.1 := fun s hs ↦ by
    have hsk := congrFun heq s; rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
    simp only [hs, hv₁, and_self, ↓reduceIte] at hsk
    by_contra hn; simp only [hn, false_and, ↓reduceIte] at hsk; cases (Prod.mk.inj hsk).2
  have hnon : ∀ s : Fin t, ((hamStateOfHist h₁).redEdge (h₁ s).1).map Prod.snd ≠ some s.1 →
      h₂ s = h₁ s := fun s hs ↦ by
    have hsk := congrFun heq s; rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
    have hs₂ : ((hamStateOfHist h₂).redEdge (h₂ s).1).map Prod.snd ≠ some s.1 := fun h2 ↦ by
      simp only [hs, false_and, ↓reduceIte, h2, hv₂, and_self] at hsk; cases (Prod.mk.inj hsk).2
    simp only [hs, hs₂, false_and, ↓reduceIte] at hsk
    exact Prod.ext (Prod.mk.inj hsk).1.symm (Option.some.inj (Prod.mk.inj hsk).2).symm
  have hrel := hamState_rel_of_masked hv₁ hnon (fun s _ ↦ hfst s) (Or.inr ⟨hv₂, hsurv₂⟩)
  exact ⟨hv₂, fun r hr ↦ let h := hrel r hr; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Validity is invariant under `hamDeferredEquiv`. -/
theorem hamDeferredEquiv_valid_iff {n t : ℕ} [NeZero n] {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : hamDeferredEquiv t h₁ h₂) : hamValidHist h₁ ↔ hamValidHist h₂ :=
  (hamValidHist_iff_of_skeleton_eq heq).1

/-- Path, matching pairs, and active-red round labels are invariant under `hamDeferredEquiv`. -/
theorem hamDeferredEquiv_state_eq {n t : ℕ} [NeZero n] {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : hamDeferredEquiv t h₁ h₂) :
    (hamStateOfHist h₁).path = (hamStateOfHist h₂).path ∧
    (hamStateOfHist h₁).pairs = (hamStateOfHist h₂).pairs ∧
    (∀ x : Fin n,
      ((hamStateOfHist h₁).redEdge x).map Prod.snd =
        ((hamStateOfHist h₂).redEdge x).map Prod.snd) := by
  by_cases hv : hamValidHist h₁
  · have h := (hamDeferredSkeleton_eq_rel hv heq).2 t le_rfl
    simpa [Function.comp_def] using ⟨h.1.symm, h.2.1.symm, fun x ↦ (h.2.2.1 x).symm⟩
  · obtain rfl := (hamValidHist_iff_of_skeleton_eq heq).2 hv; exact ⟨rfl, rfl, fun _ ↦ rfl⟩

theorem hamDeferredEquiv_hamX_eq {n t : ℕ} [NeZero n] {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : hamDeferredEquiv t h₁ h₂) : hamX h₁ = hamX h₂ := by
  rw [hamX_def, hamX_def, (hamDeferredEquiv_state_eq heq).1]

theorem hamDeferredEquiv_hamY_eq {n t : ℕ} [NeZero n] {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : hamDeferredEquiv t h₁ h₂) : hamY h₁ = hamY h₂ := by
  rw [hamY_def, hamY_def, (hamDeferredEquiv_state_eq heq).2.1]

theorem hamDeferredEquiv_hamR_eq {n t : ℕ} [NeZero n] {h₁ h₂ : Fin t → Fin n × Fin n}
    (heq : hamDeferredEquiv t h₁ h₂) : hamR h₁ = hamR h₂ := by
  obtain ⟨hp, hpr, hrm⟩ := hamDeferredEquiv_state_eq heq
  have hred : ∀ x, (hamStateOfHist h₁).isRed x = (hamStateOfHist h₂).isRed x := fun x ↦ by
    rw [HamState.isRed_def, HamState.isRed_def, ← Option.isSome_map (f := Prod.snd),
      ← Option.isSome_map (f := Prod.snd), hrm]
  rw [hamR_def, hamR_def, (hamState_predicates_congr hp hpr hred).2.2.2.1]

/-- Prefix monotonicity of `hamDeferredEquiv` (`t + 1 → t`). -/
theorem hamDeferredEquiv_castSucc {n t : ℕ} [NeZero n] {h₁ h₂ : Fin (t + 1) → Fin n × Fin n}
    (heq : hamDeferredEquiv (t + 1) h₁ h₂) :
    hamDeferredEquiv t (h₁ ∘ Fin.castSucc) (h₂ ∘ Fin.castSucc) := by
  by_cases hv₁ : hamValidHist h₁
  · have hv₂ := (hamDeferredEquiv_valid_iff heq).mp hv₁
    have hst := (hamDeferredSkeleton_eq_rel hv₁ heq).2 t (Nat.le_succ t)
    have hc : ∀ h : Fin (t + 1) → Fin n × Fin n,
        h ∘ Fin.castLE (Nat.le_succ t) = h ∘ Fin.castSucc := fun _ ↦ rfl
    rw [hc h₁, hc h₂] at hst
    have hv₁' := hamValidHist_castSucc hv₁; have hv₂' := hamValidHist_castSucc hv₂
    rw [hamDeferredEquiv_def]; funext s; have hsk := congrFun heq s.castSucc
    have hfst : (h₁ s.castSucc).1 = (h₂ s.castSucc).1 := by
      rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
      split_ifs at hsk <;> exact (Prod.mk.inj hsk).1
    rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def]
    by_cases hs : ((hamStateOfHist (h₂ ∘ Fin.castSucc)).redEdge (h₂ s.castSucc).1).map Prod.snd =
        some s.1
    · have hs1 : ((hamStateOfHist (h₁ ∘ Fin.castSucc)).redEdge (h₁ s.castSucc).1).map Prod.snd =
          some s.1 := by rw [← hst.2.2.1, hfst]; exact hs
      simp only [Function.comp_apply, hs1, hs, hv₁', hv₂', and_self, ↓reduceIte]
      exact Prod.ext hfst rfl
    · have hs1 : ((hamStateOfHist (h₁ ∘ Fin.castSucc)).redEdge (h₁ s.castSucc).1).map Prod.snd ≠
          some s.1 := by rw [← hst.2.2.1, hfst]; exact hs
      have hns : ∀ (h : Fin (t + 1) → Fin n × Fin n),
          ((hamStateOfHist (h ∘ Fin.castSucc)).redEdge (h s.castSucc).1).map Prod.snd ≠ some s.1 →
          ((hamStateOfHist h).redEdge (h s.castSucc).1).map Prod.snd ≠ some s.1 := fun h h0 hf ↦ by
        obtain ⟨⟨z, s'⟩, hre, hs'⟩ := Option.map_eq_some_iff.mp hf
        have hs'' : s' = s.1 := hs'; subst s'
        exact h0 (by simp [redEdge_castSucc_eq_some_of_lt s.2 hre])
      rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
      simp only [Fin.val_castSucc, hns h₁ hs1, hns h₂ hs, false_and, ↓reduceIte] at hsk
      simp only [Function.comp_apply, hs1, hs, false_and, ↓reduceIte]; exact hsk
  · obtain rfl := (hamValidHist_iff_of_skeleton_eq heq).2 hv₁; rfl

/-- General prefix monotonicity of `hamDeferredEquiv` (`t₂ → t₁`). -/
theorem hamDeferredEquiv_castLE {n t₁ t₂ : ℕ} [NeZero n] (ht : t₁ ≤ t₂)
    {h₁ h₂ : Fin t₂ → Fin n × Fin n} (heq : hamDeferredEquiv t₂ h₁ h₂) :
    hamDeferredEquiv t₁ (h₁ ∘ Fin.castLE ht) (h₂ ∘ Fin.castLE ht) := by
  induction t₂, ht using Nat.le_induction with
  | base => exact heq
  | succ m hm ih => exact ih (hamDeferredEquiv_castSucc heq)

theorem measurable_hamDeferredKey {n k : ℕ} [NeZero n] (t : ℕ) :
    Measurable (hamDeferredKey (n := n) (k := k) t) := by
  have h1 : SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t =
      fun ω (s : Fin t) ↦ trajEdges ω s.1 :=
    funext fun ω ↦ funext fun s ↦ SemiRandomStrategy.trajEdgePrefix_apply t ω s
  exact Measurable.of_discrete.comp (h1 ▸ measurable_trajEdges_prefix t)

/-- Deferred-decision filtration on `ℕ → StepSample n k`: at round `t`, reveals `hamDeferredKey t ω`
(all edge choices except outside endpoints of surviving red edges). -/
def hamDeferredFiltration (n k : ℕ) [NeZero n] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → StepSample n k)) where
  seq t := MeasurableSpace.comap (hamDeferredKey (n := n) (k := k) t) ⊤
  mono' t₁ t₂ ht s := fun ⟨A, _, hA⟩ ↦ by
    let trunc : Quotient (hamDeferredSetoid n t₂) → Quotient (hamDeferredSetoid n t₁) :=
      Quotient.lift (fun h ↦ Quotient.mk (hamDeferredSetoid n t₁) (h ∘ Fin.castLE ht))
        fun _ _ h ↦ Quotient.sound (hamDeferredEquiv_castLE ht h)
    have htr : trunc ∘ hamDeferredKey (n := n) (k := k) t₂ =
        hamDeferredKey (n := n) (k := k) t₁ := funext fun ω ↦ Quotient.sound (by
      change hamDeferredEquiv t₁ _ _; rw [hamDeferredEquiv_def]; congr 1; funext j; simp)
    refine ⟨trunc ⁻¹' A, trivial, ?_⟩; rw [← hA, ← Set.preimage_comp, htr]
  le' t := fun _ ⟨A, _, hA⟩ ↦ hA ▸ MeasurableSet.of_discrete.preimage (measurable_hamDeferredKey t)

theorem hamDeferredFiltration_seq (n k t : ℕ) [NeZero n] :
    hamDeferredFiltration n k t = MeasurableSpace.comap (hamDeferredKey (n := n) (k := k) t) ⊤ :=
  (rfl)

/-- Three-component state process `(X(t), Y(t), R(t))` along infinite trajectories. -/
noncomputable def hamVec {n k : ℕ} [NeZero n] (j : Fin 3) (t : ℕ) (ω : ℕ → StepSample n k) : ℝ :=
  match j with
  | 0 => hamX (SemiRandomStrategy.trajEdgePrefix t ω)
  | 1 => hamY (SemiRandomStrategy.trajEdgePrefix t ω)
  | 2 => hamR (SemiRandomStrategy.trajEdgePrefix t ω)

@[simp, grind =]
theorem hamVec_zero_apply {n k : ℕ} [NeZero n] (t : ℕ) (ω : ℕ → StepSample n k) :
    hamVec 0 t ω = hamX (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)
@[simp, grind =]
theorem hamVec_one_apply {n k : ℕ} [NeZero n] (t : ℕ) (ω : ℕ → StepSample n k) :
    hamVec 1 t ω = hamY (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)
@[simp, grind =]
theorem hamVec_two_apply {n k : ℕ} [NeZero n] (t : ℕ) (ω : ℕ → StepSample n k) :
    hamVec 2 t ω = hamR (SemiRandomStrategy.trajEdgePrefix t ω) := (rfl)

/-- `hamVec j` is `hamDeferredFiltration`-adapted for every coordinate `j : Fin 3`. -/
theorem stronglyAdapted_hamVec (n k : ℕ) [NeZero n] (j : Fin 3) :
    StronglyAdapted (hamDeferredFiltration n k) (hamVec (n := n) (k := k) j) := fun t ↦ by
  fin_cases j
  · let f : Quotient (hamDeferredSetoid n t) → ℝ :=
      Quotient.lift hamX fun _ _ heq ↦ hamDeferredEquiv_hamX_eq heq
    exact Measurable.stronglyMeasurable fun A _ ↦ ⟨f ⁻¹' A, trivial, rfl⟩
  · let f : Quotient (hamDeferredSetoid n t) → ℝ :=
      Quotient.lift hamY fun _ _ heq ↦ hamDeferredEquiv_hamY_eq heq
    exact Measurable.stronglyMeasurable fun A _ ↦ ⟨f ⁻¹' A, trivial, rfl⟩
  · let f : Quotient (hamDeferredSetoid n t) → ℝ :=
      Quotient.lift hamR fun _ _ heq ↦ hamDeferredEquiv_hamR_eq heq
    exact Measurable.stronglyMeasurable fun A _ ↦ ⟨f ⁻¹' A, trivial, rfl⟩

end DeferredFiltration

/-! ### Section 2: Fiber Reconstruction Bijection, PMF Constancy, and Conditional Fiber Law -/

section FiberBijection

private lemma hamRedRound_mem_redFinset {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    {x : Fin n} {s : ℕ} (hs : ((hamStateOfHist hist).redEdge x).map Prod.snd = some s) :
    x ∈ hamRedFinset (hamStateOfHist hist) := by
  rw [mem_hamRedFinset, HamState.isRed_def, ← Option.isSome_map (f := Prod.snd), hs]; rfl

private noncomputable def hamRecon {n t : ℕ} [NeZero n] (hist : Fin t → Fin n × Fin n)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) :
    Fin t → Fin n × Fin n := fun s ↦
  if hs : ((hamStateOfHist hist).redEdge (hist s).1).map Prod.snd = some s.1 then
    ((hist s).1, (f ⟨(hist s).1, hamRedRound_mem_redFinset hs⟩).1)
  else hist s

private lemma hamRecon_spec {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) :
    hamDeferredEquiv t (hamRecon hist f) hist ∧
    ∀ x : hamRedFinset (hamStateOfHist hist),
      ((hamStateOfHist (hamRecon hist f)).redEdge x.1).map Prod.fst = some (f x).1 := by
  have hrel := hamState_rel_of_masked (h₂ := hamRecon hist f) hvalid
    (fun s hs ↦ by dsimp only [hamRecon]; simp only [hs, ↓reduceDIte])
    (fun s hs ↦ by dsimp only [hamRecon]; simp only [hs, ↓reduceDIte])
    (Or.inl fun s hs ↦ by
      dsimp only [hamRecon]; simp only [hs, ↓reduceDIte]
      exact (mem_hamOutFinset _ _).mp (f ⟨(hist s).1, hamRedRound_mem_redFinset hs⟩).2)
    t le_rfl
  have hc : ∀ h : Fin t → Fin n × Fin n, h ∘ Fin.castLE le_rfl = h := fun _ ↦ rfl
  rw [hc hist, hc (hamRecon hist f)] at hrel
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hamDeferredEquiv_def]; funext s; rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def]
    by_cases hs : ((hamStateOfHist hist).redEdge (hist s).1).map Prod.snd = some s.1
    · have hrec : hamRecon hist f s =
          ((hist s).1, (f ⟨(hist s).1, hamRedRound_mem_redFinset hs⟩).1) := by
        dsimp only [hamRecon]; simp only [hs, ↓reduceDIte]
      rw [hrec, hrel.2.2.2.1]; simp [hs, hvalid, hrel.1]
    · have hrec : hamRecon hist f s = hist s := by
        dsimp only [hamRecon]; simp only [hs, ↓reduceDIte]
      rw [hrec, hrel.2.2.2.1]; simp [hs, hvalid, hrel.1]
  · obtain ⟨⟨z, r⟩, hre⟩ := Option.isSome_iff_exists.mp
      (HamState.isRed_def _ _ ▸ (mem_hamRedFinset _ _).mp x.2)
    obtain ⟨_, _, hrt, heq_s⟩ := (hamValidHist_state_spec hvalid).2.2.2.2.1 x.1 z r hre
    have hx1 : (hist ⟨r, hrt⟩).1 = x.1 := congrArg Prod.fst heq_s
    have hre' := hrel.2.2.2.2.1 x.1 ⟨r, hrt⟩ (by simp [hre]) (by simp [hre])
    have hs_rec : ((hamStateOfHist hist).redEdge (hist ⟨r, hrt⟩).1).map Prod.snd = some r := by
      rw [hx1]; simp [hre]
    have hrec_snd : (hamRecon hist f ⟨r, hrt⟩).2 = (f x).1 := by
      dsimp only [hamRecon]; simp only [hs_rec, ↓reduceDIte]
      exact congrArg (fun a : hamRedFinset (hamStateOfHist hist) ↦ (f a).1) (Subtype.ext hx1)
    rw [hre', hrec_snd]; rfl

/-- **Fiber Bijection**: for any valid `t`-round history `hist`, its deferred-decision fiber
`{h | hamDeferredEquiv t h hist}` is canonically equivalent to target assignments
`hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)`. -/
noncomputable def hamFiberEquiv {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist) :
    {h : Fin t → Fin n × Fin n // hamDeferredEquiv t h hist} ≃
      (hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) := by
  classical
  have heq_target : ∀ {h : Fin t → Fin n × Fin n}, hamDeferredEquiv t h hist →
      ∀ x : hamRedFinset (hamStateOfHist hist),
        ∃ z ∈ hamOutFinset (hamStateOfHist hist),
          ((hamStateOfHist h).redEdge x.1).map Prod.fst = some z := by
    intro h heq x; have hvh := (hamDeferredEquiv_valid_iff heq).mpr hvalid
    obtain ⟨hp_eq, _, hrm_eq⟩ := hamDeferredEquiv_state_eq heq
    have hx_is : ((hamStateOfHist h).redEdge x.1).isSome = true := by
      rw [← Option.isSome_map (f := Prod.snd), hrm_eq, Option.isSome_map]
      exact HamState.isRed_def _ _ ▸ (mem_hamRedFinset _ _).mp x.2
    obtain ⟨⟨z, r⟩, hre⟩ := Option.isSome_iff_exists.mp hx_is
    exact ⟨z, (mem_hamOutFinset _ _).mpr (hp_eq ▸
      ((hamValidHist_state_spec hvh).2.2.2.2.1 x.1 z r hre).2.1), by simp [hre]⟩
  refine
    { toFun := fun ⟨h, heq⟩ x ↦ ⟨(heq_target heq x).choose, (heq_target heq x).choose_spec.1⟩
      invFun := fun f ↦ ⟨hamRecon hist f, (hamRecon_spec hvalid f).1⟩
      left_inv := fun ⟨h, heq⟩ ↦ Subtype.ext <| funext fun s ↦ by
        have hvh := (hamDeferredEquiv_valid_iff heq).mpr hvalid
        have hsk := congrFun ((hamDeferredEquiv_def t h hist).mp heq) s
        rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
        obtain ⟨_, _, hrm_eq⟩ := hamDeferredEquiv_state_eq heq
        have hfst : (h s).1 = (hist s).1 := by split_ifs at hsk <;> exact (Prod.mk.inj hsk).1
        by_cases hs : ((hamStateOfHist hist).redEdge (hist s).1).map Prod.snd = some s.1
        · have hsh : ((hamStateOfHist h).redEdge (h s).1).map Prod.snd = some s.1 := by
            rw [hrm_eq, hfst]; exact hs
          obtain ⟨⟨z, r⟩, hre, hr⟩ := Option.map_eq_some_iff.mp hsh
          have hr' : r = s.1 := hr; subst r
          obtain ⟨_, _, hst, hs_eq⟩ := (hamValidHist_state_spec hvh).2.2.2.2.1 (h s).1 z s.1 hre
          have hz_eq : (h s).2 = z := by
            have hidx : (⟨s.1, hst⟩ : Fin t) = s := Fin.ext rfl
            rw [hidx] at hs_eq; exact congrArg Prod.snd hs_eq
          let c := (heq_target heq ⟨(hist s).1, hamRedRound_mem_redFinset hs⟩).choose
          have hch : ((hamStateOfHist h).redEdge (hist s).1).map Prod.fst = some c :=
            (heq_target heq ⟨(hist s).1, hamRedRound_mem_redFinset hs⟩).choose_spec.2
          rw [← hfst, hre] at hch
          have hsnd : c = (h s).2 := hz_eq ▸ Option.some.inj hch.symm
          change hamRecon hist (fun x ↦
            ⟨(heq_target heq x).choose, (heq_target heq x).choose_spec.1⟩) s = h s
          dsimp only [hamRecon]; simp only [hs, ↓reduceDIte]
          exact Prod.ext hfst.symm hsnd
        · have hs' : ((hamStateOfHist h).redEdge (h s).1).map Prod.snd ≠ some s.1 := fun h0 ↦ by
            rw [hrm_eq, hfst] at h0; exact hs h0
          simp only [hs', hs, false_and, ↓reduceIte] at hsk
          change hamRecon hist (fun x ↦
            ⟨(heq_target heq x).choose, (heq_target heq x).choose_spec.1⟩) s = h s
          dsimp only [hamRecon]; simp only [hs, ↓reduceDIte]
          exact Prod.ext hfst.symm (Option.some.inj (Prod.mk.inj hsk).2).symm
      right_inv := fun f ↦ funext fun x ↦ Subtype.ext <|
        Option.some.inj ((heq_target (hamRecon_spec hvalid f).1 x).choose_spec.2.symm.trans
          ((hamRecon_spec hvalid f).2 x)) }

theorem hamFiberEquiv_symm_redEdge_fst {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist))
    (x : hamRedFinset (hamStateOfHist hist)) :
    ((hamStateOfHist ((hamFiberEquiv hvalid).symm f).1).redEdge x.1).map Prod.fst =
      some (f x).1 :=
  (hamRecon_spec hvalid f).2 x

theorem hamFiberEquiv_symm_redEdge_none {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist))
    {x : Fin n} (hx : x ∉ hamRedFinset (hamStateOfHist hist)) :
    (hamStateOfHist ((hamFiberEquiv hvalid).symm f).1).redEdge x = none := by
  obtain ⟨_, _, hrm⟩ := hamDeferredEquiv_state_eq ((hamFiberEquiv hvalid).symm f).2
  have h0 : (hamStateOfHist hist).redEdge x = none := by
    rw [mem_hamRedFinset, HamState.isRed_def] at hx
    exact Option.not_isSome_iff_eq_none.mp (by simpa using hx)
  exact (Option.map_eq_none_iff (f := Prod.snd)).mp (by rw [hrm x, h0]; rfl)

theorem hamFiberEquiv_symm_redLoad {n t : ℕ} [NeZero n] {hist : Fin t → Fin n × Fin n}
    (hvalid : hamValidHist hist)
    (f : hamRedFinset (hamStateOfHist hist) → hamOutFinset (hamStateOfHist hist)) (v : Fin n) :
    (hamStateOfHist ((hamFiberEquiv hvalid).symm f).1).redLoad v =
      ((hamRedFinset (hamStateOfHist hist)).attach.filter fun y ↦ (f y).1 = v).card := by
  rw [HamState.redLoad_def]
  refine Finset.card_bij (fun x hx ↦ ⟨x, ?_⟩) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
  · by_contra hnx; have h0 := (Finset.mem_filter.mp hx).2
    rw [hamFiberEquiv_symm_redEdge_none hvalid f hnx] at h0; simp at h0
  · refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    have h0 := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
    exact Option.some.inj ((hamFiberEquiv_symm_redEdge_fst hvalid f ⟨x, by
      by_contra hnx; rw [hamFiberEquiv_symm_redEdge_none hvalid f hnx] at h0; cases h0⟩).symm.trans
      h0)
  · refine ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
    simp only [beq_iff_eq, hamFiberEquiv_symm_redEdge_fst hvalid f y, (Finset.mem_filter.mp hy).2]

theorem historyPMF_hamAdaptiveStrategy_snoc {n k t : ℕ} [NeZero n] [NeZero k]
    (h : Fin t → Fin n × Fin n) (uv : Fin n × Fin n) :
    (hamAdaptiveStrategy n k).historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) =
      (hamAdaptiveStrategy n k).historyPMF t h *
        ∑ sq : Fin k → Fin n, ((n ^ k : ℕ) : ℝ≥0∞)⁻¹ * ∑ iv : Fin k × Fin n,
          if (sq iv.1, iv.2) = uv then hamChoicePMF n k t h sq iv else 0 := by
  rw [SemiRandomStrategy.historyPMF_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single h]
  · congr 1; rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_congr rfl fun sq _ ↦ ?_
    rw [uniformSquaresPMF_apply]; congr 1; rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun iv _ ↦ ?_; rw [hamAdaptiveStrategy_choose]
    have hiff : (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv =
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) h (sq iv.1, iv.2)) ↔ (sq iv.1, iv.2) = uv := by
      rw [Fin.snoc_inj]; simp [eq_comm]
    by_cases hc : (sq iv.1, iv.2) = uv <;> simp [hiff, hc]
  · intro h' _ hne
    have hz : ((uniformSquaresPMF n k).bind fun sq ↦
        ((hamAdaptiveStrategy n k).choose t h' sq).map fun iv ↦
          Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2))
        (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) = 0 := by
      rw [PMF.bind_apply, tsum_fintype]; refine Finset.sum_eq_zero fun sq _ ↦ ?_
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun iv _ ↦ ?_, mul_zero]
      simp [show Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv ≠
        Fin.snoc (α := fun _ ↦ Fin n × Fin n) h' (sq iv.1, iv.2) from
          fun hh ↦ hne (Fin.snoc_inj.mp hh).1.symm]
    rw [hz, mul_zero]
  · intro hh; exact (hh (Finset.mem_univ h)).elim

/-- Every history in the support of `(hamAdaptiveStrategy n k).historyPMF t` is valid. -/
theorem hamValidHist_of_historyPMF_ne_zero {n k t : ℕ} [NeZero n] [NeZero k]
    {h : Fin t → Fin n × Fin n} (hne : (hamAdaptiveStrategy n k).historyPMF t h ≠ 0) :
    hamValidHist h := by
  induction t with
  | zero => exact hamValidHist_zero n h
  | succ t ih =>
    have hsn : h = Fin.snoc (α := fun _ ↦ Fin n × Fin n) (h ∘ Fin.castSucc) (h (Fin.last t)) :=
      funext (Fin.lastCases (by simp) fun _ ↦ by simp)
    rw [hsn, historyPMF_hamAdaptiveStrategy_snoc] at hne
    obtain ⟨sq, _, hsq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
    obtain ⟨iv, _, hiv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hsq)
    split_ifs at hiv with huv
    · rw [hsn, ← huv]; exact hamValidHist_snoc_of_choose (ih (left_ne_zero_of_mul hne)) hiv
    · exact (hiv rfl).elim

private lemma sum_ite_pmf_eq_zero_of_fst_ne {n k : ℕ} (sq : Fin k → Fin n) (i₀ : Fin k)
    (uv : Fin n × Fin n) (f : PMF (Fin k × Fin n)) (hf : ∀ iv, f iv ≠ 0 → iv.1 = i₀)
    (hne : sq i₀ ≠ uv.1) :
    (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = uv then f iv else 0) = 0 :=
  Finset.sum_eq_zero fun iv _ ↦ by
    split_ifs with h0
    · by_contra hnz; exact hne (hf iv hnz ▸ (congrArg Prod.fst h0))
    · rfl

private lemma pmf_map_fst_eq {n k : ℕ} (i₀ : Fin k) (p : PMF (Fin n)) (iv : Fin k × Fin n)
    (hnz : (p.map fun v ↦ (i₀, v)) iv ≠ 0) : iv.1 = i₀ := by
  rw [PMF.map_apply, tsum_fintype] at hnz
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  split_ifs at hv with h; · exact (Prod.mk.inj h).1
  · exact (hv rfl).elim

private lemma pmf_pure_fst_eq {n k : ℕ} (i₀ : Fin k) (v₀ : Fin n) (iv : Fin k × Fin n)
    (hnz : PMF.pure (i₀, v₀) iv ≠ 0) : iv.1 = i₀ := by
  rw [PMF.pure_apply] at hnz; split_ifs at hnz with h
  · exact (Prod.mk.inj h).1
  · exact (hnz rfl).elim

/-- **Literal Constancy on Deferred-Decision Classes**: `(hamAdaptiveStrategy n k).historyPMF t` is
identically equal on any two histories `h₁, h₂` with `hamDeferredEquiv t h₁ h₂`. -/
theorem historyPMF_hamAdaptiveStrategy_const_of_equiv {n k t : ℕ} [NeZero n] [NeZero k]
    {h₁ h₂ : Fin t → Fin n × Fin n} (heq : hamDeferredEquiv t h₁ h₂) :
    (hamAdaptiveStrategy n k).historyPMF t h₁ = (hamAdaptiveStrategy n k).historyPMF t h₂ := by
  by_cases hv₁ : hamValidHist h₁
  · obtain ⟨hv₂, hst_all⟩ := hamDeferredSkeleton_eq_rel hv₁ heq
    have hpref : ∀ (r : ℕ) (hr : r ≤ t),
        (hamAdaptiveStrategy n k).historyPMF r (h₁ ∘ Fin.castLE hr) =
        (hamAdaptiveStrategy n k).historyPMF r (h₂ ∘ Fin.castLE hr) := by
      intro r; induction r with
      | zero =>
        intro _
        rw [show h₁ ∘ Fin.castLE (Nat.zero_le t) = Fin.elim0 from funext fun i ↦ i.elim0,
          show h₂ ∘ Fin.castLE (Nat.zero_le t) = Fin.elim0 from funext fun i ↦ i.elim0]
      | succ r ih =>
        intro hr; have hr_le := Nat.le_of_succ_le hr; let sr : Fin t := ⟨r, hr⟩
        have hcs : ∀ h : Fin t → Fin n × Fin n, h ∘ Fin.castLE hr =
            Fin.snoc (α := fun _ ↦ Fin n × Fin n) (h ∘ Fin.castLE hr_le) (h sr) := fun h ↦
          funext (Fin.lastCases (by simp [sr, Fin.castLE]) fun _ ↦ by simp [Fin.castLE])
        rw [hcs h₁, hcs h₂, historyPMF_hamAdaptiveStrategy_snoc,
          historyPMF_hamAdaptiveStrategy_snoc, ih hr_le]
        congr 1; refine Finset.sum_congr rfl fun sq _ ↦ congrArg _ ?_
        obtain ⟨hp_eq, hpr_eq, hrm_eq, hre_eq⟩ := hst_all r hr_le
        have hhv₁ := hamValidHist_castLE hr_le hv₁; have hhv₂ := hamValidHist_castLE hr_le hv₂
        rw [hamChoicePMF_def, hamChoicePMF_def]
        simp only [hhv₁, hhv₂, ↓reduceIte, hamStepPMF_def]
        set st₁ := hamStateOfHist (h₁ ∘ Fin.castLE hr_le)
        set st₂ := hamStateOfHist (h₂ ∘ Fin.castLE hr_le)
        have hred_eq : ∀ x, st₂.isRed x = st₁.isRed x := fun x ↦ by
          rw [HamState.isRed_def, HamState.isRed_def, ← Option.isSome_map (f := Prod.snd),
            ← Option.isSome_map (f := Prod.snd), hrm_eq]
        have hpred := hamState_predicates_congr hp_eq hpr_eq hred_eq
        have hU_eq : ∀ v, st₂.isUnsat v = st₁.isUnsat v := hpred.2.2.2.2.2.2.2.2.2.2.2.1
        have hM_eq : ∀ v, st₂.isMatched v = st₁.isMatched v := hpred.2.2.2.2.2.2.2.2.2.2.1
        have hG_eq : ∀ v, st₂.isGreen v = st₁.isGreen v := hpred.2.2.2.2.1
        have hP_eq : ∀ v, st₂.isPermissible v = st₁.isPermissible v := hpred.2.2.2.2.2.2.2.2.2.1
        have hsk := congrFun heq sr; rw [hamDeferredSkeleton_def, hamDeferredSkeleton_def] at hsk
        simp only [hU_eq, hM_eq, hG_eq, hP_eq, hp_eq]
        by_cases hsr : ((hamStateOfHist h₁).redEdge (h₁ sr).1).map Prod.snd = some sr.1
        · have hsr₂ : ((hamStateOfHist h₂).redEdge (h₂ sr).1).map Prod.snd = some sr.1 := by
            simp only [hsr, hv₁, and_self, ↓reduceIte] at hsk
            by_contra hn; simp only [hn, false_and, ↓reduceIte] at hsk; cases (Prod.mk.inj hsk).2
          have hfst : (h₁ sr).1 = (h₂ sr).1 := by
            simp only [hsr, hsr₂, hv₁, hv₂, and_self, ↓reduceIte] at hsk; exact (Prod.mk.inj hsk).1
          have hc₁ := surviving_red_caseD_at_round hv₁ sr hsr
          have hc₂ := surviving_red_caseD_at_round hv₂ sr hsr₂
          have hne_of : ∀ {p : Fin k → Bool} {i₀ : Fin k}, (List.finRange k).find? p = some i₀ →
              (∀ i, p i = true → sq i ≠ (h₁ sr).1) → sq i₀ ≠ (h₁ sr).1 :=
            fun hf hp ↦ hp _ (List.find?_some hf)
          cases hfA : (List.finRange k).find? (fun i ↦ st₁.isUnsat (sq i)) with
          | some i₀ =>
            dsimp only
            have hne := hne_of hfA fun i hi he ↦ by rw [he, hc₁.1] at hi; cases hi
            have hf : ∀ (iv : Fin k × Fin n),
                (if hU : (Finset.univ.filter fun v ↦ st₁.isUnsat v = true).Nonempty then
                  (uniformFinsetPMF _ hU).map fun v ↦ (i₀, v) else PMF.pure (i₀, sq i₀)) iv ≠ 0 →
                iv.1 = i₀ := fun iv hnz ↦ by
              split_ifs at hnz
              · exact pmf_map_fst_eq i₀ _ iv hnz
              · exact pmf_pure_fst_eq i₀ _ iv hnz
            exact (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ hf hne).trans
              (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ hf (hfst ▸ hne)).symm
          | none =>
            dsimp only
            cases hfB : (List.finRange k).find? (fun i ↦ st₁.isMatched (sq i)) with
            | some i₀ =>
              dsimp only
              have hne := hne_of hfB fun i hi he ↦ by rw [he, hc₁.2.1] at hi; cases hi
              cases st₁.path <;>
                exact (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _) hne).trans
                  (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _)
                    (hfst ▸ hne)).symm
            | none =>
              dsimp only
              cases hfC : (List.finRange k).find? (fun i ↦ st₁.isGreen (sq i)) with
              | some i₀ =>
                dsimp only
                have hne := hne_of hfC fun i hi he ↦ by rw [he, hc₁.2.2.1] at hi; cases hi
                cases st₁.caseCTarget (sq i₀) <;> cases st₂.caseCTarget (sq i₀) <;>
                  exact (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _) hne).trans
                    (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _)
                      (hfst ▸ hne)).symm
              | none =>
                dsimp only
                cases hfD : (List.finRange k).find?
                    (fun i ↦ st₁.isPermissible (sq i) && decide (st₁.path.length < n)) with
                | some i₀ =>
                  dsimp only
                  have hv₁_m : (h₁ sr).2 ∈ Finset.univ.filter fun v : Fin n ↦ !(v ∈ st₁.path) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁.2.2.2.2⟩
                  have hv₂_m : (h₂ sr).2 ∈ Finset.univ.filter fun v : Fin n ↦ !(v ∈ st₁.path) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq ▸ hc₂.2.2.2.2⟩
                  have hOut_ne : (Finset.univ.filter fun v : Fin n ↦ !(v ∈ st₁.path)).Nonempty :=
                    ⟨(h₁ sr).2, hv₁_m⟩
                  simp only [hOut_ne, ↓reduceDIte]
                  have hsum_out : ∀ (uv : Fin n × Fin n), uv.1 = (h₁ sr).1 →
                      uv.2 ∈ Finset.univ.filter (fun v : Fin n ↦ !(v ∈ st₁.path)) →
                      (∑ iv : Fin k × Fin n, if (sq iv.1, iv.2) = uv then
                        ((uniformFinsetPMF _ hOut_ne).map (fun v ↦ (i₀, v))) iv else 0) =
                      if sq i₀ = (h₁ sr).1 then
                        ((Finset.univ.filter fun v : Fin n ↦ !(v ∈ st₁.path)).card : ℝ≥0∞)⁻¹
                      else 0 := fun uv hu hvm ↦ by
                    by_cases hsq : sq i₀ = (h₁ sr).1
                    · simp only [hsq, ↓reduceIte]
                      rw [Finset.sum_eq_single (i₀, uv.2)]
                      · have hp : (sq i₀, uv.2) = uv := Prod.ext (hsq.trans hu.symm) rfl
                        have hnv : uv.2 ∉ st₁.path := by simpa using (Finset.mem_filter.mp hvm).2
                        simp only [hp, ↓reduceIte, PMF.map_apply, tsum_fintype]
                        rw [Finset.sum_eq_single uv.2]
                        · simp [uniformFinsetPMF_apply, hnv]
                        · intro v _ hvn; simp [show (i₀, uv.2) ≠ (i₀, v) from
                            fun hh ↦ hvn (Prod.mk.inj hh).2.symm]
                        · intro hh; exact (hh (Finset.mem_univ _)).elim
                      · intro iv _ hiv; split_ifs with hc
                        · by_contra hnz
                          exact hiv (Prod.ext (pmf_map_fst_eq i₀ _ iv hnz) (Prod.mk.inj hc).2)
                        · rfl
                      · intro hh; exact (hh (Finset.mem_univ _)).elim
                    · simp only [hsq, ↓reduceIte]
                      exact sum_ite_pmf_eq_zero_of_fst_ne sq i₀ uv _ (pmf_map_fst_eq i₀ _)
                        (hu.symm ▸ hsq)
                  exact (hsum_out _ rfl hv₁_m).trans (hsum_out _ hfst.symm hv₂_m).symm
                | none =>
                  dsimp only
                  have hne0 : sq ⟨0, NeZero.pos k⟩ ≠ (h₁ sr).1 := fun he ↦ by
                    have h0 := List.find?_eq_none.mp hfD ⟨0, NeZero.pos k⟩ (List.mem_finRange _)
                    rw [he, hc₁.2.2.2.1] at h0; simp at h0
                  exact (sum_ite_pmf_eq_zero_of_fst_ne sq _ _ _ (pmf_pure_fst_eq _ _) hne0).trans
                    (sum_ite_pmf_eq_zero_of_fst_ne sq _ _ _ (pmf_pure_fst_eq _ _)
                      (hfst ▸ hne0)).symm
        · have hsr₂ : ((hamStateOfHist h₂).redEdge (h₂ sr).1).map Prod.snd ≠ some sr.1 := fun h2 ↦
            by simp only [hsr, false_and, ↓reduceIte, h2, hv₂, and_self] at hsk
               cases (Prod.mk.inj hsk).2
          simp only [hsr, hsr₂, false_and, ↓reduceIte] at hsk
          have huv_eq : h₁ sr = h₂ sr :=
            Prod.ext (Prod.mk.inj hsk).1 (Option.some.inj (Prod.mk.inj hsk).2)
          rw [← huv_eq]
          cases (List.finRange k).find? (fun i ↦ st₁.isUnsat (sq i)) with
          | some _ => rfl
          | none =>
            cases (List.finRange k).find? (fun i ↦ st₁.isMatched (sq i)) with
            | some _ => rfl
            | none =>
              cases hfC : (List.finRange k).find? (fun i ↦ st₁.isGreen (sq i)) with
              | some i₀ =>
                dsimp only
                by_cases hsq : sq i₀ = (h₁ sr).1
                · have hG_u : st₁.isGreen (h₁ sr).1 = true := by
                    have h0 : st₁.isGreen (sq i₀) = true :=
                      List.find?_some (p := fun i ↦ st₁.isGreen (sq i)) hfC
                    rwa [hsq] at h0
                  obtain ⟨y, hy_rn, hy_r, _⟩ := redNeighbor_some_of_isGreen hG_u
                  obtain ⟨⟨z, s₀⟩, hre₁⟩ :=
                    Option.isSome_iff_exists.mp (HamState.isRed_def _ _ ▸ hy_r)
                  have hU_u : st₁.isUnsat (h₁ sr).1 = false := Bool.eq_false_iff.mpr fun h ↦ by
                    have hmem : (h₁ sr).1 ∈ st₁.path :=
                      ((hamValidHist_color_counts hhv₁).2.2.2.2.2.2.2.2.2.1 _ hG_u).1
                    simp [HamState.isUnsat_def, hmem] at h
                  have hM_u : st₁.isMatched (h₁ sr).1 = false := Bool.eq_false_iff.mpr fun h ↦
                    (hamValidHist_state_spec hhv₁).2.2.2.1 _
                      ((hamValidHist_color_counts hhv₁).2.2.2.2.2.2.2.2.2.1 _ hG_u).1
                      (by simpa [HamState.isMatched_def] using h)
                  have hnf := caseC_red_not_surviving hv₁ hr hU_u hM_u hG_u hy_rn hre₁
                  have hre₂ := (hre_eq y z s₀ hnf).mpr hre₁
                  have hct : st₁.caseCTarget (sq i₀) = st₂.caseCTarget (sq i₀) := by
                    rw [HamState.caseCTarget_def, HamState.caseCTarget_def,
                      hpred.2.2.2.2.2.2.2.2.2.2.2.2, hsq, hy_rn]; dsimp only
                    rw [hre₁, hre₂]; dsimp only; rw [hU_eq, hpr_eq]
                  rw [hct]
                · cases st₁.caseCTarget (sq i₀) <;> cases st₂.caseCTarget (sq i₀) <;>
                    exact (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _) hsq).trans
                      (sum_ite_pmf_eq_zero_of_fst_ne sq i₀ _ _ (pmf_pure_fst_eq i₀ _) hsq).symm
              | none => rfl
    simpa [Function.comp_def] using hpref t le_rfl
  · obtain rfl := (hamValidHist_iff_of_skeleton_eq heq).2 hv₁; rfl

/-- **Conditional Uniform Fiber Law**: for any `t`-round deferred-decision equivalence class `q`
of positive probability, the fiber average of any `(t + 1)`-round history observable `g` equals the
uniform average of `(hamAdaptiveStrategy n k).oneStepExp g` over all target assignments
`f : hamRedFinset (hamStateOfHist q.out) → hamOutFinset (hamStateOfHist q.out)`. -/
theorem hamFiber_integral_eq_sum {n k t : ℕ} [NeZero n] [NeZero k]
    (q : Quotient (hamDeferredSetoid n t))
    (hμq : (hamAdaptiveStrategy n k).trajMeasure (hamDeferredKey t ⁻¹' {q}) ≠ 0)
    (g : (Fin (t + 1) → Fin n × Fin n) → ℝ) :
    let S := hamAdaptiveStrategy n k
    let hist := q.out
    let R := hamRedFinset (hamStateOfHist hist)
    let O := hamOutFinset (hamStateOfHist hist)
    ∃ hvalid : hamValidHist hist,
      (S.trajMeasure.real (hamDeferredKey t ⁻¹' {q}))⁻¹ *
          ∫ ω in hamDeferredKey t ⁻¹' {q},
            g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
        ((Fintype.card (R → O) : ℝ))⁻¹ * ∑ f : R → O,
          S.oneStepExp g ((hamFiberEquiv hvalid).symm f).1 := by
  classical
  dsimp only; set S := hamAdaptiveStrategy n k; set hist := q.out
  set R := hamRedFinset (hamStateOfHist hist); set O := hamOutFinset (hamStateOfHist hist)
  let Fib : Finset (Fin t → Fin n × Fin n) := Finset.univ.filter fun h ↦ hamDeferredEquiv t h hist
  have hFib_eq : ∀ h, h ∈ Fib ↔ Quotient.mk (hamDeferredSetoid n t) h = q := fun h ↦ by
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← q.out_eq]
    rw [Quotient.eq]; exact (hamDeferredSetoid_r h hist).symm
  have hpre_t : hamDeferredKey (n := n) (k := k) t ⁻¹' {q} =
      SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t ⁻¹' (Fib : Set _) := by
    ext ω; simp [hamDeferredKey_apply, hFib_eq]
  have hprefix_eq : ∀ m, SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) m =
      fun ω (s : Fin m) ↦ trajEdges ω s.1 := fun m ↦
    funext fun ω ↦ funext fun s ↦ SemiRandomStrategy.trajEdgePrefix_apply m ω s
  have hm_t : Measurable (SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t) :=
    (hprefix_eq t) ▸ measurable_trajEdges_prefix t
  have hm_t1 : Measurable (SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) (t + 1)) :=
    (hprefix_eq (t + 1)) ▸ measurable_trajEdges_prefix (t + 1)
  have hmap_t : S.trajMeasure.map (SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) t) =
      (S.historyPMF t).toMeasure := by rw [hprefix_eq t]; exact S.map_trajEdges_trajMeasure t
  have hmap_t1 : S.trajMeasure.map (SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) (t + 1)) =
      (S.historyPMF (t + 1)).toMeasure := by
    rw [hprefix_eq (t + 1)]; exact S.map_trajEdges_trajMeasure (t + 1)
  have hconst_pmf : ∀ h ∈ Fib, (S.historyPMF t h).toReal = (S.historyPMF t hist).toReal :=
    fun h hh ↦ congrArg ENNReal.toReal (historyPMF_hamAdaptiveStrategy_const_of_equiv
      (Finset.mem_filter.mp hh).2)
  have hμ_fib : S.trajMeasure.real (hamDeferredKey t ⁻¹' {q}) =
      (Fib.card : ℝ) * (S.historyPMF t hist).toReal := by
    rw [hpre_t, Measure.real_def, ← Measure.map_apply hm_t MeasurableSet.of_discrete, hmap_t,
      PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
      Finset.sum_congr rfl hconst_pmf, Finset.sum_const, nsmul_eq_mul]
  have hpos_fib : 0 < (Fib.card : ℝ) * (S.historyPMF t hist).toReal := by
    rw [← hμ_fib, Measure.real_def]; exact ENNReal.toReal_pos hμq (measure_ne_top _ _)
  have hpos_pmf : 0 < (S.historyPMF t hist).toReal := pos_of_mul_pos_right hpos_fib (by positivity)
  have hvalid : hamValidHist hist := hamValidHist_of_historyPMF_ne_zero fun h0 ↦ by
    rw [h0, ENNReal.toReal_zero] at hpos_pmf; exact lt_irrefl 0 hpos_pmf
  refine ⟨hvalid, ?_⟩
  have hFib_card : Fib.card = Fintype.card (R → O) := by
    rw [Fintype.card_congr (hamFiberEquiv hvalid).symm, Fintype.card_subtype]
  let trunc : (Fin (t + 1) → Fin n × Fin n) → (Fin t → Fin n × Fin n) := fun h i ↦ h i.castSucc
  have hpre_t1 : hamDeferredKey (n := n) (k := k) t ⁻¹' {q} =
      SemiRandomStrategy.trajEdgePrefix (n := n) (k := k) (t + 1) ⁻¹'
        (trunc ⁻¹' (Fib : Set _)) := by
    rw [hpre_t]; ext ω; simp only [Set.mem_preimage, Finset.mem_coe, trunc]
    rw [show (fun i : Fin t ↦ SemiRandomStrategy.trajEdgePrefix (t + 1) ω i.castSucc) =
      SemiRandomStrategy.trajEdgePrefix t ω from funext fun i ↦ by
        simp [SemiRandomStrategy.trajEdgePrefix_apply]]
  have hint_eq : ∫ ω in hamDeferredKey t ⁻¹' {q},
      g (SemiRandomStrategy.trajEdgePrefix (t + 1) ω) ∂S.trajMeasure =
      ∫ h in trunc ⁻¹' (Fib : Set _), g h ∂(S.historyPMF (t + 1)).toMeasure := by
    rw [hpre_t1, ← hmap_t1, setIntegral_map MeasurableSet.of_discrete
      Measurable.of_discrete.aestronglyMeasurable hm_t1.aemeasurable]
  rw [hμ_fib, hint_eq, integral_fintype Integrable.of_finite]
  have hmass : ∀ h : Fin (t + 1) → Fin n × Fin n,
      ((S.historyPMF (t + 1)).toMeasure.restrict (trunc ⁻¹' (Fib : Set _))).real {h} =
        if trunc h ∈ Fib then (S.historyPMF (t + 1) h).toReal else 0 := fun h ↦ by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.of_discrete]
    by_cases hth : trunc h ∈ Fib
    · simp only [hth, ↓reduceIte, show {h} ∩ trunc ⁻¹' (Fib : Set _) = {h} from by ext; simp [hth],
        PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    · simp only [hth, ↓reduceIte, show {h} ∩ trunc ⁻¹' (Fib : Set _) = ∅ from by
        ext h'; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage,
          Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact hth,
        measure_empty, ENNReal.toReal_zero]
  simp_rw [smul_eq_mul, hmass, ite_mul, zero_mul]
  have hsum_split : ∑ h : Fin (t + 1) → Fin n × Fin n,
      (if trunc h ∈ Fib then (S.historyPMF (t + 1) h).toReal * g h else 0) =
      ∑ h ∈ Fib, ∑ uv : Fin n × Fin n,
        (S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv)).toReal *
          g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) := by
    rw [← Finset.sum_filter (p := fun h : Fin (t + 1) → Fin n × Fin n ↦ trunc h ∈ Fib),
      ← Finset.sum_product']
    refine Finset.sum_bij (fun h _ ↦ (trunc h, h (Fin.last t)))
      (fun h hh ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hh).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ funext <| Fin.lastCases (Prod.mk.inj heq).2
        fun j ↦ congrFun (Prod.mk.inj heq).1 j)
      (fun ⟨h, uv⟩ hm ↦ ⟨Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [trunc] using (Finset.mem_product.mp hm).1⟩,
        Prod.ext (funext fun j ↦ by simp [trunc]) (by simp)⟩)
      (fun h _ ↦ by
        rw [show Fin.snoc (α := fun _ ↦ Fin n × Fin n) (trunc h) (h (Fin.last t)) = h from
          funext <| Fin.lastCases (by simp) fun j ↦ by simp [trunc]])
  rw [hsum_split]
  have hinner : ∀ h ∈ Fib, ∑ uv : Fin n × Fin n,
      (S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv)).toReal *
        g (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv) =
      (S.historyPMF t hist).toReal * S.oneStepExp g h := fun h hh ↦ by
    have hpmf_h : ∀ uv,
        (S.historyPMF (t + 1) (Fin.snoc (α := fun _ ↦ Fin n × Fin n) h uv)).toReal =
          (S.historyPMF t h).toReal * ∑ sq : Fin k → Fin n, ((n : ℝ) ^ k)⁻¹ *
            ∑ iv : Fin k × Fin n,
              if (sq iv.1, iv.2) = uv then (S.choose t h sq iv).toReal else 0 := fun uv ↦ by
      rw [historyPMF_hamAdaptiveStrategy_snoc, ENNReal.toReal_mul]; congr 1
      have hnk_ne : ((n ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (NeZero.ne n))
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hnk_ne)
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
      refine Finset.sum_congr rfl fun sq _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow]; congr 1
      rw [ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
      refine Finset.sum_congr rfl fun iv _ ↦ ?_
      by_cases hc : (sq iv.1, iv.2) = uv <;> simp [hc, S, hamAdaptiveStrategy_choose]
    simp_rw [hpmf_h, hconst_pmf h hh, mul_assoc, ← Finset.mul_sum]; congr 1
    rw [SemiRandomStrategy.oneStepExp_def, ← Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sq _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iv _ ↦ ?_
    rw [Finset.sum_eq_single (sq iv.1, iv.2)
      (fun uv _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_inv_rev,
    mul_comm ((S.historyPMF t hist).toReal)⁻¹, mul_assoc ((Fib.card : ℝ)⁻¹),
    ← mul_assoc ((S.historyPMF t hist).toReal)⁻¹, inv_mul_cancel₀ hpos_pmf.ne', one_mul, hFib_card]
  congr 1
  exact Finset.sum_bij (fun h hh ↦ hamFiberEquiv hvalid ⟨h, (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val ((hamFiberEquiv hvalid).injective heq))
    (fun f _ ↦ ⟨((hamFiberEquiv hvalid).symm f).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hamFiberEquiv hvalid).symm f).2⟩,
      (hamFiberEquiv hvalid).apply_symm_apply f⟩)
    (fun h hh ↦ by rw [(hamFiberEquiv hvalid).symm_apply_apply ⟨h, (Finset.mem_filter.mp hh).2⟩])

end FiberBijection

end Papers.arxiv_2302_13330
