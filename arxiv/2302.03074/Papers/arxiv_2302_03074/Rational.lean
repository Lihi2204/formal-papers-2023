module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03074.Bekic
public import Papers.arxiv_2302_03074.BlankEnrichment
public import Papers.arxiv_2302_03074.Transducers
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Characterization of Subsequential and Rational Functions via BMRS

This module completes the main theorems of Bhaskar, Chandlee, and Jardine,
*"Rational functions via recursive schemes"* (`arXiv:2302.03074`):

1. **Theorem `thm:subseq` (Section 5.1)**:
   - `transduction_isLeftSubsequential` and `transduction_isRightSubsequential`: every well-defined
     `BMRS^P` interpretation computes a left-subsequential function and every well-defined `BMRS^S`
     interpretation computes a right-subsequential function (proved unconditionally via Bekić's
     Lemma).
   - `exists_predBMRS_of_isLeftSubsequential` and `exists_succBMRS_of_isRightSubsequential`:
     conversely, every left-subsequential (resp. right-subsequential) function satisfying
     `f [] = []` is computed by a well-defined `BMRS^P` (resp. `BMRS^S`) interpretation.
   - `exists_predBMRS_iff_isLeftSubsequential_and_nil` and
     `exists_succBMRS_iff_isRightSubsequential_and_nil`: exact equivalences.
2. **Main Theorem (Theorem 6, Section 7)**:
   - `transduction_isRational`: every well-defined BMRS interpretation computes a rational function
     (proved unconditionally via the crossing-profile NFT constructed from Bekić's Lemma).
   - `exists_bmrs_of_isRational`: every rational function with `f [] = []` is computed by a
     well-defined BMRS interpretation (exact Section 7 proof via `elgot_mezei`, `thm:subseq`,
     and `transduction_comp`).
   - `exists_bmrs_iff_isRational_and_nil`: exact equivalence.
3. **Empty-string boundary note (`const_nonempty_not_bmrs`)**:
   - Proves that the constant function `fun _ ↦ [a]` is left-subsequential, right-subsequential,
     and rational, yet not representable by any BMRS interpretation without boundary markers
     (since `π.transduction [] = []`).
4. **Non-degenerate joint non-vacuity witness (`lastTrueFilterExample`)**:
   - Concrete non-strict two-way BMRS interpretation over `Bool` exercising `WellDefined`,
     `¬ Strict`, `transduction_isRational`, `comp_wellDefined`, and `transduction_comp`.
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Absorbing head terms into the recursive body -/

/-- Absorb all head terms `π.head σ r` into the headless body under `F ⊕ (α × Fin m)`, so that
every head becomes a simple variable call `.call (Sum.inr (σ, r)) .var`. -/
def absorbHeads {α β F : Type*} {m : ℕ} (π : Interpretation α β m F) :
    Interpretation α β m (F ⊕ (α × Fin m)) where
  defs
    | Sum.inl f => (π.defs f).mapFun Sum.inl
    | Sum.inr (σ, r) => (π.head σ r).mapFun Sum.inl
  head σ r := .call (Sum.inr (σ, r)) .var

theorem eval_absorbHeads_head_iff {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    {s : List β} {x : Fin s.length} {σ : α} {r : Fin m} {b : Bool} :
    (absorbHeads π).Eval s x ((absorbHeads π).head σ r) b ↔ π.Eval s x (π.head σ r) b := by
  have hmap := HeadlessBMRS.eval_mapFun_iff_of_defs (p := π.toHeadlessBMRS)
    (q := (absorbHeads π).toHeadlessBMRS) Sum.inl (fun _ ↦ rfl) (s := s) (x := x)
    (t := π.head σ r) (v := b)
  constructor
  · intro h
    cases h with
    | call hv hdef =>
        cases hv
        exact hmap.mp hdef
  · intro h
    exact .call (.var x) (hmap.mpr h)

theorem transduction_absorbHeads {α β F : Type*} {m : ℕ} (π : Interpretation α β m F)
    (s : List β) : (absorbHeads π).transduction s = π.transduction s :=
  Interpretation.transduction_congr_eval s (fun _ _ _ ↦ eval_absorbHeads_head_iff π)

theorem isNormalForm_absorbHeads {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.IsNormalForm) : (absorbHeads π).IsNormalForm := by
  rw [Interpretation.isNormalForm_iff] at hπ ⊢
  refine ⟨HeadlessBMRS.isNormalForm_iff.mpr ?_, fun σ r ↦ .callVar (Sum.inr (σ, r))⟩
  rintro (f | ⟨σ, r⟩)
  · exact Term.isNormalForm_mapFun (HeadlessBMRS.isNormalForm_iff.mp hπ.1 f)
  · exact Term.isNormalForm_mapFun (hπ.2 σ r)

theorem isPredBMRS_absorbHeads {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hπ : π.IsPredBMRS) : (absorbHeads π).IsPredBMRS := by
  rw [Interpretation.isPredBMRS_iff] at hπ ⊢
  refine ⟨HeadlessBMRS.isPredBMRS_iff.mpr ?_, fun _ _ ↦ Term.hasNoSucc_call.mpr Term.hasNoSucc_var⟩
  rintro (f | ⟨σ, r⟩)
  · exact Term.hasNoSucc_mapFun (HeadlessBMRS.isPredBMRS_iff.mp hπ.1 f)
  · exact Term.hasNoSucc_mapFun (hπ.2 σ r)

/-- Optional character emitted at copy `r` determined purely by a local valuation on
`F ⊕ (α × Fin m)`. -/
noncomputable def emitAtVal {α F : Type*} {m : ℕ}
    (v : LocalVal (F ⊕ (α × Fin m))) (r : Fin m) : Option α := by
  classical
  exact if h : ∃ σ, v (Sum.inr (σ, r)) true then some h.choose else none

/-- Output block determined purely by a local valuation on `F ⊕ (α × Fin m)`. -/
noncomputable def emitBlockVal {α F : Type*} {m : ℕ}
    (v : LocalVal (F ⊕ (α × Fin m))) : List α :=
  (List.finRange m).filterMap (emitAtVal v)

theorem emitBlockVal_globalLfp {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hwd : π.WellDefined) (hπ : π.IsNormalForm) (s : List β) (x : Fin s.length) :
    emitBlockVal (globalLfp (absorbHeads π).toHeadlessBMRS s x) = π.emitBlock s x := by
  have hA_nf : (absorbHeads π).toHeadlessBMRS.IsNormalForm :=
    (Interpretation.isNormalForm_iff.mp (isNormalForm_absorbHeads hπ)).1
  rw [emitBlockVal, Interpretation.emitBlock_eq_filterMap]
  congr 1
  funext r
  classical
  have hiff : ∀ σ, globalLfp (absorbHeads π).toHeadlessBMRS s x (Sum.inr (σ, r)) true ↔
      π.Eval s x (π.head σ r) true := fun σ ↦
    (eval_call_iff_globalLfp hA_nf).symm.trans (eval_absorbHeads_head_iff π)
  unfold emitAtVal
  split_ifs with hex
  · have hσ : π.Eval s x (π.head hex.choose r) true := (hiff hex.choose).mp hex.choose_spec
    exact ((Interpretation.emitAt_eq_some_iff hwd).mpr hσ).symm
  · refine ((Interpretation.emitAt_eq_none_iff π).mpr ?_).symm
    rintro ⟨σ, hσ⟩
    exact hex ⟨σ, (hiff σ).mpr hσ⟩

theorem transduction_eq_flatMap_emitBlockVal {α β F : Type*} {m : ℕ} {π : Interpretation α β m F}
    (hwd : π.WellDefined) (hπ : π.IsNormalForm) (s : List β) :
    π.transduction s =
      (List.finRange s.length).flatMap
        (fun x ↦ emitBlockVal (globalLfp (absorbHeads π).toHeadlessBMRS s x)) := by
  rw [Interpretation.transduction_eq_flatMap_emitBlock]
  congr 1
  funext x
  exact (emitBlockVal_globalLfp hwd hπ s x).symm

/-! ## Forward direction of `thm:subseq`: `BMRS^P` / `BMRS^S` → subsequential -/

private theorem globalLfp_cast {β F : Type*} (p : HeadlessBMRS β F) {s₁ s₂ : List β}
    (heq : s₁ = s₂) (j : ℕ) (hj₁ : j < s₁.length) (hj₂ : j < s₂.length) :
    globalLfp p s₁ ⟨j, hj₁⟩ = globalLfp p s₂ ⟨j, hj₂⟩ := by
  subst heq; rfl

/-- Forward direction of `thm:subseq` (left): every well-defined `BMRS^P` interpretation computes
a left-subsequential function. -/
theorem transduction_isLeftSubsequential {α β F : Type*} {m : ℕ}
    [Finite α] [Finite β] [Finite F]
    {π : Interpretation α β m F} (hwd : π.WellDefined) (hpred : π.IsPredBMRS) :
    IsLeftSubsequential π.transduction := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype F := Fintype.ofFinite F
  have hs0 : false = false → π.IsPredBMRS := fun _ ↦ hpred
  have hp0 : true = false → π.IsSuccBMRS := by simp
  let πN := normalizeInterp π false true hs0 hp0
  have hN_wd : πN.WellDefined := (wellDefined_normalizeInterp_iff π false true hs0 hp0).mpr hwd
  have hN_nf : πN.IsNormalForm := isNormalForm_normalizeInterp π false true hs0 hp0
  have hN_pred : πN.IsPredBMRS := isPredBMRS_normalizeInterp π true hs0 hp0
  let πA := absorbHeads πN
  let p := πA.toHeadlessBMRS
  have hp_nf : p.IsNormalForm :=
    (Interpretation.isNormalForm_iff.mp (isNormalForm_absorbHeads hN_nf)).1
  have hp_pred : p.IsPredBMRS :=
    (Interpretation.isPredBMRS_iff.mp (isPredBMRS_absorbHeads hN_pred)).1
  let F' := NormFun β F (interpChainBound π) false true ⊕ (α × Fin m)
  have _ : Finite F' := inferInstance
  have _ : Finite (LocalVal F') := finite_localVal F'
  let T : LeftSubsequentialTransducer (Option (LocalVal F' × LocalVal F')) β α :=
    { start := none
      step := fun st a ↦
        match st with
        | none => some (profileInit p a ⊥, endValSingleton p a)
        | some (vPrev, _) =>
            some (profileStep p (OrderHom.const _ vPrev) a ⊥,
              endValStep p (OrderHom.const _ vPrev) a)
      output := fun st _ ↦
        match st with
        | none => []
        | some (vPrev, _) => emitBlockVal vPrev
      terminal := fun st ↦
        match st with
        | none => []
        | some (_, vLast) => emitBlockVal vLast }
  -- Inductive invariant for `T.runFrom` after reading a nonempty prefix `u`
  have hinv : ∀ (w u : List β) (hu : 0 < u.length),
      T.runFrom (some (profile p u hu ⊥, globalLfp p u ⟨u.length - 1, by omega⟩)) w =
        emitBlockVal (globalLfp p (u ++ w) ⟨u.length - 1, by simp; omega⟩) ++
          (List.finRange w.length).flatMap (fun j ↦
            emitBlockVal (globalLfp p (u ++ w) ⟨u.length + j.val, by simp⟩)) := by
    intro w
    induction w with
    | nil =>
        intro u hu
        simp only [LeftSubsequentialTransducer.runFrom_nil, List.length_nil, List.finRange_zero,
          List.flatMap_nil, List.append_nil]
        change emitBlockVal (globalLfp p u ⟨u.length - 1, by omega⟩) =
          emitBlockVal (globalLfp p (u ++ []) ⟨u.length - 1, by simp; omega⟩)
        congr 1
        exact globalLfp_cast p (List.append_nil u).symm _ _ _
    | cons a w' ih =>
        intro u hu
        rw [LeftSubsequentialTransducer.runFrom_cons]
        have hconst : profile p u hu = OrderHom.const _ (profile p u hu ⊥) := by
          ext rVal f b
          exact Iff.of_eq (congrFun (congrFun
            (profile_const_of_isPredBMRS hp_nf hp_pred u hu rVal ⊥) f) b)
        have hstep_eq : T.step (some (profile p u hu ⊥, globalLfp p u ⟨u.length - 1, by omega⟩)) a =
            some (profile p (u ++ [a]) (by simp) ⊥,
              globalLfp p (u ++ [a]) ⟨(u ++ [a]).length - 1, by simp⟩) := by
          change some (profileStep p (OrderHom.const _ (profile p u hu ⊥)) a ⊥,
            endValStep p (OrderHom.const _ (profile p u hu ⊥)) a) = _
          rw [← hconst, ← profile_append_singleton p u hu a]
          have hlast := globalLfp_append_singleton_last p u hu a
          have hidx : (⟨(u ++ [a]).length - 1, by simp⟩ : Fin (u ++ [a]).length) =
              ⟨u.length, by simp⟩ := by ext; simp
          rw [hidx, hlast]
        rw [hstep_eq]
        have hout : T.output (some (profile p u hu ⊥, globalLfp p u ⟨u.length - 1, by omega⟩)) a =
            emitBlockVal (globalLfp p (u ++ a :: w') ⟨u.length - 1, by simp; omega⟩) := by
          change emitBlockVal (profile p u hu ⊥) = _
          congr 1
          have hnext := globalLfp_eq_profile_next p (u ++ a :: w')
            (k := u.length - 1) (by simp; omega)
          have htake : (u ++ a :: w').take (u.length - 1 + 1) = u := by
            have hk : u.length - 1 + 1 = u.length := by omega
            rw [hk, List.take_left]
          have hprof_eq : profile p ((u ++ a :: w').take (u.length - 1 + 1)) (by simp) ⊥ =
              profile p u hu ⊥ := by
            have hgen : ∀ (v₁ v₂ : List β) (hv : v₁ = v₂) (h1 : 0 < v₁.length) (h2 : 0 < v₂.length),
                profile p v₁ h1 ⊥ = profile p v₂ h2 ⊥ := by rintro _ _ rfl _ _; rfl
            exact hgen _ _ htake _ _
          have hpc := profile_const_of_isPredBMRS hp_nf hp_pred
            ((u ++ a :: w').take (u.length - 1 + 1)) (by simp)
            (globalLfp p (u ++ a :: w') ⟨u.length - 1 + 1, by simp; omega⟩) ⊥
          rw [hnext, hpc, hprof_eq]
        rw [hout, ih (u ++ [a]) (by simp)]
        have hassoc : (u ++ [a]) ++ w' = u ++ a :: w' := by simp
        have hhead : globalLfp p ((u ++ [a]) ++ w') ⟨(u ++ [a]).length - 1, by simp⟩ =
            globalLfp p (u ++ a :: w') ⟨u.length + 0, by simp⟩ := by
          have := globalLfp_cast p hassoc u.length (by simp) (by simp)
          convert this using 2
          ext; simp
        have hfr : List.finRange (a :: w').length =
            (0 : Fin (w'.length + 1)) :: (List.finRange w'.length).map Fin.succ :=
          List.finRange_succ
        rw [hfr, List.flatMap_cons, List.flatMap_map, hhead]
        congr 2
        refine List.flatMap_congr ?_
        intro j _
        congr 1
        have := globalLfp_cast p hassoc (u.length + 1 + j.val) (by simp; omega) (by simp; omega)
        convert this using 2
        · ext; simp
        · ext; simp; omega
  refine isLeftSubsequential_of_finite T (fun s ↦ ?_)
  rw [← transduction_normalizeInterp π false true hs0 hp0 s,
    transduction_eq_flatMap_emitBlockVal hN_wd hN_nf]
  cases s with
  | nil =>
      rw [LeftSubsequentialTransducer.eval_nil]
      rfl
  | cons a w =>
      rw [LeftSubsequentialTransducer.eval_eq_runFrom, LeftSubsequentialTransducer.runFrom_cons]
      have hstep0 : T.step T.start a =
          some (profile p [a] (by simp) ⊥, globalLfp p [a] ⟨[a].length - 1, by simp⟩) := by
        change some (profileInit p a ⊥, endValSingleton p a) = _
        have hidx : (⟨[a].length - 1, by simp⟩ : Fin [a].length) = ⟨0, by simp⟩ := rfl
        rw [profile_singleton, hidx, globalLfp_singleton]
      have hout0 : T.output T.start a = [] := rfl
      rw [hstep0, hout0, List.nil_append, hinv w [a] (by simp)]
      have hfr : List.finRange (a :: w).length =
          (0 : Fin (w.length + 1)) :: (List.finRange w.length).map Fin.succ := List.finRange_succ
      rw [hfr, List.flatMap_cons, List.flatMap_map]
      congr 1
      refine List.flatMap_congr ?_
      intro j _
      congr 2
      apply Fin.ext
      simp [Nat.add_comm]

/-- Forward direction of `thm:subseq` (right): every well-defined `BMRS^S` interpretation computes
a right-subsequential function. -/
theorem transduction_isRightSubsequential {α β F : Type*} {m : ℕ}
    [Finite α] [Finite β] [Finite F]
    {π : Interpretation α β m F} (hwd : π.WellDefined) (hsucc : π.IsSuccBMRS) :
    IsRightSubsequential π.transduction := by
  rw [isRightSubsequential_iff_reverse]
  have hpred : π.dual.IsPredBMRS := (Interpretation.isPredBMRS_dual_iff π).mpr hsucc
  have hwd' : π.dual.WellDefined := Interpretation.wellDefined_dual hwd
  have hleft := transduction_isLeftSubsequential hwd' hpred
  have heq : (fun s ↦ (π.transduction s.reverse).reverse) = π.dual.transduction := by
    funext s
    exact (Interpretation.transduction_dual hwd s).symm
  rwa [heq]

/-! ## Backward direction of `thm:subseq`: subsequential (with `f [] = []`) → `BMRS^P` / `BMRS^S` -/

private theorem filterMap_finRange_getElem? {α : Type*} {l : List α} {m : ℕ} (hle : l.length ≤ m) :
    (List.finRange m).filterMap (fun r : Fin m ↦ l[r.val]?) = l := by
  induction l generalizing m with
  | nil =>
      have : ∀ k, (List.finRange k).filterMap (fun r : Fin k ↦ ([] : List α)[r.val]?) = [] := by
        intro k
        induction k with
        | zero => rfl
        | succ k _ =>
            rw [List.finRange_succ, List.filterMap_cons]
            simp [List.filterMap_map]
      exact this m
  | cons a l ih =>
      rcases m with _ | m
      · simp at hle
      · rw [List.finRange_succ, List.filterMap_cons]
        simp only [Fin.val_zero, List.getElem?_cons_zero, List.filterMap_map]
        congr 1
        have hle' : l.length ≤ m := by simp at hle; omega
        simpa [Function.comp] using ih hle'

/-- Backward direction of `thm:subseq` (left): every left-subsequential function with `f [] = []`
is computed by a well-defined `BMRS^P` interpretation. -/
theorem exists_predBMRS_of_isLeftSubsequential {α β : Type*} [Finite α] [Finite β]
    {f : List β → List α} (hf : IsLeftSubsequential f) (hnil : f [] = []) :
    ∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
      π.WellDefined ∧ π.IsPredBMRS ∧ ∀ s, π.transduction s = f s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rcases isLeftSubsequential_iff.mp hf with ⟨n, T, hT⟩
  let emitWord (q : Fin n) (a : β) (isMax : Bool) : List α :=
    if isMax then T.output q a ++ T.terminal (T.step q a) else T.output q a
  let m : ℕ := Finset.univ.sup (fun p : Fin n × β × Bool ↦ (emitWord p.1 p.2.1 p.2.2).length)
  have hm_le : ∀ q a isMax, (emitWord q a isMax).length ≤ m := fun q a isMax ↦
    Finset.le_sup (f := fun p : Fin n × β × Bool ↦ (emitWord p.1 p.2.1 p.2.2).length)
      (Finset.mem_univ (q, a, isMax))
  let pairs : List (Fin n × β) := (Finset.univ : Finset (Fin n × β)).toList
  have hpairs_mem : ∀ p : Fin n × β, p ∈ pairs := fun p ↦ Finset.mem_toList.mpr (Finset.mem_univ p)
  let π : Interpretation α β m (Fin n) :=
    { defs := fun q ↦
        .ite (.isMin .var)
          (if q = T.start then .tt else .ff)
          (Term.bigOr (pairs.filterMap fun p ↦
            if T.step p.1 p.2 = q then
              some ((Term.call p.1 (.pred .var)).and (.char p.2 (.pred .var)))
            else none))
      head := fun σ r ↦
        .ite (.isMax .var)
          (Term.bigOr (pairs.filterMap fun p ↦
            if (emitWord p.1 p.2 true)[r.val]? = some σ then
              some ((Term.call p.1 .var).and (.char p.2 .var))
            else none))
          (Term.bigOr (pairs.filterMap fun p ↦
            if (emitWord p.1 p.2 false)[r.val]? = some σ then
              some ((Term.call p.1 .var).and (.char p.2 .var))
            else none)) }
  -- `π` is a `BMRS^P` interpretation
  have hpred : π.IsPredBMRS := by
    rw [Interpretation.isPredBMRS_iff]
    refine ⟨HeadlessBMRS.isPredBMRS_iff.mpr fun q ↦ ?_, fun σ r ↦ ?_⟩
    · rw [Term.hasNoSucc_ite_iff]
      refine ⟨by simp, by split_ifs <;> simp, Term.hasNoSucc_bigOr fun t ht ↦ ?_⟩
      rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
      split_ifs at hp
      cases hp
      exact Term.hasNoSucc_and (by simp) (by simp)
    · rw [Term.hasNoSucc_ite_iff]
      refine ⟨by simp, Term.hasNoSucc_bigOr fun t ht ↦ ?_, Term.hasNoSucc_bigOr fun t ht ↦ ?_⟩
      · rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
        split_ifs at hp; cases hp
        exact Term.hasNoSucc_and (by simp) (by simp)
      · rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
        split_ifs at hp; cases hp
        exact Term.hasNoSucc_and (by simp) (by simp)
  -- State invariant: `q(x)` evaluates to `decide (T.runState T.start (s.take x) = q)`
  have hstate : ∀ (s : List β) (k : ℕ) (hk : k < s.length) (q : Fin n),
      π.Eval s ⟨k, hk⟩ (.call q .var) (decide (T.runState T.start (s.take k) = q)) := by
    intro s k
    induction k with
    | zero =>
        intro hk q
        refine .call (.var ⟨0, hk⟩) ?_
        have hmin : π.Eval s ⟨0, hk⟩ (.isMin .var) true := .isMin (.var ⟨0, hk⟩)
        refine .iteTrue hmin ?_
        by_cases hq : q = T.start
        · subst hq
          simpa [LeftSubsequentialTransducer.runState_nil] using HeadlessBMRS.Eval.tt ⟨0, hk⟩
        · have hne : T.start ≠ q := Ne.symm hq
          simpa [LeftSubsequentialTransducer.runState_nil, hq, hne] using
            HeadlessBMRS.Eval.ff ⟨0, hk⟩
    | succ k ih =>
        intro hk q
        have hk' : k < s.length := by omega
        have hmin : π.Eval s ⟨k + 1, hk⟩ (.isMin .var) false := by
          have : strMin s ⟨k + 1, hk⟩ = false := strMin_eq_false_iff.mpr (by simp)
          simpa [this] using HeadlessBMRS.Eval.isMin (.var ⟨k + 1, hk⟩)
        have hpred_idx : strPred s ⟨k + 1, hk⟩ = ⟨k, hk'⟩ := by
          ext; simp [strPred_val]
        let qk := T.runState T.start (s.take k)
        let ak := s[k]'hk'
        have hrun_succ : T.runState T.start (s.take (k + 1)) = T.step qk ak := by
          have htake : s.take (k + 1) = s.take k ++ [ak] := by
            refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
            by_cases hjk : j < k
            · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
            · have hjeq : j = k := by simp at hj₁; omega
              subst hjeq
              rw [List.getElem_take, List.getElem_append_right (by simp)]
              have hlen : (s.take j).length = j := by simp; omega
              simp [hlen, ak]
          have hfold : ∀ (u : List β) (b : β) (r : Fin n),
              T.runState r (u ++ [b]) = T.step (T.runState r u) b := by
            intro u b
            induction u with
            | nil =>
                intro r
                simp only [List.nil_append, LeftSubsequentialTransducer.runState_cons,
                  LeftSubsequentialTransducer.runState_nil]
            | cons c u ihu =>
                intro r
                simp only [List.cons_append, LeftSubsequentialTransducer.runState_cons]
                exact ihu (T.step r c)
          rw [htake, hfold]
        have hconj_eval : ∀ p : Fin n × β,
            π.Eval s ⟨k + 1, hk⟩ ((Term.call p.1 (.pred .var)).and (.char p.2 (.pred .var)))
              (decide (qk = p.1 ∧ ak = p.2)) := by
          intro p
          have hcall : π.Eval s ⟨k + 1, hk⟩ (.call p.1 (.pred .var)) (decide (qk = p.1)) := by
            have h1 := ih hk' p.1
            cases h1 with
            | call hv hdef =>
                cases hv
                rw [← hpred_idx] at hdef
                exact .call (.pred (.var ⟨k + 1, hk⟩)) hdef
          have hchar : π.Eval s ⟨k + 1, hk⟩ (.char p.2 (.pred .var)) (decide (ak = p.2)) := by
            by_cases ha : ak = p.2
            · simp only [ha, decide_true]
              refine .charTrue (.pred (.var ⟨k + 1, hk⟩)) ?_
              simp [hpred_idx, ak, ha]
            · simp only [ha, decide_false]
              refine .charFalse (.pred (.var ⟨k + 1, hk⟩)) ?_
              simp [hpred_idx, ak, ha]
          by_cases h1 : qk = p.1
          · by_cases h2 : ak = p.2
            · simp only [h1, h2, and_self, decide_true] at hcall hchar ⊢
              exact HeadlessBMRS.eval_and_true_iff.mpr ⟨hcall, hchar⟩
            · simp only [h1, h2, and_false, decide_true, decide_false] at hcall hchar ⊢
              exact HeadlessBMRS.eval_and_false_iff.mpr (Or.inr ⟨hcall, hchar⟩)
          · simp only [h1, false_and, decide_false] at hcall ⊢
            exact HeadlessBMRS.eval_and_false_iff.mpr (Or.inl hcall)
        refine .call (.var ⟨k + 1, hk⟩) (.iteFalse hmin ?_)
        rw [hrun_succ]
        by_cases hq : T.step qk ak = q
        · simp only [hq, decide_true]
          refine HeadlessBMRS.eval_bigOr_true_of_mem (t₀ :=
            (Term.call qk (.pred .var)).and (.char ak (.pred .var))) ?_ ?_ ?_
          · intro t ht
            rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
            split_ifs at hp; cases hp
            exact ⟨_, hconj_eval p⟩
          · exact List.mem_filterMap.mpr ⟨(qk, ak), hpairs_mem (qk, ak), by simp [hq]⟩
          · simpa using hconj_eval (qk, ak)
        · simp only [hq, decide_false]
          refine HeadlessBMRS.eval_bigOr_false_iff.mpr fun t ht ↦ ?_
          rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
          split_ifs at hp with hstep_p
          cases hp
          have hne_pair : ¬ (qk = p.1 ∧ ak = p.2) := by
            rintro ⟨h1, h2⟩; rw [h1, h2] at hq; exact hq hstep_p
          simpa [hne_pair] using hconj_eval p
  -- Head evaluation at every `(s, x, σ, r)`
  have hhead : ∀ (s : List β) (x : Fin s.length) (σ : α) (r : Fin m),
      π.Eval s x (π.head σ r)
        (decide ((emitWord (T.runState T.start (s.take x.val)) (s[x.val]'x.isLt)
          (strMax s x))[r.val]? = some σ)) := by
    intro s x σ r
    let qx := T.runState T.start (s.take x.val)
    let ax := s[x.val]'x.isLt
    have hconj_eval : ∀ p : Fin n × β,
        π.Eval s x ((Term.call p.1 .var).and (.char p.2 .var))
          (decide (qx = p.1 ∧ ax = p.2)) := by
      intro p
      have hcall : π.Eval s x (.call p.1 .var) (decide (qx = p.1)) := by
        simpa only [Fin.eta] using hstate s x.val x.isLt p.1
      have hchar : π.Eval s x (.char p.2 .var) (decide (ax = p.2)) := by
        by_cases ha : ax = p.2
        · simp only [ha, decide_true]; exact .charTrue (.var x) ha
        · simp only [ha, decide_false]; exact .charFalse (.var x) ha
      by_cases h1 : qx = p.1
      · by_cases h2 : ax = p.2
        · simp only [h1, h2, and_self, decide_true] at hcall hchar ⊢
          exact HeadlessBMRS.eval_and_true_iff.mpr ⟨hcall, hchar⟩
        · simp only [h1, h2, and_false, decide_false] at hcall hchar ⊢
          simp only [decide_true] at hcall
          exact HeadlessBMRS.eval_and_false_iff.mpr (Or.inr ⟨hcall, hchar⟩)
      · simp only [h1, false_and, decide_false] at hcall ⊢
        exact HeadlessBMRS.eval_and_false_iff.mpr (Or.inl hcall)
    have hbranch : ∀ (bMax : Bool),
        π.Eval s x (Term.bigOr (pairs.filterMap fun p ↦
          if (emitWord p.1 p.2 bMax)[r.val]? = some σ then
            some ((Term.call p.1 .var).and (.char p.2 .var))
          else none))
          (decide ((emitWord qx ax bMax)[r.val]? = some σ)) := by
      intro bMax
      by_cases hem : (emitWord qx ax bMax)[r.val]? = some σ
      · simp only [hem, decide_true]
        refine HeadlessBMRS.eval_bigOr_true_of_mem
          (t₀ := (Term.call qx .var).and (.char ax .var)) ?_ ?_ ?_
        · intro t ht
          rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
          split_ifs at hp; cases hp
          exact ⟨_, hconj_eval p⟩
        · exact List.mem_filterMap.mpr ⟨(qx, ax), hpairs_mem (qx, ax), by simp [hem]⟩
        · simpa using hconj_eval (qx, ax)
      · simp only [hem, decide_false]
        refine HeadlessBMRS.eval_bigOr_false_iff.mpr fun t ht ↦ ?_
        rcases List.mem_filterMap.mp ht with ⟨p, _, hp⟩
        split_ifs at hp with hwp
        cases hp
        have hne_pair : ¬ (qx = p.1 ∧ ax = p.2) := by
          rintro ⟨h1, h2⟩; rw [h1, h2] at hem; exact hem hwp
        simpa [hne_pair] using hconj_eval p
    cases hm : strMax s x with
    | true =>
        have hmax : π.Eval s x (.isMax .var) true := by
          simpa [hm] using HeadlessBMRS.Eval.isMax (.var x)
        exact .iteTrue hmax (hbranch true)
    | false =>
        have hmax : π.Eval s x (.isMax .var) false := by
          simpa [hm] using HeadlessBMRS.Eval.isMax (.var x)
        exact .iteFalse hmax (hbranch false)
  -- Well-definedness
  have hwd : π.WellDefined := by
    rw [Interpretation.wellDefined_iff]
    intro s r x
    refine ⟨fun σ₁ σ₂ h₁ h₂ ↦ ?_, fun τ ↦ ?_⟩
    · have hd₁ := (hhead s x σ₁ r).deterministic h₁
      have hd₂ := (hhead s x σ₂ r).deterministic h₂
      have he₁ : (emitWord _ _ _)[r.val]? = some σ₁ := of_decide_eq_true hd₁
      have he₂ : (emitWord _ _ _)[r.val]? = some σ₂ := of_decide_eq_true hd₂
      exact Option.some.inj (he₁.symm.trans he₂)
    · have hτ := hhead s x τ r
      cases hb : decide ((emitWord _ _ _)[r.val]? = some τ)
      · right; rwa [hb] at hτ
      · left; rwa [hb] at hτ
  -- Transduction matches `T.eval = f`
  have htr : ∀ s, π.transduction s = f s := by
    intro s
    rw [← hT s]
    cases s with
    | nil =>
        rw [Interpretation.transduction_nil, hT [], hnil]
    | cons a s' =>
        have hblock : ∀ x : Fin (a :: s').length,
            π.emitBlock (a :: s') x =
              emitWord (T.runState T.start ((a :: s').take x.val)) ((a :: s')[x.val]'x.isLt)
                (strMax (a :: s') x) := by
          intro x
          rw [Interpretation.emitBlock_eq_filterMap]
          have hemit : ∀ r : Fin m, π.emitAt (a :: s') x r =
              (emitWord (T.runState T.start ((a :: s').take x.val)) ((a :: s')[x.val]'x.isLt)
                (strMax (a :: s') x))[r.val]? := by
            intro r
            cases hopt : (emitWord _ _ _)[r.val]? with
            | none =>
                refine (Interpretation.emitAt_eq_none_iff π).mpr ?_
                rintro ⟨σ, hσ⟩
                have hd := (hhead (a :: s') x σ r).deterministic hσ
                have heq := of_decide_eq_true hd
                rw [hopt] at heq
                cases heq
            | some σ =>
                refine (Interpretation.emitAt_eq_some_iff hwd).mpr ?_
                simpa [hopt] using hhead (a :: s') x σ r
          have hfn : (π.emitAt (a :: s') x) = (fun r : Fin m ↦
              (emitWord (T.runState T.start ((a :: s').take x.val)) ((a :: s')[x.val]'x.isLt)
                (strMax (a :: s') x))[r.val]?) := funext hemit
          rw [hfn]
          exact filterMap_finRange_getElem? (hm_le _ _ _)
        rw [Interpretation.transduction_eq_flatMap_emitBlock]
        have hflat : (List.finRange (a :: s').length).flatMap (π.emitBlock (a :: s')) =
            (List.finRange (a :: s').length).flatMap (fun x ↦
              emitWord (T.runState T.start ((a :: s').take x.val)) ((a :: s')[x.val]'x.isLt)
                (strMax (a :: s') x)) := by
          congr 1; funext x; exact hblock x
        rw [hflat, LeftSubsequentialTransducer.eval_eq_runFrom]
        have hrun : ∀ (u : List β) (q₀ : Fin n), u ≠ [] →
            (List.finRange u.length).flatMap (fun x ↦
              emitWord (T.runState q₀ (u.take x.val)) (u[x.val]'x.isLt) (strMax u x)) =
              T.runFrom q₀ u := by
          intro u
          induction u with
          | nil => intro _ hne; exact absurd rfl hne
          | cons c u' ihu =>
              intro q₀ _
              cases u' with
              | nil =>
                  have hfr1 : List.finRange 1 = [0] := rfl
                  have hmax0 : strMax [c] 0 = true := strMax_eq_true_iff.mpr rfl
                  simp [hfr1, emitWord, hmax0, LeftSubsequentialTransducer.runState_nil,
                    LeftSubsequentialTransducer.runFrom_cons,
                    LeftSubsequentialTransducer.runFrom_nil]
              | cons d u'' =>
                  have hfr : List.finRange (c :: d :: u'').length =
                      (0 : Fin (u''.length + 2)) ::
                        (List.finRange (d :: u'').length).map Fin.succ := List.finRange_succ
                  rw [hfr, List.flatMap_cons, List.flatMap_map,
                    LeftSubsequentialTransducer.runFrom_cons]
                  congr 1
                  · have hmax0 : strMax (c :: d :: u'') 0 = false :=
                      strMax_eq_false_iff.mpr (by simp)
                    simp [emitWord, hmax0, LeftSubsequentialTransducer.runState_nil]
                  · rw [← ihu (T.step q₀ c) (List.cons_ne_nil d u'')]
                    refine List.flatMap_congr fun x _ ↦ ?_
                    have hmax_s : strMax (c :: d :: u'') x.succ = strMax (d :: u'') x :=
                      Bool.eq_iff_iff.mpr (by rw [strMax_eq_true_iff, strMax_eq_true_iff]; simp)
                    simp [hmax_s, List.take_succ_cons, LeftSubsequentialTransducer.runState_cons]
        exact hrun (a :: s') T.start (List.cons_ne_nil a s')
  exact ⟨m, n, π, hwd, hpred, htr⟩

/-- Backward direction of `thm:subseq` (right): every right-subsequential function with
`f [] = []` is computed by a well-defined `BMRS^S` interpretation. -/
theorem exists_succBMRS_of_isRightSubsequential {α β : Type*} [Finite α] [Finite β]
    {f : List β → List α} (hf : IsRightSubsequential f) (hnil : f [] = []) :
    ∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
      π.WellDefined ∧ π.IsSuccBMRS ∧ ∀ s, π.transduction s = f s := by
  have hleft : IsLeftSubsequential (fun s ↦ (f s.reverse).reverse) :=
    (isRightSubsequential_iff_reverse f).mp hf
  have hnil' : (f ([] : List β).reverse).reverse = [] := by simp [hnil]
  rcases exists_predBMRS_of_isLeftSubsequential hleft hnil' with ⟨m, k, π, hwd, hpred, htr⟩
  refine ⟨m, k, π.dual, Interpretation.wellDefined_dual hwd,
    (Interpretation.isSuccBMRS_dual_iff π).mpr hpred, fun s ↦ ?_⟩
  rw [Interpretation.transduction_dual hwd, htr, List.reverse_reverse, List.reverse_reverse]

/-- Exact characterization of `BMRS^P`-definable string functions (`thm:subseq`, left, with exact
empty-string condition `f [] = []`). -/
theorem exists_predBMRS_iff_isLeftSubsequential_and_nil {α β : Type*} [Finite α] [Finite β]
    (f : List β → List α) :
    (∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
        π.WellDefined ∧ π.IsPredBMRS ∧ ∀ s, π.transduction s = f s) ↔
      IsLeftSubsequential f ∧ f [] = [] := by
  constructor
  · rintro ⟨m, k, π, hwd, hpred, htr⟩
    have hf : π.transduction = f := funext htr
    refine ⟨hf ▸ transduction_isLeftSubsequential hwd hpred, ?_⟩
    rw [← htr [], Interpretation.transduction_nil]
  · rintro ⟨hf, hnil⟩
    exact exists_predBMRS_of_isLeftSubsequential hf hnil

/-- Exact characterization of `BMRS^S`-definable string functions (`thm:subseq`, right, with exact
empty-string condition `f [] = []`). -/
theorem exists_succBMRS_iff_isRightSubsequential_and_nil {α β : Type*} [Finite α] [Finite β]
    (f : List β → List α) :
    (∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
        π.WellDefined ∧ π.IsSuccBMRS ∧ ∀ s, π.transduction s = f s) ↔
      IsRightSubsequential f ∧ f [] = [] := by
  constructor
  · rintro ⟨m, k, π, hwd, hsucc, htr⟩
    have hf : π.transduction = f := funext htr
    refine ⟨hf ▸ transduction_isRightSubsequential hwd hsucc, ?_⟩
    rw [← htr [], Interpretation.transduction_nil]
  · rintro ⟨hf, hnil⟩
    exact exists_succBMRS_of_isRightSubsequential hf hnil

/-! ## Forward direction of Theorem 6: every BMRS transduction is rational -/

/-- Finite state space of the one-way nondeterministic crossing-profile transducer for a
normal-form BMRS. -/
private inductive BekicState (F' : Type*)
  | init
  | mid (P : LocalVal F' →o LocalVal F') (vCur : LocalVal F')
  | done

private theorem finite_bekicState (F' : Type*) [Finite F'] : Finite (BekicState F') := by
  have _ : Finite (LocalVal F') := finite_localVal F'
  have _ : Finite (LocalVal F' →o LocalVal F') := finite_localVal_orderHom F'
  let f : BekicState F' → Unit ⊕ ((LocalVal F' →o LocalVal F') × LocalVal F') ⊕ Unit
    | .init => Sum.inl ()
    | .mid P v => Sum.inr (Sum.inl (P, v))
    | .done => Sum.inr (Sum.inr ())
  refine Finite.of_injective f ?_
  intro x y h
  cases x <;> cases y
  · rfl
  · cases h
  · cases h
  · cases h
  · simp only [f, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    rw [h.1, h.2]
  · cases h
  · cases h
  · cases h
  · rfl

/-- Forward direction of Theorem 6 (Main Theorem): every well-defined order-preserving BMRS
interpretation computes a rational function. -/
theorem transduction_isRational {α β F : Type*} {m : ℕ} [Finite α] [Finite β] [Finite F]
    {π : Interpretation α β m F} (hwd : π.WellDefined) : IsRationalFunction π.transduction := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype F := Fintype.ofFinite F
  let πN := normalize π
  have hN_wd : πN.WellDefined := (wellDefined_normalize_iff π).mpr hwd
  have hN_nf : πN.IsNormalForm := isNormalForm_normalize π
  let πA := absorbHeads πN
  let p := πA.toHeadlessBMRS
  let F' := NormFun β F (interpChainBound π) true true ⊕ (α × Fin m)
  have _ : Finite F' := inferInstance
  have _ : Finite (LocalVal F') := finite_localVal F'
  have _ : Finite (LocalVal F' →o LocalVal F') := finite_localVal_orderHom F'
  have _ : Finite (BekicState F') := finite_bekicState F'
  -- The four transition families (all reading `some a`, zero `ε`-transitions)
  let T₁ : Set (BekicState F' × Option β × List α × BekicState F') :=
    (fun a : β ↦
      (.init, some a, emitBlockVal (endValSingleton p a), .done)) '' Set.univ
  let T₂ : Set (BekicState F' × Option β × List α × BekicState F') :=
    (fun q : β × LocalVal F' ↦
      (.init, some q.1, emitBlockVal (profileInit p q.1 q.2),
        .mid (profileInit p q.1) q.2)) '' Set.univ
  let T₃ : Set (BekicState F' × Option β × List α × BekicState F') :=
    (fun q : (LocalVal F' →o LocalVal F') × β ↦
      (.mid q.1 (endValStep p q.1 q.2), some q.2, emitBlockVal (endValStep p q.1 q.2),
        .done)) '' Set.univ
  let T₄ : Set (BekicState F' × Option β × List α × BekicState F') :=
    (fun q : (LocalVal F' →o LocalVal F') × β × LocalVal F' ↦
      (.mid q.1 (profileStep p q.1 q.2.1 q.2.2), some q.2.1,
        emitBlockVal (profileStep p q.1 q.2.1 q.2.2),
        .mid (profileStep p q.1 q.2.1) q.2.2)) '' Set.univ
  let T : NondetTransducer (BekicState F') β α :=
    { start := {.init}
      accept := {.init, .done}
      trans := T₁ ∪ T₂ ∪ T₃ ∪ T₄
      trans_finite := by
        have h1 : T₁.Finite := (Set.toFinite (Set.univ : Set β)).image _
        have h2 : T₂.Finite := (Set.toFinite (Set.univ : Set (β × LocalVal F'))).image _
        have h3 : T₃.Finite :=
          (Set.toFinite (Set.univ : Set ((LocalVal F' →o LocalVal F') × β))).image _
        have h4 : T₄.Finite :=
          (Set.toFinite (Set.univ : Set ((LocalVal F' →o LocalVal F') × β × LocalVal F'))).image _
        exact ((h1.union h2).union h3).union h4 }
  have hno_eps : ∀ {q₁ q₂ w}, (q₁, none, w, q₂) ∉ T.trans := by
    intro q₁ q₂ w h
    rcases h with ((h | h) | h) | h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
  have hno_done : ∀ {o w q₂}, (BekicState.done, o, w, q₂) ∉ T.trans := by
    intro o w q₂ h
    rcases h with ((h | h) | h) | h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
    · rcases h with ⟨_, _, h⟩; simp at h
  have hfr1 : List.finRange 1 = [0] := rfl
  -- Suffix-run characterization from `.mid (profile p u hu) vCur`
  have hmid_iff : ∀ (w u : List β) (hu : 0 < u.length) (hw : 0 < w.length)
      (vCur : LocalVal F') (y : List α) (qf : BekicState F'),
      qf ∈ T.accept →
        (T.Run (.mid (profile p u hu) vCur) w y qf ↔
          qf = .done ∧ vCur = globalLfp p (u ++ w) ⟨u.length, by simp; omega⟩ ∧
            y = (List.finRange w.length).flatMap (fun j ↦
              emitBlockVal (globalLfp p (u ++ w) ⟨u.length + j.val, by simp⟩))) := by
    intro w
    induction w with
    | nil => intro _ _ hw; simp at hw
    | cons a w' ih =>
        intro u hu _ vCur y qf hacc
        cases w' with
        | nil =>
            constructor
            · intro hrun
              cases hrun with
              | eps ht _ => exact absurd ht hno_eps
              | @step _ q₂ _ _ _ w₁ w₂ ht hrest =>
                  rcases ht with ((h | h) | h) | h
                  · rcases h with ⟨_, _, h⟩; simp at h
                  · rcases h with ⟨_, _, h⟩; simp at h
                  · rcases h with ⟨⟨P₀, a₀⟩, _, h⟩
                    simp only [Prod.mk.injEq, BekicState.mid.injEq, Option.some.injEq] at h
                    rcases h with ⟨⟨rfl, rfl⟩, ha, rfl, rfl⟩
                    subst ha
                    cases hrest with
                    | nil =>
                        refine ⟨rfl, (globalLfp_append_singleton_last p u hu a₀).symm, ?_⟩
                        simp only [List.append_nil, List.length_singleton, hfr1,
                          List.flatMap_cons, List.flatMap_nil, Fin.val_zero, Nat.add_zero]
                        rw [globalLfp_append_singleton_last p u hu a₀]
                    | eps ht' _ => exact absurd ht' hno_eps
                  · rcases h with ⟨⟨P₀, a₀, vNext⟩, _, h⟩
                    simp only [Prod.mk.injEq, BekicState.mid.injEq, Option.some.injEq] at h
                    rcases h with ⟨⟨rfl, rfl⟩, ha, rfl, rfl⟩
                    subst ha
                    cases hrest with
                    | nil =>
                        rcases hacc with h1 | h2
                        · cases h1
                        · cases h2
                    | eps ht' _ => exact absurd ht' hno_eps
            · rintro ⟨rfl, rfl, rfl⟩
              have htr : (BekicState.mid (profile p u hu)
                    (globalLfp p (u ++ [a]) ⟨u.length, by simp⟩),
                  some a, emitBlockVal (globalLfp p (u ++ [a]) ⟨u.length, by simp⟩),
                  BekicState.done) ∈ T.trans := by
                left; right
                refine ⟨(profile p u hu, a), trivial, ?_⟩
                rw [globalLfp_append_singleton_last p u hu a]
              have hstep := NondetTransducer.Run.step htr (.nil BekicState.done)
              simpa [hfr1] using hstep
        | cons b w'' =>
            have hassoc : (u ++ [a]) ++ b :: w'' = u ++ a :: b :: w'' := by simp
            constructor
            · intro hrun
              cases hrun with
              | eps ht _ => exact absurd ht hno_eps
              | @step _ q₂ _ _ _ w₁ w₂ ht hrest =>
                  rcases ht with ((h | h) | h) | h
                  · rcases h with ⟨_, _, h⟩; simp at h
                  · rcases h with ⟨_, _, h⟩; simp at h
                  · rcases h with ⟨⟨P₀, a₀⟩, _, h⟩
                    simp only [Prod.mk.injEq, BekicState.mid.injEq, Option.some.injEq] at h
                    rcases h with ⟨⟨rfl, rfl⟩, ha, rfl, rfl⟩
                    subst ha
                    cases hrest with
                    | eps ht' _ => exact absurd ht' hno_eps
                    | step ht' _ => exact absurd ht' hno_done
                  · rcases h with ⟨⟨P₀, a₀, vNext⟩, _, h⟩
                    simp only [Prod.mk.injEq, BekicState.mid.injEq, Option.some.injEq] at h
                    rcases h with ⟨⟨rfl, rfl⟩, ha, rfl, rfl⟩
                    subst ha
                    rw [← profile_append_singleton p u hu a₀] at hrest
                    rcases (ih (u ++ [a₀]) (by simp) (by simp) vNext w₂ qf hacc).mp hrest with
                      ⟨rfl, hvNext, hw₂⟩
                    have htake : (u ++ a₀ :: b :: w'').take (u.length + 1) = u ++ [a₀] := by
                      have : u.length + 1 - u.length = 1 := by omega
                      simp [List.take_append, this]
                    have hvNext' : vNext =
                        globalLfp p (u ++ a₀ :: b :: w'') ⟨u.length + 1, by simp⟩ := by
                      rw [hvNext]
                      have hidx : (⟨(u ++ [a₀]).length, by simp⟩ :
                          Fin ((u ++ [a₀]) ++ b :: w'').length) =
                          ⟨u.length + 1, by simp⟩ := by ext; simp
                      rw [hidx]
                      exact globalLfp_cast p hassoc (u.length + 1) (by simp) (by simp)
                    have hvCur : profileStep p (profile p u hu) a₀ vNext =
                        globalLfp p (u ++ a₀ :: b :: w'') ⟨u.length, by simp⟩ := by
                      rw [← profile_append_singleton p u hu a₀, hvNext']
                      have hgn := globalLfp_eq_profile_next p (u ++ a₀ :: b :: w'')
                        (k := u.length) (by simp)
                      rw [hgn]
                      have hgen : ∀ (v₁ v₂ : List β) (heq : v₁ = v₂)
                          (h1 : 0 < v₁.length) (h2 : 0 < v₂.length) (r : LocalVal F'),
                          profile p v₁ h1 r = profile p v₂ h2 r := by rintro _ _ rfl _ _ _; rfl
                      exact hgen (u ++ [a₀]) ((u ++ a₀ :: b :: w'').take (u.length + 1)) htake.symm
                        _ _ _
                    refine ⟨rfl, hvCur, ?_⟩
                    have hfr : List.finRange (a₀ :: b :: w'').length =
                        (0 : Fin (w''.length + 2)) ::
                          (List.finRange (b :: w'').length).map Fin.succ := List.finRange_succ
                    rw [hfr, List.flatMap_cons, List.flatMap_map, hvCur, hw₂]
                    congr 1
                    refine List.flatMap_congr fun j _ ↦ ?_
                    congr 1
                    have := globalLfp_cast p hassoc ((u ++ [a₀]).length + j.val)
                      (by simp; omega) (by simp; omega)
                    convert this using 2
                    ext; simp; omega
            · rintro ⟨rfl, rfl, rfl⟩
              let vNext := globalLfp p ((u ++ [a]) ++ b :: w'') ⟨(u ++ [a]).length, by simp⟩
              have hvNext' : vNext =
                  globalLfp p (u ++ a :: b :: w'') ⟨u.length + 1, by simp⟩ := by
                have := globalLfp_cast p hassoc (u.length + 1) (by simp) (by simp)
                convert this using 2
                ext; simp
              have htake : (u ++ a :: b :: w'').take (u.length + 1) = u ++ [a] := by
                have : u.length + 1 - u.length = 1 := by omega
                simp [List.take_append, this]
              have hvCur : profileStep p (profile p u hu) a vNext =
                  globalLfp p (u ++ a :: b :: w'') ⟨u.length, by simp⟩ := by
                rw [← profile_append_singleton p u hu a, hvNext']
                have hgn := globalLfp_eq_profile_next p (u ++ a :: b :: w'')
                  (k := u.length) (by simp)
                rw [hgn]
                have hgen : ∀ (v₁ v₂ : List β) (heq : v₁ = v₂)
                    (h1 : 0 < v₁.length) (h2 : 0 < v₂.length) (r : LocalVal F'),
                    profile p v₁ h1 r = profile p v₂ h2 r := by rintro _ _ rfl _ _ _; rfl
                exact hgen (u ++ [a]) ((u ++ a :: b :: w'').take (u.length + 1)) htake.symm _ _ _
              have htr : (BekicState.mid (profile p u hu)
                    (globalLfp p (u ++ a :: b :: w'') ⟨u.length, by simp⟩),
                  some a, emitBlockVal (globalLfp p (u ++ a :: b :: w'') ⟨u.length, by simp⟩),
                  BekicState.mid (profile p (u ++ [a]) (by simp)) vNext) ∈ T.trans := by
                right
                refine ⟨(profile p u hu, a, vNext), trivial, ?_⟩
                simp only [Prod.mk.injEq, BekicState.mid.injEq]
                exact ⟨⟨trivial, hvCur⟩, trivial, congrArg emitBlockVal hvCur,
                  (profile_append_singleton p u hu a).symm, trivial⟩
              have hrest := (ih (u ++ [a]) (by simp) (by simp) vNext
                ((List.finRange (b :: w'').length).flatMap fun j ↦
                  emitBlockVal (globalLfp p ((u ++ [a]) ++ b :: w'')
                    ⟨(u ++ [a]).length + j.val, by simp; have := j.isLt; simp at this; omega⟩))
                BekicState.done (Or.inr rfl)).mpr ⟨rfl, rfl, rfl⟩
              have hfull := NondetTransducer.Run.step htr hrest
              have hfr : List.finRange (a :: b :: w'').length =
                  (0 : Fin (w''.length + 2)) ::
                    (List.finRange (b :: w'').length).map Fin.succ := List.finRange_succ
              rw [hfr, List.flatMap_cons, List.flatMap_map]
              convert hfull using 1
              congr 1
              refine List.flatMap_congr fun j _ ↦ ?_
              congr 1
              have := globalLfp_cast p hassoc ((u ++ [a]).length + j.val)
                (by simp; omega) (by simp; omega)
              convert this.symm using 2
              ext; simp; omega
  -- Prove `T.Computes π.transduction`
  refine isRationalFunction_of_finite T (NondetTransducer.computes_iff.mpr fun s y ↦ ?_)
  rw [NondetTransducer.translates_iff, ← transduction_normalize π s,
    transduction_eq_flatMap_emitBlockVal hN_wd hN_nf]
  cases s with
  | nil =>
      constructor
      · rintro ⟨q₀, hq₀, qf, _, hrun⟩
        cases hq₀
        cases hrun with
        | nil => rfl
        | eps ht _ => exact absurd ht hno_eps
      · rintro rfl
        exact ⟨.init, rfl, .init, Or.inl rfl, .nil BekicState.init⟩
  | cons a w =>
      cases w with
      | nil =>
          constructor
          · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
            cases hq₀
            cases hrun with
            | eps ht _ => exact absurd ht hno_eps
            | @step _ q₂ _ _ _ w₁ w₂ ht hrest =>
                rcases ht with ((h | h) | h) | h
                · rcases h with ⟨a₀, _, h⟩
                  simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨_, ha, rfl, rfl⟩
                  subst ha
                  cases hrest with
                  | nil =>
                      simp only [List.append_nil, List.length_singleton, hfr1,
                        List.flatMap_cons, List.flatMap_nil]
                      change emitBlockVal (endValSingleton p a₀) =
                        emitBlockVal (globalLfp p [a₀] ⟨0, by simp⟩)
                      rw [globalLfp_singleton]
                  | eps ht' _ => exact absurd ht' hno_eps
                · rcases h with ⟨⟨a₀, vNext⟩, _, h⟩
                  simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨_, ha, rfl, rfl⟩
                  subst ha
                  cases hrest with
                  | nil =>
                      rcases hqf with h1 | h2
                      · cases h1
                      · cases h2
                  | eps ht' _ => exact absurd ht' hno_eps
                · rcases h with ⟨_, _, h⟩; simp at h
                · rcases h with ⟨_, _, h⟩; simp at h
          · rintro rfl
            refine ⟨.init, rfl, .done, Or.inr rfl, ?_⟩
            have htr : (BekicState.init, some a, emitBlockVal (endValSingleton p a),
                BekicState.done) ∈ T.trans :=
              Or.inl (Or.inl (Or.inl ⟨a, trivial, rfl⟩))
            have hstep := NondetTransducer.Run.step htr (.nil BekicState.done)
            simp only [List.length_singleton, hfr1, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            change T.Run .init [a] (emitBlockVal (globalLfp p [a] ⟨0, by simp⟩)) .done
            rw [globalLfp_singleton]
            simpa only [List.append_nil] using hstep
      | cons b w' =>
          constructor
          · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
            cases hq₀
            cases hrun with
            | eps ht _ => exact absurd ht hno_eps
            | @step _ q₂ _ _ _ w₁ w₂ ht hrest =>
                rcases ht with ((h | h) | h) | h
                · rcases h with ⟨_, _, h⟩
                  simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨_, ha, rfl, rfl⟩
                  subst ha
                  cases hrest with
                  | eps ht' _ => exact absurd ht' hno_eps
                  | step ht' _ => exact absurd ht' hno_done
                · rcases h with ⟨⟨a₀, vNext⟩, _, h⟩
                  simp only [Prod.mk.injEq, Option.some.injEq] at h
                  rcases h with ⟨_, ha, rfl, rfl⟩
                  subst ha
                  rw [← profile_singleton p a₀] at hrest
                  rcases (hmid_iff (b :: w') [a₀] (by simp) (by simp) vNext w₂ qf hqf).mp hrest with
                    ⟨_, hvNext, hw₂⟩
                  have hv0 : profileInit p a₀ vNext = globalLfp p (a₀ :: b :: w') ⟨0, by simp⟩ := by
                    rw [← profile_singleton p a₀, hvNext]
                    exact (globalLfp_eq_profile_next p (a₀ :: b :: w') (k := 0) (by simp)).symm
                  have hfr : List.finRange (a₀ :: b :: w').length =
                      (0 : Fin (w'.length + 2)) ::
                        (List.finRange (b :: w').length).map Fin.succ := List.finRange_succ
                  rw [hfr, List.flatMap_cons, List.flatMap_map, hv0, hw₂]
                  congr 1
                  refine List.flatMap_congr fun j _ ↦ ?_
                  congr 2
                  apply Fin.ext
                  simp [Nat.add_comm]
                · rcases h with ⟨_, _, h⟩; simp at h
                · rcases h with ⟨_, _, h⟩; simp at h
          · rintro rfl
            let vNext := globalLfp p (a :: b :: w') ⟨1, by simp⟩
            have hv0 : profileInit p a vNext = globalLfp p (a :: b :: w') ⟨0, by simp⟩ := by
              rw [← profile_singleton p a]
              exact (globalLfp_eq_profile_next p (a :: b :: w') (k := 0) (by simp)).symm
            have htr : (BekicState.init, some a, emitBlockVal (profileInit p a vNext),
                BekicState.mid (profileInit p a) vNext) ∈ T.trans :=
              Or.inl (Or.inl (Or.inr ⟨(a, vNext), trivial, rfl⟩))
            have hrest : T.Run (.mid (profile p [a] (by simp)) vNext) (b :: w')
                ((List.finRange (b :: w').length).flatMap fun j ↦
                  emitBlockVal (globalLfp p ([a] ++ b :: w')
                    ⟨[a].length + j.val, by simp; have := j.isLt; simp at this; omega⟩))
                BekicState.done :=
              (hmid_iff (b :: w') [a] (by simp) (by simp) vNext _ BekicState.done (Or.inr rfl)).mpr
                ⟨rfl, rfl, rfl⟩
            rw [profile_singleton] at hrest
            have hfull := NondetTransducer.Run.step htr hrest
            refine ⟨.init, rfl, .done, Or.inr rfl, ?_⟩
            have hfr : List.finRange (a :: b :: w').length =
                (0 : Fin (w'.length + 2)) ::
                  (List.finRange (b :: w').length).map Fin.succ := List.finRange_succ
            rw [hfr, List.flatMap_cons, List.flatMap_map]
            have hhead0 : globalLfp (absorbHeads πN).toHeadlessBMRS (a :: b :: w') 0 =
                profileInit p a vNext := hv0.symm
            rw [hhead0]
            convert hfull using 1
            congr 1
            refine List.flatMap_congr fun j _ ↦ ?_
            congr 2
            apply Fin.ext
            simp [Nat.add_comm]

/-! ## Backward direction of Theorem 6 (Section 7): Elgot–Mezei + `thm:subseq` + `thm:comp` -/

/-- Backward direction of Theorem 6 (Main Theorem, Section 7): every rational function satisfying
`f [] = []` is computed by a well-defined order-preserving BMRS interpretation, constructed via
Elgot–Mezei (`elgot_mezei`), `thm:subseq`, and syntactic BMRS composition (`comp`). -/
theorem exists_bmrs_of_isRational {α β : Type*} [Finite α] [Finite β]
    {f : List β → List α} (hf : IsRationalFunction f) (hnil : f [] = []) :
    ∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
      π.WellDefined ∧ ∀ s, π.transduction s = f s := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  rcases elgot_mezei hf with ⟨n, g, h, hg_left, hh_right, hcomp, hh_nil, hg_nil⟩
  rcases exists_predBMRS_of_isLeftSubsequential hg_left (hg_nil.trans hnil) with
    ⟨m₁, k₁, ρ, hρ_wd, _, hρ_tr⟩
  rcases exists_succBMRS_of_isRightSubsequential hh_right hh_nil with
    ⟨m₂, k₂, π, hπ_wd, _, hπ_tr⟩
  let compInterp := comp ρ π
  have _ : Finite (CompFun (m := m₂) ρ (Fin k₂)) := inferInstance
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (CompFun (m := m₂) ρ (Fin k₂))
  refine ⟨m₂ * m₁, k, compInterp.reindex e,
    (Interpretation.wellDefined_reindex_iff e compInterp).mpr (comp_wellDefined hρ_wd hπ_wd),
    fun s ↦ ?_⟩
  rw [Interpretation.transduction_reindex, transduction_comp hρ_wd hπ_wd s, hπ_tr s, hρ_tr (h s),
    hcomp s]

/-- Exact Main Theorem (Theorem 6): a string function `f : List β → List α` is BMRS-definable
iff `f` is rational and `f [] = []`. -/
theorem exists_bmrs_iff_isRational_and_nil {α β : Type*} [Finite α] [Finite β]
    (f : List β → List α) :
    (∃ (m k : ℕ) (π : Interpretation α β m (Fin k)),
        π.WellDefined ∧ ∀ s, π.transduction s = f s) ↔
      IsRationalFunction f ∧ f [] = [] := by
  constructor
  · rintro ⟨m, k, π, hwd, htr⟩
    have hf : π.transduction = f := funext htr
    refine ⟨hf ▸ transduction_isRational hwd, ?_⟩
    rw [← htr [], Interpretation.transduction_nil]
  · rintro ⟨hf, hnil⟩
    exact exists_bmrs_of_isRational hf hnil

/-! ## Empty-string boundary witness (`thm:subseq` and Theorem 6) -/

/-- Counterexample witnessing that the literal statement of `thm:subseq` / Theorem 6 without
boundary markers requires `f [] = []`: the constant function `fun _ ↦ [a]` is left-subsequential,
right-subsequential, and rational, yet no BMRS interpretation computes it because
`π.transduction [] = []`. -/
theorem const_nonempty_not_bmrs {α β : Type*} [Finite β] (a : α) :
    IsLeftSubsequential (fun _ : List β ↦ [a]) ∧
    IsRightSubsequential (fun _ : List β ↦ [a]) ∧
    IsRationalFunction (fun _ : List β ↦ [a]) ∧
    ∀ (m : ℕ) (F : Type*) (π : Interpretation α β m F), ∃ s, π.transduction s ≠ [a] := by
  let TL : LeftSubsequentialTransducer (Fin 1) β α :=
    { start := 0
      step := fun _ _ ↦ 0
      output := fun _ _ ↦ []
      terminal := fun _ ↦ [a] }
  have hTL : ∀ s, TL.eval s = [a] := by
    intro s
    rw [LeftSubsequentialTransducer.eval_eq_runFrom]
    have haux : ∀ q u, TL.runFrom q u = [a] := by
      intro q u
      induction u with
      | nil => rw [LeftSubsequentialTransducer.runFrom_nil]
      | cons b u ih =>
          rw [LeftSubsequentialTransducer.runFrom_cons]
          have hq : TL.step q b = q := Subsingleton.elim _ _
          have ho : TL.output q b = [] := rfl
          rw [hq, ho, List.nil_append]
          exact ih
    exact haux 0 s
  have hleft : IsLeftSubsequential (fun _ : List β ↦ [a]) :=
    isLeftSubsequential_iff.mpr ⟨1, TL, hTL⟩
  have hright : IsRightSubsequential (fun _ : List β ↦ [a]) :=
    (isRightSubsequential_iff_reverse _).mpr
      (isLeftSubsequential_iff.mpr ⟨1, TL, fun s ↦ by simpa using hTL s⟩)
  let TN2 : NondetTransducer (Fin 2) β α :=
    { start := {0}
      accept := {1}
      trans := (fun b : β ↦ ((0 : Fin 2), some b, ([] : List α), (0 : Fin 2))) '' Set.univ ∪
        {((0 : Fin 2), none, [a], (1 : Fin 2))}
      trans_finite := ((Set.toFinite (Set.univ : Set β)).image _).union (Set.finite_singleton _) }
  have hrat : IsRationalFunction (fun _ : List β ↦ [a]) := by
    refine isRationalFunction_iff.mpr ⟨2, TN2, NondetTransducer.computes_iff.mpr fun s y ↦ ?_⟩
    rw [NondetTransducer.translates_iff]
    constructor
    · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
      cases hq₀; cases hqf
      have haux : ∀ {p₁ p₂ : Fin 2} {u : List β} {w : List α},
          TN2.Run p₁ u w p₂ → p₁ = 0 → p₂ = 1 → w = [a] := by
        intro p₁ p₂ u w h
        induction h with
        | nil q => intro h1 h2; subst h1; cases h2
        | eps ht _ ih =>
            intro h1 h2
            rcases ht with ⟨b, _, heq⟩ | heq
            · simp at heq
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
              rcases heq with ⟨_, _, rfl, rfl⟩
              rename_i hrest
              cases hrest with
              | nil => rfl
              | eps ht' _ =>
                  rcases ht' with ⟨_, _, h'⟩ | h'
                  · simp at h'
                  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h'
                    exact absurd h'.1 (by decide)
              | step ht' _ =>
                  rcases ht' with ⟨_, _, h'⟩ | h'
                  · simp only [Prod.mk.injEq] at h'
                    exact absurd h'.1 (by decide)
                  · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h'
                    exact absurd h'.1 (by decide)
        | step ht _ ih =>
            intro h1 h2
            rcases ht with ⟨b, _, heq⟩ | heq
            · simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨_, _, rfl, rfl⟩
              simpa using ih rfl h2
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
              cases heq.2.1
      exact haux hrun rfl rfl
    · rintro rfl
      refine ⟨0, rfl, 1, rfl, ?_⟩
      have haux : ∀ u : List β, TN2.Run 0 u [a] 1 := by
        intro u
        induction u with
        | nil =>
            simpa using NondetTransducer.Run.eps (Or.inr rfl) (.nil (1 : Fin 2))
        | cons b u ih =>
            simpa using NondetTransducer.Run.step (Or.inl ⟨b, trivial, rfl⟩) ih
      exact haux s
  refine ⟨hleft, hright, hrat, fun m F π ↦ ⟨[], ?_⟩⟩
  rw [Interpretation.transduction_nil]
  simp

/-! ## Non-degenerate joint non-vacuity witness -/

/-- A concrete non-strict, genuinely right-lookahead two-way `BMRS` interpretation over `Bool`:
if the last input character is `true`, keeps all `true` characters and deletes all `false`
characters; if the last input character is `false`, erases the entire string. -/
def lastTrueFilterExample : Interpretation Bool Bool 1 Unit where
  defs _ := .ite (.isMax .var) (.char true .var) (.call () (.succ .var))
  head σ _ :=
    match σ with
    | true => (Term.char true .var).and (.call () .var)
    | false => .ff

theorem lastTrueFilterExample_eval_call (s : List Bool) (x : Fin s.length) :
    lastTrueFilterExample.Eval s x (.call () .var)
      (s[s.length - 1]'(by have := x.isLt; omega)) := by
  have hgen : ∀ (d : ℕ) (x : Fin s.length), s.length - 1 - x.val = d →
      lastTrueFilterExample.Eval s x (.call () .var)
        (s[s.length - 1]'(by have := x.isLt; omega)) := by
    intro d
    induction d with
    | zero =>
        intro x hd
        have hx : x.val = s.length - 1 := by have := x.isLt; omega
        have hmax : lastTrueFilterExample.Eval s x (.isMax .var) true := by
          have : strMax s x = true := strMax_eq_true_iff.mpr (by omega)
          simpa [this] using HeadlessBMRS.Eval.isMax (.var x)
        refine .call (.var x) (.iteTrue hmax ?_)
        cases hlast : s[s.length - 1]'(by have := x.isLt; omega)
        · refine .charFalse (.var x) ?_
          simp [hx, hlast]
        · refine .charTrue (.var x) ?_
          simp [hx, hlast]
    | succ d ih =>
        intro x hd
        have hlt : x.val + 1 < s.length := by have := x.isLt; omega
        have hmax : lastTrueFilterExample.Eval s x (.isMax .var) false := by
          have : strMax s x = false := strMax_eq_false_iff.mpr (by omega)
          simpa [this] using HeadlessBMRS.Eval.isMax (.var x)
        have hsucc_eq : strSucc s x = ⟨x.val + 1, hlt⟩ := by
          ext; simp [strSucc_val, hlt]
        have hnext := ih ⟨x.val + 1, hlt⟩ (by simp; omega)
        cases hnext with
        | call hv hdef =>
            cases hv
            rw [← hsucc_eq] at hdef
            exact .call (.var x) (.iteFalse hmax (.call (.succ (.var x)) hdef))
  exact hgen (s.length - 1 - x.val) x rfl

theorem lastTrueFilterExample_wellDefined : lastTrueFilterExample.WellDefined := by
  rw [Interpretation.wellDefined_iff]
  intro s i x
  refine ⟨fun σ₁ σ₂ h₁ h₂ ↦ ?_, fun τ ↦ ?_⟩
  · cases σ₁ <;> cases σ₂
    · rfl
    · cases h₁
    · cases h₂
    · rfl
  · cases τ with
    | false => exact Or.inr (.ff x)
    | true =>
        have hcall := lastTrueFilterExample_eval_call s x
        cases hch : s[x.val]'x.isLt with
        | false =>
            right
            exact HeadlessBMRS.eval_and_false_iff.mpr
              (Or.inl (.charFalse (.var x) (by simp [hch])))
        | true =>
            cases hlast : s[s.length - 1]'(by have := x.isLt; omega) with
            | false =>
                right
                rw [hlast] at hcall
                exact HeadlessBMRS.eval_and_false_iff.mpr
                  (Or.inr ⟨.charTrue (.var x) hch, hcall⟩)
            | true =>
                left
                rw [hlast] at hcall
                exact HeadlessBMRS.eval_and_true_iff.mpr ⟨.charTrue (.var x) hch, hcall⟩

theorem lastTrueFilterExample_not_strict : ¬ lastTrueFilterExample.Strict := by
  intro hstr
  rcases hstr.exists_char [false] 0 ⟨0, by simp⟩ with ⟨σ, hσ⟩
  cases σ with
  | false => cases hσ
  | true =>
      change lastTrueFilterExample.Eval [false] ⟨0, by simp⟩
        ((Term.char true .var).and (.call () .var)) true at hσ
      have h1 := (HeadlessBMRS.eval_and_true_iff.mp hσ).1
      cases h1 with
      | charTrue hv hch =>
          cases hv
          simp at hch

/-- Joint non-vacuity witness exercising non-strict `WellDefined`, concrete non-trivial
evaluations, `IsRationalFunction`, and self-composition (`comp_wellDefined`,
`transduction_comp`). -/
theorem lastTrueFilterExample_witness :
    lastTrueFilterExample.WellDefined ∧
    ¬ lastTrueFilterExample.Strict ∧
    lastTrueFilterExample.transduction [true, false, true] = [true, true] ∧
    lastTrueFilterExample.transduction [true, false] = [] ∧
    IsRationalFunction lastTrueFilterExample.transduction ∧
    (comp lastTrueFilterExample lastTrueFilterExample).WellDefined ∧
    (comp lastTrueFilterExample lastTrueFilterExample).transduction [true, false, true] =
      [true, true] := by
  have hwd := lastTrueFilterExample_wellDefined
  have hev_true : ∀ (s : List Bool) (x : Fin s.length),
      lastTrueFilterExample.Eval s x (lastTrueFilterExample.head true 0) true ↔
        s[x.val]'x.isLt = true ∧ s[s.length - 1]'(by have := x.isLt; omega) = true := by
    intro s x
    have hcall := lastTrueFilterExample_eval_call s x
    constructor
    · intro h
      change lastTrueFilterExample.Eval s x ((Term.char true .var).and (.call () .var)) true at h
      rcases HeadlessBMRS.eval_and_true_iff.mp h with ⟨hch, hc⟩
      have h1 : s[x.val]'x.isLt = true := by
        cases hch with
        | charTrue hv heq => cases hv; exact heq
      have h2 : s[s.length - 1]'(by have := x.isLt; omega) = true := hcall.deterministic hc
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [h2] at hcall
      exact HeadlessBMRS.eval_and_true_iff.mpr ⟨.charTrue (.var x) h1, hcall⟩
  have hemit : ∀ (s : List Bool) (x : Fin s.length),
      lastTrueFilterExample.emitAt s x 0 =
        if s[x.val]'x.isLt = true ∧ s[s.length - 1]'(by have := x.isLt; omega) = true then
          some true
        else none := by
    intro s x
    split_ifs with h
    · exact (Interpretation.emitAt_eq_some_iff hwd).mpr ((hev_true s x).mpr h)
    · refine (Interpretation.emitAt_eq_none_iff lastTrueFilterExample).mpr ?_
      rintro ⟨σ, hσ⟩
      cases σ with
      | false => cases hσ
      | true => exact h ((hev_true s x).mp hσ)
  have hfr1 : List.finRange 1 = [0] := rfl
  have htr1 : lastTrueFilterExample.transduction [true, false, true] = [true, true] := by
    rw [Interpretation.transduction_eq_flatMap_emitBlock]
    have hfr : List.finRange ([true, false, true] : List Bool).length = [0, 1, 2] := by decide
    rw [hfr]
    simp only [List.flatMap_cons, List.flatMap_nil, Interpretation.emitBlock_eq_filterMap,
      hfr1, List.filterMap_cons, List.filterMap_nil, hemit]
    decide
  have htr2 : lastTrueFilterExample.transduction [true, false] = [] := by
    rw [Interpretation.transduction_eq_flatMap_emitBlock]
    have hfr : List.finRange ([true, false] : List Bool).length = [0, 1] := by decide
    rw [hfr]
    simp only [List.flatMap_cons, List.flatMap_nil, Interpretation.emitBlock_eq_filterMap,
      hfr1, List.filterMap_cons, List.filterMap_nil, hemit]
    decide
  have htr3 : lastTrueFilterExample.transduction [true, true] = [true, true] := by
    rw [Interpretation.transduction_eq_flatMap_emitBlock]
    have hfr : List.finRange ([true, true] : List Bool).length = [0, 1] := by decide
    rw [hfr]
    simp only [List.flatMap_cons, List.flatMap_nil, Interpretation.emitBlock_eq_filterMap,
      hfr1, List.filterMap_cons, List.filterMap_nil, hemit]
    decide
  refine ⟨hwd, lastTrueFilterExample_not_strict, htr1, htr2,
    transduction_isRational hwd,
    comp_wellDefined hwd hwd, ?_⟩
  rw [transduction_comp hwd hwd, htr1, htr3]

end Papers.arxiv_2302_03074

end
