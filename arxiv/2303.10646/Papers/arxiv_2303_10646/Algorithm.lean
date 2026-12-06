module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, "Metric dimension parameterized by treewidth in chordal graphs", arXiv:2303.10646,
   https://arxiv.org/abs/2303.10646. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10646.PEOAlgorithm
public import Papers.arxiv_2303_10646.DPIntroduceForget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FPT Dynamic Programming Algorithm and Proof of Theorem 1 (`arXiv:2303.10646`, §§3.3 & 4)

This module formalizes Section 3.3 (`IMD` bottom-up dynamic programming algorithm) and Section 4
(**Lemma `multi`**, **Lemma `complexity_instance`**, **Corollary `complexiteIMD`**, and
**Theorem `thm:main`**) of Bousquet–Deschamps–Parreau (`arXiv:2303.10646`) using the `TimeM ℕ`
time-complexity monad from `Cslib.Algorithms.Lean.TimeM`.

## Cost Model (`Cslib.Algorithms.Lean.TimeM ℕ`)

Every elementary step charges `≥ 1` tick via `addTime`:
- `buildPEOM` (`O(n^3)`) and `precomputePEOTreeM` (`O(n^2)`) run once; `buildNiceCliqueTreeAtM`
  (`O(n^2)`) runs once per root `r : V` (`O(n^3)` total across all `n` roots).
- `buildInsideCacheM` precomputes `insideDist3` bottom-up in `O(T.size * 5^ω * ω)` ticks;
  `dpSubtreeM` propagates `outsideDist3` top-down and materializes bottom-up DP tables in
  `O(T.size * f(ω))` ticks (`imdAlgorithmM`, **Corollary `complexiteIMD`**).
- Combining all `n` roots via **Lemma `multi`** yields `metricDimensionChordalM` and
  `decideMetricDimensionChordalM` running in `O(n^3 + n^2 * f(tw))` time (**Theorem `thm:main`**).
-/

public section

namespace Papers.arxiv_2303_10646

open SimpleGraph Cslib.Algorithms.Lean

/-! ### Bag-size bound, `alphaBound`, and computable EMD instance enumeration -/

section Enumeration

variable {V : Type*} [DecidableEq V]

/-- Maximum cardinality of any bag appearing in a `NiceCliqueTree`. -/
@[expose, nolint defsWithUnderscore]
def maxBagCard : NiceCliqueTree V → ℕ
  | .leaf _ => 1
  | .introduce v c => max (insert v c.bag).card (maxBagCard c)
  | .forget v c => max (c.bag.erase v).card (maxBagCard c)
  | .join l r => max l.bag.card (max (maxBagCard l) (maxBagCard r))

theorem bag_card_le_maxBagCard : ∀ t : NiceCliqueTree V, t.bag.card ≤ maxBagCard t
  | .leaf _ => by simp [NiceCliqueTree.bag, maxBagCard]
  | .introduce _ _ => le_max_left _ _
  | .forget _ _ => le_max_left _ _
  | .join _ _ => le_max_left _ _

theorem maxBagCard_le_cliqueNum [Finite V] {G : SimpleGraph V} :
    ∀ {t : NiceCliqueTree V}, t.LocalValid G → maxBagCard t ≤ G.cliqueNum
  | .leaf v, _ => by
    have hcl : G.IsClique (({v} : Finset V) : Set V) := by simp
    simpa [maxBagCard] using hcl.card_le_cliqueNum
  | .introduce v c, hval => by
    refine max_le ?_ (maxBagCard_le_cliqueNum hval.2.2)
    have hcl : G.IsClique ((insert v c.bag : Finset V) : Set V) := hval.bag_isClique
    exact hcl.card_le_cliqueNum
  | .forget v c, hval => by
    refine max_le ?_ (maxBagCard_le_cliqueNum hval.2.2)
    have hcl : G.IsClique ((c.bag.erase v : Finset V) : Set V) := hval.bag_isClique
    exact hcl.card_le_cliqueNum
  | .join l r, hval => by
    refine max_le ?_ (max_le (maxBagCard_le_cliqueNum hval.2.2.1)
      (maxBagCard_le_cliqueNum hval.2.2.2))
    have hcl : G.IsClique (l.bag : Set V) := hval.2.2.1.bag_isClique
    exact hcl.card_le_cliqueNum

/-- Upper bound `α(k)` on the number of `EMDData` tuples on a bag of size `k`
(`arXiv:2303.10646`, `main.tex:791`, with `D_pair` closed on `Fin 4 × Fin 5`). -/
@[expose, nolint defsWithUnderscore]
def alphaBound (k : ℕ) : ℕ :=
  2 ^ k * 2 ^ (2 ^ k) * 2 ^ (2 ^ k) * 2 ^ (4 ^ k * 5 ^ k)

theorem alphaBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : alphaBound k₁ ≤ alphaBound k₂ := by
  unfold alphaBound
  have h1 : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h2 : 2 ^ (2 ^ k₁) ≤ 2 ^ (2 ^ k₂) := Nat.pow_le_pow_right (by omega) h1
  have h4 : 4 ^ k₁ ≤ 4 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h5 : 5 ^ k₁ ≤ 5 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h45 : 4 ^ k₁ * 5 ^ k₁ ≤ 4 ^ k₂ * 5 ^ k₂ := Nat.mul_le_mul h4 h5
  have h6 : 2 ^ (4 ^ k₁ * 5 ^ k₁) ≤ 2 ^ (4 ^ k₂ * 5 ^ k₂) := Nat.pow_le_pow_right (by omega) h45
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2) h6

/-- Computable powerset list of a list of elements as `Finset`s. -/
@[expose, nolint defsWithUnderscore]
def powersetList {α : Type*} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | a :: rest =>
    let ps := powersetList rest
    ps ++ ps.map (insert a)

theorem length_powersetList {α : Type*} [DecidableEq α] :
    ∀ l : List α, (powersetList l).length = 2 ^ l.length
  | [] => rfl
  | a :: rest => by
    simp only [powersetList, List.length_append, List.length_map, List.length_cons,
      length_powersetList rest, pow_succ]
    omega

theorem mem_powersetList_of_subset {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (s : Finset α), s ⊆ l.toFinset → s ∈ powersetList l
  | [], s, hs => by
    have : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst this; exact List.mem_singleton_self _
  | a :: rest, s, hs => by
    simp only [powersetList, List.mem_append, List.mem_map]
    by_cases ha : a ∈ s
    · right
      refine ⟨s.erase a, mem_powersetList_of_subset rest (s.erase a) ?_, Finset.insert_erase ha⟩
      intro x hx
      obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
      have h := hs hxs
      rw [List.toFinset_cons, Finset.mem_insert] at h
      exact h.resolve_left hne
    · left
      refine mem_powersetList_of_subset rest s fun x hx ↦ ?_
      have h := hs hx
      rw [List.toFinset_cons, Finset.mem_insert] at h
      exact h.resolve_left fun hxa ↦ ha (hxa ▸ hx)

/-- Enumerate all functions on a list of domain elements taking values in `vals`. -/
@[expose, nolint defsWithUnderscore]
def allFunList {α : Type*} (d : α) (vals : List α) : List V → List (V → α)
  | [] => [fun _ ↦ d]
  | u :: rest =>
    (allFunList d vals rest).flatMap fun f ↦
      vals.map fun a ↦ fun x ↦ if x = u then a else f x

theorem length_allFunList {α : Type*} (d : α) (vals : List α) :
    ∀ l : List V, (allFunList d vals l).length = vals.length ^ l.length
  | [] => rfl
  | u :: rest => by
    simp only [allFunList, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_allFunList d vals rest, List.length_cons, pow_succ]

theorem exists_mem_allFunList {α : Type*} (d : α) {vals : List α}
    (hvals : ∀ a : α, a ∈ vals) :
    ∀ (l : List V) (g : V → α), ∃ f ∈ allFunList d vals l, ∀ u ∈ l, f u = g u
  | [], _ => ⟨fun _ ↦ d, List.mem_singleton_self _, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | u :: rest, g => by
    obtain ⟨f, hf, hfg⟩ := exists_mem_allFunList d hvals rest g
    refine ⟨fun x ↦ if x = u then g u else f x, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g u, hvals (g u), rfl⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu, hfg x hx']

end Enumeration

section OrderedEnumeration

variable {V : Type*} [LinearOrder V]

/-- Computable list of all functions `K → α` taking values in `vals`. -/
@[expose, nolint defsWithUnderscore]
def allBagFunList {α : Type*} (K : Finset V) (d : α) (vals : List α) : List (K → α) :=
  (allFunList d vals (K.sort (· ≤ ·))).map fun f u ↦ f u.1

theorem length_allBagFunList {α : Type*} (K : Finset V) (d : α) (vals : List α) :
    (allBagFunList K d vals).length = vals.length ^ K.card := by
  simp [allBagFunList, length_allFunList, Finset.length_sort]

theorem mem_allBagFunList {α : Type*} (K : Finset V) (d : α) {vals : List α}
    (hvals : ∀ a : α, a ∈ vals) (g : K → α) :
    g ∈ allBagFunList K d vals := by
  let g' : V → α := fun x ↦ if h : x ∈ K then g ⟨x, h⟩ else d
  obtain ⟨f, hf, hfg⟩ := exists_mem_allFunList d hvals (K.sort (· ≤ ·)) g'
  refine List.mem_map.mpr ⟨f, hf, ?_⟩
  ext ⟨u, hu⟩
  have hmem : u ∈ K.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hu
  have h1 := hfg u hmem
  simpa [g', hu] using h1

/-- Computable list of all `EMDData K` tuples with `sI ⊆ K`, of length `alphaBound K.card`. -/
@[expose, nolint defsWithUnderscore]
def allEMDDataList (K : Finset V) : List (EMDData K) :=
  let allSI := powersetList (K.sort (· ≤ ·))
  let allTr := powersetList (allBagFunList K false [false, true])
  let basePairs :=
    (allBagFunList K (0 : Fin 4) (List.finRange 4)).flatMap fun p ↦
      (allBagFunList K (0 : Fin 5) (List.finRange 5)).map fun q ↦ (p, q)
  let allPr := powersetList basePairs
  allSI.flatMap fun sI ↦
    allTr.flatMap fun dInt ↦
      allTr.flatMap fun dExt ↦
        allPr.map fun dPair ↦ ⟨sI, dInt, dExt, dPair⟩

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a (List.mem_cons_self ..), ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]
    ring

theorem length_allEMDDataList (K : Finset V) :
    (allEMDDataList K).length = alphaBound K.card := by
  unfold allEMDDataList alphaBound
  dsimp only
  have hbase : ((allBagFunList K (0 : Fin 4) (List.finRange 4)).flatMap fun p ↦
      (allBagFunList K (0 : Fin 5) (List.finRange 5)).map fun q ↦ (p, q)).length =
      4 ^ K.card * 5 ^ K.card := by
    rw [length_flatMap_const _ _ (5 ^ K.card) (fun _ _ ↦ by
      rw [List.length_map, length_allBagFunList, List.length_finRange])]
    rw [length_allBagFunList, List.length_finRange]
  have hSI : (powersetList (K.sort (· ≤ ·))).length = 2 ^ K.card := by
    rw [length_powersetList, Finset.length_sort]
  have hTr : (powersetList (allBagFunList K false [false, true])).length = 2 ^ (2 ^ K.card) := by
    rw [length_powersetList, length_allBagFunList]; rfl
  have hPr : (powersetList ((allBagFunList K (0 : Fin 4) (List.finRange 4)).flatMap fun p ↦
      (allBagFunList K (0 : Fin 5) (List.finRange 5)).map fun q ↦ (p, q))).length =
      2 ^ (4 ^ K.card * 5 ^ K.card) := by
    rw [length_powersetList, hbase]
  rw [length_flatMap_const _ _ (2 ^ (2 ^ K.card) * (2 ^ (2 ^ K.card) *
      2 ^ (4 ^ K.card * 5 ^ K.card))) (fun _ _ ↦ by
    rw [length_flatMap_const _ _ (2 ^ (2 ^ K.card) * 2 ^ (4 ^ K.card * 5 ^ K.card)) (fun _ _ ↦ by
      rw [length_flatMap_const _ _ (2 ^ (4 ^ K.card * 5 ^ K.card)) (fun _ _ ↦ by
        rw [List.length_map, hPr]), hTr]), hTr]), hSI]
  ring

theorem mem_allEMDDataList_of_subset {K : Finset V} {I : EMDData K} (hSI : I.sI ⊆ K) :
    I ∈ allEMDDataList K := by
  rcases I with ⟨sI, dInt, dExt, dPair⟩
  simp only [allEMDDataList, List.mem_flatMap, List.mem_map]
  refine ⟨sI, mem_powersetList_of_subset _ sI (by
    intro u hu; rw [List.mem_toFinset, Finset.mem_sort]; exact hSI hu),
    dInt, mem_powersetList_of_subset _ dInt (fun r _ ↦ List.mem_toFinset.mpr
      (mem_allBagFunList K false (fun b ↦ by cases b <;> simp) r)),
    dExt, mem_powersetList_of_subset _ dExt (fun r _ ↦ List.mem_toFinset.mpr
      (mem_allBagFunList K false (fun b ↦ by cases b <;> simp) r)),
    dPair, mem_powersetList_of_subset _ dPair (fun ⟨p, q⟩ _ ↦ List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨p, mem_allBagFunList K 0 (fun a ↦ List.mem_finRange a) p,
        List.mem_map.mpr ⟨q, mem_allBagFunList K 0 (fun a ↦ List.mem_finRange a) q, rfl⟩⟩)),
    rfl⟩

/-- Computable list of all valid EMD instances at a bag `K` given precomputed `in3`, `out3`. -/
@[expose, nolint defsWithUnderscore]
def validEMDDataList {K : Finset V} (in3 out3 : Finset (K → Fin 5)) : List (EMDData K) :=
  (allEMDDataList K).filter fun I ↦ decide (IsValidEMDData in3 out3 I)

theorem length_validEMDDataList_le {K : Finset V} (in3 out3 : Finset (K → Fin 5)) :
    (validEMDDataList in3 out3).length ≤ alphaBound K.card :=
  (List.length_filter_le _ _).trans (le_of_eq (length_allEMDDataList K))

theorem mem_validEMDDataList_iff {K : Finset V} (in3 out3 : Finset (K → Fin 5)) (I : EMDData K) :
    I ∈ validEMDDataList in3 out3 ↔ IsValidEMDData in3 out3 I := by
  simp only [validEMDDataList, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_allEMDDataList_of_subset h.1, h⟩⟩

end OrderedEnumeration

/-! ### Bottom-up `insideDist3` cache and fast compatibility checkers -/

section InsideCacheSection

/-- Tree-indexed bottom-up cache storing `insideDist3` at every subtree of `t`, avoiding any
redundant re-traversal of subtrees during top-down `outsideDist3` propagation or DP transitions. -/
inductive InsideCache (V : Type*) [DecidableEq V] : NiceCliqueTree V → Type _ where
  | leaf (v : V) (in3 : Finset (({v} : Finset V) → Fin 5)) : InsideCache V (.leaf v)
  | introduce (v : V) {c : NiceCliqueTree V} (hc : InsideCache V c)
      (in3 : Finset (↥(insert v c.bag) → Fin 5)) : InsideCache V (.introduce v c)
  | forget (v : V) {c : NiceCliqueTree V} (hc : InsideCache V c)
      (in3 : Finset (↥(c.bag.erase v) → Fin 5)) : InsideCache V (.forget v c)
  | join {l r : NiceCliqueTree V} (hl : InsideCache V l) (hr : InsideCache V r)
      (in3 : Finset (l.bag → Fin 5)) : InsideCache V (.join l r)

variable {V : Type*} [DecidableEq V]

/-- Cached `insideDist3` set at the root of `InsideCache V t`. -/
@[expose, nolint defsWithUnderscore]
def InsideCache.val : {t : NiceCliqueTree V} → InsideCache V t → Finset (t.bag → Fin 5)
  | _, .leaf _ s => s
  | _, .introduce _ _ s => s
  | _, .forget _ _ s => s
  | _, .join _ _ s => s

/-- Invariant asserting that every node in an `InsideCache V t` stores the exact `insideDist3`. -/
@[expose, nolint defsWithUnderscore]
def InsideCache.AllEq : {t : NiceCliqueTree V} → InsideCache V t → Prop
  | .leaf v, .leaf _ s => s = insideDist3 (.leaf v)
  | .introduce v c, .introduce _ hc s => hc.AllEq ∧ s = insideDist3 (.introduce v c)
  | .forget v c, .forget _ hc s => hc.AllEq ∧ s = insideDist3 (.forget v c)
  | .join l r, .join hl hr s => hl.AllEq ∧ hr.AllEq ∧ s = insideDist3 (.join l r)

theorem InsideCache.AllEq.val_eq :
    ∀ {t : NiceCliqueTree V} {ic : InsideCache V t}, ic.AllEq → ic.val = insideDist3 t
  | .leaf _, .leaf _ _, h => h
  | .introduce _ _, .introduce _ _ _, h => h.2
  | .forget _ _, .forget _ _ _, h => h.2
  | .join _ _, .join _ _ _, h => h.2.2

/-- Cost bound for one node of `buildInsideCacheM` on bags of size `≤ k`. -/
@[expose, nolint defsWithUnderscore]
def insideStepCost (k : ℕ) : ℕ := 2 * 5 ^ k * (k + 1) + 2

theorem insideStepCost_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    insideStepCost k₁ ≤ insideStepCost k₂ := by
  unfold insideStepCost
  have h5 : 5 ^ k₁ ≤ 5 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h5) (Nat.add_le_add_right h 1)
  omega

/-- Bottom-up computation of `InsideCache V t` in `TimeM ℕ`, charging per processed distance
vector (`≤ t.size * insideStepCost (maxBagCard t)` ticks). -/
@[expose, nolint defsWithUnderscore]
def buildInsideCacheM : (t : NiceCliqueTree V) → TimeM ℕ (InsideCache V t)
  | .leaf v =>
    addTime 2 (TimeM.pure (.leaf v {fun _ ↦ ⟨0, by omega⟩}))
  | .introduce v c =>
    TimeM.bind (buildInsideCacheM c) fun hc ↦
      let in3 : Finset (↥(insert v c.bag) → Fin 5) :=
        insert (extendVec (fun _ ↦ (⟨1, by omega⟩ : Fin 5)) v ⟨0, by omega⟩)
          (hc.val.image fun p ↦ extendVec p v (toFin5 (vecMin (toNat5 p) + 1)))
      addTime (hc.val.card * (c.bag.card + 1) + 2) (TimeM.pure (.introduce v hc in3))
  | .forget v c =>
    TimeM.bind (buildInsideCacheM c) fun hc ↦
      let in3 : Finset (↥(c.bag.erase v) → Fin 5) :=
        (hc.val.filter fun p ↦
          vecMin (restrictVec (Finset.erase_subset v c.bag) (toNat5 p)) ≤ 3).image
          (restrictVec (Finset.erase_subset v c.bag))
      addTime (hc.val.card * (c.bag.card + 1) + 2) (TimeM.pure (.forget v hc in3))
  | .join l r =>
    TimeM.bind (buildInsideCacheM l) fun hl ↦
      TimeM.bind (buildInsideCacheM r) fun hr ↦
        let in3 : Finset (l.bag → Fin 5) :=
          hl.val ∪ if h : l.bag = r.bag then hr.val.image (castVec h.symm) else ∅
        addTime ((hl.val.card + hr.val.card) * (l.bag.card + 1) + 2)
          (TimeM.pure (.join hl hr in3))

omit [DecidableEq V] in
private lemma card_finset_fin5_le (K : Finset V) (s : Finset (K → Fin 5)) :
    s.card ≤ 5 ^ K.card := by
  classical
  calc s.card ≤ Fintype.card (K → Fin 5) := Finset.card_le_univ s
    _ = 5 ^ K.card := by simp [Fintype.card_pi]

theorem buildInsideCacheM_spec :
    ∀ t : NiceCliqueTree V,
      (buildInsideCacheM t).ret.AllEq ∧
        (buildInsideCacheM t).time ≤ t.size * insideStepCost (maxBagCard t)
  | .leaf v => by
    refine ⟨rfl, ?_⟩
    simp [buildInsideCacheM, NiceCliqueTree.size_leaf, maxBagCard, insideStepCost]
  | .introduce v c => by
    obtain ⟨hce, hct⟩ := buildInsideCacheM_spec c
    have hcval : (buildInsideCacheM c).ret.val = insideDist3 c := hce.val_eq
    refine ⟨⟨hce, by
      change insert _ ((buildInsideCacheM c).ret.val.image _) = insideDist3 (.introduce v c)
      rw [hcval]; rfl⟩, ?_⟩
    simp only [buildInsideCacheM, timeM_bind_time, addTime_time, timeM_pure_time,
      NiceCliqueTree.size_introduce, maxBagCard]
    let M := max (insert v c.bag).card (maxBagCard c)
    have hcard : (buildInsideCacheM c).ret.val.card ≤ 5 ^ c.bag.card := card_finset_fin5_le _ _
    have hcb : c.bag.card ≤ M := (bag_card_le_maxBagCard c).trans (le_max_right _ _)
    have hcm : maxBagCard c ≤ M := le_max_right _ _
    have hstep1 : insideStepCost (maxBagCard c) ≤ insideStepCost M := insideStepCost_mono hcm
    have hstep2 : (buildInsideCacheM c).ret.val.card * (c.bag.card + 1) + 2 ≤
        insideStepCost M := by
      have h5 : 5 ^ c.bag.card ≤ 5 ^ M := Nat.pow_le_pow_right (by omega) hcb
      have hmul := Nat.mul_le_mul (hcard.trans h5) (Nat.add_le_add_right hcb 1)
      unfold insideStepCost; nlinarith
    have hmul_c : c.size * insideStepCost (maxBagCard c) ≤ c.size * insideStepCost M :=
      Nat.mul_le_mul_left c.size hstep1
    have hadd : (c.size + 1) * insideStepCost M = c.size * insideStepCost M + insideStepCost M :=
      Nat.succ_mul _ _
    change (buildInsideCacheM c).time + ((buildInsideCacheM c).ret.val.card * (c.bag.card + 1) +
      2 + 0) ≤ (c.size + 1) * insideStepCost M
    omega
  | .forget v c => by
    obtain ⟨hce, hct⟩ := buildInsideCacheM_spec c
    have hcval : (buildInsideCacheM c).ret.val = insideDist3 c := hce.val_eq
    refine ⟨⟨hce, by
      change ((buildInsideCacheM c).ret.val.filter _).image _ = insideDist3 (.forget v c)
      rw [hcval]; rfl⟩, ?_⟩
    simp only [buildInsideCacheM, timeM_bind_time, addTime_time, timeM_pure_time,
      NiceCliqueTree.size_forget, maxBagCard]
    let M := max (c.bag.erase v).card (maxBagCard c)
    have hcard : (buildInsideCacheM c).ret.val.card ≤ 5 ^ c.bag.card := card_finset_fin5_le _ _
    have hcb : c.bag.card ≤ M := (bag_card_le_maxBagCard c).trans (le_max_right _ _)
    have hcm : maxBagCard c ≤ M := le_max_right _ _
    have hstep1 : insideStepCost (maxBagCard c) ≤ insideStepCost M := insideStepCost_mono hcm
    have hstep2 : (buildInsideCacheM c).ret.val.card * (c.bag.card + 1) + 2 ≤
        insideStepCost M := by
      have h5 : 5 ^ c.bag.card ≤ 5 ^ M := Nat.pow_le_pow_right (by omega) hcb
      have hmul := Nat.mul_le_mul (hcard.trans h5) (Nat.add_le_add_right hcb 1)
      unfold insideStepCost; nlinarith
    have hmul_c : c.size * insideStepCost (maxBagCard c) ≤ c.size * insideStepCost M :=
      Nat.mul_le_mul_left c.size hstep1
    have hadd : (c.size + 1) * insideStepCost M = c.size * insideStepCost M + insideStepCost M :=
      Nat.succ_mul _ _
    change (buildInsideCacheM c).time + ((buildInsideCacheM c).ret.val.card * (c.bag.card + 1) +
      2 + 0) ≤ (c.size + 1) * insideStepCost M
    omega
  | .join l r => by
    obtain ⟨hle, hlt⟩ := buildInsideCacheM_spec l
    obtain ⟨hre, hrt⟩ := buildInsideCacheM_spec r
    have hlval : (buildInsideCacheM l).ret.val = insideDist3 l := hle.val_eq
    have hrval : (buildInsideCacheM r).ret.val = insideDist3 r := hre.val_eq
    refine ⟨⟨hle, hre, by rw [hlval, hrval]; rfl⟩, ?_⟩
    simp only [buildInsideCacheM, timeM_bind_time, addTime_time, timeM_pure_time,
      NiceCliqueTree.size_join, maxBagCard]
    let M := max l.bag.card (max (maxBagCard l) (maxBagCard r))
    have hl_le : maxBagCard l ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hr_le : maxBagCard r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hlb : l.bag.card ≤ M := le_max_left _ _
    have hrb : r.bag.card ≤ M := (bag_card_le_maxBagCard r).trans hr_le
    have hc1 : (buildInsideCacheM l).ret.val.card ≤ 5 ^ M :=
      (card_finset_fin5_le _ _).trans (Nat.pow_le_pow_right (by omega) hlb)
    have hc2 : (buildInsideCacheM r).ret.val.card ≤ 5 ^ M :=
      (card_finset_fin5_le _ _).trans (Nat.pow_le_pow_right (by omega) hrb)
    have hsum : (buildInsideCacheM l).ret.val.card + (buildInsideCacheM r).ret.val.card ≤
        2 * 5 ^ M := by omega
    have hstep : ((buildInsideCacheM l).ret.val.card + (buildInsideCacheM r).ret.val.card) *
        (l.bag.card + 1) + 2 ≤ insideStepCost M := by
      have hmul := Nat.mul_le_mul hsum (Nat.add_le_add_right hlb 1)
      unfold insideStepCost; omega
    have hml : l.size * insideStepCost (maxBagCard l) ≤ l.size * insideStepCost M :=
      Nat.mul_le_mul_left _ (insideStepCost_mono hl_le)
    have hmr : r.size * insideStepCost (maxBagCard r) ≤ r.size * insideStepCost M :=
      Nat.mul_le_mul_left _ (insideStepCost_mono hr_le)
    have hdist : (l.size + r.size + 1) * insideStepCost M =
        l.size * insideStepCost M + r.size * insideStepCost M + insideStepCost M := by ring
    change (buildInsideCacheM l).time + ((buildInsideCacheM r).time +
      (((buildInsideCacheM l).ret.val.card + (buildInsideCacheM r).ret.val.card) *
        (l.bag.card + 1) + 2 + 0)) ≤ (l.size + r.size + 1) * insideStepCost M
    omega

/-- Compute `insideDist2` directly from a cached `in3` set without re-traversing subtrees. -/
@[expose, nolint defsWithUnderscore]
def insideDist2Of3 {K : Finset V} (in3 : Finset (K → Fin 5)) : Finset (K → Fin 4) :=
  (in3.filter fun p ↦ vecMin (toNat5 p) ≤ 2).image fin5ToFin4

/-- Compute `insideDist2Strict` directly from `in2` without re-traversing subtrees. -/
@[expose, nolint defsWithUnderscore]
def insideDist2StrictOf2 {K : Finset V} (in2 : Finset (K → Fin 4)) : Finset (K → Fin 4) :=
  in2.filter fun p ↦ 1 ≤ vecMin (toNat4 p)

/-- Cached `JoinCompat` predicate taking precomputed `in2L`, `in2SL`, `in2R`, `in2SR`. -/
@[expose, nolint defsWithUnderscore]
def JoinCompatCached {Kl Kr : Finset V} (in2L in2SL : Finset (Kl → Fin 4))
    (in2R in2SR : Finset (Kr → Fin 4)) (hbag : Kl = Kr)
    (I I₁ : EMDData Kl) (I₂ : EMDData Kr) : Prop :=
  let I₂' := castEMDData hbag.symm I₂
  I₁.sI = I.sI ∧ I₂'.sI = I.sI ∧
  I₁.dExt ⊆ I.dExt ∪ I₂'.dInt ∧
  I₂'.dExt ⊆ I.dExt ∪ I₁.dInt ∧
  I.dInt ⊆ I₁.dInt ∪ I₂'.dInt ∧
  (∀ pq ∈ I.dPair,
    (pq.1 ∉ in2L ∨ pq ∈ I₁.dPair ∨
      SetResolvesVec I₂'.dInt (toNat4 pq.1) (toNat5 pq.2)) ∧
    (castVec hbag pq.1 ∉ in2R ∨ pq ∈ I₂'.dPair ∨
      SetResolvesVec I₁.dInt (toNat4 pq.1) (toNat5 pq.2))) ∧
  (∀ p₁ ∈ in2SL, ∀ p₂ ∈ in2SR,
    (p₁, fin4ToFin5 (castVec hbag.symm p₂)) ∈ I₁.dPair ∨
    (castVec hbag.symm p₂, fin4ToFin5 p₁) ∈ I₂'.dPair ∨
    SetResolvesVec I.dExt (toNat4 p₁) (toNat4 (castVec hbag.symm p₂)))

@[nolint defsWithUnderscore]
instance instDecidableJoinCompatCached {Kl Kr : Finset V} (in2L in2SL : Finset (Kl → Fin 4))
    (in2R in2SR : Finset (Kr → Fin 4)) (hbag : Kl = Kr)
    (I I₁ : EMDData Kl) (I₂ : EMDData Kr) :
    Decidable (JoinCompatCached in2L in2SL in2R in2SR hbag I I₁ I₂) := by
  dsimp only [JoinCompatCached]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance ?_)))))
  let _ : ∀ p₁ ∈ in2SL,
      Decidable (∀ p₂ ∈ in2SR,
        (p₁, fin4ToFin5 (castVec hbag.symm p₂)) ∈ I₁.dPair ∨
        (castVec hbag.symm p₂, fin4ToFin5 p₁) ∈ (castEMDData hbag.symm I₂).dPair ∨
        SetResolvesVec I.dExt (toNat4 p₁) (toNat4 (castVec hbag.symm p₂))) :=
    fun _ _ ↦ Finset.decidableDforallFinset
  exact Finset.decidableDforallFinset

theorem joinCompatCached_iff {l r : NiceCliqueTree V} (hbag : l.bag = r.bag)
    (I I₁ : EMDData l.bag) (I₂ : EMDData r.bag) :
    JoinCompatCached (insideDist2Of3 (insideDist3 l))
      (insideDist2StrictOf2 (insideDist2Of3 (insideDist3 l)))
      (insideDist2Of3 (insideDist3 r))
      (insideDist2StrictOf2 (insideDist2Of3 (insideDist3 r))) hbag I I₁ I₂ ↔
      JoinCompat l r hbag I I₁ I₂ := Iff.rfl

/-- Cached `IntroCompat1` predicate taking precomputed `in2C`. -/
@[expose, nolint defsWithUnderscore]
def IntroCompat1Cached (v : V) (c : NiceCliqueTree V) (in2C : Finset (c.bag → Fin 4))
    (I : EMDData (insert v c.bag)) (I₁ : EMDData c.bag) : Prop :=
  v ∉ I.sI ∧
  I₁.sI = I.sI ∧
  I₁.dExt ⊆ I.dExt.image (projTrace v c) ∧
  I.dInt ⊆ I₁.dInt.image (fun r ↦ extendVec r v true) ∧
  (∀ pq ∈ I.dPair,
    if (pq.1 ⟨v, Finset.mem_insert_self v c.bag⟩).1 = 0 then
      SetResolvesVec I₁.dInt (fun _ ↦ 1)
        (restrictVec (Finset.subset_insert v c.bag) (toNat5 pq.2))
    else
      if vecMin (toNat5 (restrictVec (Finset.subset_insert v c.bag) pq.2)) ≤
          vecMin (toNat4 (restrictVec (Finset.subset_insert v c.bag) pq.1)) + 1 then
        (restrictVec (Finset.subset_insert v c.bag) pq.1,
          restrictVec (Finset.subset_insert v c.bag) pq.2) ∈ I₁.dPair
      else
        I₁.dInt.Nonempty) ∧
  (∀ p ∈ in2C,
    (p, fun _ ↦ ⟨1, by omega⟩) ∈ I₁.dPair ∨
    SetResolvesVec I.dExt
      (extendVec (fun _ ↦ 1) v 0)
      (extendVec (toNat4 p) v (vecMin (toNat4 p) + 1)))

@[nolint defsWithUnderscore]
instance instDecidableIntroCompat1Cached (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4)) (I : EMDData (insert v c.bag)) (I₁ : EMDData c.bag) :
    Decidable (IntroCompat1Cached v c in2C I I₁) := by
  dsimp only [IntroCompat1Cached]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ ?_ ?_))))
  · exact Finset.decidableDforallFinset
  · exact Finset.decidableDforallFinset

theorem introCompat1Cached_iff (v : V) (c : NiceCliqueTree V)
    (I : EMDData (insert v c.bag)) (I₁ : EMDData c.bag) :
    IntroCompat1Cached v c (insideDist2Of3 (insideDist3 c)) I I₁ ↔ IntroCompat1 v c I I₁ :=
  by rfl

/-- Cached `ForgetCompat` predicate taking precomputed `in2C`. -/
@[expose, nolint defsWithUnderscore]
def ForgetCompatCached (v : V) (c : NiceCliqueTree V) (in2C : Finset (c.bag → Fin 4))
    (I : EMDData (c.bag.erase v)) (I₁ : EMDData c.bag) : Prop :=
  (I₁.sI = I.sI ∨ I₁.sI = insert v I.sI) ∧
  I₁.dExt ⊆ I.dExt.image (fun r ↦ extendErase v r true) ∧
  (∀ r ∈ I.dInt,
    extendErase v r false ∈ I₁.dInt ∨
    extendErase v r true ∈ I₁.dInt ∨
    (r = (fun _ ↦ false) ∧ extendErase v (fun _ ↦ true) false ∈ I₁.dInt)) ∧
  (∀ pq ∈ I.dPair, ∀ p' ∈ in2C,
    restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
      if vecMin (toNat5 (forgetExtendOuter v c pq.2)) ≤ vecMin (toNat4 p') + 1 then
        (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair
      else
        I₁.dInt.Nonempty)

@[nolint defsWithUnderscore]
instance instDecidableForgetCompatCached (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4)) (I : EMDData (c.bag.erase v)) (I₁ : EMDData c.bag) :
    Decidable (ForgetCompatCached v c in2C I I₁) := by
  dsimp only [ForgetCompatCached]
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance ?_))
  let _ : ∀ pq ∈ I.dPair,
      Decidable (∀ p' ∈ in2C,
        restrictVec (Finset.erase_subset v c.bag) p' = pq.1 →
          if vecMin (toNat5 (forgetExtendOuter v c pq.2)) ≤ vecMin (toNat4 p') + 1 then
            (p', forgetExtendOuter v c pq.2) ∈ I₁.dPair
          else
            I₁.dInt.Nonempty) :=
    fun _ _ ↦ Finset.decidableDforallFinset
  exact Finset.decidableDforallFinset

theorem forgetCompatCached_iff (v : V) (c : NiceCliqueTree V)
    (I : EMDData (c.bag.erase v)) (I₁ : EMDData c.bag) :
    ForgetCompatCached v c (insideDist2Of3 (insideDist3 c)) I I₁ ↔ ForgetCompat v c I I₁ :=
  by rfl

end InsideCacheSection

/-! ### Per-instance solvers (Lemma `complexity_instance`), bottom-up DP, and `IMD` -/

section IMDAlgorithm

variable {V : Type*} [LinearOrder V]

/-- Explicit computable upper bound on the time to test a single compatibility condition on bags of
size `≤ k` and look up the child DP value(s). -/
@[expose, nolint defsWithUnderscore]
def compatCheckCost (k : ℕ) : ℕ :=
  (k + 1) ^ 2 * (4 ^ k * 5 ^ k + 2 ^ k + 1) + 2 * alphaBound k + 4

theorem compatCheckCost_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    compatCheckCost k₁ ≤ compatCheckCost k₂ := by
  unfold compatCheckCost
  have ha := alphaBound_mono h
  have h1 : (k₁ + 1) ^ 2 ≤ (k₂ + 1) ^ 2 := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2
  have h2 : 2 ^ k₁ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h4 : 4 ^ k₁ ≤ 4 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h5 : 5 ^ k₁ ≤ 5 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h45 := Nat.mul_le_mul h4 h5
  have hmul := Nat.mul_le_mul h1 (show 4 ^ k₁ * 5 ^ k₁ + 2 ^ k₁ + 1 ≤
    4 ^ k₂ * 5 ^ k₂ + 2 ^ k₂ + 1 by omega)
  omega

/-- Explicit computable bound `f_inst(k)` for **Lemma `complexity_instance`** (`main.tex:793`):
time to compute `emdDim G t I` for a single instance `I` given the child DP table(s). -/
@[expose, nolint defsWithUnderscore]
def instanceTimeBound (k : ℕ) : ℕ :=
  (alphaBound k + 1) * (alphaBound k + 1) * (compatCheckCost k + 2) + 4

theorem instanceTimeBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    instanceTimeBound k₁ ≤ instanceTimeBound k₂ := by
  unfold instanceTimeBound
  have ha := alphaBound_mono h
  have hc := compatCheckCost_mono h
  have h1 := Nat.mul_le_mul (Nat.add_le_add_right ha 1) (Nat.add_le_add_right ha 1)
  have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hc 2)
  omega

/-- Per-instance DP transition at a leaf node (`Lemma calcul_leaf`). -/
@[expose, nolint defsWithUnderscore]
def solveLeafInstanceM (v : V) (I : EMDData (NiceCliqueTree.leaf v).bag) : TimeM ℕ ℕ∞ :=
  addTime 4 <|
    if I.sI = ∅ ∧ I.dInt = ∅ ∧ I.dPair = ∅ then TimeM.pure 0
    else if I.sI = {v} ∧ I.dInt ⊆ {fun _ ↦ false} then TimeM.pure 1
    else TimeM.pure ⊤

/-- Per-instance DP transition at a join node (`Lemma node_pair_main`). -/
@[expose, nolint defsWithUnderscore]
def solveJoinInstanceM {l r : NiceCliqueTree V}
    (in2L in2SL : Finset (l.bag → Fin 4)) (in2R in2SR : Finset (r.bag → Fin 4))
    (hbag : l.bag = r.bag)
    (valL : List (EMDData l.bag)) (valR : List (EMDData r.bag))
    (tabL : List (EMDData l.bag × ℕ∞)) (tabR : List (EMDData r.bag × ℕ∞))
    (I : EMDData l.bag) : TimeM ℕ ℕ∞ :=
  let k := max l.bag.card r.bag.card
  minOverListM valL fun I₁ ↦
    minOverListM valR fun I₂ ↦
      addTime (compatCheckCost k) <|
        if JoinCompatCached in2L in2SL in2R in2SR hbag I I₁ I₂ then
          TimeM.pure (lookupTable tabL I₁ + lookupTable tabR I₂ - (I.sI.card : ℕ∞))
        else
          TimeM.pure ⊤

/-- Per-instance DP transition at an introduce node (`Lemma node_introduce_main`). -/
@[expose, nolint defsWithUnderscore]
def solveIntroduceInstanceM (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4))
    (valC : List (EMDData c.bag)) (tabC : List (EMDData c.bag × ℕ∞))
    (I : EMDData (insert v c.bag)) : TimeM ℕ ℕ∞ :=
  let k := (insert v c.bag).card
  let m1 := minOverListM valC fun I₁ ↦
    addTime (compatCheckCost k) <|
      if IntroCompat1Cached v c in2C I I₁ then TimeM.pure (lookupTable tabC I₁) else TimeM.pure ⊤
  let m2 := minOverListM valC fun I₂ ↦
    addTime (compatCheckCost k) <|
      if IntroCompat2 v c I I₂ then TimeM.pure (lookupTable tabC I₂ + 1) else TimeM.pure ⊤
  TimeM.bind m1 fun v1 ↦
    TimeM.bind m2 fun v2 ↦
      addTime 1 (TimeM.pure (minENat v1 v2))

/-- Per-instance DP transition at a forget node (`Lemma node_forget_main`). -/
@[expose, nolint defsWithUnderscore]
def solveForgetInstanceM (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4))
    (valC : List (EMDData c.bag)) (tabC : List (EMDData c.bag × ℕ∞))
    (I : EMDData (c.bag.erase v)) : TimeM ℕ ℕ∞ :=
  let k := c.bag.card
  minOverListM valC fun I₁ ↦
    addTime (compatCheckCost k) <|
      if ForgetCompatCached v c in2C I I₁ then TimeM.pure (lookupTable tabC I₁) else TimeM.pure ⊤

/-- **Lemma `complexity_instance` (`arXiv:2303.10646`, `main.tex:793-804`)** — leaf case. -/
theorem solveLeafInstanceM_time_le (v : V) (I : EMDData (NiceCliqueTree.leaf v).bag) :
    (solveLeafInstanceM v I).time ≤ instanceTimeBound 1 := by
  unfold solveLeafInstanceM instanceTimeBound
  rcases I with ⟨sI, dInt, dExt, dPair⟩
  split_ifs <;> simp only [addTime_time, timeM_pure_time] <;> omega

/-- **Lemma `complexity_instance` (`arXiv:2303.10646`, `main.tex:793-804`)** — join case. -/
theorem solveJoinInstanceM_time_le {l r : NiceCliqueTree V}
    (in2L in2SL : Finset (l.bag → Fin 4)) (in2R in2SR : Finset (r.bag → Fin 4))
    (hbag : l.bag = r.bag)
    {valL : List (EMDData l.bag)} {valR : List (EMDData r.bag)}
    (hL : valL.length ≤ alphaBound (max l.bag.card r.bag.card))
    (hR : valR.length ≤ alphaBound (max l.bag.card r.bag.card))
    (tabL : List (EMDData l.bag × ℕ∞)) (tabR : List (EMDData r.bag × ℕ∞))
    (I : EMDData l.bag) :
    (solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR I).time ≤
      instanceTimeBound (max l.bag.card r.bag.card) := by
  let k := max l.bag.card r.bag.card
  have hinner : ∀ I₁ ∈ valL,
      (minOverListM valR fun I₂ ↦
        addTime (compatCheckCost k) <|
          if JoinCompatCached in2L in2SL in2R in2SR hbag I I₁ I₂ then
            TimeM.pure (lookupTable tabL I₁ + lookupTable tabR I₂ - (I.sI.card : ℕ∞))
          else TimeM.pure ⊤).time ≤ alphaBound k * (compatCheckCost k + 1) := by
    intro I₁ _
    refine (minOverListM_time_le (B := compatCheckCost k) fun I₂ _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ hR)
    split_ifs <;> simp
  have houter := minOverListM_time_le (xs := valL) (B := alphaBound k * (compatCheckCost k + 1))
    hinner
  have hbound : valL.length * (alphaBound k * (compatCheckCost k + 1) + 1) ≤
      (alphaBound k + 1) * (alphaBound k + 1) * (compatCheckCost k + 2) := by
    calc valL.length * (alphaBound k * (compatCheckCost k + 1) + 1)
        ≤ alphaBound k * (alphaBound k * (compatCheckCost k + 1) + (compatCheckCost k + 1)) := by
          refine Nat.mul_le_mul hL ?_; omega
      _ = alphaBound k * ((alphaBound k + 1) * (compatCheckCost k + 1)) := by ring
      _ ≤ (alphaBound k + 1) * ((alphaBound k + 1) * (compatCheckCost k + 2)) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ (by omega))
      _ = (alphaBound k + 1) * (alphaBound k + 1) * (compatCheckCost k + 2) := by ring
  unfold solveJoinInstanceM instanceTimeBound
  exact houter.trans (hbound.trans (Nat.le_add_right _ 4))

/-- **Lemma `complexity_instance` (`arXiv:2303.10646`, `main.tex:793-804`)** — introduce case. -/
theorem solveIntroduceInstanceM_time_le (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4))
    {valC : List (EMDData c.bag)} (hC : valC.length ≤ alphaBound (insert v c.bag).card)
    (tabC : List (EMDData c.bag × ℕ∞)) (I : EMDData (insert v c.bag)) :
    (solveIntroduceInstanceM v c in2C valC tabC I).time ≤
      instanceTimeBound (insert v c.bag).card := by
  let k := (insert v c.bag).card
  have h1 : (minOverListM valC fun I₁ ↦
      addTime (compatCheckCost k) <|
        if IntroCompat1Cached v c in2C I I₁ then TimeM.pure (lookupTable tabC I₁)
        else TimeM.pure ⊤).time ≤ alphaBound k * (compatCheckCost k + 1) :=
    (minOverListM_time_le (B := compatCheckCost k) fun _ _ ↦ by split_ifs <;> simp).trans
      (Nat.mul_le_mul_right _ hC)
  have h2 : (minOverListM valC fun I₂ ↦
      addTime (compatCheckCost k) <|
        if IntroCompat2 v c I I₂ then TimeM.pure (lookupTable tabC I₂ + 1)
        else TimeM.pure ⊤).time ≤ alphaBound k * (compatCheckCost k + 1) :=
    (minOverListM_time_le (B := compatCheckCost k) fun _ _ ↦ by split_ifs <;> simp).trans
      (Nat.mul_le_mul_right _ hC)
  have halpha_pos : 1 ≤ alphaBound k := by
    unfold alphaBound; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hbound : 2 * (alphaBound k * (compatCheckCost k + 1)) + 1 ≤ instanceTimeBound k := by
    unfold instanceTimeBound
    have hmul : 2 * alphaBound k ≤ (alphaBound k + 1) * (alphaBound k + 1) := by
      have : alphaBound k * alphaBound k ≥ alphaBound k :=
        Nat.le_mul_of_pos_right _ halpha_pos
      nlinarith
    have hmul2 := Nat.mul_le_mul hmul (show compatCheckCost k + 1 ≤ compatCheckCost k + 2 by omega)
    nlinarith
  simp only [solveIntroduceInstanceM, timeM_bind_time, addTime_time, timeM_pure_time]
  dsimp only [k] at h1 h2 hbound
  omega

/-- **Lemma `complexity_instance` (`arXiv:2303.10646`, `main.tex:793-804`)** — forget case. -/
theorem solveForgetInstanceM_time_le (v : V) (c : NiceCliqueTree V)
    (in2C : Finset (c.bag → Fin 4))
    {valC : List (EMDData c.bag)} (hC : valC.length ≤ alphaBound c.bag.card)
    (tabC : List (EMDData c.bag × ℕ∞)) (I : EMDData (c.bag.erase v)) :
    (solveForgetInstanceM v c in2C valC tabC I).time ≤ instanceTimeBound c.bag.card := by
  let k := c.bag.card
  unfold solveForgetInstanceM
  have h1 := (minOverListM_time_le (xs := valC) (B := compatCheckCost k)
    (step := fun I₁ ↦ addTime (compatCheckCost k) <|
      if ForgetCompatCached v c in2C I I₁ then TimeM.pure (lookupTable tabC I₁) else TimeM.pure ⊤)
    fun _ _ ↦ by split_ifs <;> simp).trans (Nat.mul_le_mul_right _ hC)
  have hbound : alphaBound k * (compatCheckCost k + 1) ≤ instanceTimeBound k := by
    unfold instanceTimeBound
    have hmul : alphaBound k ≤ (alphaBound k + 1) * (alphaBound k + 1) := by nlinarith
    have h2 := Nat.mul_le_mul hmul (show compatCheckCost k + 1 ≤ compatCheckCost k + 2 by omega)
    omega
  exact h1.trans hbound

/-- Explicit per-node DP time bound `f_node(k)` (valid-instance filtering + DP table build +
top-down `outsideDist3` propagation). -/
@[expose, nolint defsWithUnderscore]
def nodeTimeBound (k : ℕ) : ℕ :=
  (alphaBound k + 1) * (instanceTimeBound k + compatCheckCost k + 2) + 4 * 5 ^ k * (k + 1) + 8

theorem nodeTimeBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    nodeTimeBound k₁ ≤ nodeTimeBound k₂ := by
  unfold nodeTimeBound
  have ha := alphaBound_mono h
  have hi := instanceTimeBound_mono h
  have hc := compatCheckCost_mono h
  have h5 : 5 ^ k₁ ≤ 5 ^ k₂ := Nat.pow_le_pow_right (by omega) h
  have h1 := Nat.mul_le_mul (Nat.add_le_add_right ha 1)
    (show instanceTimeBound k₁ + compatCheckCost k₁ + 2 ≤
      instanceTimeBound k₂ + compatCheckCost k₂ + 2 by omega)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5) (Nat.add_le_add_right h 1)
  omega

/-- Cached left-child `outsideDist3` set at a join node. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3JoinLeftCached {l r : NiceCliqueTree V}
    (hrVal : Finset (r.bag → Fin 5)) (out3 : Finset (l.bag → Fin 5)) : Finset (l.bag → Fin 5) :=
  out3 ∪ if h : l.bag = r.bag then
    (hrVal.filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h.symm)
  else ∅

/-- Cached right-child `outsideDist3` set at a join node. -/
@[expose, nolint defsWithUnderscore]
def outsideDist3JoinRightCached {l r : NiceCliqueTree V}
    (hlVal : Finset (l.bag → Fin 5)) (out3 : Finset (l.bag → Fin 5)) : Finset (r.bag → Fin 5) :=
  if h : l.bag = r.bag then
    out3.image (castVec h) ∪ (hlVal.filter fun q ↦ 1 ≤ vecMin (toNat5 q)).image (castVec h)
  else ∅

/-- Bottom-up dynamic programming pass on an `InsideCache V t` with propagated `out3` set,
returning `(validList, materializedTable)` in `TimeM ℕ`. -/
@[expose, nolint defsWithUnderscore]
def dpSubtreeM : {t : NiceCliqueTree V} → InsideCache V t → Finset (t.bag → Fin 5) →
    TimeM ℕ (List (EMDData t.bag) × List (EMDData t.bag × ℕ∞))
  | .leaf v, .leaf _ in3, out3 =>
    let vals := validEMDDataList in3 out3
    addTime (alphaBound 1 * compatCheckCost 1 + 2) <|
      TimeM.bind (buildTableM vals (solveLeafInstanceM v)) fun tbl ↦
        TimeM.pure (vals, tbl)
  | .introduce v c, .introduce _ hc in3, out3 =>
    let outC := outsideDist3IntroChild v c out3
    let in2C := insideDist2Of3 hc.val
    let k := max (insert v c.bag).card c.bag.card
    addTime (2 * 5 ^ k * (k + 1) + 2) <|
      TimeM.bind (dpSubtreeM hc outC) fun resC ↦
        let vals := validEMDDataList in3 out3
        addTime (alphaBound k * compatCheckCost k + 2) <|
          TimeM.bind (buildTableM vals (solveIntroduceInstanceM v c in2C resC.1 resC.2)) fun tbl ↦
            TimeM.pure (vals, tbl)
  | .forget v c, .forget _ hc in3, out3 =>
    let outC := outsideDist3ForgetChild v c out3
    let in2C := insideDist2Of3 hc.val
    let k := max (c.bag.erase v).card c.bag.card
    addTime (2 * 5 ^ k * (k + 1) + 2) <|
      TimeM.bind (dpSubtreeM hc outC) fun resC ↦
        let vals := validEMDDataList in3 out3
        addTime (alphaBound k * compatCheckCost k + 2) <|
          TimeM.bind (buildTableM vals (solveForgetInstanceM v c in2C resC.1 resC.2)) fun tbl ↦
            TimeM.pure (vals, tbl)
  | .join l r, .join hl hr in3, out3 =>
    let k := max l.bag.card r.bag.card
    let outL := outsideDist3JoinLeftCached (l := l) (r := r) hr.val out3
    let outR := outsideDist3JoinRightCached (l := l) (r := r) hl.val out3
    let in2L := insideDist2Of3 hl.val
    let in2R := insideDist2Of3 hr.val
    let in2SL := insideDist2StrictOf2 in2L
    let in2SR := insideDist2StrictOf2 in2R
    addTime (4 * 5 ^ k * (k + 1) + 2) <|
      TimeM.bind (dpSubtreeM hl outL) fun resL ↦
        TimeM.bind (dpSubtreeM hr outR) fun resR ↦
          let vals := validEMDDataList in3 out3
          addTime (alphaBound k * compatCheckCost k + 2) <|
            if hbag : l.bag = r.bag then
              TimeM.bind
                (buildTableM vals
                  (solveJoinInstanceM in2L in2SL in2R in2SR hbag resL.1 resR.1 resL.2 resR.2))
                fun tbl ↦ TimeM.pure (vals, tbl)
            else
              TimeM.pure (vals, [])

private lemma dpSubtreeM_fst_eq :
    ∀ {t : NiceCliqueTree V} (ic : InsideCache V t) (out3 : Finset (t.bag → Fin 5)),
      (dpSubtreeM ic out3).ret.1 = validEMDDataList ic.val out3
  | .leaf _, .leaf _ _, _ => rfl
  | .introduce _ _, .introduce _ _ _, _ => rfl
  | .forget _ _, .forget _ _ _, _ => rfl
  | .join l r, .join _ _ _, _ => by
    simp only [dpSubtreeM, addTime_ret, timeM_bind_ret]
    split_ifs <;> rfl

/-- Correctness and FPT node-linear time bound of `dpSubtreeM`. -/
theorem dpSubtreeM_spec {G : SimpleGraph V} (hG : G.Connected) :
    ∀ {t : NiceCliqueTree V} (ic : InsideCache V t), SubtreeSpec G t →
      ic.AllEq → ∀ {out3 : Finset (t.bag → Fin 5)}, IsOutsideDist3 G t out3 →
      (∀ I, I ∈ (dpSubtreeM ic out3).ret.1 ↔ IsValidEMDInstance G t I) ∧
      (∀ I, IsValidEMDInstance G t I →
        lookupTable (dpSubtreeM ic out3).ret.2 I = emdDim G t I) ∧
      (dpSubtreeM ic out3).time ≤ t.size * nodeTimeBound (maxBagCard t)
  | .leaf v, .leaf _ in3, hSpec, hic, out3, hout => by
    have hin3 : in3 = insideDist3 (.leaf v) := hic
    have hvals_iff : ∀ I : EMDData (NiceCliqueTree.leaf v).bag,
        I ∈ validEMDDataList in3 out3 ↔ IsValidEMDInstance G (.leaf v) I := fun I ↦
      (mem_validEMDDataList_iff in3 out3 I).trans
        (by rw [hin3]; exact isValidEMDData_iff hG hSpec hout I)
    have hret1 : (dpSubtreeM (.leaf v in3) out3).ret.1 = validEMDDataList in3 out3 := rfl
    have hret2 : (dpSubtreeM (.leaf v in3) out3).ret.2 =
        (buildTableM (validEMDDataList in3 out3) (solveLeafInstanceM v)).ret := rfl
    refine ⟨fun I ↦ hret1 ▸ hvals_iff I, ?_, ?_⟩
    · intro I hI
      rw [hret2]
      refine lookupTable_eq_of_mem (f := emdDim G (.leaf v)) ?_ ?_
      · rintro ⟨J, w⟩ hmem
        obtain ⟨hJ_in, rfl⟩ := mem_buildTableM_ret.mp hmem
        have hJ := (hvals_iff J).mp hJ_in
        rw [emdDim_leaf hG hJ]
        simp only [solveLeafInstanceM, addTime_ret]
        split_ifs <;> rfl
      · exact ⟨(solveLeafInstanceM v I).ret,
          mem_buildTableM_ret.mpr ⟨(hvals_iff I).mpr hI, rfl⟩⟩
    · simp only [dpSubtreeM, addTime_time, timeM_bind_time, timeM_pure_time,
        NiceCliqueTree.size_leaf, maxBagCard, one_mul]
      have hlen : (validEMDDataList in3 out3).length ≤ alphaBound 1 := by
        simpa [NiceCliqueTree.bag_leaf] using length_validEMDDataList_le in3 out3
      have htbl := (buildTableM_time_le (xs := validEMDDataList in3 out3)
        (step := solveLeafInstanceM v) (B := instanceTimeBound 1)
        (fun I _ ↦ solveLeafInstanceM_time_le v I)).trans (Nat.mul_le_mul_right _ hlen)
      unfold nodeTimeBound
      nlinarith
  | .introduce v c, .introduce _ hc in3, hSpec, hic, out3, hout => by
    have hSpec_c := hSpec.introduce_child
    have hc_val : hc.val = insideDist3 c := hic.1.val_eq
    have hin3 : in3 = insideDist3 (.introduce v c) := hic.2
    have houtC : IsOutsideDist3 G c (outsideDist3IntroChild v c out3) :=
      isOutsideDist3_intro_child hG hSpec hout
    obtain ⟨hC_vals, hC_tab, hC_time⟩ := dpSubtreeM_spec hG hc hSpec_c hic.1 houtC
    let valC := (dpSubtreeM hc (outsideDist3IntroChild v c out3)).ret.1
    let tabC := (dpSubtreeM hc (outsideDist3IntroChild v c out3)).ret.2
    let in2C := insideDist2Of3 hc.val
    have hvals_iff : ∀ I : EMDData (NiceCliqueTree.introduce v c).bag,
        I ∈ validEMDDataList in3 out3 ↔ IsValidEMDInstance G (.introduce v c) I := fun I ↦
      (mem_validEMDDataList_iff in3 out3 I).trans
        (by rw [hin3]; exact isValidEMDData_iff hG hSpec hout I)
    have hstep_ret : ∀ I, IsValidEMDInstance G (.introduce v c) I →
        (solveIntroduceInstanceM v c in2C valC tabC I).ret = emdDim G (.introduce v c) I := by
      intro I hI
      rw [emdDim_introduce_eq hG hSpec hI]
      simp only [solveIntroduceInstanceM, timeM_bind_ret, addTime_ret, timeM_pure_ret,
        minENat_eq_min, minOverListM_ret]
      congr 1
      · apply le_antisymm
        · refine le_iInf₂ fun I₁ ⟨hval₁, hc₁⟩ ↦ ?_
          have hc₁' : IntroCompat1Cached v c in2C I I₁ := by
            dsimp only [in2C]; rw [hc_val]; exact (introCompat1Cached_iff v c I I₁).mpr hc₁
          refine iInf_le_of_le I₁ (iInf_le_of_le ((hC_vals I₁).mpr hval₁) ?_)
          simp only [hc₁', ↓reduceIte, timeM_pure_ret]
          dsimp only [tabC]; rw [hC_tab I₁ hval₁]
        · refine le_iInf₂ fun I₁ hmem ↦ ?_
          have hval₁ := (hC_vals I₁).mp hmem
          by_cases hc₁' : IntroCompat1Cached v c in2C I I₁
          · have hc₁ : IntroCompat1 v c I I₁ :=
              (introCompat1Cached_iff v c I I₁).mp (by rwa [← hc_val])
            simp only [hc₁', ↓reduceIte, timeM_pure_ret]
            dsimp only [tabC]; rw [hC_tab I₁ hval₁]
            exact iInf_le_of_le I₁ (iInf_le_of_le ⟨hval₁, hc₁⟩ le_rfl)
          · simp [hc₁']
      · apply le_antisymm
        · refine le_iInf₂ fun I₂ ⟨hval₂, hc₂⟩ ↦ ?_
          refine iInf_le_of_le I₂ (iInf_le_of_le ((hC_vals I₂).mpr hval₂) ?_)
          simp only [hc₂, ↓reduceIte, timeM_pure_ret]
          dsimp only [tabC]; rw [hC_tab I₂ hval₂]
        · refine le_iInf₂ fun I₂ hmem ↦ ?_
          have hval₂ := (hC_vals I₂).mp hmem
          by_cases hc₂ : IntroCompat2 v c I I₂
          · simp only [hc₂, ↓reduceIte, timeM_pure_ret]
            dsimp only [tabC]; rw [hC_tab I₂ hval₂]
            exact iInf_le_of_le I₂ (iInf_le_of_le ⟨hval₂, hc₂⟩ le_rfl)
          · simp [hc₂]
    refine ⟨fun I ↦ hvals_iff I, ?_, ?_⟩
    · intro I hI
      refine lookupTable_eq_of_mem (f := emdDim G (.introduce v c)) ?_ ?_
      · rintro ⟨J, w⟩ hmem
        obtain ⟨hJ_in, rfl⟩ := mem_buildTableM_ret.mp hmem
        exact hstep_ret J ((hvals_iff J).mp hJ_in)
      · exact ⟨(solveIntroduceInstanceM v c in2C valC tabC I).ret,
          mem_buildTableM_ret.mpr ⟨(hvals_iff I).mpr hI, rfl⟩⟩
    · let M := maxBagCard (.introduce v c)
      let k := max (insert v c.bag).card c.bag.card
      have hk_le_M : k ≤ M := max_le (le_max_left _ _) ((bag_card_le_maxBagCard c).trans
        (le_max_right _ _))
      have hc_le_M : maxBagCard c ≤ M := le_max_right _ _
      have hi_le_M : (insert v c.bag).card ≤ M := le_max_left _ _
      have hvalC_len : valC.length ≤ alphaBound (insert v c.bag).card := by
        have hsub : c.bag.card ≤ (insert v c.bag).card :=
          Finset.card_le_card (Finset.subset_insert v c.bag)
        have hlenC : valC.length ≤ alphaBound c.bag.card := by
          dsimp only [valC]; rw [dpSubtreeM_fst_eq]; exact length_validEMDDataList_le _ _
        exact hlenC.trans (alphaBound_mono hsub)
      have hvals_len : (validEMDDataList in3 out3).length ≤ alphaBound M :=
        (length_validEMDDataList_le in3 out3).trans (alphaBound_mono hi_le_M)
      have htbl := (buildTableM_time_le (xs := validEMDDataList in3 out3)
        (step := solveIntroduceInstanceM v c in2C valC tabC)
        (B := instanceTimeBound M)
        (fun I _ ↦ (solveIntroduceInstanceM_time_le v c in2C hvalC_len tabC I).trans
          (instanceTimeBound_mono hi_le_M))).trans (Nat.mul_le_mul_right _ hvals_len)
      have hC_node : c.size * nodeTimeBound (maxBagCard c) ≤ c.size * nodeTimeBound M :=
        Nat.mul_le_mul_left _ (nodeTimeBound_mono hc_le_M)
      have h5 : 5 ^ k ≤ 5 ^ M := Nat.pow_le_pow_right (by omega) hk_le_M
      have ha_k : alphaBound k ≤ alphaBound M := alphaBound_mono hk_le_M
      have hc_k : compatCheckCost k ≤ compatCheckCost M := compatCheckCost_mono hk_le_M
      have hcur : 2 * 5 ^ k * (k + 1) + 2 + (alphaBound k * compatCheckCost k + 2) +
          alphaBound M * (instanceTimeBound M + 1) ≤ nodeTimeBound M := by
        unfold nodeTimeBound
        have hm1 : 2 * 5 ^ k * (k + 1) ≤ 4 * 5 ^ M * (M + 1) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right hk_le_M 1)
        have hm2 := Nat.mul_le_mul ha_k hc_k
        nlinarith
      simp only [dpSubtreeM, addTime_time, timeM_bind_time, timeM_pure_time,
        NiceCliqueTree.size_introduce]
      have hdist : (c.size + 1) * nodeTimeBound M = c.size * nodeTimeBound M + nodeTimeBound M :=
        Nat.succ_mul _ _
      change 2 * 5 ^ k * (k + 1) + 2 +
          ((dpSubtreeM hc (outsideDist3IntroChild v c out3)).time +
            (alphaBound k * compatCheckCost k + 2 +
              ((buildTableM (validEMDDataList in3 out3)
                (solveIntroduceInstanceM v c in2C valC tabC)).time + 0))) ≤
        (c.size + 1) * nodeTimeBound M
      omega
  | .forget v c, .forget _ hc in3, hSpec, hic, out3, hout => by
    have hSpec_c := hSpec.forget_child
    have hc_val : hc.val = insideDist3 c := hic.1.val_eq
    have hin3 : in3 = insideDist3 (.forget v c) := hic.2
    have houtC : IsOutsideDist3 G c (outsideDist3ForgetChild v c out3) :=
      isOutsideDist3_forget_child hG hSpec hout
    obtain ⟨hC_vals, hC_tab, hC_time⟩ := dpSubtreeM_spec hG hc hSpec_c hic.1 houtC
    let valC := (dpSubtreeM hc (outsideDist3ForgetChild v c out3)).ret.1
    let tabC := (dpSubtreeM hc (outsideDist3ForgetChild v c out3)).ret.2
    let in2C := insideDist2Of3 hc.val
    have hvals_iff : ∀ I : EMDData (NiceCliqueTree.forget v c).bag,
        I ∈ validEMDDataList in3 out3 ↔ IsValidEMDInstance G (.forget v c) I := fun I ↦
      (mem_validEMDDataList_iff in3 out3 I).trans
        (by rw [hin3]; exact isValidEMDData_iff hG hSpec hout I)
    have hstep_ret : ∀ I, IsValidEMDInstance G (.forget v c) I →
        (solveForgetInstanceM v c in2C valC tabC I).ret = emdDim G (.forget v c) I := by
      intro I hI
      rw [emdDim_forget_eq hG hSpec hI]
      simp only [solveForgetInstanceM, minOverListM_ret, addTime_ret]
      apply le_antisymm
      · refine le_iInf₂ fun I₁ ⟨hval₁, hc₁⟩ ↦ ?_
        have hc₁' : ForgetCompatCached v c in2C I I₁ := by
          dsimp only [in2C]; rw [hc_val]; exact (forgetCompatCached_iff v c I I₁).mpr hc₁
        refine iInf_le_of_le I₁ (iInf_le_of_le ((hC_vals I₁).mpr hval₁) ?_)
        simp only [hc₁', ↓reduceIte, timeM_pure_ret]
        dsimp only [tabC]; rw [hC_tab I₁ hval₁]
      · refine le_iInf₂ fun I₁ hmem ↦ ?_
        have hval₁ := (hC_vals I₁).mp hmem
        by_cases hc₁' : ForgetCompatCached v c in2C I I₁
        · have hc₁ : ForgetCompat v c I I₁ :=
            (forgetCompatCached_iff v c I I₁).mp (by rwa [← hc_val])
          simp only [hc₁', ↓reduceIte, timeM_pure_ret]
          dsimp only [tabC]; rw [hC_tab I₁ hval₁]
          exact iInf_le_of_le I₁ (iInf_le_of_le ⟨hval₁, hc₁⟩ le_rfl)
        · simp [hc₁']
    refine ⟨fun I ↦ hvals_iff I, ?_, ?_⟩
    · intro I hI
      refine lookupTable_eq_of_mem (f := emdDim G (.forget v c)) ?_ ?_
      · rintro ⟨J, w⟩ hmem
        obtain ⟨hJ_in, rfl⟩ := mem_buildTableM_ret.mp hmem
        exact hstep_ret J ((hvals_iff J).mp hJ_in)
      · exact ⟨(solveForgetInstanceM v c in2C valC tabC I).ret,
          mem_buildTableM_ret.mpr ⟨(hvals_iff I).mpr hI, rfl⟩⟩
    · let M := maxBagCard (.forget v c)
      let k := max (c.bag.erase v).card c.bag.card
      have hk_le_M : k ≤ M := max_le (le_max_left _ _) ((bag_card_le_maxBagCard c).trans
        (le_max_right _ _))
      have hc_le_M : maxBagCard c ≤ M := le_max_right _ _
      have hcb_le_M : c.bag.card ≤ M := (bag_card_le_maxBagCard c).trans hc_le_M
      have hf_le_M : (c.bag.erase v).card ≤ M := le_max_left _ _
      have hvalC_len : valC.length ≤ alphaBound c.bag.card := by
        dsimp only [valC]; rw [dpSubtreeM_fst_eq]; exact length_validEMDDataList_le _ _
      have hvals_len : (validEMDDataList in3 out3).length ≤ alphaBound M :=
        (length_validEMDDataList_le in3 out3).trans (alphaBound_mono hf_le_M)
      have htbl := (buildTableM_time_le (xs := validEMDDataList in3 out3)
        (step := solveForgetInstanceM v c in2C valC tabC)
        (B := instanceTimeBound M)
        (fun I _ ↦ (solveForgetInstanceM_time_le v c in2C hvalC_len tabC I).trans
          (instanceTimeBound_mono hcb_le_M))).trans (Nat.mul_le_mul_right _ hvals_len)
      have hC_node : c.size * nodeTimeBound (maxBagCard c) ≤ c.size * nodeTimeBound M :=
        Nat.mul_le_mul_left _ (nodeTimeBound_mono hc_le_M)
      have h5 : 5 ^ k ≤ 5 ^ M := Nat.pow_le_pow_right (by omega) hk_le_M
      have ha_k : alphaBound k ≤ alphaBound M := alphaBound_mono hk_le_M
      have hc_k : compatCheckCost k ≤ compatCheckCost M := compatCheckCost_mono hk_le_M
      have hcur : 2 * 5 ^ k * (k + 1) + 2 + (alphaBound k * compatCheckCost k + 2) +
          alphaBound M * (instanceTimeBound M + 1) ≤ nodeTimeBound M := by
        unfold nodeTimeBound
        have hm1 : 2 * 5 ^ k * (k + 1) ≤ 4 * 5 ^ M * (M + 1) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_right hk_le_M 1)
        have hm2 := Nat.mul_le_mul ha_k hc_k
        nlinarith
      simp only [dpSubtreeM, addTime_time, timeM_bind_time, timeM_pure_time,
        NiceCliqueTree.size_forget]
      have hdist : (c.size + 1) * nodeTimeBound M = c.size * nodeTimeBound M + nodeTimeBound M :=
        Nat.succ_mul _ _
      change 2 * 5 ^ k * (k + 1) + 2 +
          ((dpSubtreeM hc (outsideDist3ForgetChild v c out3)).time +
            (alphaBound k * compatCheckCost k + 2 +
              ((buildTableM (validEMDDataList in3 out3)
                (solveForgetInstanceM v c in2C valC tabC)).time + 0))) ≤
        (c.size + 1) * nodeTimeBound M
      omega
  | .join l r, .join hl hr in3, hSpec, hic, out3, hout => by
    have hbag : l.bag = r.bag := hSpec.1.1
    have hSpec_l := hSpec.join_left
    have hSpec_r := hSpec.join_right
    have hl_val : hl.val = insideDist3 l := hic.1.val_eq
    have hr_val : hr.val = insideDist3 r := hic.2.1.val_eq
    have hin3 : in3 = insideDist3 (.join l r) := hic.2.2
    let outL := outsideDist3JoinLeftCached (l := l) (r := r) hr.val out3
    let outR := outsideDist3JoinRightCached (l := l) (r := r) hl.val out3
    have houtL_eq : outL = outsideDist3JoinLeft l r out3 := by
      dsimp only [outL, outsideDist3JoinLeftCached]; rw [hr_val]; rfl
    have houtR_eq : outR = outsideDist3JoinRight l r out3 := by
      dsimp only [outR, outsideDist3JoinRightCached]; rw [hl_val]; rfl
    have houtL : IsOutsideDist3 G l outL := houtL_eq ▸ isOutsideDist3_join_left hG hSpec hout
    have houtR : IsOutsideDist3 G r outR := houtR_eq ▸ isOutsideDist3_join_right hG hSpec hout
    obtain ⟨hL_vals, hL_tab, hL_time⟩ := dpSubtreeM_spec hG hl hSpec_l hic.1 houtL
    obtain ⟨hR_vals, hR_tab, hR_time⟩ := dpSubtreeM_spec hG hr hSpec_r hic.2.1 houtR
    let valL := (dpSubtreeM hl outL).ret.1
    let tabL := (dpSubtreeM hl outL).ret.2
    let valR := (dpSubtreeM hr outR).ret.1
    let tabR := (dpSubtreeM hr outR).ret.2
    let in2L := insideDist2Of3 hl.val
    let in2R := insideDist2Of3 hr.val
    let in2SL := insideDist2StrictOf2 in2L
    let in2SR := insideDist2StrictOf2 in2R
    have hvals_iff : ∀ I : EMDData (NiceCliqueTree.join l r).bag,
        I ∈ validEMDDataList in3 out3 ↔ IsValidEMDInstance G (.join l r) I := fun I ↦
      (mem_validEMDDataList_iff in3 out3 I).trans
        (by rw [hin3]; exact isValidEMDData_iff hG hSpec hout I)
    have hstep_ret : ∀ I, IsValidEMDInstance G (.join l r) I →
        (solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR I).ret =
          emdDim G (.join l r) I := by
      intro I hI
      rw [emdDim_join_eq hG hSpec hI]
      simp only [solveJoinInstanceM, minOverListM_ret, addTime_ret]
      apply le_antisymm
      · refine le_iInf fun I₁ ↦ le_iInf fun I₂ ↦ le_iInf fun ⟨hval₁, hval₂, hcompat⟩ ↦ ?_
        have hc' : JoinCompatCached in2L in2SL in2R in2SR hbag I I₁ I₂ := by
          dsimp only [in2L, in2R, in2SL, in2SR]; rw [hl_val, hr_val]
          exact (joinCompatCached_iff hbag I I₁ I₂).mpr hcompat
        refine iInf_le_of_le I₁ (iInf_le_of_le ((hL_vals I₁).mpr hval₁)
          (iInf_le_of_le I₂ (iInf_le_of_le ((hR_vals I₂).mpr hval₂) ?_)))
        simp only [hc', ↓reduceIte, timeM_pure_ret]
        dsimp only [tabL, tabR]; rw [hL_tab I₁ hval₁, hR_tab I₂ hval₂]
      · refine le_iInf fun I₁ ↦ le_iInf fun hmem₁ ↦ le_iInf fun I₂ ↦ le_iInf fun hmem₂ ↦ ?_
        have hval₁ := (hL_vals I₁).mp hmem₁
        have hval₂ := (hR_vals I₂).mp hmem₂
        by_cases hc' : JoinCompatCached in2L in2SL in2R in2SR hbag I I₁ I₂
        · have hcompat : JoinCompat l r hbag I I₁ I₂ :=
            (joinCompatCached_iff hbag I I₁ I₂).mp (by
              dsimp only [in2L, in2R, in2SL, in2SR] at hc'; rwa [hl_val, hr_val] at hc')
          simp only [hc', ↓reduceIte, timeM_pure_ret]
          dsimp only [tabL, tabR]; rw [hL_tab I₁ hval₁, hR_tab I₂ hval₂]
          exact iInf_le_of_le I₁ (iInf_le_of_le I₂ (iInf_le_of_le ⟨hval₁, hval₂, hcompat⟩ le_rfl))
        · simp [hc']
    have hret_eq : (dpSubtreeM (.join hl hr in3) out3).ret =
        (validEMDDataList in3 out3,
          (buildTableM (validEMDDataList in3 out3)
            (solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR)).ret) := by
      simp only [dpSubtreeM, addTime_ret, timeM_bind_ret, timeM_pure_ret, dite_eq_left hbag]
      rfl
    refine ⟨fun I ↦ by rw [hret_eq]; exact hvals_iff I, ?_, ?_⟩
    · intro I hI
      rw [hret_eq]
      refine lookupTable_eq_of_mem (f := emdDim G (.join l r)) ?_ ?_
      · rintro ⟨J, w⟩ hmem
        obtain ⟨hJ_in, rfl⟩ := mem_buildTableM_ret.mp hmem
        exact hstep_ret J ((hvals_iff J).mp hJ_in)
      · exact ⟨(solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR I).ret,
          mem_buildTableM_ret.mpr ⟨(hvals_iff I).mpr hI, rfl⟩⟩
    · let M := maxBagCard (.join l r)
      let k := max l.bag.card r.bag.card
      have hl_le_M : maxBagCard l ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hr_le_M : maxBagCard r ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have hk_le_M : k ≤ M := max_le (le_max_left _ _) ((bag_card_le_maxBagCard r).trans hr_le_M)
      have hvalL_len : valL.length ≤ alphaBound k := by
        have hlen : valL.length ≤ alphaBound l.bag.card := by
          dsimp only [valL]; rw [dpSubtreeM_fst_eq]; exact length_validEMDDataList_le _ _
        exact hlen.trans (alphaBound_mono (le_max_left _ _))
      have hvalR_len : valR.length ≤ alphaBound k := by
        have hlen : valR.length ≤ alphaBound r.bag.card := by
          dsimp only [valR]; rw [dpSubtreeM_fst_eq]; exact length_validEMDDataList_le _ _
        exact hlen.trans (alphaBound_mono (le_max_right _ _))
      have hvals_len : (validEMDDataList in3 out3).length ≤ alphaBound M :=
        (length_validEMDDataList_le in3 out3).trans (alphaBound_mono (le_max_left _ _))
      have htbl := (buildTableM_time_le (xs := validEMDDataList in3 out3)
        (step := solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR)
        (B := instanceTimeBound M)
        (fun I _ ↦ (solveJoinInstanceM_time_le in2L in2SL in2R in2SR hbag
          hvalL_len hvalR_len tabL tabR I).trans
          (instanceTimeBound_mono hk_le_M))).trans (Nat.mul_le_mul_right _ hvals_len)
      have hL_node : l.size * nodeTimeBound (maxBagCard l) ≤ l.size * nodeTimeBound M :=
        Nat.mul_le_mul_left _ (nodeTimeBound_mono hl_le_M)
      have hR_node : r.size * nodeTimeBound (maxBagCard r) ≤ r.size * nodeTimeBound M :=
        Nat.mul_le_mul_left _ (nodeTimeBound_mono hr_le_M)
      have h5 : 5 ^ k ≤ 5 ^ M := Nat.pow_le_pow_right (by omega) hk_le_M
      have ha_k : alphaBound k ≤ alphaBound M := alphaBound_mono hk_le_M
      have hc_k : compatCheckCost k ≤ compatCheckCost M := compatCheckCost_mono hk_le_M
      have hcur : 4 * 5 ^ k * (k + 1) + 2 + (alphaBound k * compatCheckCost k + 2) +
          alphaBound M * (instanceTimeBound M + 1) ≤ nodeTimeBound M := by
        unfold nodeTimeBound
        have hm1 : 4 * 5 ^ k * (k + 1) ≤ 4 * 5 ^ M * (M + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 h5) (Nat.add_le_add_right hk_le_M 1)
        have hm2 := Nat.mul_le_mul ha_k hc_k
        nlinarith
      have htime_eq : (dpSubtreeM (.join hl hr in3) out3).time =
          4 * 5 ^ k * (k + 1) + 2 +
            ((dpSubtreeM hl outL).time +
              ((dpSubtreeM hr outR).time +
                (alphaBound k * compatCheckCost k + 2 +
                  ((buildTableM (validEMDDataList in3 out3)
                    (solveJoinInstanceM in2L in2SL in2R in2SR hbag valL valR tabL tabR)).time
                    + 0)))) := by
        simp only [dpSubtreeM, addTime_time, timeM_bind_time, timeM_pure_time, dite_eq_left hbag]
        rfl
      rw [htime_eq, NiceCliqueTree.size_join]
      have hdist : (l.size + r.size + 1) * nodeTimeBound M =
          l.size * nodeTimeBound M + r.size * nodeTimeBound M + nodeTimeBound M := by ring
      change _ ≤ (l.size + r.size + 1) * nodeTimeBound M
      omega

/-- Computable per-node complexity factor `f_IMD(ω)` for **Corollary `complexiteIMD`**
(`arXiv:2303.10646`, `main.tex:806-812`). -/
@[expose, nolint defsWithUnderscore]
def imdNodeFactor (ω : ℕ) : ℕ :=
  insideStepCost ω + nodeTimeBound ω + alphaBound 1 + 2

theorem imdNodeFactor_mono {ω₁ ω₂ : ℕ} (h : ω₁ ≤ ω₂) :
    imdNodeFactor ω₁ ≤ imdNodeFactor ω₂ := by
  unfold imdNodeFactor
  have h1 := insideStepCost_mono h
  have h2 := nodeTimeBound_mono h
  omega

/-- **Algorithm `IMD` (`arXiv:2303.10646`, Section 3.3, `main.tex:767-773`)**: given a nice clique
tree `T` rooted at `{r}`, computes the minimum size of a resolving set containing `r` in time
`O(T.size * f(ω))` via bottom-up `insideDist3` caching and bottom-up EMD dynamic programming. -/
@[expose, nolint defsWithUnderscore]
def imdAlgorithmM (T : NiceCliqueTree V) (r : V) : TimeM ℕ ℕ :=
  TimeM.bind (buildInsideCacheM T) fun ic ↦
    TimeM.bind (dpSubtreeM ic ∅) fun res ↦
      addTime (alphaBound 1 + 1)
        (TimeM.pure (lookupTable res.2 (rootEMDInstance (T := T) (r := r))).toNat)

/-- **Correctness and Corollary `complexiteIMD` (`arXiv:2303.10646`, `main.tex:770, 806-812`)**:
on any valid nice clique tree `T` of a finite connected graph `G` rooted at `{r}`, `imdAlgorithmM`
outputs `minResolvingContaining G r` in time at most `T.size * imdNodeFactor G.cliqueNum` (and
hence `≤ T.size ^ 2 + T.size * imdNodeFactor G.cliqueNum`). -/
theorem imdAlgorithmM_spec [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {T : NiceCliqueTree V} {r : V} (hT : T.IsNiceCliqueTreeRootedAt G r) :
    (imdAlgorithmM T r).ret = minResolvingContaining G r ∧
      (imdAlgorithmM T r).time ≤ T.size * imdNodeFactor G.cliqueNum := by
  have hSpec : SubtreeSpec G T := hT.1.subtreeSpec
  obtain ⟨hic, hic_time⟩ := buildInsideCacheM_spec T
  have hout0 : IsOutsideDist3 G T ∅ := isOutsideDist3_root hT.1
  obtain ⟨_, htab, hdp_time⟩ := dpSubtreeM_spec hG (buildInsideCacheM T).ret hSpec hic hout0
  obtain ⟨hval_root, hemd_root⟩ := emdDim_root_eq_minResolvingContaining hG hT
  constructor
  · simp only [imdAlgorithmM, timeM_bind_ret, addTime_ret, timeM_pure_ret]
    rw [htab _ hval_root, hemd_root, ENat.toNat_natCast]
  · simp only [imdAlgorithmM, timeM_bind_time, addTime_time, timeM_pure_time]
    have hω : maxBagCard T ≤ G.cliqueNum := maxBagCard_le_cliqueNum hT.1.1
    have h1 : T.size * insideStepCost (maxBagCard T) ≤ T.size * insideStepCost G.cliqueNum :=
      Nat.mul_le_mul_left _ (insideStepCost_mono hω)
    have h2 : T.size * nodeTimeBound (maxBagCard T) ≤ T.size * nodeTimeBound G.cliqueNum :=
      Nat.mul_le_mul_left _ (nodeTimeBound_mono hω)
    have hsz : 1 ≤ T.size := T.size_pos
    have hdist : T.size * imdNodeFactor G.cliqueNum =
        T.size * insideStepCost G.cliqueNum + T.size * nodeTimeBound G.cliqueNum +
          T.size * (alphaBound 1 + 2) := by unfold imdNodeFactor; ring
    have hroot_le : alphaBound 1 + 1 ≤ T.size * (alphaBound 1 + 2) := by nlinarith
    omega

end IMDAlgorithm

/-! ### Lemma `multi` and Theorem `thm:main` (`arXiv:2303.10646`, Section 4) -/

section MainTheorem

/-- **Lemma `multi` (`arXiv:2303.10646`, `main.tex:779-785`, nontrivial graphs)**: on every finite
connected graph `G` with at least two vertices (`[Nontrivial V]`), the metric dimension equals the
minimum over all vertices `r` of `minResolvingContaining G r`. (On `K₁`, `metricDim = 0 ≠ 1`; see
`Counterexamples.lean`.) -/
theorem metricDim_eq_sInf_minResolvingContaining {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.metricDim = sInf {k : ℕ | ∃ r : V, minResolvingContaining G r = k} := by
  have := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ r : V, minResolvingContaining G r = k}.Nonempty := by
    obtain ⟨r⟩ := hG.nonempty
    exact ⟨minResolvingContaining G r, r, rfl⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro k ⟨r, rfl⟩
    have hset_ne :
        {m : ℕ | ∃ S : Finset V, S.card = m ∧ r ∈ S ∧ G.IsMetricGenerator (S : Set V)}.Nonempty :=
      ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, Finset.mem_univ r,
        by simpa using G.isMetricGenerator_univ⟩
    obtain ⟨S, hScard, -, hSgen⟩ := Nat.sInf_mem hset_ne
    rw [minResolvingContaining_eq_sInf, ← hScard]
    exact G.metricDim_le_of_isMetricGenerator hSgen
  · obtain ⟨S, hScard, hSgen⟩ := G.exists_finset_card_eq_metricDim
    have hpos : 1 ≤ G.metricDim := G.one_le_metricDim_of_nontrivial
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hSne
    have hle_min : minResolvingContaining G r ≤ S.card :=
      Nat.sInf_le ⟨S, rfl, hr, hSgen⟩
    have hle_inf : sInf {k : ℕ | ∃ v : V, minResolvingContaining G v = k} ≤
        minResolvingContaining G r := Nat.sInf_le ⟨r, rfl⟩
    omega

/-- Computable FPT factor `f_clique(ω)` for **Theorem `thm:main`** parameterized by clique number
`ω = G.cliqueNum`. -/
@[expose, nolint defsWithUnderscore]
def mainFPTClique (ω : ℕ) : ℕ :=
  3 * ω * imdNodeFactor ω

/-- Computable FPT factor `f_tw(tw)` for **Theorem `thm:main`** parameterized by treewidth
`tw = G.treewidth`. -/
@[expose, nolint defsWithUnderscore]
def mainFPTTreewidth (tw : ℕ) : ℕ :=
  mainFPTClique (tw + 1)

/-- Per-root step of `metricDimensionChordalM`: builds a nice clique tree rooted at `{r}` and runs
`imdAlgorithmM`. -/
@[expose, nolint defsWithUnderscore]
def metricDimensionChordalStep {V : Type*} [Fintype V] [LinearOrder V]
    (σ : Fin (Fintype.card V) ≃ V) (adj : Fin (Fintype.card V) → List (Fin (Fintype.card V)))
    (bag : Fin (Fintype.card V) → Finset V) (r : V) : TimeM ℕ ℕ :=
  TimeM.bind (buildNiceCliqueTreeAtM σ adj bag r) fun T ↦ imdAlgorithmM T r

/-- **Main FPT algorithm (`arXiv:2303.10646`, Theorem `thm:main`)**: computes the exact metric
dimension of any finite connected chordal graph `G` in `TimeM ℕ` time
`O(n^3 + n^2 * f(tw))`. Handles `|V| ≤ 1` in `O(1)` (returning `0`), and for `|V| ≥ 2` computes a
PEO once (`buildPEOM`), precomputes the PEO clique tree once (`precomputePEOTreeM`), and runs
`buildNiceCliqueTreeAtM` + `imdAlgorithmM` for each vertex `r : V`. -/
@[expose, nolint defsWithUnderscore]
def metricDimensionChordalM {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : TimeM ℕ ℕ :=
  if Fintype.card V ≤ 1 then
    addTime 1 (TimeM.pure 0)
  else
    TimeM.bind (buildPEOM G) fun σ ↦
      TimeM.bind (precomputePEOTreeM G σ) fun p ↦
        minNatListM (metricDimensionChordalStep σ p.1 p.2)
          ((Finset.univ : Finset V).sort (· ≤ ·))

/-- **Main FPT decision algorithm (`arXiv:2303.10646`, Theorem `thm:main`, `main.tex:128-130`)**:
decides whether `G.metricDim ≤ k` on any finite connected chordal graph `G` in `TimeM ℕ` time
`O(n^3 + n^2 * f(tw))`. -/
@[expose, nolint defsWithUnderscore]
def decideMetricDimensionChordalM {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : TimeM ℕ Bool :=
  TimeM.bind (metricDimensionChordalM G) fun d ↦
    addTime 1 (TimeM.pure (decide (d ≤ k)))

private lemma metricDimensionChordalStep_spec {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {σ : Fin (Fintype.card V) ≃ V} (hpeo : G.IsPerfectElimination σ) (r : V) :
    (metricDimensionChordalStep σ (peoAdj G σ) (peoBag G σ) r).ret =
        minResolvingContaining G r ∧
      (metricDimensionChordalStep σ (peoAdj G σ) (peoBag G σ) r).time ≤
        11 * (Fintype.card V ^ 2 + 1) + Fintype.card V * mainFPTClique G.cliqueNum := by
  obtain ⟨hT_eq, hT_time⟩ := buildNiceCliqueTreeAtM_spec hconn hpeo r
  obtain ⟨hT_root, hT_sz⟩ := niceCliqueTreeOfPEO_spec hconn hpeo r
  obtain ⟨himd_ret, himd_time⟩ := imdAlgorithmM_spec hconn hT_root
  refine ⟨?_, ?_⟩
  · rw [metricDimensionChordalStep, timeM_bind_ret, hT_eq, himd_ret]
  · rw [metricDimensionChordalStep, timeM_bind_time, hT_eq]
    have hmul : (niceCliqueTreeOfPEO G σ r).size * imdNodeFactor G.cliqueNum ≤
        3 * G.cliqueNum * Fintype.card V * imdNodeFactor G.cliqueNum :=
      Nat.mul_le_mul_right _ hT_sz
    have hring : 3 * G.cliqueNum * Fintype.card V * imdNodeFactor G.cliqueNum =
        Fintype.card V * mainFPTClique G.cliqueNum := by unfold mainFPTClique; ring
    omega

private lemma metricDimensionChordalM_unfold {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn1 : ¬ Fintype.card V ≤ 1) :
    (metricDimensionChordalM G).ret =
        (minNatListM (metricDimensionChordalStep (buildPEOM G).ret
          (peoAdj G (buildPEOM G).ret) (peoBag G (buildPEOM G).ret))
          ((Finset.univ : Finset V).sort (· ≤ ·))).ret ∧
      (metricDimensionChordalM G).time =
        (buildPEOM G).time + (3 * Fintype.card V * Fintype.card V + 1 +
          (minNatListM (metricDimensionChordalStep (buildPEOM G).ret
            (peoAdj G (buildPEOM G).ret) (peoBag G (buildPEOM G).ret))
            ((Finset.univ : Finset V).sort (· ≤ ·))).time) := by
  have hdef : metricDimensionChordalM G =
      TimeM.bind (buildPEOM G) fun σ ↦
        TimeM.bind (precomputePEOTreeM G σ) fun p ↦
          minNatListM (metricDimensionChordalStep σ p.1 p.2)
            ((Finset.univ : Finset V).sort (· ≤ ·)) := by
    unfold metricDimensionChordalM; simp only [hn1, ↓reduceIte]
  constructor
  · rw [hdef, timeM_bind_ret, timeM_bind_ret, precomputePEOTreeM_ret]
  · rw [hdef, timeM_bind_time, timeM_bind_time, precomputePEOTreeM_time, precomputePEOTreeM_ret]

/-- **Theorem `thm:main` (optimization form, `arXiv:2303.10646`, `main.tex:128-130, 815-822`)**:
for every finite connected chordal graph `G` on `n` vertices with clique number `ω` and treewidth
`tw`, `metricDimensionChordalM G` returns `G.metricDim` in time at most
`40 * (n ^ 3 + n ^ 2 * mainFPTClique ω + 1)` (and equivalently
`40 * (n ^ 3 + n ^ 2 * mainFPTTreewidth tw + 1)`). -/
theorem metricDimensionChordalM_spec {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hchord : G.IsChordal) :
    (metricDimensionChordalM G).ret = G.metricDim ∧
      (metricDimensionChordalM G).time ≤
        40 * (Fintype.card V ^ 3 + Fintype.card V ^ 2 * mainFPTClique G.cliqueNum + 1) ∧
      (metricDimensionChordalM G).time ≤
        40 * (Fintype.card V ^ 3 + Fintype.card V ^ 2 * mainFPTTreewidth G.treewidth + 1) := by
  have hω_eq : G.cliqueNum = G.treewidth + 1 := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hω_pos : 1 ≤ G.cliqueNum := by
      have hcl : G.IsClique (({v₀} : Finset V) : Set V) := by simp
      simpa using hcl.card_le_cliqueNum
    have htw := treewidth_eq_cliqueNum_sub_one_of_isChordal hchord
    omega
  have hf_eq : mainFPTTreewidth G.treewidth = mainFPTClique G.cliqueNum := by
    unfold mainFPTTreewidth; rw [hω_eq]
  by_cases hn1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    have hdim0 : G.metricDim = 0 := by
      have hgen : G.IsMetricGenerator ((∅ : Finset V) : Set V) := by
        intro x y hne; exact (hne (Subsingleton.elim x y)).elim
      exact Nat.eq_zero_of_le_zero (by simpa using G.metricDim_le_of_isMetricGenerator hgen)
    refine ⟨?_, ?_, ?_⟩
    · simp [metricDimensionChordalM, hn1, hdim0]
    · simp only [metricDimensionChordalM, hn1, ↓reduceIte, addTime_time, timeM_pure_time]; omega
    · simp only [metricDimensionChordalM, hn1, ↓reduceIte, addTime_time, timeM_pure_time]; omega
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨hpeo, hpeo_time⟩ := buildPEOM_spec (G := G) hchord
    obtain ⟨hret_eq, htime_eq⟩ := metricDimensionChordalM_unfold G hn1
    set n := Fintype.card V
    set verts := (Finset.univ : Finset V).sort (· ≤ ·)
    set step := metricDimensionChordalStep (buildPEOM G).ret
      (peoAdj G (buildPEOM G).ret) (peoBag G (buildPEOM G).ret)
    have hverts_len : verts.length = n := by
      simp [verts, n, Finset.length_sort]
    have hverts_ne : verts ≠ [] := by
      intro h; rw [h] at hverts_len; simp at hverts_len; omega
    have hverts_mem : ∀ r : V, r ∈ verts := fun r ↦
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ r)
    have hstep_spec : ∀ r : V,
        (step r).ret = minResolvingContaining G r ∧
          (step r).time ≤ 11 * (n ^ 2 + 1) + n * mainFPTClique G.cliqueNum := fun r ↦
      metricDimensionChordalStep_spec hconn hpeo r
    have hcorrect : (metricDimensionChordalM G).ret = G.metricDim := by
      rw [hret_eq, metricDim_eq_sInf_minResolvingContaining hconn]
      apply le_antisymm
      · obtain ⟨r₀⟩ := hconn.nonempty
        refine le_csInf ⟨minResolvingContaining G r₀, r₀, rfl⟩ ?_
        rintro k ⟨r, rfl⟩
        rw [← (hstep_spec r).1]
        exact minNatListM_ret_le (hverts_mem r)
      · obtain ⟨r, _, hreq⟩ := exists_minNatListM_ret_eq (step := step) hverts_ne
        rw [hreq, (hstep_spec r).1]
        exact Nat.sInf_le ⟨r, rfl⟩
    have htime_clique : (metricDimensionChordalM G).time ≤
        40 * (n ^ 3 + n ^ 2 * mainFPTClique G.cliqueNum + 1) := by
      have hmin_time := minNatListM_time_le (xs := verts) (step := step)
        (B := 11 * (n ^ 2 + 1) + n * mainFPTClique G.cliqueNum)
        (fun r _ ↦ (hstep_spec r).2)
      rw [hverts_len] at hmin_time
      have hn_pos : 1 ≤ n := by omega
      have hsq : n ^ 2 ≤ n ^ 3 := by
        calc n ^ 2 = n ^ 2 * 1 := by ring
          _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn_pos
          _ = n ^ 3 := by ring
      have hlin : n ≤ n ^ 3 := by
        calc n = n * 1 := by ring
          _ ≤ n * n := Nat.mul_le_mul_left _ hn_pos
          _ = n ^ 2 := by ring
          _ ≤ n ^ 3 := hsq
      have hmin_expand : n * (11 * (n ^ 2 + 1) + n * mainFPTClique G.cliqueNum + 1) =
          11 * n ^ 3 + 12 * n + n ^ 2 * mainFPTClique G.cliqueNum := by ring
      have hpre : 3 * n * n = 3 * n ^ 2 := by ring
      have hpeo_time' : (buildPEOM G).time ≤ 8 * (n ^ 3 + 1) := hpeo_time
      have htime_eq' : (metricDimensionChordalM G).time =
          (buildPEOM G).time + (3 * n * n + 1 + (minNatListM step verts).time) := htime_eq
      rw [htime_eq']
      omega
    exact ⟨hcorrect, htime_clique, hf_eq ▸ htime_clique⟩

/-- **Theorem `thm:main` (`arXiv:2303.10646`, `main.tex:128-130`)**: `Metric Dimension` is FPT
parameterized by treewidth on chordal graphs — `decideMetricDimensionChordalM G k` decides
`G.metricDim ≤ k` in time `O(n^3 + n^2 * f(tw))` (equivalently `O(n^3 + n^2 * f(ω))`). -/
theorem decideMetricDimensionChordalM_spec {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hchord : G.IsChordal)
    (k : ℕ) :
    ((decideMetricDimensionChordalM G k).ret = true ↔ G.metricDim ≤ k) ∧
      (decideMetricDimensionChordalM G k).time ≤
        41 * (Fintype.card V ^ 3 + Fintype.card V ^ 2 * mainFPTClique G.cliqueNum + 1) ∧
      (decideMetricDimensionChordalM G k).time ≤
        41 * (Fintype.card V ^ 3 + Fintype.card V ^ 2 * mainFPTTreewidth G.treewidth + 1) := by
  obtain ⟨hret, ht1, ht2⟩ := metricDimensionChordalM_spec hconn hchord
  refine ⟨?_, ?_, ?_⟩
  · simp [decideMetricDimensionChordalM, hret]
  · simp only [decideMetricDimensionChordalM, timeM_bind_time, addTime_time, timeM_pure_time]
    omega
  · simp only [decideMetricDimensionChordalM, timeM_bind_time, addTime_time, timeM_pure_time]
    omega

end MainTheorem

end Papers.arxiv_2303_10646
