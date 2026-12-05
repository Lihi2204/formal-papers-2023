module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2303_02390.Tomita
public import Papers.arxiv_2303_02390.Tsukiyama

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost-Tracked `DoubleScan` (`TimeM ℕ`), Lemma 6, and
Repaired Lemma 7

Establishes the time-complexity theorems for the `DoubleScan` procedure (`main.tex:226-293,
315-338`) inside `Cslib.Algorithms.Lean.TimeM ℕ` unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Lemma 6 (`\label{exp}`, `main.tex:315-324`)**: `lemma_exp_doubleScan_tomita_time`, proving
  `((doubleScanTimeM G σ i us ord tomitaEnumerator).time : ℝ) ≤ 30 * (c + 1) ^ 2 * 3 ^ (c / 3) * n`.
- **Recursive `DoubleScan` sum bound**: `sum_doubleScan_tomita_time_le`, summing Lemma 6 across
  all `n` recursive steps to `O(poly(c) * 3 ^ (c / 3) * n ^ 2)`.
- **Repaired Lemma 7 (`\label{lemsens}`, `main.tex:328-338`)**:
  `lemma_sens_doubleScan_tsukiyama_time_union` and `lemma_sens_doubleScan_tsukiyama_time_induced`,
  proving `(doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time ≤`
  `5 * (c + 1) ^ 3 * n * α_i + 4 * n` for both graph-union and induced-subgraph interpretations
  of `G_{v_i}`.
- **Lower bound**: `sum_beta_le_doubleScanTimeM_time`, used in `RefutationsAsymptotic.lean` to
  refute Lemma 7's literal statement (which drops the factor `n` on `α_i`).
-/

public section

namespace Papers.arxiv_2303_02390

open Cslib.Algorithms.Lean

section DoubleScanComplexity

/-- A verified maximal clique enumerator on finite `Fin m` graphs in `TimeM ℕ`. -/
structure CliqueEnumerator where
  /-- Enumeration procedure taking a graph on `Fin m` and returning a timed list of maximal
  cliques. -/
  run : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    TimeM ℕ (List (Finset (Fin m)))
  /-- The output list is duplicate-free. -/
  nodup : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj], (run H).ret.Nodup
  /-- The output finset equals `H.maximalCliquesFinset`. -/
  toFinset_eq : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    (run H).ret.toFinset = H.maximalCliquesFinset

/-- Tomita–Tanaka–Takahashi (2006) packaged as a `CliqueEnumerator`. -/
def tomitaEnumerator : CliqueEnumerator where
  run := @tomitaEnum
  nodup H _ := (tomitaEnum_correct H).1
  toFinset_eq H _ := (tomitaEnum_correct H).2

/-- Tsukiyama–Ide–Ariyoshi–Shirakawa (1977) packaged as a `CliqueEnumerator`. -/
def tsukiyamaEnumerator : CliqueEnumerator where
  run := @tsukiyamaEnum
  nodup H _ := (tsukiyamaEnum_correct H).1
  toFinset_eq H _ := (tsukiyamaEnum_correct H).2

/-- Canonical `j`-th vertex of `S` in increasing `ord`-order. -/
private def finsetSortedVert {V : Type*} {n : ℕ} (ord : V ≃ Fin n) (S : Finset V)
    (j : Fin S.card) : V :=
  (sortFinset ord S)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (length_sortFinset ord S).symm)

/-- Induced subgraph on `S` transported to `Fin S.card` via `finsetSortedVert`. -/
private def finsetInducedFinGraph {V : Type*} {n : ℕ} (ord : V ≃ Fin n)
    (G : SimpleGraph V) (S : Finset V) : SimpleGraph (Fin S.card) where
  Adj a b := G.Adj (finsetSortedVert ord S a) (finsetSortedVert ord S b)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ G.loopless.irrefl (finsetSortedVert ord S a) h⟩

/-- Decidability of adjacency for `finsetInducedFinGraph`. -/
private instance instDecidableRelFinsetInducedFinGraph {V : Type*} {n : ℕ} (ord : V ≃ Fin n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (finsetInducedFinGraph ord G S).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj (finsetSortedVert ord S a)
    (finsetSortedVert ord S b)))

/-- Enumerate maximal cliques of `G[S]` by transporting `S` along its canonical sorted `Fin S.card`
indexing and running `E.run`. -/
def enumOnFinset {V : Type*} [DecidableEq V] {n : ℕ} (ord : V ≃ Fin n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : CliqueEnumerator) (S : Finset V) :
    TimeM ℕ (List (Finset V)) :=
  let r := E.run (finsetInducedFinGraph ord G S)
  ⟨r.ret.map fun C ↦ C.image (finsetSortedVert ord S), r.time⟩

/-- `finsetInducedFinGraph ord G S` is isomorphic to `G.induce (S : Set V)`. -/
private lemma finsetInducedFinGraph_iso {V : Type*} {n : ℕ} (ord : V ≃ Fin n)
    (G : SimpleGraph V) (S : Finset V) :
    Nonempty (finsetInducedFinGraph ord G S ≃g G.induce (S : Set V)) := by
  have hnd : (sortFinset ord S).Nodup :=
    (pairwise_lt_sortFinset ord S).imp
      (fun {a b} (h : ord a < ord b) (heq : a = b) ↦ lt_irrefl _ (heq ▸ h))
  have hinj : Function.Injective (finsetSortedVert ord S) := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  have hmem : ∀ j : Fin S.card, finsetSortedVert ord S j ∈ (S : Set V) := fun j ↦
    (mem_sortFinset_iff ord S).mp (List.getElem_mem _)
  let g : Fin S.card → (S : Set V) := fun j ↦ ⟨finsetSortedVert ord S j, hmem j⟩
  have hginj : Function.Injective g := fun a b h ↦ hinj (congrArg Subtype.val h)
  let _ : Fintype (S : Set V) := Finset.fintypeCoeSort S
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, by simp⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hbij
           map_rel_iff' := Iff.rfl }⟩

/-- Timed forward scan loop of `DoubleScan` (`main.tex:241-255`), charging `1` tick per `u` plus
`E.run` on `G[N_H(u)]` plus `(K.card + 1) ^ 2` per clique for sorting and prefix-tree updates. -/
def doubleScanForwardTimeM {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (ord : V ≃ Fin n)
    (E : CliqueEnumerator) :
    List V → Finset (List V) → TimeM ℕ (Finset (List V))
  | [], Tstart => pure Tstart
  | u :: us, Tstart => do
    TimeM.tick 1
    let cs ← enumOnFinset ord G E (stepWedgeNeighbors G σ i u)
    let T1 ← cs.foldlM (fun T K ↦ do
      TimeM.tick ((K.card + 1) ^ 2)
      pure (trieInsertForward T (sortFinset ord K))) Tstart
    doubleScanForwardTimeM G σ i ord E us T1

/-- Timed reverse scan loop of `DoubleScan` (`main.tex:257-271`), charging `1` tick per `u` plus
`E.run` on `G[N_H(u)]` plus `(K.card + 1) ^ 2` per clique for reverse sorting, `T_end` insertion,
and prefix flagging into `T_check`. -/
def doubleScanReverseTimeM {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (ord : V ≃ Fin n)
    (E : CliqueEnumerator) :
    List V → Finset (List V) × Finset (List V) →
      TimeM ℕ (Finset (List V) × Finset (List V))
  | [], st => pure st
  | u :: us, st => do
    TimeM.tick 1
    let cs ← enumOnFinset ord G E (stepWedgeNeighbors G σ i u)
    let st1 ← cs.foldlM (fun s K ↦ do
      TimeM.tick ((K.card + 1) ^ 2)
      pure (trieInsertReverse s (sortFinset (revOrd ord) K))) st
    doubleScanReverseTimeM G σ i ord E us st1

/-- Full cost-tracked `DoubleScan` procedure (`main.tex:237-285`) in `TimeM ℕ`, charging the
forward scan, the reverse scan, and the `T_check` removal pass. -/
def doubleScanTimeM {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (us : List V) (ord : V ≃ Fin n) (E : CliqueEnumerator) :
    TimeM ℕ (Finset (Finset V)) := do
  let Tstart0 ← doubleScanForwardTimeM G σ i ord E us ∅
  let (_, Tcheck) ← doubleScanReverseTimeM G σ i ord E us.reverse (∅, ∅)
  let removalCost := Tcheck.sum (fun w ↦ w.length + 1)
  TimeM.tick removalCost
  let TstartFinal := Tstart0 \ Tcheck
  pure ((trieLeaves TstartFinal).image List.toFinset)

/-- Helper: return value of `List.foldlM` with per-item tick cost equals pure `List.foldl`. -/
private lemma foldlM_tick_ret_eq {α β : Type*} (l : List α) (init : β) (cost : α → ℕ)
    (step : β → α → β) :
    (l.foldlM (m := TimeM ℕ) (fun acc a ↦ do TimeM.tick (cost a); pure (step acc a)) init).ret =
      l.foldl step init := by
  induction l generalizing init with
  | nil => simp [TimeM.ret_pure]
  | cons a tl ih =>
    simp only [List.foldlM_cons, List.foldl_cons, TimeM.ret_bind, TimeM.ret_pure]
    exact ih (step init a)

/-- Return value of `doubleScanForwardTimeM` equals pure `foldl trieInsertForward`. -/
private lemma doubleScanForwardTimeM_ret {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (ord : V ≃ Fin n)
    (E : CliqueEnumerator) (us : List V) (T : Finset (List V)) :
    (doubleScanForwardTimeM G σ i ord E us T).ret =
      (us.flatMap fun u ↦
        ((enumOnFinset ord G E (stepWedgeNeighbors G σ i u)).ret).map (sortFinset ord)).foldl
        trieInsertForward T := by
  induction us generalizing T with
  | nil => simp [doubleScanForwardTimeM, TimeM.ret_pure]
  | cons u tl ih =>
    simp only [doubleScanForwardTimeM, List.flatMap_cons, List.foldl_append, TimeM.ret_bind]
    rw [ih, foldlM_tick_ret_eq, List.foldl_map]

/-- Return value of `doubleScanReverseTimeM` equals pure `foldl trieInsertReverse`. -/
private lemma doubleScanReverseTimeM_ret {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (ord : V ≃ Fin n)
    (E : CliqueEnumerator) (us : List V) (st : Finset (List V) × Finset (List V)) :
    (doubleScanReverseTimeM G σ i ord E us st).ret =
      (us.flatMap fun u ↦
        ((enumOnFinset ord G E (stepWedgeNeighbors G σ i u)).ret).map
          (sortFinset (revOrd ord))).foldl
        trieInsertReverse st := by
  induction us generalizing st with
  | nil => simp [doubleScanReverseTimeM, TimeM.ret_pure]
  | cons u tl ih =>
    simp only [doubleScanReverseTimeM, List.flatMap_cons, List.foldl_append, TimeM.ret_bind]
    rw [ih, foldlM_tick_ret_eq, List.foldl_map]

/-- Functional equivalence between the cost-tracked `doubleScanTimeM` and the pure `doubleScanExec`
specification: `doubleScanTimeM` returns the exact same set of candidate cliques. -/
theorem doubleScanTimeM_ret_eq_doubleScanExec {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (us : List V) (ord : V ≃ Fin n) (E : CliqueEnumerator) :
    (doubleScanTimeM G σ i us ord E).ret =
      doubleScanExec
        (fun u ↦ (enumOnFinset ord G E (stepWedgeNeighbors G σ i u)).ret) us ord := by
  rw [doubleScanExec_eq_image_trieLeaves]
  simp only [doubleScanTimeM, TimeM.ret_bind, TimeM.ret_pure,
    doubleScanForwardTimeM_ret, doubleScanReverseTimeM_ret]

/-- Helper: time of `List.foldlM` with per-item tick cost. -/
private lemma foldlM_tick_time_eq {α β : Type*} (l : List α) (init : β) (cost : α → ℕ)
    (step : β → α → β) :
    (l.foldlM (m := TimeM ℕ) (fun acc a ↦ do TimeM.tick (cost a); pure (step acc a)) init).time =
      (l.map cost).sum := by
  induction l generalizing init with
  | nil => simp [TimeM.time_pure]
  | cons a tl ih =>
    simp only [List.foldlM_cons, List.map_cons, List.sum_cons, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, TimeM.ret_bind, TimeM.ret_pure]
    rw [ih]

/-- Helper: cumulative length sum of `T_check` across a reverse-scan `foldlM`. -/
private lemma foldlM_trieInsertReverse_sum_le {V : Type*} [DecidableEq V] {n : ℕ}
    (ord : V ≃ Fin n) (cs : List (Finset V)) (st : Finset (List V) × Finset (List V)) {c : ℕ}
    (hcard : ∀ K ∈ cs, K.card ≤ c) :
    ((cs.foldlM (m := TimeM ℕ) (fun s K ↦ do
      TimeM.tick ((K.card + 1) ^ 2)
      pure (trieInsertReverse s (sortFinset (revOrd ord) K))) st).ret.2).sum (fun w ↦ w.length + 1)
    ≤ st.2.sum (fun w ↦ w.length + 1) + cs.length * ((c + 1) ^ 2) := by
  induction cs generalizing st with
  | nil => simp
  | cons K tl ih =>
    simp only [List.foldlM_cons, List.length_cons, TimeM.ret_bind, TimeM.ret_pure]
    have hKle : K.card ≤ c := hcard K List.mem_cons_self
    have htl : ∀ K' ∈ tl, K'.card ≤ c := fun K' h ↦ hcard K' (List.mem_cons_of_mem K h)
    have hstep := trieInsertReverse_snd_sum_le st (sortFinset (revOrd ord) K)
    have hsq : ((sortFinset (revOrd ord) K).length + 1) ^ 2 ≤ (c + 1) ^ 2 := by
      rw [length_sortFinset]
      nlinarith
    have hih := ih (trieInsertReverse st (sortFinset (revOrd ord) K)) htl
    have hring : (tl.length + 1) * (c + 1) ^ 2 = (c + 1) ^ 2 + tl.length * (c + 1) ^ 2 := by ring
    omega

/-- Per-subgraph properties of `enumOnFinset`: output length equals
`(G.induce (S : Set V)).maximalCliquesFinset.card` and every emitted clique has size `≤ S.card`. -/
private lemma enumOnFinset_len_and_card {V : Type*} [DecidableEq V] {n : ℕ} (ord : V ≃ Fin n)
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : CliqueEnumerator) (S : Finset V) :
    let _ : Fintype (S : Set V) := Finset.fintypeCoeSort S
    (enumOnFinset ord G E S).ret.length = (G.induce (S : Set V)).maximalCliquesFinset.card ∧
    ∀ K ∈ (enumOnFinset ord G E S).ret, K.card ≤ S.card := by
  let _ : Fintype (S : Set V) := Finset.fintypeCoeSort S
  simp only [enumOnFinset, List.length_map]
  obtain ⟨iso⟩ := finsetInducedFinGraph_iso ord G S
  set H := finsetInducedFinGraph ord G S
  constructor
  · have h1 : (E.run H).ret.length = H.maximalCliquesFinset.card := by
      rw [← E.toFinset_eq H, List.toFinset_card_of_nodup (E.nodup H)]
    have h2 : H.maximalCliquesFinset.card = (G.induce (S : Set V)).maximalCliquesFinset.card := by
      have hmap := SimpleGraph.Iso.maximalCliquesFinset_map iso
      rw [← hmap, Finset.card_map]
    exact h1.trans h2
  · intro K hK
    rcases List.mem_map.mp hK with ⟨C, _, rfl⟩
    calc (C.image (finsetSortedVert ord S)).card ≤ C.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin S.card)).card := Finset.card_le_univ C
      _ = S.card := Fintype.card_fin S.card

/-- **Lemma 6 (`\label{exp}`, `main.tex:315-324`)**: using the Tomita–Tanaka–Takahashi maximal
clique enumerator (`tomitaEnumerator`), `doubleScanTimeM` runs in time
`O(poly(c) * 3 ^ (c / 3) * n)` (explicitly `≤ 30 * (c + 1) ^ 2 * 3 ^ (c / 3) * n`) at every
recursive step `i` of a weakly `c`-closed ordering `σ`. -/
theorem lemma_exp_doubleScan_tomita_time {V : Type*} [DecidableEq V] {n c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (hσ : IsWeaklyCClosedOrdering G c σ)
    (us : List V) (hus_nd : us.Nodup) (hus_eq : us.toFinset = stepNonNeighbors G σ i)
    (ord : V ≃ Fin n) :
    ((doubleScanTimeM G σ i us ord tomitaEnumerator).time : ℝ) ≤
      30 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) * (n : ℝ) := by
  have hus_mem : ∀ u ∈ us, u ∈ stepNonNeighbors G σ i :=
    fun u hu ↦ hus_eq ▸ List.mem_toFinset.mpr hu
  have hus_len : us.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hus_nd, hus_eq]
    exact card_stepNonNeighbors_le G σ i
  have hper_u : ∀ u ∈ stepNonNeighbors G σ i,
      ((enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).time : ℝ) ≤
        12 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) ∧
      ((enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).ret.length : ℝ) ≤
        (3 : ℝ) ^ ((c : ℝ) / 3) ∧
      ∀ K ∈ (enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).ret,
        K.card ≤ c := by
    intro u hu
    have hlt : (stepWedgeNeighbors G σ i u).card < c := card_stepWedgeNeighbors_lt hσ i hu
    have hle : (stepWedgeNeighbors G σ i u).card ≤ c := Nat.le_of_lt hlt
    have hspec := enumOnFinset_len_and_card ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)
    refine ⟨?_, ?_, fun K hK ↦ (hspec.2 K hK).trans hle⟩
    · simp only [enumOnFinset, tomitaEnumerator]
      calc ((tomitaEnum _).time : ℝ)
          ≤ 12 * (((stepWedgeNeighbors G σ i u).card + 1 : ℕ) : ℝ) ^ 2 *
              (3 : ℝ) ^ (((stepWedgeNeighbors G σ i u).card : ℝ) / 3) := tomitaEnum_time_le _
        _ ≤ 12 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by
            have hle1 : (((stepWedgeNeighbors G σ i u).card + 1 : ℕ) : ℝ) ≤
                ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hle
            have hle2 : ((stepWedgeNeighbors G σ i u).card : ℝ) / 3 ≤ (c : ℝ) / 3 := by
              have : ((stepWedgeNeighbors G σ i u).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
              linarith
            refine mul_le_mul (by gcongr)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle2)
              (by positivity) (by positivity)
    · rw [hspec.1]
      let _ : Fintype (stepWedgeNeighbors G σ i u : Set V) := Finset.fintypeCoeSort _
      calc (((G.induce (stepWedgeNeighbors G σ i u : Set V)).maximalCliquesFinset.card : ℝ))
          ≤ (3 : ℝ) ^ ((Fintype.card (stepWedgeNeighbors G σ i u : Set V) : ℝ) / 3) :=
            card_maximalCliquesFinset_le_moonMoser _
        _ = (3 : ℝ) ^ (((stepWedgeNeighbors G σ i u).card : ℝ) / 3) := by simp
        _ ≤ (3 : ℝ) ^ ((c : ℝ) / 3) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : ((stepWedgeNeighbors G σ i u).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
            linarith
  have hfwd : ∀ (l : List V) (T : Finset (List V)),
      (∀ u ∈ l, u ∈ stepNonNeighbors G σ i) →
      ((doubleScanForwardTimeM G σ i ord tomitaEnumerator l T).time : ℝ) ≤
        (l.length : ℝ) * (14 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3)) := by
    intro l
    induction l with
    | nil =>
      intro T _
      simp [doubleScanForwardTimeM, TimeM.time_pure]
    | cons u tl ih =>
      intro T hall
      have hu := hall u List.mem_cons_self
      have htl := fun w hw ↦ hall w (List.mem_cons_of_mem u hw)
      obtain ⟨ht_enum, hlen_enum, hcard_enum⟩ := hper_u u hu
      simp only [doubleScanForwardTimeM, TimeM.time_bind, TimeM.time_tick, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      have hfold_t := foldlM_tick_time_eq
        (enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).ret T
        (fun K ↦ (K.card + 1) ^ 2) (fun T' K ↦ trieInsertForward T' (sortFinset ord K))
      have hsum_le : ((((enumOnFinset ord G tomitaEnumerator
          (stepWedgeNeighbors G σ i u)).ret.map (fun K ↦ (K.card + 1) ^ 2)).sum : ℕ) : ℝ) ≤
          ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by
        have hnat : ((enumOnFinset ord G tomitaEnumerator
            (stepWedgeNeighbors G σ i u)).ret.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤
            (enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).ret.length *
              (c + 1) ^ 2 := by
          have hle_each : ∀ x ∈ (enumOnFinset ord G tomitaEnumerator
              (stepWedgeNeighbors G σ i u)).ret.map (fun K ↦ (K.card + 1) ^ 2),
              x ≤ (c + 1) ^ 2 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩
            have hKc := hcard_enum K hK
            nlinarith
          simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((c + 1) ^ 2) hle_each
        have hnatR : ((((enumOnFinset ord G tomitaEnumerator
            (stepWedgeNeighbors G σ i u)).ret.map (fun K ↦ (K.card + 1) ^ 2)).sum : ℕ) : ℝ) ≤
            ((enumOnFinset ord G tomitaEnumerator
              (stepWedgeNeighbors G σ i u)).ret.length : ℝ) * ((c + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast hnat
        have hnn : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have h1le : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by
        have h1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 (c + 1) (Nat.succ_pos c)
        have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ ((c : ℝ) / 3) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        nlinarith
      have hih := ih (((enumOnFinset ord G tomitaEnumerator
        (stepWedgeNeighbors G σ i u)).ret.foldlM (m := TimeM ℕ) (fun T' K ↦ do
          TimeM.tick ((K.card + 1) ^ 2)
          pure (trieInsertForward T' (sortFinset ord K))) T).ret) htl
      rw [hfold_t]
      push_cast at hsum_le h1le ht_enum hih ⊢
      linarith
  have hrev : ∀ (l : List V) (st : Finset (List V) × Finset (List V)),
      (∀ u ∈ l, u ∈ stepNonNeighbors G σ i) →
      ((doubleScanReverseTimeM G σ i ord tomitaEnumerator l st).time : ℝ) +
        (((doubleScanReverseTimeM G σ i ord tomitaEnumerator l st).ret.2.sum
          fun w ↦ w.length + 1) : ℝ) ≤
        ((st.2.sum fun w ↦ w.length + 1) : ℝ) +
        (l.length : ℝ) * (15 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3)) := by
    intro l
    induction l with
    | nil =>
      intro st _
      simp [doubleScanReverseTimeM, TimeM.time_pure, TimeM.ret_pure]
    | cons u tl ih =>
      intro st hall
      have hu := hall u List.mem_cons_self
      have htl := fun w hw ↦ hall w (List.mem_cons_of_mem u hw)
      obtain ⟨ht_enum, hlen_enum, hcard_enum⟩ := hper_u u hu
      simp only [doubleScanReverseTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      set cs := (enumOnFinset ord G tomitaEnumerator (stepWedgeNeighbors G σ i u)).ret
      have hfold_t := foldlM_tick_time_eq cs st
        (fun K ↦ (K.card + 1) ^ 2) (fun s K ↦ trieInsertReverse s (sortFinset (revOrd ord) K))
      have hfold_sum := foldlM_trieInsertReverse_sum_le ord cs st hcard_enum
      have hfold_sumR : (((cs.foldlM (m := TimeM ℕ) (fun s K ↦ do
            TimeM.tick ((K.card + 1) ^ 2)
            pure (trieInsertReverse s (sortFinset (revOrd ord) K))) st).ret.2.sum
            fun w ↦ w.length + 1) : ℝ) ≤
          ((st.2.sum fun w ↦ w.length + 1) : ℝ) +
          (cs.length : ℝ) * ((c + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hfold_sum
      have hsum_le : (((cs.map (fun K ↦ (K.card + 1) ^ 2)).sum : ℕ) : ℝ) ≤
          ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by
        have hnat : (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤ cs.length * (c + 1) ^ 2 := by
          have hle_each : ∀ x ∈ cs.map (fun K ↦ (K.card + 1) ^ 2), x ≤ (c + 1) ^ 2 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩
            have hKc := hcard_enum K hK
            nlinarith
          simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((c + 1) ^ 2) hle_each
        have hnatR : (((cs.map (fun K ↦ (K.card + 1) ^ 2)).sum : ℕ) : ℝ) ≤
            (cs.length : ℝ) * ((c + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        have hnn : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith
      have hnn : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hcs_sq : (cs.length : ℝ) * ((c + 1 : ℕ) : ℝ) ^ 2 ≤
          ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by nlinarith
      have h1le : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by
        have h1 : (1 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.one_le_pow 2 (c + 1) (Nat.succ_pos c)
        have h2 : (1 : ℝ) ≤ (3 : ℝ) ^ ((c : ℝ) / 3) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        nlinarith
      have hih := ih ((cs.foldlM (m := TimeM ℕ) (fun s K ↦ do
        TimeM.tick ((K.card + 1) ^ 2)
        pure (trieInsertReverse s (sortFinset (revOrd ord) K))) st).ret) htl
      rw [hfold_t]
      push_cast at hfold_sumR hsum_le hcs_sq h1le ht_enum hih ⊢
      linarith
  have h1 := hfwd us ∅ hus_mem
  have h2 := hrev us.reverse (∅, ∅) (fun u hu ↦ hus_mem u (List.mem_reverse.mp hu))
  simp only [doubleScanTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  simp only [List.length_reverse, Finset.sum_empty, zero_add] at h2
  have hus_lenR : (us.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hus_len
  have hcoeff_nn : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) := by positivity
  push_cast at h1 h2 hcoeff_nn ⊢
  nlinarith

/-- Sum of Lemma 6's `DoubleScan` cost across all `n` recursive steps:
`∑ i, time(DoubleScan_i) ≤ 30 * (c + 1) ^ 2 * 3 ^ (c / 3) * n ^ 2`.
(Note: bounds the total `DoubleScan` work only, not correctness of Algorithm 2.) -/
theorem sum_doubleScan_tomita_time_le {V : Type*} [DecidableEq V] {n c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (hσ : IsWeaklyCClosedOrdering G c σ)
    (us : Fin n → List V) (hus_nd : ∀ i, (us i).Nodup)
    (hus_eq : ∀ i, (us i).toFinset = stepNonNeighbors G σ i)
    (ord : Fin n → V ≃ Fin n) :
    (∑ i : Fin n, ((doubleScanTimeM G σ i (us i) (ord i) tomitaEnumerator).time : ℝ)) ≤
      30 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) * (n : ℝ) ^ 2 := by
  calc ∑ i : Fin n, ((doubleScanTimeM G σ i (us i) (ord i) tomitaEnumerator).time : ℝ)
      ≤ ∑ _i : Fin n, 30 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) * (n : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          lemma_exp_doubleScan_tomita_time G σ i hσ (us i) (hus_nd i) (hus_eq i) (ord i)
    _ = (n : ℝ) * (30 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) * (n : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 30 * ((c + 1 : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ ((c : ℝ) / 3) * (n : ℝ) ^ 2 := by ring

/-- Helper for repaired Lemma 7: total `doubleScanTimeM` time using `tsukiyamaEnumerator` bounded
directly in terms of `∑_{u ∈ A_i} |M(G[N_H(u)])|` and `|A_i|`. -/
theorem doubleScan_tsukiyama_time_le_sum_beta {V : Type*} [DecidableEq V] {n c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (hσ : IsWeaklyCClosedOrdering G c σ)
    (us : List V) (hus_nd : us.Nodup) (hus_eq : us.toFinset = stepNonNeighbors G σ i)
    (ord : V ≃ Fin n) :
    (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time ≤
      5 * (c + 1) ^ 3 * (∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card) +
        4 * (stepNonNeighbors G σ i).card := by
  have hus_mem : ∀ u ∈ us, u ∈ stepNonNeighbors G σ i :=
    fun u hu ↦ hus_eq ▸ List.mem_toFinset.mpr hu
  have hper_u : ∀ u ∈ stepNonNeighbors G σ i,
      (enumOnFinset ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)).time ≤
        1 + (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card ∧
      (enumOnFinset ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)).ret.length =
        (wedgeMaximalCliques G σ i u).card ∧
      ∀ K ∈ (enumOnFinset ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)).ret,
        K.card ≤ c := by
    intro u hu
    have hlt : (stepWedgeNeighbors G σ i u).card < c := card_stepWedgeNeighbors_lt hσ i hu
    have hle : (stepWedgeNeighbors G σ i u).card ≤ c := Nat.le_of_lt hlt
    have hspec := enumOnFinset_len_and_card ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)
    have hcard_eq : (enumOnFinset ord G tsukiyamaEnumerator
        (stepWedgeNeighbors G σ i u)).ret.length = (wedgeMaximalCliques G σ i u).card := by
      rw [hspec.1, card_wedgeMaximalCliques]
    refine ⟨?_, hcard_eq, fun K hK ↦ (hspec.2 K hK).trans hle⟩
    simp only [enumOnFinset, tsukiyamaEnumerator]
    obtain ⟨iso⟩ := finsetInducedFinGraph_iso ord G (stepWedgeNeighbors G σ i u)
    have hmc_eq :
        (finsetInducedFinGraph ord G (stepWedgeNeighbors G σ i u)).maximalCliquesFinset.card =
        (wedgeMaximalCliques G σ i u).card := by
      let _ : Fintype (stepWedgeNeighbors G σ i u : Set V) := Finset.fintypeCoeSort _
      rw [card_wedgeMaximalCliques]
      have hmap := SimpleGraph.Iso.maximalCliquesFinset_map iso
      dsimp only
      rw [← hmap, Finset.card_map]
    calc (tsukiyamaEnum _).time
        ≤ 1 + ((stepWedgeNeighbors G σ i u).card + 1) ^ 3 * _ := tsukiyamaEnum_time_le _
      _ = 1 + ((stepWedgeNeighbors G σ i u).card + 1) ^ 3 *
            (wedgeMaximalCliques G σ i u).card := by rw [hmc_eq]
      _ ≤ 1 + (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := by gcongr
  have hfwd : ∀ (l : List V) (T : Finset (List V)),
      (∀ u ∈ l, u ∈ stepNonNeighbors G σ i) →
      (doubleScanForwardTimeM G σ i ord tsukiyamaEnumerator l T).time ≤
        2 * (c + 1) ^ 3 * (l.map fun u ↦ (wedgeMaximalCliques G σ i u).card).sum +
          2 * l.length := by
    intro l
    induction l with
    | nil =>
      intro T _
      simp [doubleScanForwardTimeM, TimeM.time_pure]
    | cons u tl ih =>
      intro T hall
      have hu := hall u List.mem_cons_self
      have htl := fun w hw ↦ hall w (List.mem_cons_of_mem u hw)
      obtain ⟨ht_enum, hlen_enum, hcard_enum⟩ := hper_u u hu
      simp only [doubleScanForwardTimeM, TimeM.time_bind, TimeM.time_tick, List.map_cons,
        List.sum_cons, List.length_cons]
      set cs := (enumOnFinset ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)).ret
      have hfold_t := foldlM_tick_time_eq cs T
        (fun K ↦ (K.card + 1) ^ 2) (fun T' K ↦ trieInsertForward T' (sortFinset ord K))
      have hsum_le : (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤
          (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := by
        have hle_each : ∀ x ∈ cs.map (fun K ↦ (K.card + 1) ^ 2), x ≤ (c + 1) ^ 2 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩
          have := hcard_enum K hK
          nlinarith
        have h1 : (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤ cs.length * (c + 1) ^ 2 := by
          simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((c + 1) ^ 2) hle_each
        rw [hlen_enum] at h1
        have h2 : (c + 1) ^ 2 ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos c) (by omega)
        calc (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum
            ≤ (wedgeMaximalCliques G σ i u).card * (c + 1) ^ 2 := h1
          _ ≤ (wedgeMaximalCliques G σ i u).card * (c + 1) ^ 3 := Nat.mul_le_mul_left _ h2
          _ = (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := Nat.mul_comm _ _
      have hih := ih ((cs.foldlM (m := TimeM ℕ) (fun T' K ↦ do
        TimeM.tick ((K.card + 1) ^ 2)
        pure (trieInsertForward T' (sortFinset ord K))) T).ret) htl
      rw [hfold_t]
      linarith
  have hrev : ∀ (l : List V) (st : Finset (List V) × Finset (List V)),
      (∀ u ∈ l, u ∈ stepNonNeighbors G σ i) →
      (doubleScanReverseTimeM G σ i ord tsukiyamaEnumerator l st).time +
        ((doubleScanReverseTimeM G σ i ord tsukiyamaEnumerator l st).ret.2.sum
          fun w ↦ w.length + 1) ≤
        (st.2.sum fun w ↦ w.length + 1) +
        3 * (c + 1) ^ 3 * (l.map fun u ↦ (wedgeMaximalCliques G σ i u).card).sum +
        2 * l.length := by
    intro l
    induction l with
    | nil =>
      intro st _
      simp [doubleScanReverseTimeM, TimeM.time_pure, TimeM.ret_pure]
    | cons u tl ih =>
      intro st hall
      have hu := hall u List.mem_cons_self
      have htl := fun w hw ↦ hall w (List.mem_cons_of_mem u hw)
      obtain ⟨ht_enum, hlen_enum, hcard_enum⟩ := hper_u u hu
      simp only [doubleScanReverseTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind,
        List.map_cons, List.sum_cons, List.length_cons]
      set cs := (enumOnFinset ord G tsukiyamaEnumerator (stepWedgeNeighbors G σ i u)).ret
      have hfold_t := foldlM_tick_time_eq cs st
        (fun K ↦ (K.card + 1) ^ 2) (fun s K ↦ trieInsertReverse s (sortFinset (revOrd ord) K))
      have hfold_sum := foldlM_trieInsertReverse_sum_le ord cs st hcard_enum
      have hsq_le_cube : (c + 1) ^ 2 ≤ (c + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos c) (by omega)
      have hcs_cube : cs.length * (c + 1) ^ 2 ≤
          (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := by
        rw [hlen_enum]
        calc (wedgeMaximalCliques G σ i u).card * (c + 1) ^ 2
            ≤ (wedgeMaximalCliques G σ i u).card * (c + 1) ^ 3 :=
              Nat.mul_le_mul_left _ hsq_le_cube
          _ = (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := Nat.mul_comm _ _
      have hsum_le : (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤
          (c + 1) ^ 3 * (wedgeMaximalCliques G σ i u).card := by
        have hle_each : ∀ x ∈ cs.map (fun K ↦ (K.card + 1) ^ 2), x ≤ (c + 1) ^ 2 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨K, hK, rfl⟩
          have := hcard_enum K hK
          nlinarith
        have h1 : (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum ≤ cs.length * (c + 1) ^ 2 := by
          simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((c + 1) ^ 2) hle_each
        exact h1.trans hcs_cube
      have hih := ih ((cs.foldlM (m := TimeM ℕ) (fun s K ↦ do
        TimeM.tick ((K.card + 1) ^ 2)
        pure (trieInsertReverse s (sortFinset (revOrd ord) K))) st).ret) htl
      rw [hfold_t]
      linarith
  have h1 := hfwd us ∅ hus_mem
  have h2 := hrev us.reverse (∅, ∅) (fun u hu ↦ hus_mem u (List.mem_reverse.mp hu))
  simp only [List.length_reverse, Finset.sum_empty, zero_add, List.map_reverse,
    List.sum_reverse] at h2
  have hsum_eq : (us.map fun u ↦ (wedgeMaximalCliques G σ i u).card).sum =
      ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card := by
    rw [← hus_eq, List.sum_toFinset _ hus_nd]
  have hlen_eq : us.length = (stepNonNeighbors G σ i).card := by
    rw [← hus_eq, List.toFinset_card_of_nodup hus_nd]
  simp only [doubleScanTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  rw [hsum_eq, hlen_eq] at h1 h2
  linarith

/-- **Repaired Lemma 7 (`\label{lemsens}`, `main.tex:328-338`) — graph-union `G_{v_i}`**:
using an output-sensitive maximal clique enumerator (`tsukiyamaEnumerator`), `doubleScanTimeM`
runs in time `O(n * poly(c) * α_i + poly(c) * n)` (explicitly
`≤ 5 * (c + 1) ^ 3 * n * α_i + 4 * n`). -/
theorem lemma_sens_doubleScan_tsukiyama_time_union {V : Type*} [DecidableEq V] {n c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (hσ : IsWeaklyCClosedOrdering G c σ)
    (us : List V) (hus_nd : us.Nodup) (hus_eq : us.toFinset = stepNonNeighbors G σ i)
    (ord : V ≃ Fin n) :
    (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time ≤
      5 * (c + 1) ^ 3 * n * (stepUnionMaximalCliques G σ i).card + 4 * n := by
  have h1 := doubleScan_tsukiyama_time_le_sum_beta G σ i hσ us hus_nd hus_eq ord
  have h2 := sum_card_wedgeMaximalCliques_le_stepUnion G σ i
  have h3 := card_stepNonNeighbors_le G σ i
  calc (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time
      ≤ 5 * (c + 1) ^ 3 * (∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card) +
          4 * (stepNonNeighbors G σ i).card := h1
    _ ≤ 5 * (c + 1) ^ 3 * (n * (stepUnionMaximalCliques G σ i).card) + 4 * n := by gcongr
    _ = 5 * (c + 1) ^ 3 * n * (stepUnionMaximalCliques G σ i).card + 4 * n := by ring

/-- **Repaired Lemma 7 (`\label{lemsens}`, `main.tex:328-338`) — induced-subgraph `G_{v_i}`**:
same sharp repaired bound `≤ 5 * (c + 1) ^ 3 * n * α_i + 4 * n` under `stepInducedGraph`. -/
theorem lemma_sens_doubleScan_tsukiyama_time_induced {V : Type*} [DecidableEq V] {n c : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (hσ : IsWeaklyCClosedOrdering G c σ)
    (us : List V) (hus_nd : us.Nodup) (hus_eq : us.toFinset = stepNonNeighbors G σ i)
    (ord : V ≃ Fin n) :
    (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time ≤
      5 * (c + 1) ^ 3 * n * (stepInducedMaximalCliques G σ i).card + 4 * n := by
  have h1 := doubleScan_tsukiyama_time_le_sum_beta G σ i hσ us hus_nd hus_eq ord
  have h2 := sum_card_wedgeMaximalCliques_le_stepInduced G σ i
  have h3 := card_stepNonNeighbors_le G σ i
  calc (doubleScanTimeM G σ i us ord tsukiyamaEnumerator).time
      ≤ 5 * (c + 1) ^ 3 * (∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card) +
          4 * (stepNonNeighbors G σ i).card := h1
    _ ≤ 5 * (c + 1) ^ 3 * (n * (stepInducedMaximalCliques G σ i).card) + 4 * n := by gcongr
    _ = 5 * (c + 1) ^ 3 * n * (stepInducedMaximalCliques G σ i).card + 4 * n := by ring

/-- Lower bound on `doubleScanTimeM` time: since the forward loop ticks at least
`(K.card + 1) ^ 2 ≥ 1` for every clique emitted on every `u ∈ us`, total time is at least
`∑_{u ∈ A_i} |M(G[N_H(u)])|`. -/
theorem sum_beta_le_doubleScanTimeM_time {V : Type*} [DecidableEq V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (us : List V) (hus_nd : us.Nodup) (hus_eq : us.toFinset = stepNonNeighbors G σ i)
    (ord : V ≃ Fin n) (E : CliqueEnumerator) :
    ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card ≤
      (doubleScanTimeM G σ i us ord E).time := by
  have hfwd_ge : ∀ (l : List V) (T : Finset (List V)),
      (l.map fun u ↦ (wedgeMaximalCliques G σ i u).card).sum ≤
        (doubleScanForwardTimeM G σ i ord E l T).time := by
    intro l
    induction l with
    | nil =>
      intro T
      simp [doubleScanForwardTimeM]
    | cons u tl ih =>
      intro T
      simp only [doubleScanForwardTimeM, List.map_cons, List.sum_cons, TimeM.time_bind,
        TimeM.time_tick]
      set cs := (enumOnFinset ord G E (stepWedgeNeighbors G σ i u)).ret
      have hfold_t := foldlM_tick_time_eq cs T
        (fun K ↦ (K.card + 1) ^ 2) (fun T' K ↦ trieInsertForward T' (sortFinset ord K))
      have hspec := enumOnFinset_len_and_card ord G E (stepWedgeNeighbors G σ i u)
      have hlen_eq : cs.length = (wedgeMaximalCliques G σ i u).card := by
        rw [hspec.1, card_wedgeMaximalCliques]
      have hge1 : cs.length ≤ (cs.map (fun K ↦ (K.card + 1) ^ 2)).sum := by
        have h1 : ∀ x ∈ cs.map (fun K ↦ (K.card + 1) ^ 2), 1 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨K, _, rfl⟩
          exact Nat.one_le_pow 2 (K.card + 1) (Nat.succ_pos _)
        simpa [smul_eq_mul] using List.length_nsmul_le_sum _ 1 h1
      have hih := ih (cs.foldlM (m := TimeM ℕ) (fun T' K ↦ do
        TimeM.tick ((K.card + 1) ^ 2)
        pure (trieInsertForward T' (sortFinset ord K))) T).ret
      rw [hfold_t]
      omega
  have hsum_eq : (us.map fun u ↦ (wedgeMaximalCliques G σ i u).card).sum =
      ∑ u ∈ stepNonNeighbors G σ i, (wedgeMaximalCliques G σ i u).card := by
    rw [← hus_eq, List.sum_toFinset _ hus_nd]
  simp only [doubleScanTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have h := hfwd_ge us ∅
  rw [hsum_eq] at h
  omega

end DoubleScanComplexity

end Papers.arxiv_2303_02390
