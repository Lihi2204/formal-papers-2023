module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, Robert P. Streit, "Parallel
   Algorithms for Equilevel Predicates", arXiv:2311.06206, https://arxiv.org/abs/2311.06206.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06206.Helpful
public import Papers.arxiv_2311_06206.NCCircuits

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Log

/-!
# Equilevel Predicates with the Independently Helpful Property & NC (Section 5)

This module formalizes Section 5 of Vijay K. Garg and Robert P. Streit,
*Parallel Algorithms for Equilevel Predicates* (`arXiv:2311.06206`, `main.tex:603-683`):

* **Independently Helpful Property (`main.tex:613-632`)**:
  Literal definition `IsLiteralIndepHelpful` / `HasLiteralIndepHelpfulProperty` (with
  `eq_top_of_hasLiteralIndepHelpfulProperty` documenting the same `G = ⊤` issue as Section 4) and
  repaired extensible `IsIndepHelpful` / `HasIndepHelpfulProperty`, proving
  `IsIndepHelpful.isHelpful` (`main.tex:624-625`).
* **Algorithm 2 (`Equilevel-Independence`, `fig:alg-equi-indep`, `main.tex:666-682`)** and
  **Theorem `thm:equi-independent` (`main.tex:638-647`)**:
  Combinatorial soundness/completeness/minimality (`equilevelIndepDetect_correct`) and genuine
  `Cslib.Circuits.Boolean.NC` circuit membership (`NCIndepHelpfulFamily.language_mem_NC`).
* **Section 5, Example 1 (Borůvka's parallel MST algorithm, `main.tex:650-661`)**:
  Cut property (`mem_mst_of_min_cut_edge`), uniqueness of MST under injective weights
  (`isSolitary_minSpanningTree_of_injective_weight`), independent helpfulness of the Borůvka
  parallel batch (`boruvkaBatch_isIndepHelpful`), component halving
  (`card_components_boruvkaStep_le`), and the `≤ ⌈log₂ |V|⌉` parallel round bound
  (`boruvka_rounds_le_clog`).
-/

public section

namespace Papers.arxiv_2311_06206

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ## Independently Helpful Property & Algorithm 2 (`main.tex:613-682`) -/

/-- Literal `independently-Helpful(J, G, B)` from `main.tex:619-620`:
`B(L) → ∃ H > G, (∀ i ∈ J, H[i] > G[i]) ∧ B(H)`. -/
@[expose] def IsLiteralIndepHelpful {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (J : Finset (Fin n)) (G : P.Ideal) : Prop :=
  Detectable P B → ∃ H : P.Ideal, G < H ∧ (∀ i ∈ J, P.coord G i < P.coord H i) ∧ B H

/-- Literal Independently Helpful Property from `main.tex:613-622`, quantified over all `G ∈ L`. -/
@[expose] def HasLiteralIndepHelpfulProperty {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → (A G).Nonempty ∧ IsLiteralIndepHelpful P B (A G) G

/-- Just as for `HasLiteralHelpfulProperty`, quantifying over all `G ∈ L` with premise `B(L)`
forces every satisfiable equilevel predicate to hold solely at `⊤`. -/
theorem eq_top_of_hasLiteralIndepHelpfulProperty {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hequi : IsEquilevel P B)
    (hhelp : HasLiteralIndepHelpfulProperty P B A) (hdet : Detectable P B) :
    ∀ G : P.Ideal, B G ↔ G = ⊤ := by
  have hlit : HasLiteralHelpfulProperty P B A := fun G hnot => by
    obtain ⟨hne, hindep⟩ := hhelp G hnot
    refine ⟨hne, fun i hi hdet' => ?_⟩
    obtain ⟨H, hgt, hall, hBH⟩ := hindep hdet'
    exact ⟨H, hgt, hall i hi, hBH⟩
  exact eq_top_of_hasLiteralHelpfulProperty hequi hlit hdet

/-- Repaired extensible `independently-Helpful(J, G, B)` (`main.tex:613-627`): whenever `G` is
extensible (`∃ H ≥ G, B H`), there exists a single satisfying `H > G` advancing strictly on every
coordinate `i ∈ J` simultaneously. -/
@[expose] def IsIndepHelpful {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (J : Finset (Fin n)) (G : P.Ideal) : Prop :=
  (∃ H : P.Ideal, G ≤ H ∧ B H) →
    ∃ H : P.Ideal, G < H ∧ (∀ i ∈ J, P.coord G i < P.coord H i) ∧ B H

/-- `independently-Helpful(J, G, B)` implies `helpful(i, G, B)` for every `i ∈ J`
(`main.tex:624-625`). -/
theorem IsIndepHelpful.isHelpful {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {J : Finset (Fin n)} {G : P.Ideal} (h : IsIndepHelpful P B J G) {i : Fin n} (hi : i ∈ J) :
    IsHelpful P B i G := fun hext => by
  obtain ⟨H, hgt, hall, hBH⟩ := h hext
  exact ⟨H, hgt, hall i hi, hBH⟩

/-- **Definition (Independently Helpful Property)** (`main.tex:613-622`, sharpened to non-top
advanceable sets on extensible states). -/
@[expose] def HasIndepHelpfulProperty {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) : Prop :=
  ∀ G : P.Ideal, ¬ B G → G ≠ ⊤ →
    (A G).Nonempty ∧ (∀ i ∈ A G, P.coord G i < P.chainLen i) ∧ IsIndepHelpful P B (A G) G

/-- Every independently helpful property implies the helpful property. -/
theorem HasIndepHelpfulProperty.hasHelpfulProperty {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (h : HasIndepHelpfulProperty P B A) :
    HasHelpfulProperty P B A := fun G hnot hne => by
  obtain ⟨hneA, hadv, hindep⟩ := h G hnot hne
  exact ⟨hneA, fun i hi => ⟨hadv i hi, hindep.isHelpful hi⟩⟩

/-- One parallel round of Algorithm 2 (`Equilevel-Independence`, `fig:alg-equi-indep`,
`main.tex:666-682`): advance on all indices `i ∈ A G` in parallel whenever `¬ B G` and `G ≠ ⊤`. -/
noncomputable def equilevelIndepStep {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) (G : P.Ideal) : P.Ideal := by
  classical
  by_cases hB : B G
  · exact G
  · by_cases htop : G = ⊤
    · exact ⊤
    · by_cases hadv : ∀ i ∈ A G, P.coord G i < P.chainLen i
      · exact P.advanceSet G (A G) hadv
      · exact G

/-- Equation lemma: `equilevelIndepStep` fixes any state already satisfying `B`. -/
theorem equilevelIndepStep_of_pred {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} {G : P.Ideal} (hB : B G) :
    equilevelIndepStep P B A G = G := by
  classical
  unfold equilevelIndepStep
  simp [hB]

/-- Equation lemma: `equilevelIndepStep` fixes `⊤`. -/
theorem equilevelIndepStep_top {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} :
    equilevelIndepStep P B A ⊤ = ⊤ := by
  classical
  unfold equilevelIndepStep
  by_cases hB : B ⊤ <;> simp [hB]

/-- Equation lemma: when `¬ B G`, `G ≠ ⊤`, and every index in `A G` is advanceable,
`equilevelIndepStep` advances simultaneously on `A G`. -/
theorem equilevelIndepStep_of_not_pred_of_ne_top_of_lt {n : ℕ} {P : ChainPoset n}
    {B : P.Ideal → Prop} {A : P.Ideal → Finset (Fin n)} {G : P.Ideal}
    (hB : ¬ B G) (htop : G ≠ ⊤) (hadv : ∀ i ∈ A G, P.coord G i < P.chainLen i) :
    equilevelIndepStep P B A G = P.advanceSet G (A G) hadv := by
  classical
  unfold equilevelIndepStep
  rw [dite_eq_right hB, dite_eq_right htop, dite_eq_left hadv]

/-- **Algorithm 2 (`Equilevel-Independence`, `fig:alg-equi-indep`, `main.tex:666-682`)**:
starting from `⊥`, execute `r` parallel rounds of `equilevelIndepStep` and return `some G` if
`B G` holds, else `none`. -/
noncomputable def equilevelIndepDetect {n : ℕ} (P : ChainPoset n) (B : P.Ideal → Prop)
    (A : P.Ideal → Finset (Fin n)) (r : ℕ) : Option P.Ideal := by
  classical
  let G := (equilevelIndepStep P B A)^[r] ⊥
  exact if B G then some G else none

/-- Loop invariant for Algorithm 2 (`Equilevel-Independence`): every parallel round preserves
extensibility `Detectable P B → ∃ H ≥ G, B H` and strictly increases `level` while `¬ B G ∧ G ≠ ⊤`.
-/
theorem equilevelIndepStep_iterate_inv {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hhelp : HasIndepHelpfulProperty P B A) (k : ℕ) :
    let G := (equilevelIndepStep P B A)^[k] ⊥
    (Detectable P B → ∃ H : P.Ideal, G ≤ H ∧ B H) ∧ (B G ∨ G = ⊤ ∨ k ≤ P.level G) := by
  induction k with
  | zero =>
    exact ⟨fun ⟨H, hH⟩ => ⟨H, bot_le, hH⟩, Or.inr (Or.inr (Nat.zero_le _))⟩
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    set G := (equilevelIndepStep P B A)^[k] ⊥
    rcases ih with ⟨hext, hprog⟩
    classical
    unfold equilevelIndepStep
    split_ifs with hB htop hadv
    · exact ⟨hext, Or.inl hB⟩
    · exact ⟨htop ▸ hext, Or.inr (Or.inl rfl)⟩
    · obtain ⟨hneA, -, hindep⟩ := hhelp G hB htop
      refine ⟨?_, ?_⟩
      · intro hdet
        obtain ⟨H, hGH, hall, hBH⟩ := hindep (hext hdet)
        exact ⟨H, P.advanceSet_le_of_le_of_forall_lt hadv hGH.le hall, hBH⟩
      · rcases hprog with hBG | hGtop | hk
        · exact absurd hBG hB
        · exact absurd hGtop htop
        · right; right
          have hlt := P.level_lt_level (P.lt_advanceSet G (A G) hadv hneA)
          omega
    · obtain ⟨-, hadv', -⟩ := hhelp G hB htop
      exact absurd hadv' hadv

/-- **Combinatorial Correctness of Algorithm 2 (`thm:equi-independent`, `main.tex:638-647`)**:
whenever `r` parallel rounds suffice to reach a satisfying state or `⊤` (in particular for
`r = P.posetCard`, or any polylog `r` witnessed by a progress bound), Algorithm 2 accurately
detects `B` and returns a minimal satisfying state when `B` is equilevel. -/
theorem equilevelIndepDetect_correct {n : ℕ} {P : ChainPoset n} {B : P.Ideal → Prop}
    {A : P.Ideal → Finset (Fin n)} (hhelp : HasIndepHelpfulProperty P B A) {r : ℕ}
    (hterm : let G := (equilevelIndepStep P B A)^[r] ⊥; B G ∨ G = ⊤) :
    ((equilevelIndepDetect P B A r).isSome ↔ Detectable P B) ∧
    (∀ G, equilevelIndepDetect P B A r = some G → B G) ∧
    (IsEquilevel P B → ∀ G, equilevelIndepDetect P B A r = some G →
      ∀ H : P.Ideal, B H → H ≤ G → H = G) := by
  classical
  have hinv := equilevelIndepStep_iterate_inv hhelp r
  dsimp only at hinv hterm
  set G := (equilevelIndepStep P B A)^[r] ⊥
  have hdet_iff : B G ↔ Detectable P B := by
    constructor
    · intro hBG; exact ⟨G, hBG⟩
    · intro hdet
      rcases hterm with hBG | htop
      · exact hBG
      · obtain ⟨H, hGH, hBH⟩ := hinv.1 hdet
        have hHtop : H = ⊤ := le_antisymm le_top (htop ▸ hGH)
        exact (htop.trans hHtop.symm) ▸ hBH
  have heq_detect : equilevelIndepDetect P B A r = if B G then some G else none := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq_detect]
    split_ifs with hB
    · simp [hdet_iff.1 hB]
    · simp [mt hdet_iff.2 hB]
  · intro G' hEq
    rw [heq_detect] at hEq
    split_ifs at hEq with hB
    · cases hEq; exact hB
  · intro hequi G' hEq H hBH hHG
    rw [heq_detect] at hEq
    have hBG' : B G' := by
      split_ifs at hEq with hB
      · cases hEq; exact hB
    exact hequi.eq_of_le hBH hBG' hHG

/-! ## Theorem 4 (`thm:equi-independent`): `NC` Circuit Membership (`main.tex:638-647`) -/

/-- A uniform family of equilevel predicate detection problems indexed by input bitstrings
`Fin n → Bool`, equipped with polynomial-size polylog-depth De Morgan circuits implementing
Algorithm 2 (`Equilevel-Independence`) for a polylogarithmic number of parallel rounds
(`main.tex:613-647`). -/
structure NCIndepHelpfulFamily where
  /-- Number of chains for input `x : Fin n → Bool`. -/
  numChains : ∀ {n : ℕ}, (Fin n → Bool) → ℕ
  /-- Chain-decomposed poset `P(x)` for input `x`. -/
  poset : ∀ {n : ℕ} (x : Fin n → Bool), ChainPoset (numChains x)
  /-- Equilevel predicate `B_x` on `L(x)`. -/
  pred : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Prop
  /-- Every `B_x` is equilevel. -/
  isEquilevel : ∀ {n : ℕ} (x : Fin n → Bool), IsEquilevel (poset x) (pred x)
  /-- Independently helpful index-selection operator `A_x`. -/
  op : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → Finset (Fin (numChains x))
  /-- `op x` satisfies the independently helpful property for `pred x`. -/
  hasIndepHelpful : ∀ {n : ℕ} (x : Fin n → Bool),
    HasIndepHelpfulProperty (poset x) (pred x) (op x)
  /-- Bit-width `w n` of the state register encoding an ideal of `poset x`. -/
  stateWidth : ℕ → ℕ
  /-- Encoding of ideals of `poset x` into bitstrings of length `stateWidth n`. -/
  encodeState : ∀ {n : ℕ} (x : Fin n → Bool), (poset x).Ideal → (Fin (stateWidth n) → Bool)
  /-- Circuit initializing the state register to `encodeState x ⊥`. -/
  initC : ∀ n, Circuit signature n (stateWidth n)
  /-- Circuit performing one parallel step of Algorithm 2 (`equilevelIndepStep`). -/
  stepC : ∀ n, Circuit signature (n + stateWidth n) (stateWidth n)
  /-- Circuit deciding `pred x G` from `(x, encodeState x G)`. -/
  outC : ∀ n, Circuit signature (n + stateWidth n) 1
  /-- Depth exponent `j` of the `initC`/`stepC`/`outC` circuits (`O((log n)^j)`). -/
  stepDepthExp : ℕ
  /-- Depth exponent `k` of the parallel round count (`O((log n)^k)`). -/
  roundExp : ℕ
  /-- Number of parallel rounds executed at input length `n`. -/
  rounds : ℕ → ℕ
  /-- Polynomial size bound on `initC`. -/
  sInit : ℕ → ℕ
  /-- Polynomial size bound on `stepC`. -/
  sStep : ℕ → ℕ
  /-- Polynomial size bound on `outC`. -/
  sOut : ℕ → ℕ
  /-- `sInit` is polynomially bounded. -/
  hsInit : PolynomiallyBounded sInit
  /-- `sStep` is polynomially bounded. -/
  hsStep : PolynomiallyBounded sStep
  /-- `sOut` is polynomially bounded. -/
  hsOut : PolynomiallyBounded sOut
  /-- Constant factor for `initC` depth. -/
  dInit : ℕ
  /-- Constant factor for `stepC` depth. -/
  dStep : ℕ
  /-- Constant factor for `outC` depth. -/
  dOut : ℕ
  /-- Constant factor for `rounds`. -/
  cRounds : ℕ
  /-- `initC` size bound. -/
  hsizeInit : ∀ n, (initC n).size ≤ sInit n
  /-- `stepC` size bound. -/
  hsizeStep : ∀ n, (stepC n).size ≤ sStep n
  /-- `outC` size bound. -/
  hsizeOut : ∀ n, (outC n).size ≤ sOut n
  /-- `initC` polylog depth bound. -/
  hdepthInit : ∀ n, (initC n).depth ≤ dInit * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `stepC` polylog depth bound. -/
  hdepthStep : ∀ n, (stepC n).depth ≤ dStep * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- `outC` polylog depth bound. -/
  hdepthOut : ∀ n, (outC n).depth ≤ dOut * (Nat.log 2 n + 1) ^ stepDepthExp
  /-- Polylog round count bound. -/
  hrounds : ∀ n, rounds n ≤ cRounds * (Nat.log 2 n + 1) ^ roundExp
  /-- `initC` computes `encodeState x ⊥`. -/
  hinit_eval : ∀ {n : ℕ} (x : Fin n → Bool),
    (initC n).eval interpretation x = encodeState x ⊥
  /-- `stepC` simulates `equilevelIndepStep` on encoded ideals. -/
  hstep_eval : ∀ {n : ℕ} (x : Fin n → Bool) (G : (poset x).Ideal),
    (stepC n).eval interpretation (Fin.append x (encodeState x G)) =
      encodeState x (equilevelIndepStep (poset x) (pred x) (op x) G)
  /-- `outC` decides `pred x G` on encoded ideals. -/
  hout_eval : ∀ {n : ℕ} (x : Fin n → Bool) (G : (poset x).Ideal),
    (outC n).eval interpretation (Fin.append x (encodeState x G)) 0 = true ↔ pred x G
  /-- Polylogarithmic termination guarantee: after `rounds n` parallel steps, Algorithm 2 reaches
  either a satisfying state or `⊤`. -/
  hterm : ∀ {n : ℕ} (x : Fin n → Bool),
    let G := (equilevelIndepStep (poset x) (pred x) (op x))^[rounds n] ⊥
    pred x G ∨ G = ⊤

namespace NCIndepHelpfulFamily

/-- The Boolean language decided by an `NCIndepHelpfulFamily`: all bitstrings `w` for which the
corresponding equilevel predicate is detectable (`B_w(L_w)`). -/
@[expose] noncomputable def language (F : NCIndepHelpfulFamily) : Language Bool :=
  Language.ofSlices fun n x =>
    by classical exact decide (Detectable (F.poset x) (F.pred x))

/-- Membership characterization for `NCIndepHelpfulFamily.language`. -/
theorem mem_language_iff (F : NCIndepHelpfulFamily) (w : List Bool) :
    w ∈ F.language ↔
      Detectable (F.poset fun i : Fin w.length => w[i]) (F.pred fun i : Fin w.length => w[i]) := by
  classical
  rw [language, Language.mem_ofSlices, decide_eq_true_eq]

/-- **Theorem `thm:equi-independent` (`main.tex:638-647`)**: Every equilevel predicate family with
an `NC` independently helpful property terminating in polylogarithmically many parallel rounds is
decidable in `Cslib.Circuits.Boolean.NC`. -/
theorem language_mem_NC (F : NCIndepHelpfulFamily) :
    F.language ∈ NC (F.stepDepthExp + F.roundExp) := by
  refine mem_NC_of_polylog_rounds F.stateWidth F.initC F.stepC F.outC F.rounds
    F.sInit F.sStep F.sOut F.hsInit F.hsStep F.hsOut
    F.dInit F.dStep F.dOut F.cRounds
    F.hsizeInit F.hsizeStep F.hsizeOut
    F.hdepthInit F.hdepthStep F.hdepthOut F.hrounds fun n x => ?_
  classical
  dsimp only
  let stepFn : (Fin (n + F.stateWidth n) → Bool) → (Fin (n + F.stateWidth n) → Bool) := fun y =>
    Fin.append (y ∘ Fin.castAdd (F.stateWidth n)) ((F.stepC n).eval interpretation y)
  have hiter_eq : ∀ r : ℕ,
      stepFn^[r] (Fin.append x ((F.initC n).eval interpretation x)) =
      Fin.append x (F.encodeState x
        ((equilevelIndepStep (F.poset x) (F.pred x) (F.op x))^[r] ⊥)) := by
    intro r
    induction r with
    | zero =>
      simp [F.hinit_eval x]
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [stepFn]
      rw [Fin.append_comp_castAdd, F.hstep_eval x]
  rw [hiter_eq (F.rounds n)]
  unfold NCIndepHelpfulFamily.language
  rw [Language.slice_ofSlices]
  have hcorr := equilevelIndepDetect_correct (F.hasIndepHelpful x) (F.hterm x)
  have hiff : F.pred x ((equilevelIndepStep (F.poset x) (F.pred x) (F.op x))^[F.rounds n] ⊥) ↔
      Detectable (F.poset x) (F.pred x) := by
    have h1 := hcorr.1
    unfold equilevelIndepDetect at h1
    dsimp only at h1
    split_ifs at h1 with hB
    · exact ⟨fun _ => h1.1 rfl, fun _ => hB⟩
    · exact ⟨fun h => absurd h hB, fun hdet => absurd (h1.2 hdet) (by simp)⟩
  apply Bool.eq_iff_iff.2
  rw [F.hout_eval x, hiff, decide_eq_true_iff]

end NCIndepHelpfulFamily

/-! ## Section 5, Example 1: MST Cut Property, Uniqueness & Borůvka (`main.tex:650-661`) -/

section BoruvkaMST

variable {V W : Type*} [Finite V] [AddCommMonoid W] [LinearOrder W] [IsOrderedCancelAddMonoid W]
variable {m : ℕ} (edge : Fin m → Sym2 V) (weight : Fin m → W)

/-- An indexed edge `e` crosses vertex cut `U : Set V` when one endpoint lies in `U` and the other
lies outside `U`. -/
@[expose] def CrossesCut (U : Set V) (e : Fin m) : Prop :=
  ∃ u v : V, edge e = s(u, v) ∧ u ∈ U ∧ v ∉ U

omit [Finite V] in
private theorem exists_cut_edge_of_isPath {H : SimpleGraph V} {U : Set V} {x y : V}
    (p : H.Walk x y) (hp : p.IsPath) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ (a b : V), H.Adj a b ∧ a ∈ U ∧ b ∉ U ∧ s(a, b) ∈ p.edges ∧
      (H.deleteEdges {s(a, b)}).Reachable x a ∧ (H.deleteEdges {s(a, b)}).Reachable b y := by
  induction p with
  | nil => exact absurd hx hy
  | @cons u v w huv q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have hnodup : (s(u, v) :: q.edges).Nodup := hp.isTrail.edges_nodup
    have hnotmem : s(u, v) ∉ q.edges := (List.nodup_cons.1 hnodup).1
    by_cases hv : v ∈ U
    · obtain ⟨a, b, hab, ha, hb, hmem_q, hreach1, hreach2⟩ := ih hq_path hv hy
      have hne_edge : s(u, v) ≠ s(a, b) := fun heq => hnotmem (heq ▸ hmem_q)
      have huv_del : (H.deleteEdges {s(a, b)}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv, fun h => hne_edge (Set.mem_singleton_iff.1 h)⟩
      exact ⟨a, b, hab, ha, hb, List.mem_cons_of_mem _ hmem_q,
        huv_del.reachable.trans hreach1, hreach2⟩
    · have hq_del : ∀ e ∈ q.edges, e ∈ (H.deleteEdges {s(u, v)}).edgeSet := by
        intro e he
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
        exact ⟨q.edges_subset_edgeSet he, fun h => hnotmem (Set.mem_singleton_iff.1 h ▸ he)⟩
      let q' : (H.deleteEdges {s(u, v)}).Walk v w := q.transfer _ hq_del
      exact ⟨u, v, huv, hx, hv, List.mem_cons_self, SimpleGraph.Reachable.refl u, ⟨q'⟩⟩

/-- **MST Cut Property**: if edge weights are injective and `e₀` is the minimum-weight edge
crossing cut `U`, then `e₀` belongs to every minimum-weight spanning tree `T`. -/
theorem mem_mst_of_min_cut_edge (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight)
    {U : Set V} {e₀ : Fin m} (hcross : CrossesCut edge U e₀)
    (hmin : ∀ e : Fin m, CrossesCut edge U e → weight e₀ ≤ weight e)
    {T : (ChainPoset.boolLattice m).Ideal} (hT : minSpanningTreePred edge weight T) :
    e₀ ∈ ChainPoset.boolLatticeEquivFinset m T := by
  classical
  set S := ChainPoset.boolLatticeEquivFinset m T
  set H := edgeSubgraph edge S
  have htree : H.IsTree := hT.1
  by_contra he₀S
  obtain ⟨u₀, v₀, he₀_eq, hu₀, hv₀⟩ := hcross
  have hu₀v₀_ne : u₀ ≠ v₀ := fun heq => hv₀ (heq ▸ hu₀)
  obtain ⟨p0⟩ := htree.connected u₀ v₀
  obtain ⟨a, b, hab, haU, hbU, _, hreach1, hreach2⟩ :=
    exists_cut_edge_of_isPath p0.toPath.1 p0.toPath.2 hu₀ hv₀
  have hab_H : (edgeSubgraph edge S).Adj a b := hab
  rw [edgeSubgraph_adj] at hab_H
  obtain ⟨⟨f, hfS', hf_eq⟩, _⟩ := hab_H
  have hf_ne : f ≠ e₀ := fun heq => he₀S (heq ▸ hfS')
  have hwt_lt : weight e₀ < weight f :=
    lt_of_le_of_ne (hmin f ⟨a, b, hf_eq, haU, hbU⟩) (fun h => hf_ne (hinj_wt h.symm))
  let S' : Finset (Fin m) := insert e₀ (S.erase f)
  let H' : SimpleGraph V := edgeSubgraph edge S'
  have hdel_le_H' : H.deleteEdges {s(a, b)} ≤ H' := by
    intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    rcases hxy with ⟨hxyH, hne_ab⟩
    change (edgeSubgraph edge S).Adj x y at hxyH
    rw [edgeSubgraph_adj] at hxyH
    obtain ⟨⟨g, hgS, hg_eq⟩, hxy_ne⟩ := hxyH
    have hg_ne_f : g ≠ f := fun heq =>
      hne_ab (Set.mem_singleton_iff.2 (hg_eq.symm.trans (heq ▸ hf_eq)))
    change (edgeSubgraph edge S').Adj x y
    rw [edgeSubgraph_adj]
    exact ⟨⟨g, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hg_ne_f, hgS⟩), hg_eq⟩, hxy_ne⟩
  have he₀_H' : H'.Adj u₀ v₀ := by
    change (edgeSubgraph edge S').Adj u₀ v₀
    rw [edgeSubgraph_adj]
    exact ⟨⟨e₀, Finset.mem_insert_self e₀ _, he₀_eq⟩, hu₀v₀_ne⟩
  have hab_H' : H'.Reachable a b :=
    (hreach1.mono hdel_le_H').symm.trans (he₀_H'.reachable.trans (hreach2.mono hdel_le_H').symm)
  have hH'_conn : H'.Connected := by
    have : Nonempty V := htree.connected.nonempty
    refine ⟨fun x y => ?_⟩
    obtain ⟨q⟩ := htree.connected x y
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w huv _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hEq : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab_H'
        · exact hab_H'.symm
      · have hdel_uv : (H.deleteEdges {s(a, b)}).Adj u v := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨huv, fun h => hEq (Set.mem_singleton_iff.1 h)⟩
        exact (hdel_le_H' hdel_uv).reachable
  have hedge_card : ∀ R : Finset (Fin m), Nat.card (edgeSubgraph edge R).edgeSet = R.card := by
    intro R
    have hset : (edgeSubgraph edge R).edgeSet = (R.image edge : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, edgeSubgraph_adj, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, hi, heq⟩, _⟩; exact ⟨i, hi, heq⟩
        · rintro ⟨i, hi, heq⟩
          exact ⟨⟨i, hi, heq⟩, fun huv => hnotDiag i (heq ▸ by simp [huv])⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj_edge]
  have hS'_card : S'.card = S.card := by
    have he₀_not : e₀ ∉ S.erase f := fun h => he₀S (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem he₀_not, Finset.card_erase_add_one hfS']
  have hH'_tree : H'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hH'_conn, ?_⟩
    have hH_card := (SimpleGraph.isTree_iff_connected_and_card.1 htree).2
    rw [hedge_card S', hS'_card, ← hedge_card S]
    exact hH_card
  have hT'_le := hT.2 ((ChainPoset.boolLatticeEquivFinset m).symm S') (by
    rw [spanningTreePred_iff, OrderIso.apply_symm_apply]; exact hH'_tree)
  rw [OrderIso.apply_symm_apply] at hT'_le
  have hwt_lt_sum : ∑ e ∈ S', weight e < ∑ e ∈ S, weight e := by
    have he₀_not : e₀ ∉ S.erase f := fun h => he₀S (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert he₀_not, ← Finset.add_sum_erase S weight hfS']
    exact add_lt_add_left hwt_lt _
  exact not_lt_of_ge hT'_le hwt_lt_sum

omit [Finite V] [IsOrderedCancelAddMonoid W] in
/-- **Existence of an MST**: if `edgeSubgraph edge Finset.univ` is connected on a finite vertex set,
then `minSpanningTreePred edge weight` is detectable. -/
theorem exists_mst_of_connected (hconn : (edgeSubgraph edge Finset.univ).Connected) :
    Detectable (ChainPoset.boolLattice m) (minSpanningTreePred edge weight) := by
  classical
  have hex_tree : ∃ T : (ChainPoset.boolLattice m).Ideal, spanningTreePred edge T := by
    obtain ⟨H', -, hmax⟩ := SimpleGraph.exists_maximal_isAcyclic_of_le_isAcyclic
      (G := edgeSubgraph edge Finset.univ) bot_le SimpleGraph.isAcyclic_bot
    have htree : H'.IsTree := by
      have : Nonempty V := hconn.nonempty
      refine ⟨⟨fun u v => ?_⟩, hmax.1.2⟩
      obtain ⟨p⟩ := hconn u v
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        by_cases hH : H'.Reachable a b
        · exact hH
        · let H'' := H' ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
          have hle'' : H'' ≤ edgeSubgraph edge Finset.univ := by
            refine sup_le hmax.1.1 fun x y hxy => ?_
            rw [SimpleGraph.fromEdgeSet_adj] at hxy
            rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hxy.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact hab.symm
          have hbr : H''.IsBridge s(a, b) := by
            rw [SimpleGraph.isBridge_iff]
            intro hdel
            apply hH
            exact hdel.mono fun x y hxy => by
              rw [SimpleGraph.deleteEdges_adj] at hxy
              exact hxy.1.resolve_right fun h2 => by
                rw [SimpleGraph.fromEdgeSet_adj] at h2
                exact hxy.2 h2.1
          have hacyc'' : H''.IsAcyclic := by
            rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
            intro f hf
            rw [SimpleGraph.edgeSet_sup] at hf
            rcases hf with hfH | hf1
            · rw [SimpleGraph.isBridge_iff_forall_cycle_notMem
                (SimpleGraph.edgeSet_mono le_sup_left hfH)]
              intro u₀ q hq hmem
              by_cases hab_q : s(a, b) ∈ q.edges
              · exact hbr.notMem_edges_of_isCycle hq hab_q
              · have hqH : ∀ e ∈ q.edges, e ∈ H'.edgeSet := fun e he => by
                  have he' := q.edges_subset_edgeSet he
                  rw [SimpleGraph.edgeSet_sup] at he'
                  rcases he' with h1 | h2
                  · exact h1
                  · rw [SimpleGraph.edgeSet_fromEdgeSet] at h2
                    exact absurd (Set.mem_singleton_iff.1 h2.1) (fun h => hab_q (h ▸ he))
                have hqcyc : (q.transfer H' hqH).IsCycle := by simpa using hq
                have hqmem : f ∈ (q.transfer H' hqH).edges := by simpa using hmem
                exact (SimpleGraph.isAcyclic_iff_forall_isBridge.1
                  hmax.1.2 hfH).notMem_edges_of_isCycle hqcyc hqmem
            · rw [SimpleGraph.edgeSet_fromEdgeSet] at hf1
              exact Set.mem_singleton_iff.1 hf1.1 ▸ hbr
          have hle_H' : H'' ≤ H' := hmax.2 ⟨hle'', hacyc''⟩ le_sup_left
          have hadj_H' : H'.Adj a b :=
            hle_H' (Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, hab.ne⟩))
          exact hadj_H'.reachable
    let S : Finset (Fin m) := Finset.univ.filter fun i => edge i ∈ H'.edgeSet
    have hSeq : edgeSubgraph edge S = H' := by
      ext u v
      rw [edgeSubgraph_adj]
      constructor
      · rintro ⟨⟨i, hi, heq⟩, _⟩
        exact (SimpleGraph.mem_edgeSet H').1 (heq ▸ (Finset.mem_filter.1 hi).2)
      · intro huv
        have huvG : (edgeSubgraph edge Finset.univ).Adj u v := hmax.1.1 huv
        rw [edgeSubgraph_adj] at huvG
        obtain ⟨⟨i, -, heq⟩, hne⟩ := huvG
        exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, heq ▸ huv⟩, heq⟩, hne⟩
    exact ⟨(ChainPoset.boolLatticeEquivFinset m).symm S, by
      rw [spanningTreePred_iff, OrderIso.apply_symm_apply, hSeq]; exact htree⟩
  let trees : Finset (ChainPoset.boolLattice m).Ideal :=
    Finset.univ.filter (spanningTreePred edge)
  have hne : trees.Nonempty := by
    obtain ⟨T, hT⟩ := hex_tree
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image trees
    (fun I => ∑ e ∈ ChainPoset.boolLatticeEquivFinset m I, weight e) hne
  refine ⟨T, (Finset.mem_filter.1 hTmem).2, fun J hJ => ?_⟩
  exact hTmin J (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩)

/-- **Uniqueness of MST (`IsSolitary`)**: when edge weights are injective, there is at most one
minimum-weight spanning tree (`main.tex:992-1003, 1026-1046`). -/
theorem isSolitary_minSpanningTree_of_injective_weight (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight) :
    IsSolitary (ChainPoset.boolLattice m) (minSpanningTreePred edge weight) := by
  classical
  intro T₁ T₂ hT₁ hT₂
  apply (ChainPoset.boolLatticeEquivFinset m).injective
  set S₁ := ChainPoset.boolLatticeEquivFinset m T₁
  set S₂ := ChainPoset.boolLatticeEquivFinset m T₂
  have hsub : S₁ ⊆ S₂ := by
    intro f hf₁
    set H₁ := edgeSubgraph edge S₁
    have hnotDiag_f := hnotDiag f
    let a₀ : V := (edge f).out.1
    let b₀ : V := (edge f).out.2
    have hf_eq : edge f = s(a₀, b₀) := (Quot.out_eq (edge f)).symm
    have hab_ne : a₀ ≠ b₀ := by
      intro heq
      exact hnotDiag_f (hf_eq ▸ by simp [heq])
    have hab_H₁ : H₁.Adj a₀ b₀ := by
      change (edgeSubgraph edge S₁).Adj a₀ b₀
      rw [edgeSubgraph_adj]
      exact ⟨⟨f, hf₁, hf_eq⟩, hab_ne⟩
    have hbr : H₁.IsBridge s(a₀, b₀) :=
      SimpleGraph.isAcyclic_iff_forall_isBridge.1 hT₁.1.isAcyclic hab_H₁
    let U : Set V := {x | (H₁.deleteEdges {s(a₀, b₀)}).Reachable a₀ x}
    have haU : a₀ ∈ U := SimpleGraph.Reachable.refl a₀
    have hbU : b₀ ∉ U := SimpleGraph.isBridge_iff.1 hbr
    let crossSet : Finset (Fin m) := Finset.univ.filter (CrossesCut edge U)
    have hf_cross : f ∈ crossSet :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a₀, b₀, hf_eq, haU, hbU⟩⟩
    obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image crossSet weight ⟨f, hf_cross⟩
    have he₀_cross : CrossesCut edge U e₀ := (Finset.mem_filter.1 he₀_mem).2
    have hmin_all : ∀ e, CrossesCut edge U e → weight e₀ ≤ weight e :=
      fun e he => he₀_min e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    have he₀_S₁ : e₀ ∈ S₁ :=
      mem_mst_of_min_cut_edge edge weight hnotDiag hinj_edge hinj_wt he₀_cross hmin_all hT₁
    have he₀_S₂ : e₀ ∈ S₂ :=
      mem_mst_of_min_cut_edge edge weight hnotDiag hinj_edge hinj_wt he₀_cross hmin_all hT₂
    have he₀_eq_f : e₀ = f := by
      by_contra hne
      obtain ⟨u, v, he₀_eq, huU, hvU⟩ := he₀_cross
      have huv_ne : u ≠ v := fun h => hvU (h ▸ huU)
      have huv_H₁ : H₁.Adj u v := by
        change (edgeSubgraph edge S₁).Adj u v
        rw [edgeSubgraph_adj]
        exact ⟨⟨e₀, he₀_S₁, he₀_eq⟩, huv_ne⟩
      have hne_s : s(u, v) ≠ s(a₀, b₀) :=
        fun heq => hne (hinj_edge (he₀_eq.trans (heq.trans hf_eq.symm)))
      have huv_del : (H₁.deleteEdges {s(a₀, b₀)}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv_H₁, fun h => hne_s (Set.mem_singleton_iff.1 h)⟩
      exact hvU (huU.trans huv_del.reachable)
    exact he₀_eq_f ▸ he₀_S₂
  have hcard : S₁.card = S₂.card := by
    have hlev := isEquilevel_minSpanningTree edge weight hnotDiag hinj_edge T₁ T₂ hT₁ hT₂
    rwa [ChainPoset.level_boolLattice_eq_card, ChainPoset.level_boolLattice_eq_card] at hlev
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

omit [Finite V] [AddCommMonoid W] [IsOrderedCancelAddMonoid W] in
/-- **Borůvka parallel batch (`main.tex:650-661`)**: for a current edge set `S`, collect the unique
minimum-weight outgoing edge from every connected component of `edgeSubgraph edge S`. -/
noncomputable def boruvkaBatch (S : Finset (Fin m)) : Finset (Fin m) := by
  classical
  let H := edgeSubgraph edge S
  exact Finset.univ.filter fun e =>
    ∃ C : H.ConnectedComponent,
      CrossesCut edge {v | H.connectedComponentMk v = C} e ∧
      ∀ e' : Fin m, CrossesCut edge {v | H.connectedComponentMk v = C} e' → weight e ≤ weight e'

omit [Finite V] [AddCommMonoid W] [IsOrderedCancelAddMonoid W] in
theorem mem_boruvkaBatch {S : Finset (Fin m)} {e : Fin m} :
    e ∈ boruvkaBatch edge weight S ↔
      ∃ C : (edgeSubgraph edge S).ConnectedComponent,
        CrossesCut edge {v | (edgeSubgraph edge S).connectedComponentMk v = C} e ∧
        ∀ e' : Fin m,
          CrossesCut edge {v | (edgeSubgraph edge S).connectedComponentMk v = C} e' →
          weight e ≤ weight e' := by
  classical
  unfold boruvkaBatch
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every edge selected by `boruvkaBatch` lies outside `S` and inside every MST `T`
(`main.tex:654-657`). -/
theorem boruvkaBatch_subset_mst_sdiff (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight)
    {S : Finset (Fin m)} {T : (ChainPoset.boolLattice m).Ideal}
    (hT : minSpanningTreePred edge weight T) :
    boruvkaBatch edge weight S ⊆ ChainPoset.boolLatticeEquivFinset m T \ S := by
  classical
  intro e he
  unfold boruvkaBatch at he
  obtain ⟨C, hcross, hmin⟩ := (Finset.mem_filter.1 he).2
  refine Finset.mem_sdiff.2 ⟨mem_mst_of_min_cut_edge edge weight hnotDiag hinj_edge hinj_wt
    hcross hmin hT, ?_⟩
  intro heS
  obtain ⟨u, v, he_eq, huC, hvC⟩ := hcross
  have huv_ne : u ≠ v := fun h => hvC (h ▸ huC)
  have huv_H : (edgeSubgraph edge S).Adj u v := by
    rw [edgeSubgraph_adj]
    exact ⟨⟨e, heS, he_eq⟩, huv_ne⟩
  have heqC : (edgeSubgraph edge S).connectedComponentMk u =
      (edgeSubgraph edge S).connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv_H
  exact hvC (heqC.symm.trans huC)

/-- **Borůvka step is independently helpful (`main.tex:650-661`)**: whenever `S` is a proper subset
of an MST `T`, `boruvkaBatch edge weight S` is independently helpful for
`minSpanningTreePred edge weight`. -/
theorem boruvkaBatch_isIndepHelpful (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight)
    (I : (ChainPoset.boolLattice m).Ideal) (hnotB : ¬ minSpanningTreePred edge weight I) :
    IsIndepHelpful (ChainPoset.boolLattice m) (minSpanningTreePred edge weight)
      (boruvkaBatch edge weight (ChainPoset.boolLatticeEquivFinset m I)) I := by
  classical
  rintro ⟨T, hIT, hT⟩
  have hsub_mst := boruvkaBatch_subset_mst_sdiff edge weight hnotDiag hinj_edge hinj_wt
    (S := ChainPoset.boolLatticeEquivFinset m I) hT
  have hlt : I < T := lt_of_le_of_ne hIT (fun h => hnotB (h ▸ hT))
  refine ⟨T, hlt, fun i hi => ?_, hT⟩
  have hi_sdiff := hsub_mst hi
  have hiT : i ∈ ChainPoset.boolLatticeEquivFinset m T := (Finset.mem_sdiff.1 hi_sdiff).1
  have hiI : i ∉ ChainPoset.boolLatticeEquivFinset m I := (Finset.mem_sdiff.1 hi_sdiff).2
  have hT1 : (ChainPoset.boolLattice m).coord T i = 1 :=
    (ChainPoset.mem_boolLatticeEquivFinset_iff).1 hiT
  have hI0 : (ChainPoset.boolLattice m).coord I i = 0 := by
    have hne1 : (ChainPoset.boolLattice m).coord I i ≠ 1 :=
      fun h => hiI ((ChainPoset.mem_boolLatticeEquivFinset_iff).2 h)
    have hle := (ChainPoset.boolLattice m).coord_le_chainLen I i
    have h1 : (ChainPoset.boolLattice m).chainLen i = 1 :=
      ChainPoset.productChains_chainLen _ i
    omega
  omega

omit [AddCommMonoid W] [IsOrderedCancelAddMonoid W] in
/-- **Borůvka component halving (`main.tex:658-659`)**: when `edgeSubgraph edge Finset.univ` is
connected and `edgeSubgraph edge S` has at least `2` connected components, adding
`boruvkaBatch edge weight S` cuts the number of connected components by at least a factor of `2`. -/
theorem card_components_boruvkaStep_le (hconn : (edgeSubgraph edge Finset.univ).Connected)
    (S : Finset (Fin m))
    (hge2 : 2 ≤ Nat.card (edgeSubgraph edge S).ConnectedComponent) :
    2 * Nat.card (edgeSubgraph edge (S ∪ boruvkaBatch edge weight S)).ConnectedComponent ≤
      Nat.card (edgeSubgraph edge S).ConnectedComponent := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set H := edgeSubgraph edge S
  set S' := S ∪ boruvkaBatch edge weight S
  set H' := edgeSubgraph edge S'
  have hle : H ≤ H' := edgeSubgraph_mono edge Finset.subset_union_left
  let φ : H.ConnectedComponent → H'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hφ_mk : ∀ v : V, φ (H.connectedComponentMk v) = H'.connectedComponentMk v := fun v =>
    SimpleGraph.ConnectedComponent.map_mk (SimpleGraph.Hom.ofLE hle) v
  have hpartner : ∀ C : H.ConnectedComponent, ∃ C₂ : H.ConnectedComponent, C₂ ≠ C ∧ φ C₂ = φ C := by
    intro C
    let U : Set V := {v | H.connectedComponentMk v = C}
    obtain ⟨v₀, hv₀⟩ := C.exists_rep
    have hv₀U : v₀ ∈ U := hv₀
    have hex_out : ∃ v₁ : V, v₁ ∉ U := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton H.ConnectedComponent := by
        refine ⟨fun C₁ C₂ => ?_⟩
        obtain ⟨a, rfl⟩ := C₁.exists_rep
        obtain ⟨b, rfl⟩ := C₂.exists_rep
        exact (hall a).trans (hall b).symm
      have hle1 : Nat.card H.ConnectedComponent ≤ 1 := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_one_iff_subsingleton.2 hsub
      omega
    obtain ⟨v₁, hv₁U⟩ := hex_out
    obtain ⟨p0⟩ := hconn v₀ v₁
    obtain ⟨a, b, hab, haU, hbU, _, -, -⟩ :=
      exists_cut_edge_of_isPath p0.toPath.1 p0.toPath.2 hv₀U hv₁U
    rw [edgeSubgraph_adj] at hab
    obtain ⟨⟨e_wit, -, he_wit_eq⟩, _⟩ := hab
    let crossSet : Finset (Fin m) := Finset.univ.filter (CrossesCut edge U)
    have hne_cross : crossSet.Nonempty :=
      ⟨e_wit, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, b, he_wit_eq, haU, hbU⟩⟩⟩
    obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image crossSet weight hne_cross
    have he₀_cross : CrossesCut edge U e₀ := (Finset.mem_filter.1 he₀_mem).2
    have he₀_batch : e₀ ∈ boruvkaBatch edge weight S :=
      (mem_boruvkaBatch edge weight).2 ⟨C, he₀_cross, fun e' he' =>
        he₀_min e' (Finset.mem_filter.2 ⟨Finset.mem_univ _, he'⟩)⟩
    obtain ⟨u, v, he₀_eq, huU, hvU⟩ := he₀_cross
    have huv_ne : u ≠ v := fun h => hvU (h ▸ huU)
    have huv_H' : H'.Adj u v := by
      change (edgeSubgraph edge S').Adj u v
      rw [edgeSubgraph_adj]
      exact ⟨⟨e₀, Finset.mem_union_right S he₀_batch, he₀_eq⟩, huv_ne⟩
    refine ⟨H.connectedComponentMk v, hvU, ?_⟩
    rw [hφ_mk v, ← huU, hφ_mk u]
    exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv_H').symm
  have hfiber_ge2 : ∀ C' : H'.ConnectedComponent,
      2 ≤ (Finset.univ.filter fun C : H.ConnectedComponent => φ C = C').card := by
    intro C'
    obtain ⟨v, rfl⟩ := C'.exists_rep
    let C₁ : H.ConnectedComponent := H.connectedComponentMk v
    have hC₁ : φ C₁ = H'.connectedComponentMk v := hφ_mk v
    obtain ⟨C₂, hne, hC₂⟩ := hpartner C₁
    have hsub : ({C₁, C₂} : Finset H.ConnectedComponent) ⊆
        Finset.univ.filter fun C => φ C = H'.connectedComponentMk v := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hC with rfl | rfl
      · exact hC₁
      · exact hC₂.trans hC₁
    have h2 : ({C₁, C₂} : Finset H.ConnectedComponent).card = 2 := Finset.card_pair hne.symm
    exact h2 ▸ Finset.card_le_card hsub
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc 2 * Fintype.card H'.ConnectedComponent
      = ∑ _C' : H'.ConnectedComponent, 2 := by simp [mul_comm]
    _ ≤ ∑ C' : H'.ConnectedComponent,
          (Finset.univ.filter fun C : H.ConnectedComponent => φ C = C').card :=
        Finset.sum_le_sum fun C' _ => hfiber_ge2 C'
    _ = Fintype.card H.ConnectedComponent := by
        simpa using (Finset.card_eq_sum_card_fiberwise (f := φ)
          (s := (Finset.univ : Finset H.ConnectedComponent))
          (t := (Finset.univ : Finset H'.ConnectedComponent))
          (fun _ _ => Finset.mem_univ _)).symm

/-- **Borůvka `⌈log₂ |V|⌉` Parallel Round Bound (`main.tex:658-660`)**: iterating the Borůvka
parallel step `S ↦ S ∪ boruvkaBatch edge weight S` from `∅` produces the unique minimum-weight
spanning tree in at most `⌈log₂ |V|⌉` parallel rounds. -/
theorem boruvka_rounds_le_clog (hnotDiag : ∀ e, ¬ (edge e).IsDiag)
    (hinj_edge : Function.Injective edge) (hinj_wt : Function.Injective weight)
    (hconn : (edgeSubgraph edge Finset.univ).Connected) :
    let step : Finset (Fin m) → Finset (Fin m) := fun S => S ∪ boruvkaBatch edge weight S
    let S_final := step^[Nat.clog 2 (Nat.card V)] ∅
    minSpanningTreePred edge weight ((ChainPoset.boolLatticeEquivFinset m).symm S_final) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT⟩ := exists_mst_of_connected edge weight hconn
  let step : Finset (Fin m) → Finset (Fin m) := fun S => S ∪ boruvkaBatch edge weight S
  have hinv : ∀ k : ℕ,
      step^[k] ∅ ⊆ ChainPoset.boolLatticeEquivFinset m T ∧
      (Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent = 1 ∨
        2 ^ k * Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent ≤ Nat.card V) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Finset.empty_subset _, Or.inr ?_⟩
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      have hbot : edgeSubgraph edge (∅ : Finset (Fin m)) = ⊥ := by
        ext u v; rw [edgeSubgraph_adj]; simp
      rw [hbot]
      have hbot_eq : ∀ {x y : V}, (⊥ : SimpleGraph V).Reachable x y → x = y := by
        intro x y ⟨p⟩
        cases p with
        | nil => rfl
        | cons hab _ => exact hab.elim
      have hcard_bot : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_congr
          { toFun := fun C => Classical.choose C.exists_rep
            invFun := fun v => (⊥ : SimpleGraph V).connectedComponentMk v
            left_inv := fun C => Classical.choose_spec C.exists_rep
            right_inv := fun v =>
              hbot_eq (SimpleGraph.ConnectedComponent.exact
                (Classical.choose_spec (((⊥ : SimpleGraph V).connectedComponentMk v).exists_rep))) }
      exact hcard_bot.le
    | succ k ih =>
      rcases ih with ⟨hsub, hcomp⟩
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · exact Finset.union_subset hsub ((boruvkaBatch_subset_mst_sdiff edge weight hnotDiag
          hinj_edge hinj_wt hT).trans Finset.sdiff_subset)
      · have hpos : 0 < Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent := by
          have : Nonempty (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent :=
            ⟨(edgeSubgraph edge (step^[k] ∅)).connectedComponentMk hconn.nonempty.some⟩
          exact Nat.card_pos
        by_cases h1 : Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent = 1
        · left
          have hpos' : 0 < Nat.card (edgeSubgraph edge (step (step^[k] ∅))).ConnectedComponent := by
            have : Nonempty (edgeSubgraph edge (step (step^[k] ∅))).ConnectedComponent :=
              ⟨(edgeSubgraph edge (step (step^[k] ∅))).connectedComponentMk hconn.nonempty.some⟩
            exact Nat.card_pos
          have hle_graph :
              edgeSubgraph edge (step^[k] ∅) ≤ edgeSubgraph edge (step (step^[k] ∅)) :=
            edgeSubgraph_mono edge Finset.subset_union_left
          have hsurj : Function.Surjective
              (SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle_graph)) := by
            intro C'
            obtain ⟨v, rfl⟩ := C'.exists_rep
            exact ⟨(edgeSubgraph edge (step^[k] ∅)).connectedComponentMk v,
              SimpleGraph.ConnectedComponent.map_mk _ v⟩
          have hle_card : Nat.card (edgeSubgraph edge (step (step^[k] ∅))).ConnectedComponent ≤
              Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent :=
            Nat.card_le_card_of_surjective _ hsurj
          omega
        · have hge2 : 2 ≤ Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent := by omega
          have hhalf := card_components_boruvkaStep_le edge weight hconn (step^[k] ∅) hge2
          rcases hcomp with hcomp1 | hcomp2
          · exact absurd hcomp1 h1
          · right
            calc 2 ^ (k + 1) * Nat.card (edgeSubgraph edge (step (step^[k] ∅))).ConnectedComponent
                = 2 ^ k * (2 * Nat.card
                    (edgeSubgraph edge (step (step^[k] ∅))).ConnectedComponent) := by
                  rw [pow_succ]; ring
              _ ≤ 2 ^ k * Nat.card (edgeSubgraph edge (step^[k] ∅)).ConnectedComponent :=
                  Nat.mul_le_mul_left _ hhalf
              _ ≤ Nat.card V := hcomp2
  obtain ⟨hsub, hcomp⟩ := hinv (Nat.clog 2 (Nat.card V))
  dsimp only
  set S_final := step^[Nat.clog 2 (Nat.card V)] ∅
  have hcard1 : Nat.card (edgeSubgraph edge S_final).ConnectedComponent = 1 := by
    rcases hcomp with h1 | h2
    · exact h1
    · have hpos : 0 < Nat.card (edgeSubgraph edge S_final).ConnectedComponent := by
        have : Nonempty (edgeSubgraph edge S_final).ConnectedComponent :=
          ⟨(edgeSubgraph edge S_final).connectedComponentMk hconn.nonempty.some⟩
        exact Nat.card_pos
      have hpow : Nat.card V ≤ 2 ^ Nat.clog 2 (Nat.card V) := Nat.le_pow_clog (by omega) _
      by_contra hne1
      have hge2 : 2 ≤ Nat.card (edgeSubgraph edge S_final).ConnectedComponent := by omega
      have hVpos : 0 < Nat.card V := by
        have : Nonempty V := hconn.nonempty
        exact Nat.card_pos
      nlinarith
  have hconn_final : (edgeSubgraph edge S_final).Connected := by
    have : Nonempty V := hconn.nonempty
    have hsubsing : Subsingleton (edgeSubgraph edge S_final).ConnectedComponent := by
      rw [Nat.card_eq_fintype_card] at hcard1
      exact Fintype.card_le_one_iff_subsingleton.1 hcard1.le
    refine ⟨fun u v => ?_⟩
    exact SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  have hle_T : edgeSubgraph edge S_final ≤
      edgeSubgraph edge (ChainPoset.boolLatticeEquivFinset m T) :=
    edgeSubgraph_mono edge hsub
  have htree_final : (edgeSubgraph edge S_final).IsTree :=
    ⟨hconn_final, hT.1.isAcyclic.anti hle_T⟩
  have heq_T : (ChainPoset.boolLatticeEquivFinset m).symm S_final = T := by
    have hI_le_T : (ChainPoset.boolLatticeEquivFinset m).symm S_final ≤ T := by
      rw [← (ChainPoset.boolLatticeEquivFinset m).le_iff_le, OrderIso.apply_symm_apply]
      exact hsub
    exact (isEquilevel_spanningTree edge hnotDiag hinj_edge).eq_of_le
      (by rw [spanningTreePred_iff, OrderIso.apply_symm_apply]; exact htree_final) hT.1 hI_le_T
  exact heq_T.symm ▸ hT

end BoruvkaMST

end Papers.arxiv_2311_06206
