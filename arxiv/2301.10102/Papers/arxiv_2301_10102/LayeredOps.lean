module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.LayeredFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Formula Operations for the Partitioning PRG (Section 4)

Formalizes the structural transformations on `DNF`, `CNF`, and `LayeredFormula` used in Section 4
of Lyu's paper:
- Negated-DNF and width-1 DNF conversions to `CNF` (`dnfNegToCNF`, `widthOneDNFToCNF`,
  `layeredOneWidthOneToCNF`).
- Bitwise XOR-shift invariance (`xorShiftLit`, `xorShiftCNF`, `xorShiftDNF`, `xorShiftLayered`).
- Active variable tracking (`dnfActiveVars`, `layeredActiveVars`), active-set projection bounds
  for `LayeredFormula.collapse` (`collapse_length_and_activeVars_le`), leaf-conditioning
  conjunction (`conjoinTermNegLayered`), and deterministic active-set collapse
  (`deterministic_partialDT_of_activeVars`).
-/

public section

namespace Papers.arxiv_2301_10102

/-! ### Negated-DNF and Width-1 DNF Conversions to CNF -/

/-- De Morgan negation of a `DNF n` as an exact `CNF n` with the same number of clauses as terms. -/
@[expose] def dnfNegToCNF {n : ℕ} (D : DNF n) : CNF n :=
  D.map fun T => T.map litNeg

/-- `dnfNegToCNF` preserves list length. -/
theorem dnfNegToCNF_length {n : ℕ} (D : DNF n) :
    (dnfNegToCNF D).length = D.length := by
  simp [dnfNegToCNF]

/-- `dnfNegToCNF D` evaluates to the Boolean negation of `D`. -/
theorem dnfNegToCNF_eval {n : ℕ} (D : DNF n) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (dnfNegToCNF D) = !(Cslib.Logic.PL.DNF.eval x D) := by
  unfold dnfNegToCNF Cslib.Logic.PL.CNF.eval Cslib.Logic.PL.DNF.eval
  induction D with
  | nil => rfl
  | cons T tl ih =>
    simp only [List.map_cons, List.all_cons, List.any_cons, Bool.not_or, ih]
    congr 1
    unfold Cslib.Logic.PL.Clause.eval Cslib.Logic.PL.Term.eval
    induction T with
    | nil => rfl
    | cons l ls ihl =>
      simp only [List.map_cons, List.any_cons, List.all_cons, Bool.not_and, ihl]
      congr 1
      simp only [litNeg_eval]

/-- Convert any width-`1` `DNF n` into an equivalent `CNF n` of length `≤ 1`. -/
@[expose] def widthOneDNFToCNF {n : ℕ} (G : DNF n) : CNF n :=
  if G.any List.isEmpty then [] else [G.filterMap List.head?]

/-- `widthOneDNFToCNF G` has at most one clause. -/
theorem widthOneDNFToCNF_length_le {n : ℕ} (G : DNF n) :
    (widthOneDNFToCNF G).length ≤ 1 := by
  unfold widthOneDNFToCNF
  split_ifs <;> simp

/-- `widthOneDNFToCNF G` agrees with `G` whenever `G.WidthAtMost 1`. -/
theorem widthOneDNFToCNF_eval {n : ℕ} {G : DNF n} (hw : G.WidthAtMost 1) (x : Assignment n) :
    Cslib.Logic.PL.CNF.eval x (widthOneDNFToCNF G) = Cslib.Logic.PL.DNF.eval x G := by
  unfold widthOneDNFToCNF
  cases hemp : G.any List.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Logic.PL.CNF.eval, List.all_cons,
      List.all_nil, Bool.and_true]
    unfold Cslib.Logic.PL.Clause.eval Cslib.Logic.PL.DNF.eval
    induction G with
    | nil => rfl
    | cons T tl ih =>
      have hne_T : T.isEmpty = false := by
        cases h : T.isEmpty
        · rfl
        · exfalso; simp [h] at hemp
      have hemp_tl : tl.any List.isEmpty = false := by
        cases h : tl.any List.isEmpty
        · rfl
        · exfalso; simp [h] at hemp
      have hlen_T : T.length ≤ 1 := hw T List.mem_cons_self
      cases T with
      | nil => cases hne_T
      | cons l ls =>
        have hls_nil : ls = [] := by
          cases ls with
          | nil => rfl
          | cons _ _ => simp at hlen_T
        subst hls_nil
        simp only [List.filterMap_cons, List.head?_cons, List.any_cons,
          Cslib.Logic.PL.Term.eval, List.all_cons, List.all_nil, Bool.and_true]
        congr 1
        exact ih (fun T' hT' => hw T' (List.mem_cons_of_mem _ hT')) hemp_tl
  · simp only [↓reduceIte]
    rcases List.any_eq_true.mp hemp with ⟨T, hTG, hTe⟩
    have hTnil : T = [] := List.isEmpty_iff.mp hTe
    subst hTnil
    have htrue : Cslib.Logic.PL.DNF.eval x G = true :=
      (Cslib.Logic.PL.DNF.eval_eq_true_iff x G).mpr ⟨[], hTG, rfl⟩
    rw [htrue]
    rfl

/-- Convert any `step : LayeredFormula n 1` whose bottom DNFs have width `≤ 1` into
`(isNeg, C : CNF n)` with `C.length ≤ step.nodeCount`. -/
@[expose] def layeredOneWidthOneToCNF {n : ℕ} (step : LayeredFormula n 1) : Bool × CNF n :=
  match step with
  | .dnf G => (false, widthOneDNFToCNF G)
  | .orNeg cs => (true, cs.flatMap widthOneDNFToCNF)

/-- Specification of `layeredOneWidthOneToCNF`. -/
theorem layeredOneWidthOneToCNF_spec {n : ℕ} (step : LayeredFormula n 1)
    (hw : ∀ G ∈ step.bottomDNFs, G.WidthAtMost 1) :
    let res := layeredOneWidthOneToCNF step
    (∀ x : Assignment n,
      step.eval x = if res.1 then !(Cslib.Logic.PL.CNF.eval x res.2)
        else Cslib.Logic.PL.CNF.eval x res.2) ∧
    res.2.length ≤ step.nodeCount := by
  cases step with
  | dnf G =>
    have hG : G.WidthAtMost 1 := hw G (List.mem_singleton_self G)
    refine ⟨fun x => ?_, ?_⟩
    · simp only [layeredOneWidthOneToCNF, Bool.false_eq_true, ↓reduceIte]
      exact (widthOneDNFToCNF_eval hG x).symm
    · exact widthOneDNFToCNF_length_le G
  | orNeg cs =>
    let gs : List (DNF n) := cs
    have hgs : ∀ G ∈ gs, G.WidthAtMost 1 := by
      intro G hGm
      refine hw G ?_
      change G ∈ gs.flatMap (fun D => [D])
      exact List.mem_flatMap.mpr ⟨G, hGm, List.mem_singleton_self G⟩
    refine ⟨fun x => ?_, ?_⟩
    · change gs.any (fun G => !(Cslib.Logic.PL.DNF.eval x G)) =
        !(Cslib.Logic.PL.CNF.eval x (gs.flatMap widthOneDNFToCNF))
      have hall : ∀ l : List (DNF n), (∀ G ∈ l, G.WidthAtMost 1) →
          Cslib.Logic.PL.CNF.eval x (l.flatMap widthOneDNFToCNF) =
            l.all (fun G => Cslib.Logic.PL.DNF.eval x G) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons G tl ihl =>
          have h1 : ∀ c1 c2 : CNF n,
              Cslib.Logic.PL.CNF.eval x (c1 ++ c2) =
                (Cslib.Logic.PL.CNF.eval x c1 && Cslib.Logic.PL.CNF.eval x c2) :=
            fun c1 c2 => List.all_append
          have hG0 : Cslib.Logic.PL.CNF.eval x (widthOneDNFToCNF G) =
              Cslib.Logic.PL.DNF.eval x G :=
            widthOneDNFToCNF_eval (hl G List.mem_cons_self) x
          rw [List.flatMap_cons, h1, hG0,
            ihl (fun G' hG' => hl G' (List.mem_cons_of_mem G hG')), List.all_cons]
      rw [hall gs hgs]
      clear hw hgs hall
      induction gs with
      | nil => rfl
      | cons G tl ihl =>
        simp only [List.any_cons, List.all_cons, Bool.not_and, ihl]
    · change (gs.flatMap widthOneDNFToCNF).length ≤ max 1 (gs.map (fun _ : DNF n => (1 : ℕ))).sum
      refine le_trans ?_ (Nat.le_max_right 1 _)
      clear hw hgs
      induction gs with
      | nil => simp
      | cons G tl ihl =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have h1 := widthOneDNFToCNF_length_le G
        omega

/-! ### Bitwise XOR-Shift Invariance of Literals, Clauses, CNFs, DNFs, and `LayeredFormula` -/

/-- Flip literal polarity on coordinates where `a : Assignment n` is `true`. -/
@[expose] def xorShiftLit {n : ℕ} (a : Assignment n) (l : Literal n) : Literal n :=
  if a l.1 then litNeg l else l

/-- `xorShiftLit` preserves the variable index of a literal. -/
theorem xorShiftLit_var {n : ℕ} (a : Assignment n) (l : Literal n) :
    (xorShiftLit a l).1 = l.1 := by
  unfold xorShiftLit
  split_ifs <;> rfl

/-- Evaluating `xorShiftLit a l` at `x` equals evaluating `l` at `xorAssign x a`. -/
theorem xorShiftLit_eval {n : ℕ} (a x : Assignment n) (l : Literal n) :
    Cslib.Logic.PL.Literal.eval x (xorShiftLit a l) =
      Cslib.Logic.PL.Literal.eval (xorAssign x a) l := by
  unfold xorShiftLit
  rcases l with ⟨v, pos⟩
  cases ha : a v with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Logic.PL.Literal.eval, xorAssign_eval, ha,
      Bool.xor_false]
  | true =>
    simp only [↓reduceIte, Cslib.Logic.PL.Literal.eval, litNeg_fst, litNeg_snd, xorAssign_eval,
      ha, Bool.xor_true]
    cases pos <;> cases x v <;> rfl

/-- Shift a `CNF n` by `a : Assignment n`, preserving clause count and clause widths. -/
@[expose] def xorShiftCNF {n : ℕ} (a : Assignment n) (C : CNF n) : CNF n :=
  C.map fun cl => cl.map (xorShiftLit a)

/-- `xorShiftCNF` preserves clause count. -/
theorem xorShiftCNF_length {n : ℕ} (a : Assignment n) (C : CNF n) :
    (xorShiftCNF a C).length = C.length := by
  simp [xorShiftCNF]

/-- Evaluating `xorShiftCNF a C` at `x` equals evaluating `C` at `xorAssign x a`. -/
theorem xorShiftCNF_eval {n : ℕ} (a x : Assignment n) (C : CNF n) :
    Cslib.Logic.PL.CNF.eval x (xorShiftCNF a C) = Cslib.Logic.PL.CNF.eval (xorAssign x a) C := by
  unfold xorShiftCNF Cslib.Logic.PL.CNF.eval
  induction C with
  | nil => rfl
  | cons cl tl ih =>
    simp only [List.map_cons, List.all_cons, ih]
    congr 1
    unfold Cslib.Logic.PL.Clause.eval
    induction cl with
    | nil => rfl
    | cons l ls ihl =>
      simp only [List.map_cons, List.any_cons, xorShiftLit_eval, ihl]

/-- Shift a `DNF n` by `a : Assignment n`, preserving term count and widths. -/
@[expose] def xorShiftDNF {n : ℕ} (a : Assignment n) (G : DNF n) : DNF n :=
  G.map fun T => T.map (xorShiftLit a)

/-- `xorShiftDNF` preserves term count. -/
theorem xorShiftDNF_length {n : ℕ} (a : Assignment n) (G : DNF n) :
    (xorShiftDNF a G).length = G.length := by
  simp [xorShiftDNF]

/-- Evaluating `xorShiftDNF a G` at `x` equals evaluating `G` at `xorAssign x a`. -/
theorem xorShiftDNF_eval {n : ℕ} (a x : Assignment n) (G : DNF n) :
    Cslib.Logic.PL.DNF.eval x (xorShiftDNF a G) = Cslib.Logic.PL.DNF.eval (xorAssign x a) G := by
  unfold xorShiftDNF Cslib.Logic.PL.DNF.eval
  induction G with
  | nil => rfl
  | cons T tl ih =>
    simp only [List.map_cons, List.any_cons, ih]
    congr 1
    unfold Cslib.Logic.PL.Term.eval
    induction T with
    | nil => rfl
    | cons l ls ihl =>
      simp only [List.map_cons, List.all_cons, xorShiftLit_eval, ihl]

/-- `xorShiftDNF` preserves DNF width bounds. -/
theorem xorShiftDNF_widthAtMost {n k : ℕ} (a : Assignment n) {G : DNF n}
    (hw : G.WidthAtMost k) : (xorShiftDNF a G).WidthAtMost k := by
  intro T' hT'
  rcases List.mem_map.mp hT' with ⟨T, hTG, rfl⟩
  simpa using hw T hTG

/-- Shift every bottom DNF of a `LayeredFormula n m` by `a : Assignment n`. -/
@[expose] def xorShiftLayered {n : ℕ} (a : Assignment n) :
    {m : ℕ} → LayeredFormula n m → LayeredFormula n m :=
  @Nat.rec (fun m => LayeredFormula n m → LayeredFormula n m)
    (fun G => xorShiftDNF a G)
    (fun _ ih step =>
      match step with
      | .dnf G => .dnf (xorShiftDNF a G)
      | .orNeg cs => .orNeg (cs.map ih))

/-- Specification of `xorShiftLayered`: shifts evaluation by `xorAssign · a` while preserving
`nodeCount` and mapping `bottomDNFs` by `xorShiftDNF a`. -/
theorem xorShiftLayered_spec {n : ℕ} (a : Assignment n) :
    ∀ {m : ℕ} (F : LayeredFormula n m),
      (∀ x : Assignment n, (xorShiftLayered a F).eval x = F.eval (xorAssign x a)) ∧
      (xorShiftLayered a F).nodeCount = F.nodeCount ∧
      (xorShiftLayered a F).bottomDNFs = F.bottomDNFs.map (xorShiftDNF a) := by
  intro m
  induction m with
  | zero =>
    intro G
    exact ⟨fun x => xorShiftDNF_eval a x G, rfl, rfl⟩
  | succ m ih =>
    intro step
    cases step with
    | dnf G =>
      exact ⟨fun x => xorShiftDNF_eval a x G, rfl, rfl⟩
    | orNeg cs =>
      refine ⟨fun x => ?_, ?_, ?_⟩
      · change (cs.map (@xorShiftLayered n a m)).any (fun c => !(c.eval x)) =
          cs.any (fun c => !(c.eval (xorAssign x a)))
        rw [List.any_map]
        induction cs with
        | nil => rfl
        | cons c tl ihl =>
          simp only [List.any_cons, Function.comp_apply, (ih c).1 x, ihl]
      · change max 1 ((cs.map (@xorShiftLayered n a m)).map LayeredFormula.nodeCount).sum =
          max 1 (cs.map LayeredFormula.nodeCount).sum
        rw [List.map_map]
        congr 2
        exact List.map_congr_left fun c _ => (ih c).2.1
      · change (cs.map (@xorShiftLayered n a m)).flatMap LayeredFormula.bottomDNFs =
          (cs.flatMap LayeredFormula.bottomDNFs).map (xorShiftDNF a)
        induction cs with
        | nil => rfl
        | cons c tl ihl =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, (ih c).2.2, ihl]

/-! ### Active Coordinate Tracking and Decision-Tree Projection -/

/-- Set of input coordinates mentioned anywhere in `G : DNF n`. -/
@[expose] def dnfActiveVars {n : ℕ} (G : DNF n) : Finset (Fin n) :=
  (G.flatten.map litVar).toFinset

/-- `xorShiftDNF` preserves active variables. -/
theorem dnfActiveVars_xorShiftDNF {n : ℕ} (a : Assignment n) (G : DNF n) :
    dnfActiveVars (xorShiftDNF a G) = dnfActiveVars G := by
  unfold dnfActiveVars xorShiftDNF
  congr 1
  induction G with
  | nil => rfl
  | cons T tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => xorShiftLit_var a l

/-- `DNF.eval` depends only on coordinates in `dnfActiveVars G`. -/
theorem dnf_eval_eq_of_eq_on_activeVars {n : ℕ} (G : DNF n) {x y : Assignment n}
    (heq : ∀ v ∈ dnfActiveVars G, x v = y v) :
    Cslib.Logic.PL.DNF.eval x G = Cslib.Logic.PL.DNF.eval y G := by
  unfold Cslib.Logic.PL.DNF.eval
  have hterm : ∀ T_t : Term n, (∀ l ∈ T_t, x l.1 = y l.1) →
      T_t.all (Cslib.Logic.PL.Literal.eval x) = T_t.all (Cslib.Logic.PL.Literal.eval y) := by
    intro T_t hT
    induction T_t with
    | nil => rfl
    | cons l ls ihl =>
      simp only [List.all_cons, Cslib.Logic.PL.Literal.eval, hT l List.mem_cons_self,
        ihl (fun l' hl' => hT l' (List.mem_cons_of_mem l hl'))]
  have hall : ∀ D : DNF n, (∀ l ∈ D.flatten, x l.1 = y l.1) →
      D.any (Cslib.Logic.PL.Term.eval x) = D.any (Cslib.Logic.PL.Term.eval y) := by
    intro D hD
    induction D with
    | nil => rfl
    | cons T tl ih =>
      simp only [List.any_cons]
      congr 1
      · unfold Cslib.Logic.PL.Term.eval
        exact hterm T (fun l hl => hD l (List.mem_flatten.mpr ⟨T, List.mem_cons_self, hl⟩))
      · exact ih fun l hl => by
          rcases List.mem_flatten.mp hl with ⟨T', hT', hlT'⟩
          exact hD l (List.mem_flatten.mpr ⟨T', List.mem_cons_of_mem T hT', hlT'⟩)
  refine hall G fun l hl => heq l.1 ?_
  unfold dnfActiveVars
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Set of input coordinates mentioned in any bottom DNF of `F : LayeredFormula n m`. -/
@[expose] def layeredActiveVars {n : ℕ} {m : ℕ} (F : LayeredFormula n m) : Finset (Fin n) :=
  (F.bottomDNFs.flatMap fun G => G.flatten.map litVar).toFinset

/-- Active variables of each bottom DNF are contained in `layeredActiveVars F`. -/
theorem dnfActiveVars_subset_layeredActiveVars {n m : ℕ} (F : LayeredFormula n m)
    {G : DNF n} (hG : G ∈ F.bottomDNFs) :
    dnfActiveVars G ⊆ layeredActiveVars F := by
  intro v hv
  unfold dnfActiveVars at hv
  unfold layeredActiveVars
  rw [List.mem_toFinset] at hv ⊢
  exact List.mem_flatMap.mpr ⟨G, hG, hv⟩

/-- `xorShiftLayered` preserves active variables. -/
theorem layeredActiveVars_xorShiftLayered {n m : ℕ} (a : Assignment n) (F : LayeredFormula n m) :
    layeredActiveVars (xorShiftLayered a F) = layeredActiveVars F := by
  ext v
  unfold layeredActiveVars
  rw [(xorShiftLayered_spec a F).2.2]
  simp only [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨G', hG', hv⟩
    rcases List.mem_map.mp hG' with ⟨G, hG, rfl⟩
    have hv' : v ∈ dnfActiveVars (xorShiftDNF a G) := List.mem_toFinset.mpr hv
    rw [dnfActiveVars_xorShiftDNF] at hv'
    exact ⟨G, hG, List.mem_toFinset.mp hv'⟩
  · rintro ⟨G, hG, hv⟩
    have hv' : v ∈ dnfActiveVars G := List.mem_toFinset.mpr hv
    rw [← dnfActiveVars_xorShiftDNF a G] at hv'
    exact ⟨xorShiftDNF a G, List.mem_map.mpr ⟨G, hG, rfl⟩, List.mem_toFinset.mp hv'⟩

/-- The number of active variables of `F` is at most the sum of leaf counts of its bottom DNFs. -/
theorem card_layeredActiveVars_le_sum_leafCount {n m : ℕ} (F : LayeredFormula n m) :
    (layeredActiveVars F).card ≤ (F.bottomDNFs.map dnfLeafCount).sum := by
  unfold layeredActiveVars
  calc
    ((F.bottomDNFs.flatMap fun G => G.flatten.map litVar).toFinset).card
      ≤ (F.bottomDNFs.flatMap fun G => G.flatten.map litVar).length :=
        List.toFinset_card_le _
    _ = (F.bottomDNFs.map dnfLeafCount).sum := by
        induction F.bottomDNFs with
        | nil => rfl
        | cons G tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_flatten, List.map_cons, List.sum_cons, dnfLeafCount_eq_sum, ih]

/-- Active variables of `dtFalsePaths (dtProjectVars V T)` (and its negation) lie inside `V`. -/
theorem dnfActiveVars_dtFalsePaths_project_subset {n : ℕ} (V : Finset (Fin n)) :
    ∀ (T : DecisionTree n),
      dnfActiveVars (dtFalsePaths (dtProjectVars V T)) ⊆ V ∧
      dnfActiveVars (dtFalsePaths (dtNeg (dtProjectVars V T))) ⊆ V := by
  intro T
  have haux : ∀ S : DecisionTree n,
      (∀ T_term ∈ dtFalsePaths S, ∀ l ∈ T_term, l.1 ∈ V) →
      dnfActiveVars (dtFalsePaths S) ⊆ V := by
    intro S hS u hu
    unfold dnfActiveVars at hu
    rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨l, hl, rfl⟩
    rcases List.mem_flatten.mp hl with ⟨T_term, hTt, hlT⟩
    exact hS T_term hTt l hlT
  have htree : ∀ S : DecisionTree n,
      (∀ T_term ∈ dtFalsePaths (dtProjectVars V S), ∀ l ∈ T_term, l.1 ∈ V) ∧
      (∀ T_term ∈ dtFalsePaths (dtNeg (dtProjectVars V S)), ∀ l ∈ T_term, l.1 ∈ V) := by
    intro S
    induction S with
    | leaf b =>
      cases b <;> simp
    | node v lo hi ihlo ihhi =>
      rw [dtProjectVars_node]
      by_cases hv : v ∈ V
      · simp only [hv, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro T_term hTt l hl
          simp only [dtFalsePaths_node, List.mem_append] at hTt
          rcases hTt with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t0, ht0, rfl⟩
            rcases List.mem_cons.mp hl with rfl | hlt0
            · exact hv
            · exact ihlo.1 t0 ht0 l hlt0
          · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
            rcases List.mem_cons.mp hl with rfl | hlt0
            · exact hv
            · exact ihhi.1 t0 ht0 l hlt0
        · intro T_term hTt l hl
          change T_term ∈ dtFalsePaths (.node v (dtNeg (dtProjectVars V lo))
            (dtNeg (dtProjectVars V hi))) at hTt
          simp only [dtFalsePaths_node, List.mem_append] at hTt
          rcases hTt with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t0, ht0, rfl⟩
            rcases List.mem_cons.mp hl with rfl | hlt0
            · exact hv
            · exact ihlo.2 t0 ht0 l hlt0
          · rcases List.mem_map.mp h2 with ⟨t0, ht0, rfl⟩
            rcases List.mem_cons.mp hl with rfl | hlt0
            · exact hv
            · exact ihhi.2 t0 ht0 l hlt0
      · simp only [hv, ↓reduceIte]
        exact ihlo
  exact ⟨haux _ (htree T).1, haux _ (htree T).2⟩

private theorem list_sum_map_one_ops {α : Type*} (l : List α) :
    (l.map fun _ => (1 : ℕ)).sum = l.length := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- Strengthened bottom-length and active-coordinate bounds for `LayeredFormula.collapse`. -/
theorem collapse_length_and_activeVars_le {n ℓ : ℕ}
    (collapsed : DNF n → DecisionTree n) :
    ∀ {m : ℕ} (F : LayeredFormula n (m + 1)),
      (∀ G ∈ F.bottomDNFs,
        (collapsed G).depth ≤ ℓ ∧
        dnfActiveVars (dtFalsePaths (collapsed G)) ⊆ dnfActiveVars G ∧
        dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) ⊆ dnfActiveVars G) →
      (∀ H ∈ (F.collapse collapsed).bottomDNFs, H.length ≤ F.nodeCount * 2 ^ ℓ) ∧
      layeredActiveVars (F.collapse collapsed) ⊆ layeredActiveVars F := by
  intro m
  induction m with
  | zero =>
    intro step hG
    cases step with
    | dnf G =>
      obtain ⟨hd, _, hact_neg⟩ := hG G (List.mem_singleton_self G)
      refine ⟨?_, ?_⟩
      · intro H hH
        change H ∈ [dtFalsePaths (dtNeg (collapsed G))] at hH
        rw [List.mem_singleton] at hH
        subst hH
        change (dtFalsePaths (dtNeg (collapsed G))).length ≤ 1 * 2 ^ ℓ
        rw [one_mul]
        calc
          (dtFalsePaths (dtNeg (collapsed G))).length ≤ 2 ^ (dtNeg (collapsed G)).depth :=
            dtFalsePaths_length_le _
          _ = 2 ^ (collapsed G).depth := by rw [depth_dtNeg]
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hd
      · intro v hv
        have hv' : v ∈ dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) := by
          unfold layeredActiveVars at hv
          unfold dnfActiveVars
          simpa using hv
        let step0 : LayeredFormula n 1 := LayeredStep.dnf G
        exact dnfActiveVars_subset_layeredActiveVars step0 (List.mem_singleton_self G)
          (hact_neg hv')
    | orNeg cs =>
      let gs : List (DNF n) := cs
      have hgs : ∀ G ∈ gs,
          (collapsed G).depth ≤ ℓ ∧
          dnfActiveVars (dtFalsePaths (collapsed G)) ⊆ dnfActiveVars G ∧
          dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) ⊆ dnfActiveVars G := by
        intro G hGm
        refine hG G ?_
        change G ∈ gs.flatMap (fun D => [D])
        exact List.mem_flatMap.mpr ⟨G, hGm, List.mem_singleton_self G⟩
      refine ⟨?_, ?_⟩
      · intro H hH
        change H ∈ [gs.flatMap fun G => dtFalsePaths (collapsed G)] at hH
        rw [List.mem_singleton] at hH
        subst hH
        change (gs.flatMap fun G => dtFalsePaths (collapsed G)).length ≤
          max 1 (gs.map (fun _ : DNF n => (1 : ℕ))).sum * 2 ^ ℓ
        have hlen_le : ∀ l : List (DNF n),
            (∀ G ∈ l, (collapsed G).depth ≤ ℓ) →
            (l.flatMap fun G => dtFalsePaths (collapsed G)).length ≤
              (l.map (fun _ : DNF n => (1 : ℕ))).sum * 2 ^ ℓ := by
          intro l hl
          induction l with
          | nil => simp
          | cons G tl ihl =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
            have h1 : (dtFalsePaths (collapsed G)).length ≤ 2 ^ ℓ :=
              le_trans (dtFalsePaths_length_le _)
                (Nat.pow_le_pow_right (by norm_num) (hl G List.mem_cons_self))
            have h2 := ihl fun G' hG' => hl G' (List.mem_cons_of_mem G hG')
            calc
              (dtFalsePaths (collapsed G)).length +
                  (tl.flatMap fun G' => dtFalsePaths (collapsed G')).length
                ≤ 2 ^ ℓ + (tl.map fun _ => 1).sum * 2 ^ ℓ := add_le_add h1 h2
              _ = (1 + (tl.map fun _ => 1).sum) * 2 ^ ℓ := by ring
        exact le_trans (hlen_le gs fun G hGm => (hgs G hGm).1)
          (Nat.mul_le_mul_right _ (Nat.le_max_right 1 _))
      · intro v hv
        unfold layeredActiveVars at hv ⊢
        change v ∈ ((([gs.flatMap fun G => dtFalsePaths (collapsed G)]).flatMap
          fun D => D.flatten.map litVar).toFinset) at hv
        rw [List.mem_toFinset] at hv ⊢
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv
        rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
        rcases List.mem_flatten.mp hl with ⟨T_term, hTt, hlT⟩
        rcases List.mem_flatMap.mp hTt with ⟨G, hGm, hTG⟩
        have hvar_in : l.1 ∈ dnfActiveVars (dtFalsePaths (collapsed G)) := by
          unfold dnfActiveVars
          exact List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨T_term, hTG, hlT⟩, rfl⟩)
        have hvar_G : l.1 ∈ dnfActiveVars G := (hgs G hGm).2.1 hvar_in
        unfold dnfActiveVars at hvar_G
        have hmem_F : G ∈ LayeredFormula.bottomDNFs (m := 1) (LayeredStep.orNeg cs) := by
          change G ∈ gs.flatMap (fun D => [D])
          exact List.mem_flatMap.mpr ⟨G, hGm, List.mem_singleton_self G⟩
        exact List.mem_flatMap.mpr ⟨G, hmem_F, List.mem_toFinset.mp hvar_G⟩
  | succ m ih =>
    intro step hG
    cases step with
    | dnf G =>
      obtain ⟨hd, _, hact_neg⟩ := hG G (List.mem_singleton_self G)
      refine ⟨?_, ?_⟩
      · intro H hH
        change H ∈ [dtFalsePaths (dtNeg (collapsed G))] at hH
        rw [List.mem_singleton] at hH
        subst hH
        change (dtFalsePaths (dtNeg (collapsed G))).length ≤ 1 * 2 ^ ℓ
        rw [one_mul]
        calc
          (dtFalsePaths (dtNeg (collapsed G))).length ≤ 2 ^ (dtNeg (collapsed G)).depth :=
            dtFalsePaths_length_le _
          _ = 2 ^ (collapsed G).depth := by rw [depth_dtNeg]
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hd
      · intro v hv
        have hv' : v ∈ dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) := by
          unfold layeredActiveVars at hv
          unfold dnfActiveVars
          simpa using hv
        let step0 : LayeredFormula n (m + 2) := LayeredStep.dnf G
        exact dnfActiveVars_subset_layeredActiveVars step0 (List.mem_singleton_self G)
          (hact_neg hv')
    | orNeg cs =>
      have hchildren : ∀ c ∈ cs, ∀ G ∈ c.bottomDNFs,
          (collapsed G).depth ≤ ℓ ∧
          dnfActiveVars (dtFalsePaths (collapsed G)) ⊆ dnfActiveVars G ∧
          dnfActiveVars (dtFalsePaths (dtNeg (collapsed G))) ⊆ dnfActiveVars G := by
        intro c hc G hGc
        refine hG G ?_
        change G ∈ cs.flatMap LayeredFormula.bottomDNFs
        exact List.mem_flatMap.mpr ⟨c, hc, hGc⟩
      refine ⟨?_, ?_⟩
      · intro H hH
        change H ∈ (cs.map (LayeredFormula.collapse collapsed)).flatMap
            LayeredFormula.bottomDNFs at hH
        rcases List.mem_flatMap.mp hH with ⟨c', hc', hHc'⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        let step0 : LayeredFormula n (m + 2) := LayeredStep.orNeg cs
        have hc_le : c.nodeCount ≤ step0.nodeCount := by
          change c.nodeCount ≤ max 1 (cs.map LayeredFormula.nodeCount).sum
          refine le_trans ?_ (Nat.le_max_right 1 _)
          exact List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        exact le_trans ((ih c (hchildren c hc)).1 H hHc')
          (Nat.mul_le_mul_right _ hc_le)
      · intro v hv
        unfold layeredActiveVars at hv ⊢
        rw [List.mem_toFinset] at hv ⊢
        change v ∈ ((cs.map (LayeredFormula.collapse collapsed)).flatMap
            LayeredFormula.bottomDNFs).flatMap (fun G => G.flatten.map litVar) at hv
        rcases List.mem_flatMap.mp hv with ⟨H, hH, hvH⟩
        rcases List.mem_flatMap.mp hH with ⟨c', hc', hHc'⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        have hv_col : v ∈ layeredActiveVars (c.collapse collapsed) := by
          unfold layeredActiveVars
          exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨H, hHc', hvH⟩)
        have hv_c : v ∈ layeredActiveVars c := (ih c (hchildren c hc)).2 hv_col
        unfold layeredActiveVars at hv_c
        rcases List.mem_flatMap.mp (List.mem_toFinset.mp hv_c) with ⟨G, hGc, hvG⟩
        change v ∈ (cs.flatMap LayeredFormula.bottomDNFs).flatMap (fun G => G.flatten.map litVar)
        exact List.mem_flatMap.mpr ⟨G, List.mem_flatMap.mpr ⟨c, hc, hGc⟩, hvG⟩

/-! ### Leaf-Conditioning Conjunction and Deterministic Active-Set Collapse -/

/-- Conjoin `Term.eval z pathLits` onto `!(F.eval z)` by adjoining negated literals of `pathLits`
directly into `F : LayeredFormula n m`. -/
@[expose] def conjoinTermNegLayered {n : ℕ} (pathLits : List (Literal n)) :
    {m : ℕ} → LayeredFormula n m → LayeredFormula n m :=
  @Nat.rec (fun m => LayeredFormula n m → LayeredFormula n m)
    (fun D : DNF n => (D ++ pathLits.map (fun l => [litNeg l]) : DNF n))
    (fun m' _ step =>
      match step with
      | .dnf D => .dnf (D ++ pathLits.map (fun l => [litNeg l]))
      | .orNeg sub_cs => .orNeg (sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))))

/-- Specification of `conjoinTermNegLayered`. -/
theorem conjoinTermNegLayered_spec {n : ℕ} (pathLits : List (Literal n)) {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ {m : ℕ} (F : LayeredFormula n m),
      (∀ z : Assignment n,
        (!((conjoinTermNegLayered pathLits F).eval z)) =
          (!(F.eval z) && Cslib.Logic.PL.Term.eval z pathLits)) ∧
      (conjoinTermNegLayered pathLits F).nodeCount ≤ F.nodeCount + pathLits.length ∧
      ((∀ G ∈ F.bottomDNFs, G.WidthAtMost k) →
        (∀ H ∈ (conjoinTermNegLayered pathLits F).bottomDNFs, H.WidthAtMost k) ∧
        (∀ M_D : ℕ, 1 ≤ M_D → (∀ G ∈ F.bottomDNFs, G.length ≤ M_D) →
          ∀ H ∈ (conjoinTermNegLayered pathLits F).bottomDNFs, H.length ≤ M_D + pathLits.length) ∧
        (layeredActiveVars (conjoinTermNegLayered pathLits F)).card ≤
          (layeredActiveVars F).card + pathLits.length) := by
  have hterm_any : ∀ (ls : List (Literal n)) (z : Assignment n),
      (!(ls.any fun l => !(Cslib.Logic.PL.Literal.eval z l))) =
        Cslib.Logic.PL.Term.eval z ls := by
    intro ls z
    unfold Cslib.Logic.PL.Term.eval
    induction ls with
    | nil => rfl
    | cons l tl ih =>
      simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]
  have hd_eval : ∀ (D : DNF n) (z : Assignment n),
      (!(Cslib.Logic.PL.DNF.eval z (D ++ pathLits.map (fun l => [litNeg l])))) =
        (!(Cslib.Logic.PL.DNF.eval z D) && Cslib.Logic.PL.Term.eval z pathLits) := by
    intro D z
    unfold Cslib.Logic.PL.DNF.eval
    rw [List.any_append, Bool.not_or]
    congr 1
    rw [List.any_map, ← hterm_any pathLits z]
    congr 1
    refine List.any_congr rfl fun l => ?_
    simp only [Function.comp_apply, Cslib.Logic.PL.Term.eval, List.all_cons, List.all_nil,
      Bool.and_true, litNeg_eval]
  intro m
  cases m with
  | zero =>
    intro D
    let D0 : DNF n := D
    have hD0_mem : D0 ∈ D.bottomDNFs := List.mem_singleton_self D0
    refine ⟨hd_eval D0, ?_, fun hw => ⟨?_, ?_, ?_⟩⟩
    · change 1 ≤ 1 + pathLits.length
      omega
    · intro H hH T hT
      have hH' : H ∈ [(D0 ++ pathLits.map (fun l => [litNeg l]) : DNF n)] := hH
      rw [List.mem_singleton] at hH'
      subst hH'
      rcases List.mem_append.mp hT with hTD | hTp
      · exact hw D0 hD0_mem T hTD
      · rcases List.mem_map.mp hTp with ⟨l, _, rfl⟩
        simpa using hk1
    · intro M_D _ hMD H hH
      have hH' : H ∈ [(D0 ++ pathLits.map (fun l => [litNeg l]) : DNF n)] := hH
      rw [List.mem_singleton] at hH'
      subst hH'
      rw [List.length_append, List.length_map]
      exact Nat.add_le_add_right (hMD D0 hD0_mem) _
    · have hsub :
          layeredActiveVars (m := 0) (D0 ++ pathLits.map (fun l => [litNeg l]) : DNF n) ⊆
          layeredActiveVars (m := 0) D ∪ (pathLits.map litVar).toFinset := by
        intro v hv
        have hv' : v ∈ ([(D0 ++ pathLits.map (fun l => [litNeg l]) : DNF n)].flatMap
            fun G => G.flatten.map litVar).toFinset := hv
        change v ∈ ([D0].flatMap fun G => G.flatten.map litVar).toFinset ∪
            (pathLits.map litVar).toFinset
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv' ⊢
        rw [List.mem_toFinset] at hv'
        rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
        rcases List.mem_map.mp hv' with ⟨l, hl, rfl⟩
        rcases List.mem_flatten.mp hl with ⟨T, hT, hlT⟩
        rcases List.mem_append.mp hT with hTD | hTp
        · exact Or.inl (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨T, hTD, hlT⟩, rfl⟩)
        · rcases List.mem_map.mp hTp with ⟨l₀, hl₀, rfl⟩
          simp only [List.mem_singleton] at hlT
          subst hlT
          exact Or.inr (List.mem_map.mpr ⟨l₀, hl₀, rfl⟩)
      calc
        (layeredActiveVars (conjoinTermNegLayered pathLits (m := 0) D)).card
          ≤ (layeredActiveVars (m := 0) D ∪ (pathLits.map litVar).toFinset).card :=
            Finset.card_le_card hsub
        _ ≤ (layeredActiveVars (m := 0) D).card + (pathLits.map litVar).toFinset.card :=
            Finset.card_union_le _ _
        _ ≤ (layeredActiveVars (m := 0) D).card + pathLits.length :=
            Nat.add_le_add_left
              (le_trans (List.toFinset_card_le _) (by rw [List.length_map])) _
  | succ m' =>
    intro step
    cases step with
    | dnf D =>
      refine ⟨hd_eval D, ?_, fun hw => ⟨?_, ?_, ?_⟩⟩
      · change 1 ≤ 1 + pathLits.length; omega
      · intro H hH T hT
        change H ∈ [D ++ pathLits.map (fun l => [litNeg l])] at hH
        rw [List.mem_singleton] at hH
        subst hH
        rcases List.mem_append.mp hT with hTD | hTp
        · exact hw D (List.mem_singleton_self D) T hTD
        · rcases List.mem_map.mp hTp with ⟨l, _, rfl⟩
          simpa using hk1
      · intro M_D _ hMD H hH
        change H ∈ [D ++ pathLits.map (fun l => [litNeg l])] at hH
        rw [List.mem_singleton] at hH
        subst hH
        rw [List.length_append, List.length_map]
        exact Nat.add_le_add_right (hMD D (List.mem_singleton_self D)) _
      · have hsub : layeredActiveVars (m := m' + 1)
            (LayeredStep.dnf (D ++ pathLits.map (fun l => [litNeg l]))) ⊆
            layeredActiveVars (m := m' + 1) (LayeredStep.dnf D) ∪
              (pathLits.map litVar).toFinset := by
          intro v hv
          unfold layeredActiveVars at hv ⊢
          simp only [LayeredFormula.bottomDNFs_dnf, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_toFinset, Finset.mem_union] at hv ⊢
          rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
          rcases List.mem_flatten.mp hl with ⟨T, hT, hlT⟩
          rcases List.mem_append.mp hT with hTD | hTp
          · exact Or.inl (List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨T, hTD, hlT⟩, rfl⟩)
          · rcases List.mem_map.mp hTp with ⟨l₀, hl₀, rfl⟩
            simp only [List.mem_singleton] at hlT
            subst hlT
            exact Or.inr (List.mem_map.mpr ⟨l₀, hl₀, rfl⟩)
        calc
          (layeredActiveVars (conjoinTermNegLayered pathLits (m := m' + 1)
              (LayeredStep.dnf D))).card
            ≤ (layeredActiveVars (m := m' + 1) (LayeredStep.dnf D) ∪
                (pathLits.map litVar).toFinset).card := Finset.card_le_card hsub
          _ ≤ (layeredActiveVars (m := m' + 1) (LayeredStep.dnf D)).card +
                (pathLits.map litVar).toFinset.card := Finset.card_union_le _ _
          _ ≤ (layeredActiveVars (m := m' + 1) (LayeredStep.dnf D)).card + pathLits.length :=
              Nat.add_le_add_left
                (le_trans (List.toFinset_card_le _) (by rw [List.length_map])) _
    | orNeg sub_cs =>
      refine ⟨?_, ?_, fun hw => ⟨?_, ?_, ?_⟩⟩
      · intro z
        change (!((sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))).any
            (fun c => !(c.eval z)))) =
          (!(sub_cs.any (fun c => !(c.eval z))) && Cslib.Logic.PL.Term.eval z pathLits)
        rw [List.any_append, Bool.not_or]
        congr 1
        rw [List.any_map, ← hterm_any pathLits z]
        congr 1
        refine List.any_congr rfl fun l => ?_
        simp only [Function.comp_apply, (ac0NegLeaf_spec m' (.lit (litNeg l))).1 z,
          AC0Base.eval_lit, litNeg_eval, Bool.not_not]
      · change max 1 ((sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))).map
            LayeredFormula.nodeCount).sum ≤
          max 1 (sub_cs.map LayeredFormula.nodeCount).sum + pathLits.length
        rw [List.map_append, List.sum_append, List.map_map]
        have hones : (pathLits.map
            (LayeredFormula.nodeCount ∘ fun l => ac0NegLeaf m' (.lit (litNeg l)))).sum =
            pathLits.length := by
          have h1 : pathLits.map
              (LayeredFormula.nodeCount ∘ fun l => ac0NegLeaf m' (.lit (litNeg l))) =
              pathLits.map (fun _ => 1) :=
            List.map_congr_left fun l _ => (ac0NegLeaf_spec m' (.lit (litNeg l))).2.1
          rw [h1, list_sum_map_one_ops]
        rw [hones]
        omega
      · intro H hH
        change H ∈ (sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))).flatMap
            LayeredFormula.bottomDNFs at hH
        rw [List.flatMap_append] at hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hw H h1
        · rcases List.mem_flatMap.mp h2 with ⟨c', hc', hHc'⟩
          rcases List.mem_map.mp hc' with ⟨l, _, rfl⟩
          have hw1 := (ac0NegLeaf_spec m' (.lit (litNeg l))).2.2 H hHc'
          exact fun T hT => le_trans (hw1 T hT) hk1
      · intro M_D hMD1 hMD H hH
        change H ∈ (sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))).flatMap
            LayeredFormula.bottomDNFs at hH
        rw [List.flatMap_append] at hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact le_trans (hMD H h1) (Nat.le_add_right _ _)
        · rcases List.mem_flatMap.mp h2 with ⟨c', hc', hHc'⟩
          rcases List.mem_map.mp hc' with ⟨l, _, rfl⟩
          have hH_eq : H = [[l]] := by
            simpa [litNeg_litNeg] using hHc'
          subst hH_eq
          simp only [List.length_singleton]
          omega
      · let step0 : LayeredFormula n (m' + 1) := LayeredStep.orNeg sub_cs
        have hsub : layeredActiveVars (conjoinTermNegLayered pathLits step0) ⊆
            layeredActiveVars step0 ∪ (pathLits.map litVar).toFinset := by
          intro v hv
          unfold layeredActiveVars at hv ⊢
          dsimp only [step0] at hv ⊢
          rw [List.mem_toFinset] at hv
          rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
          change v ∈ ((sub_cs ++ pathLits.map (fun l => ac0NegLeaf m' (.lit (litNeg l)))).flatMap
              LayeredFormula.bottomDNFs).flatMap (fun G => G.flatten.map litVar) at hv
          rcases List.mem_flatMap.mp hv with ⟨H, hH, hvH⟩
          rw [List.flatMap_append] at hH
          rcases List.mem_append.mp hH with h1 | h2
          · exact Or.inl (List.mem_flatMap.mpr ⟨H, h1, hvH⟩)
          · rcases List.mem_flatMap.mp h2 with ⟨c', hc', hHc'⟩
            rcases List.mem_map.mp hc' with ⟨l, hl, rfl⟩
            have hH_eq : H = [[l]] := by
              simpa [litNeg_litNeg] using hHc'
            subst hH_eq
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
              List.map_cons, List.map_nil, List.mem_singleton] at hvH
            subst hvH
            exact Or.inr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        calc
          (layeredActiveVars (conjoinTermNegLayered pathLits step0)).card
            ≤ (layeredActiveVars step0 ∪ (pathLits.map litVar).toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ (layeredActiveVars step0).card + (pathLits.map litVar).toFinset.card :=
              Finset.card_union_le _ _
          _ ≤ (layeredActiveVars step0).card + pathLits.length :=
              Nat.add_le_add_left
                (le_trans (List.toFinset_card_le _) (by rw [List.length_map])) _

/-- Deterministic full-query tree over `layeredActiveVars F` collapses every `G ∈ F.bottomDNFs`
to decision-tree depth `0` under any `ρ`. -/
theorem deterministic_partialDT_of_activeVars {n m w_dt : ℕ} {F : LayeredFormula n (m + 1)}
    (ρ : Restriction n) :
    ∃ T : DecisionTree n,
      T.depth ≤ (layeredActiveVars F).card ∧
      ∀ leaf ∈ dtLeaves T, ∀ G ∈ F.bottomDNFs,
        dtDepth (restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) leaf.1) ≤
          w_dt := by
  let V := layeredActiveVars F
  let V_list := (List.finRange n).filter (· ∈ V)
  let L_V : List (Literal n) := V_list.map fun v => (v, true)
  have hLV_len : L_V.length = V.card := by
    dsimp only [L_V, V_list]
    rw [List.length_map]
    have hnd : ((List.finRange n).filter (· ∈ V)).Nodup :=
      List.Nodup.filter _ (List.nodup_finRange n)
    have htf : ((List.finRange n).filter (· ∈ V)).toFinset = V := by
      ext v; simp
    rw [← List.toFinset_card_of_nodup hnd, htf]
  let T_all := fullQueryTree L_V (fun _ => Cslib.DecisionTree.leaf false)
  have hdepth : T_all.depth ≤ V.card := by
    have hd := fullQueryTree_depth_le L_V (fun _ => Cslib.DecisionTree.leaf false) 0
      (fun _ _ => by simp [Cslib.DecisionTree.depth])
    dsimp only [T_all]
    omega
  have hpres_some : ∀ (S : DecisionTree n) (α : Restriction n) (pl : List (Literal n)) (v : Fin n),
      α v ≠ none → ∀ lf ∈ dtLeavesAux S α pl, lf.1 v ≠ none := by
    intro S
    induction S with
    | leaf _ =>
      intro α pl v hv lf hlf
      simp only [dtLeavesAux_leaf, List.mem_singleton] at hlf
      subst hlf
      exact hv
    | node u lo hi ihlo ihhi =>
      intro α pl v hv lf hlf
      rw [dtLeavesAux_node] at hlf
      cases hαu : α u with
      | some b =>
        rw [hαu] at hlf
        cases b
        · exact ihlo α pl v hv lf hlf
        · exact ihhi α pl v hv lf hlf
      | none =>
        rw [hαu] at hlf
        dsimp only at hlf
        have hup : ∀ b : Bool, Function.update α u (some b) v ≠ none := by
          intro b
          by_cases huv : v = u
          · subst huv; simp
          · simpa [Function.update_of_ne huv] using hv
        rcases List.mem_append.mp hlf with h1 | h2
        · exact ihlo _ _ v (hup false) lf h1
        · exact ihhi _ _ v (hup true) lf h2
  have hfixes : ∀ (ls : List (Literal n)) (α : Restriction n) (pl : List (Literal n)),
      ∀ lf ∈ dtLeavesAux (fullQueryTree ls (fun _ => .leaf false)) α pl,
        ∀ v ∈ ls.map litVar, lf.1 v ≠ none := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _ v hv; cases hv
    | cons l tl ih =>
      intro α pl lf hlf v hv
      rw [fullQueryTree_cons, dtLeavesAux_node] at hlf
      rcases List.mem_cons.mp hv with rfl | hv_tl
      · cases hαl : α l.1 with
        | some b =>
          rw [hαl] at hlf
          cases b <;> exact hpres_some _ α pl l.1 (by rw [hαl]; simp) lf hlf
        | none =>
          rw [hαl] at hlf
          dsimp only at hlf
          rcases List.mem_append.mp hlf with h1 | h2
          · exact hpres_some _ _ _ l.1 (by simp) lf h1
          · exact hpres_some _ _ _ l.1 (by simp) lf h2
      · cases hαl : α l.1 with
        | some b =>
          rw [hαl] at hlf
          cases b <;> exact ih α pl lf hlf v hv_tl
        | none =>
          rw [hαl] at hlf
          dsimp only at hlf
          rcases List.mem_append.mp hlf with h1 | h2
          · exact ih _ _ lf h1 v hv_tl
          · exact ih _ _ lf h2 v hv_tl
  refine ⟨T_all, hdepth, fun lf hlf G hGF => ?_⟩
  have hV_fixed : ∀ v ∈ V, lf.1 v ≠ none := by
    intro v hv
    have hv_mem : v ∈ L_V.map litVar := by
      dsimp only [L_V, V_list]
      rw [List.map_map]
      exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, rfl⟩
    exact hfixes L_V (fun _ => none) [] lf hlf v hv_mem
  let g := restrictFunc (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x G) ρ) lf.1
  let c0 := g (fun _ => false)
  have hg_const : (Cslib.DecisionTree.leaf c0).Computes g := by
    intro x
    change c0 = Cslib.Logic.PL.DNF.eval (ρ.fill (lf.1.fill x)) G
    dsimp only [c0, g]
    simp only [restrictFunc_eval]
    refine dnf_eval_eq_of_eq_on_activeVars G fun v hvG => ?_
    have hvV : v ∈ V := dnfActiveVars_subset_layeredActiveVars F hGF hvG
    have hne := hV_fixed v hvV
    cases hlfv : lf.1 v with
    | none => exact absurd hlfv hne
    | some b => simp [Cslib.BitString.PartialAssignment.fill, hlfv]
  have hd0 : dtDepth g ≤ 0 := Cslib.DecisionTree.complexity_le_depth hg_const
  dsimp only [g] at hd0
  omega

end Papers.arxiv_2301_10102
