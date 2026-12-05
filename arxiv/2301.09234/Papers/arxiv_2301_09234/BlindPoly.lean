module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.Pebble
public import Papers.arxiv_2301_09234.LocalVisits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Context Polynomials and Simultaneous Self-Loop Splicing for Polyblind Functions

This module builds the bimachine context-polynomial representation of output lengths of `Blind ℓ`
functions and proves the simultaneous self-loop splicing lemma used in Theorem `thm:blind-min`.

## Main definitions

* `Papers.arxiv_2301_09234.dfaCtx`: the `(DL, c, DR)` local context of a position in a word.
* `Papers.arxiv_2301_09234.ctxCount`: number of occurrences of a context `κ` in a word `w`.
* `Papers.arxiv_2301_09234.IsCtxPoly`: exact polynomial representation of `F : List Γ → ℕ` in
  terms of `ctxCount DL DR w` with coefficients depending on `DL.run w`.

## Main results

* `Papers.arxiv_2301_09234.Blind.exists_ctxPoly`: every `f ∈ Blind ℓ` admits a finite DFA pair
  `(DL, DR)` giving an exact `IsCtxPoly` formula for `(f w).length`.
* `Papers.arxiv_2301_09234.simultaneous_splice`: simultaneous linear-length splicing pumping all
  contexts occurring at least twice in `w` to at least `n` while preserving `DL.run`.
* `Papers.arxiv_2301_09234.poly_active_pumpable_le`: if `F` has `IsCtxPoly` and growth
  `O(|w|^k)` on a regular domain `L`, every active monomial at `w ∈ L` contains at most `k`
  contexts occurring `≥ 2` times in `w`.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## DFA homomorphisms, products, and local contexts -/

theorem SimpleDFA.foldl_replicate_eq {Q Γ : Type*} (D : SimpleDFA Q Γ) {q : Q} {y : List Γ}
    (hloop : y.foldl D.step q = q) (n : ℕ) :
    (List.replicate n y).flatten.foldl D.step q = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, hloop, ih]

/-- Homomorphism of `SimpleDFA`s from `D'` to `D`. -/
structure SimpleDFA.Hom {Q' Q Γ : Type*} (D' : SimpleDFA Q' Γ) (D : SimpleDFA Q Γ) where
  /-- State projection map. -/
  toFun : Q' → Q
  /-- Preservation of start state. -/
  map_start : toFun D'.start = D.start
  /-- Preservation of transition steps. -/
  map_step : ∀ q c, toFun (D'.step q c) = D.step (toFun q) c

theorem SimpleDFA.Hom.map_foldl {Q' Q Γ : Type*} {D' : SimpleDFA Q' Γ} {D : SimpleDFA Q Γ}
    (π : D'.Hom D) (q : Q') (w : List Γ) :
    π.toFun (w.foldl D'.step q) = w.foldl D.step (π.toFun q) := by
  induction w generalizing q with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih, π.map_step]

theorem SimpleDFA.Hom.map_run {Q' Q Γ : Type*} {D' : SimpleDFA Q' Γ} {D : SimpleDFA Q Γ}
    (π : D'.Hom D) (w : List Γ) :
    π.toFun (D'.run w) = D.run w := by
  change π.toFun (w.foldl D'.step D'.start) = w.foldl D.step D.start
  rw [π.map_foldl, π.map_start]

/-- Binary product of two `SimpleDFA`s. -/
@[expose] def SimpleDFA.prod {Q₁ Q₂ Γ : Type*} (D₁ : SimpleDFA Q₁ Γ) (D₂ : SimpleDFA Q₂ Γ) :
    SimpleDFA (Q₁ × Q₂) Γ where
  start := (D₁.start, D₂.start)
  step s c := (D₁.step s.1 c, D₂.step s.2 c)

/-- First projection homomorphism from `D₁.prod D₂`. -/
@[expose] def SimpleDFA.prodFst {Q₁ Q₂ Γ : Type*} (D₁ : SimpleDFA Q₁ Γ) (D₂ : SimpleDFA Q₂ Γ) :
    (D₁.prod D₂).Hom D₁ where
  toFun := Prod.fst
  map_start := rfl
  map_step _ _ := rfl

/-- Second projection homomorphism from `D₁.prod D₂`. -/
@[expose] def SimpleDFA.prodSnd {Q₁ Q₂ Γ : Type*} (D₁ : SimpleDFA Q₁ Γ) (D₂ : SimpleDFA Q₂ Γ) :
    (D₁.prod D₂).Hom D₂ where
  toFun := Prod.snd
  map_start := rfl
  map_step _ _ := rfl

/-- Indexed product of a family of `SimpleDFA`s. -/
@[expose] def SimpleDFA.pi {ι Γ : Type*} (Q : ι → Type*) (D : ∀ i, SimpleDFA (Q i) Γ) :
    SimpleDFA (∀ i, Q i) Γ where
  start i := (D i).start
  step s c i := (D i).step (s i) c

/-- Coordinate projection homomorphism from `SimpleDFA.pi`. -/
@[expose] def SimpleDFA.piProj {ι Γ : Type*} {Q : ι → Type*} (D : ∀ i, SimpleDFA (Q i) Γ)
    (i : ι) : (SimpleDFA.pi Q D).Hom (D i) where
  toFun s := s i
  map_start := rfl
  map_step _ _ := rfl

/-- Composition of DFA homomorphisms. -/
@[expose] def SimpleDFA.Hom.comp {Q₁ Q₂ Q₃ Γ : Type*} {D₁ : SimpleDFA Q₁ Γ}
    {D₂ : SimpleDFA Q₂ Γ} {D₃ : SimpleDFA Q₃ Γ} (g : D₂.Hom D₃) (f : D₁.Hom D₂) :
    D₁.Hom D₃ where
  toFun := g.toFun ∘ f.toFun
  map_start := by simp [f.map_start, g.map_start]
  map_step q c := by simp [f.map_step, g.map_step]

/-- Local `(DL, letter, DR)` context at position `j` of word `w`. -/
@[expose] def dfaCtx {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (j : Fin w.length) : SL × Γ × SR :=
  (DL.run (w.take j.1), w[j], DR.run (w.drop (j.1 + 1)).reverse)

theorem dfaCtx_eq {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (j : Fin w.length) :
    dfaCtx DL DR w j = (DL.run (w.take j.1), w[j], DR.run (w.drop (j.1 + 1)).reverse) := rfl

/-- Number of positions in `w` whose `(DL, letter, DR)` context equals `κ`. -/
@[expose] noncomputable def ctxCount {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (κ : SL × Γ × SR) : ℕ :=
  (@Finset.filter _ (fun j : Fin w.length => dfaCtx DL DR w j = κ)
    (fun _ => Classical.propDecidable _) Finset.univ).card

theorem ctxCount_eq_card {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (κ : SL × Γ × SR)
    [DecidablePred (fun j : Fin w.length => dfaCtx DL DR w j = κ)] :
    ctxCount DL DR w κ =
      (Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ).card := by
  dsimp only [ctxCount]
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

theorem ctxCount_le_length {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (κ : SL × Γ × SR) : ctxCount DL DR w κ ≤ w.length := by
  classical
  rw [ctxCount_eq_card]
  calc (Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ).card
      ≤ (Finset.univ : Finset (Fin w.length)).card := Finset.card_filter_le _ _
    _ = w.length := by simp

theorem sum_fn_eq_sum_ctxCount {SL SR Γ : Type*} [Fintype SL] [Fintype SR] [Fintype Γ]
    (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ) (w : List Γ) (g : SL × Γ × SR → ℕ) :
    (∑ j : Fin w.length, g (dfaCtx DL DR w j)) =
      ∑ κ : SL × Γ × SR, g κ * ctxCount DL DR w κ := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin w.length)))
    (t := (Finset.univ : Finset (SL × Γ × SR))) (g := dfaCtx DL DR w)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin w.length => dfaCtx DL DR w j = κ),
      g (dfaCtx DL DR w j) =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin w.length => dfaCtx DL DR w j = κ), g κ :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ctxCount_eq_card]

private theorem finset_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem ctxCount_eq_sum_fiber {SL' SR' SL SR Γ : Type*} [Fintype SL'] [Fintype SR'] [Fintype Γ]
    {DL' : SimpleDFA SL' Γ} {DR' : SimpleDFA SR' Γ}
    {DL : SimpleDFA SL Γ} {DR : SimpleDFA SR Γ}
    (πL : DL'.Hom DL) (πR : DR'.Hom DR) (w : List Γ) (κ : SL × Γ × SR) :
    ctxCount DL DR w κ =
      ∑ κ' : SL' × Γ × SR',
        @ite _ ((πL.toFun κ'.1, κ'.2.1, πR.toFun κ'.2.2) = κ) (Classical.propDecidable _)
          (ctxCount DL' DR' w κ') 0 := by
  classical
  let proj : SL' × Γ × SR' → SL × Γ × SR := fun κ' => (πL.toFun κ'.1, κ'.2.1, πR.toFun κ'.2.2)
  have hproj_ctx : ∀ j : Fin w.length, proj (dfaCtx DL' DR' w j) = dfaCtx DL DR w j := fun j => by
    simp [proj, dfaCtx, πL.map_run, πR.map_run]
  have hlhs : ctxCount DL DR w κ =
      ∑ j : Fin w.length, if dfaCtx DL DR w j = κ then 1 else 0 := by
    rw [ctxCount_eq_card, Finset.card_filter]
  rw [hlhs]
  have hrw : (∑ j : Fin w.length, if dfaCtx DL DR w j = κ then 1 else 0) =
      ∑ j : Fin w.length, (fun κ' => if proj κ' = κ then 1 else 0) (dfaCtx DL' DR' w j) :=
    Finset.sum_congr rfl fun j _ => by dsimp only; rw [hproj_ctx j]
  rw [hrw, sum_fn_eq_sum_ctxCount DL' DR' w (fun κ' => if proj κ' = κ then 1 else 0)]
  refine Finset.sum_congr rfl fun κ' _ => ?_
  dsimp only [proj]
  split_ifs <;> simp

/-! ## Context-polynomial length formulas for `Blind ℓ` -/

/-- Monomial term `c(DL.run w) * ∏ r : Fin d, ctxCount DL DR w (vs r)`. -/
abbrev CtxTerm (SL SR Γ : Type*) :=
  Σ d : ℕ, (SL → ℕ) × (Fin d → SL × Γ × SR)

/-- Evaluate a list of context monomial terms on `w`. -/
@[expose] noncomputable def evalCtxTerms {SL SR Γ : Type*} (DL : SimpleDFA SL Γ)
    (DR : SimpleDFA SR Γ) (terms : List (CtxTerm SL SR Γ)) (w : List Γ) : ℕ :=
  (terms.map fun ⟨_, c, vs⟩ => c (DL.run w) * ∏ r, ctxCount DL DR w (vs r)).sum

theorem evalCtxTerms_eq {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (terms : List (CtxTerm SL SR Γ)) (w : List Γ) :
    evalCtxTerms DL DR terms w =
      (terms.map fun ⟨_, c, vs⟩ => c (DL.run w) * ∏ r, ctxCount DL DR w (vs r)).sum := rfl

/-- A function `F : List Γ → ℕ` admits an exact context-polynomial formula over `(DL, DR)`. -/
@[expose] def IsCtxPoly {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (F : List Γ → ℕ) : Prop :=
  ∃ terms : List (CtxTerm SL SR Γ), ∀ w, F w = evalCtxTerms DL DR terms w

theorem evalCtxTerms_append {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (t₁ t₂ : List (CtxTerm SL SR Γ)) (w : List Γ) :
    evalCtxTerms DL DR (t₁ ++ t₂) w = evalCtxTerms DL DR t₁ w + evalCtxTerms DL DR t₂ w := by
  simp [evalCtxTerms, List.map_append, List.sum_append]

private theorem evalCtxTerms_flatMap {α SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (l : List α) (F : α → List (CtxTerm SL SR Γ)) (w : List Γ) :
    evalCtxTerms DL DR (l.flatMap F) w = (l.map fun a => evalCtxTerms DL DR (F a) w).sum := by
  induction l with
  | nil => rfl
  | cons a as iha =>
    rw [List.flatMap_cons, evalCtxTerms_append, List.map_cons, List.sum_cons, iha]

/-- Context polynomials pull back along DFA homomorphisms (refinement). -/
theorem IsCtxPoly.refine {SL' SR' SL SR Γ : Type*} [Finite SL'] [Finite SR'] [Finite Γ]
    {DL' : SimpleDFA SL' Γ} {DR' : SimpleDFA SR' Γ}
    {DL : SimpleDFA SL Γ} {DR : SimpleDFA SR Γ}
    (πL : DL'.Hom DL) (πR : DR'.Hom DR) {F : List Γ → ℕ}
    (hF : IsCtxPoly DL DR F) : IsCtxPoly DL' DR' F := by
  classical
  have := Fintype.ofFinite SL'
  have := Fintype.ofFinite SR'
  have := Fintype.ofFinite Γ
  rcases hF with ⟨terms, hterms⟩
  let proj : SL' × Γ × SR' → SL × Γ × SR := fun κ' => (πL.toFun κ'.1, κ'.2.1, πR.toFun κ'.2.2)
  let refineTerm : CtxTerm SL SR Γ → List (CtxTerm SL' SR' Γ) := fun ⟨d, c, vs⟩ =>
    (Finset.univ.filter fun φ : Fin d → SL' × Γ × SR' => ∀ r, proj (φ r) = vs r).toList.map
      fun φ => ⟨d, fun q' => c (πL.toFun q'), φ⟩
  refine ⟨terms.flatMap refineTerm, fun w => ?_⟩
  rw [hterms w]
  dsimp only [evalCtxTerms]
  clear hterms F
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    rcases t with ⟨d, c, vs⟩
    dsimp only [refineTerm]
    rw [List.map_map]
    have hsum_toList :
        ((Finset.univ.filter fun φ : Fin d → SL' × Γ × SR' => ∀ r, proj (φ r) = vs r).toList.map
          fun φ => c (πL.toFun (DL'.run w)) * ∏ r, ctxCount DL' DR' w (φ r)).sum =
        ∑ φ ∈ Finset.univ.filter (fun φ : Fin d → SL' × Γ × SR' => ∀ r, proj (φ r) = vs r),
          c (πL.toFun (DL'.run w)) * ∏ r, ctxCount DL' DR' w (φ r) :=
      finset_map_toList_sum _ _
    change c (DL.run w) * ∏ r, ctxCount DL DR w (vs r) =
      ((Finset.univ.filter fun φ : Fin d → SL' × Γ × SR' => ∀ r, proj (φ r) = vs r).toList.map
        fun φ => c (πL.toFun (DL'.run w)) * ∏ r, ctxCount DL' DR' w (φ r)).sum
    rw [hsum_toList, ← Finset.mul_sum, πL.map_run]
    congr 1
    have hprod_eq :
        (∏ r : Fin d, ctxCount DL DR w (vs r)) =
        ∏ r : Fin d, ∑ κ' : SL' × Γ × SR',
          if proj κ' = vs r then ctxCount DL' DR' w κ' else 0 :=
      Finset.prod_congr rfl fun r _ => by
        rw [ctxCount_eq_sum_fiber πL πR w (vs r)]
        exact Finset.sum_congr rfl fun κ' _ => by split_ifs <;> rfl
    rw [hprod_eq, Fintype.prod_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hφ : ∀ r, proj (φ r) = vs r
    · rw [ite_eq_left_iff.2 fun h => absurd hφ h]
      exact Finset.prod_congr rfl fun r _ => by simp [hφ r]
    · rw [ite_eq_right_iff.2 fun h => absurd h hφ]
      push Not at hφ
      rcases hφ with ⟨r0, hr0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])

/-- Symbol counts of a `TwoWayDFT` are degree-1 context polynomials over `(leftDFA, rightDFA)`. -/
theorem twoWayDFT_count_eq_sum_ctxCount {Q Γ I : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq I]
    (T : TwoWayDFT Q Γ I) (w : List Γ) (htot : T.HaltsOn w) (i : I) :
    (T.eval w).count i =
      ∑ κ : TwoWayDFT.LeftBehavior Q × Γ × TwoWayDFT.RightBehavior Q,
        ((T.interiorVisits κ.1 κ.2.1 κ.2.2).flatMap (fun q => T.emitAt q κ.2.1)).count i *
          ctxCount T.leftDFA T.rightDFA w κ := by
  classical
  let φ : I → ℕ := fun x => if x = i then 1 else 0
  have hcnt : ∀ l : List I, l.count i = (l.map φ).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a as iha =>
      by_cases h : a = i
      · subst h; simp [φ, iha, Nat.add_comm]
      · rw [List.count_cons_of_ne h, List.map_cons, List.sum_cons, iha]
        simp [φ, h]
  rw [hcnt, T.sum_eval_eq_sum_interiorVisits w htot φ]
  have hstate : ∀ j : Fin w.length,
      (T.leftDFA.stateAt w ⟨j.1 + 1, by omega⟩, w[j],
        Lookahead2DFT.rightStateAt T.rightDFA w ⟨j.1 + 1, by omega⟩) =
      dfaCtx T.leftDFA T.rightDFA w j := fun j => by
    have hj : j.1 + 1 ≤ w.length := j.2
    simp [SimpleDFA.stateAt_eq_ite, Lookahead2DFT.rightStateAt_eq_ite, hj, dfaCtx]
  have hsum :
      (∑ j : Fin w.length,
        (((T.interiorVisits (T.leftDFA.stateAt w ⟨j.1 + 1, by omega⟩) w[j]
            (Lookahead2DFT.rightStateAt T.rightDFA w ⟨j.1 + 1, by omega⟩)).flatMap
          (fun q => T.emitAt q w[j])).map φ).sum) =
      ∑ j : Fin w.length,
        (fun κ : TwoWayDFT.LeftBehavior Q × Γ × TwoWayDFT.RightBehavior Q =>
          ((T.interiorVisits κ.1 κ.2.1 κ.2.2).flatMap (fun q => T.emitAt q κ.2.1)).count i)
          (dfaCtx T.leftDFA T.rightDFA w j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcnt, ← hstate j]
  rw [hsum]
  exact sum_fn_eq_sum_ctxCount T.leftDFA T.rightDFA w
    (fun κ => ((T.interiorVisits κ.1 κ.2.1 κ.2.2).flatMap (fun q => T.emitAt q κ.2.1)).count i)

/-- Every `f ∈ Blind ℓ` admits a finite DFA pair `(DL, DR)` giving an exact `IsCtxPoly` formula
for `(f w).length`. -/
theorem Blind.exists_ctxPoly {Γ Δ : Type*} [Finite Γ] :
    ∀ {ℓ : ℕ} {f : List Γ → List Δ}, f ∈ Blind ℓ →
      ∃ (SL SR : Type) (_ : Fintype SL) (_ : Fintype SR)
        (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ),
        IsCtxPoly DL DR (fun w => (f w).length)
  | 0, f, ⟨hf_reg, hf_fin⟩ => by
    classical
    have := Fintype.ofFinite Γ
    -- Finite range: index fibers `f ⁻¹' {v}` by `Fin n` so `SL : Type` is universe-0
    have hR_fin : Fintype (Set.range f) := hf_fin.fintype
    let nR : ℕ := Fintype.card (Set.range f)
    let eR : Set.range f ≃ Fin nR := Fintype.equivFin (Set.range f)
    have hfib_reg : ∀ idx : Fin nR,
        (show Language Γ from f ⁻¹' ({(eR.symm idx).1} : Set (List Δ))).IsRegular :=
      fun idx => IsRegularFun.preimage_isRegular hf_reg (isRegular_singleton (eR.symm idx).1)
    have hdfa_ex : ∀ idx : Fin nR, ∃ (Qv : Type) (_ : Fintype Qv) (Dv : SimpleDFA Qv Γ)
        (acc : Qv → Bool), ∀ w, f w = (eR.symm idx).1 ↔ acc (Dv.run w) = true := fun idx => by
      obtain ⟨Qv, hQv, Dv, acc, hacc⟩ := isRegular_iff_simpleDFA.1 (hfib_reg idx)
      exact ⟨Qv, hQv, Dv, acc, fun w => hacc w⟩
    choose Qv hQv Dv acc hacc using hdfa_ex
    let SL : Type := ∀ idx : Fin nR, Qv idx
    let DL : SimpleDFA SL Γ := SimpleDFA.pi Qv Dv
    let DR : SimpleDFA Unit Γ := { start := (), step := fun _ _ => () }
    let coeff : SL → ℕ := fun s =>
      if h : ∃ idx : Fin nR, acc idx (s idx) = true then
        (eR.symm (Classical.choose h)).1.length
      else 0
    refine ⟨SL, Unit, inferInstance, inferInstance, DL, DR,
      [⟨0, coeff, Fin.elim0⟩], fun w => ?_⟩
    simp only [evalCtxTerms, List.map_singleton, List.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    have hex : ∃ idx : Fin nR, acc idx (DL.run w idx) = true := by
      let idx0 : Fin nR := eR ⟨f w, ⟨w, rfl⟩⟩
      refine ⟨idx0, ?_⟩
      rw [show DL.run w idx0 = (Dv idx0).run w from (SimpleDFA.piProj Dv idx0).map_run w]
      exact (hacc idx0 w).1 (by simp [idx0])
    have hspec : acc (Classical.choose hex) (DL.run w (Classical.choose hex)) = true :=
      Classical.choose_spec hex
    rw [show DL.run w (Classical.choose hex) = (Dv (Classical.choose hex)).run w from
      (SimpleDFA.piProj Dv (Classical.choose hex)).map_run w] at hspec
    have heq : f w = (eR.symm (Classical.choose hex)).1 := (hacc (Classical.choose hex) w).2 hspec
    dsimp only [coeff]
    simp only [hex, ↓reduceDIte, heq]
  | ℓ + 1, f, ⟨I, hI, g, h, hg_reg, hh_blind, hf_eq⟩ => by
    classical
    subst hf_eq
    have := Fintype.ofFinite Γ
    rcases hg_reg with ⟨Qg, hQg, Tg, hTg_tot, hTg_eq⟩
    have hpoly_i : ∀ i : I, ∃ (SLi SRi : Type) (_ : Fintype SLi) (_ : Fintype SRi)
        (DLi : SimpleDFA SLi Γ) (DRi : SimpleDFA SRi Γ),
        IsCtxPoly DLi DRi (fun w => (h i w).length) :=
      fun i => Blind.exists_ctxPoly (hh_blind i)
    choose SLi SRi hSLi hSRi DLi DRi hPi using hpoly_i
    let SL := TwoWayDFT.LeftBehavior Qg × (∀ i : I, SLi i)
    let SR := TwoWayDFT.RightBehavior Qg × (∀ i : I, SRi i)
    let DL : SimpleDFA SL Γ := Tg.leftDFA.prod (SimpleDFA.pi SLi DLi)
    let DR : SimpleDFA SR Γ := Tg.rightDFA.prod (SimpleDFA.pi SRi DRi)
    let πLg : DL.Hom Tg.leftDFA := SimpleDFA.prodFst _ _
    let πRg : DR.Hom Tg.rightDFA := SimpleDFA.prodFst _ _
    have hPi_ref : ∀ i : I, IsCtxPoly DL DR (fun w => (h i w).length) := fun i =>
      (hPi i).refine ((SimpleDFA.piProj DLi i).comp (SimpleDFA.prodSnd _ _))
        ((SimpleDFA.piProj DRi i).comp (SimpleDFA.prodSnd _ _))
    choose terms_i hterms_i using hPi_ref
    let K := SL × Γ × SR
    let emitCnt (i : I) (κ : K) : ℕ :=
      ((Tg.interiorVisits (πLg.toFun κ.1) κ.2.1 (πRg.toFun κ.2.2)).flatMap
        (fun q => Tg.emitAt q κ.2.1)).count i
    let allTerms : List (CtxTerm SL SR Γ) :=
      (Finset.univ : Finset I).toList.flatMap fun i =>
        (Finset.univ : Finset K).toList.flatMap fun κ =>
          (terms_i i).map fun ⟨d, c, vs⟩ =>
            ⟨d + 1, fun q => emitCnt i κ * c q, Fin.cons κ vs⟩
    refine ⟨SL, SR, inferInstance, inferInstance, DL, DR, allTerms, fun w => ?_⟩
    -- Express `(blind g h w).length` as `∑ i : I, (g w).count i * (h i w).length`
    have hlen_blind : (blind g h w).length = ∑ i : I, (g w).count i * (h i w).length := by
      rw [blind_eq_flatMap, List.length_flatMap]
      have haux : ∀ l : List I, (l.map fun i => (h i w).length).sum =
          ∑ i : I, l.count i * (h i w).length := fun l => by
        induction l with
        | nil => simp
        | cons a as iha =>
          rw [List.map_cons, List.sum_cons, iha]
          have hstep : ∑ i : I, (a :: as).count i * (h i w).length =
              (h a w).length + ∑ i : I, as.count i * (h i w).length := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            have hsame : ∑ x ∈ Finset.univ.erase a, (a :: as).count x * (h x w).length =
                ∑ x ∈ Finset.univ.erase a, as.count x * (h x w).length :=
              Finset.sum_congr rfl fun x hx => by
                rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))]
            rw [hsame, List.count_cons_self]; ring
          exact hstep.symm
      exact haux (g w)
    -- Express `(g w).count i` over `(DL, DR)` via `ctxCount_eq_sum_fiber`
    have hcnt_g : ∀ i : I, (g w).count i = ∑ κ : K, emitCnt i κ * ctxCount DL DR w κ := by
      intro i
      rw [← hTg_eq w, twoWayDFT_count_eq_sum_ctxCount Tg w (hTg_tot w) i]
      have h1 := fun κg => ctxCount_eq_sum_fiber πLg πRg w κg
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.sum_eq_single (πLg.toFun κ.1, κ.2.1, πRg.toFun κ.2.2)]
      · simp [emitCnt]
      · intro b _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (blind g h w).length = evalCtxTerms DL DR allTerms w
    rw [hlen_blind]
    dsimp only [allTerms]
    rw [evalCtxTerms_flatMap, finset_map_toList_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcnt_g i, show (h i w).length = evalCtxTerms DL DR (terms_i i) w from hterms_i i w,
      Finset.sum_mul, evalCtxTerms_flatMap, finset_map_toList_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    dsimp only [evalCtxTerms]
    rw [List.map_map]
    have hmul_sum : ∀ ts : List (CtxTerm SL SR Γ),
        (emitCnt i κ * ctxCount DL DR w κ) *
          (ts.map fun t : CtxTerm SL SR Γ =>
            t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)).sum =
        (ts.map ((fun t : CtxTerm SL SR Γ =>
            t.2.1 (DL.run w) * ∏ r, ctxCount DL DR w (t.2.2 r)) ∘
          fun t : CtxTerm SL SR Γ =>
            (⟨t.1 + 1, fun q => emitCnt i κ * t.2.1 q,
              Fin.cons κ t.2.2⟩ : CtxTerm SL SR Γ))).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts iht =>
        rcases t with ⟨d, c, vs⟩
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.mul_add, iht,
          Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        congr 1; ring
    exact hmul_sum (terms_i i)

/-! ## Simultaneous self-loop splicing and degree drop -/

/-- Splice `n` copies of `loopAt i` immediately before position `i` of `w`. -/
@[expose] def spliceLoops {Γ : Type*} (w : List Γ) (loopAt : Fin w.length → List Γ) (n : ℕ) :
    List Γ :=
  (List.finRange w.length).flatMap fun i => (List.replicate n (loopAt i)).flatten ++ [w[i]]

private theorem spliceLoops_length {Γ : Type*} (w : List Γ) (loopAt : Fin w.length → List Γ)
    (n : ℕ) :
    (spliceLoops w loopAt n).length =
      w.length + n * ∑ i : Fin w.length, (loopAt i).length := by
  dsimp only [spliceLoops]
  rw [List.length_flatMap]
  have h1 : ((List.finRange w.length).map fun i =>
      ((List.replicate n (loopAt i)).flatten ++ [w[i]]).length).sum =
      ∑ i : Fin w.length, (n * (loopAt i).length + 1) := by
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_comm]

/-- Simultaneous self-loop splicing lemma: for any word `w` and set `P` of contexts occurring at
least twice in `w`, there exists a family `W : ℕ → List Γ` such that for all `n ≥ 1`,
`DL.run (W n) = DL.run w`, `|W n| ≤ (w.length + 1)^2 * (n + 1)`, every context `κ'` satisfies
`ctxCount DL DR w κ' ≤ ctxCount DL DR (W n) κ'`, and every `κ ∈ P` occurs at least `n` times in
`W n`. -/
theorem simultaneous_splice {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    (w : List Γ) (P : Finset (SL × Γ × SR)) (hP : ∀ κ ∈ P, 2 ≤ ctxCount DL DR w κ) :
    ∃ W : ℕ → List Γ, ∀ n : ℕ, 1 ≤ n →
      DL.run (W n) = DL.run w ∧
      (W n).length ≤ (w.length + 1) ^ 2 * (n + 1) ∧
      (∀ κ' : SL × Γ × SR, ctxCount DL DR w κ' ≤ ctxCount DL DR (W n) κ') ∧
      ∀ κ ∈ P, n ≤ ctxCount DL DR (W n) κ := by
  classical
  -- For each `κ ∈ P`, pick two distinct positions `a < b < w.length` with context `κ`
  have hex_ab : ∀ κ : SL × Γ × SR, κ ∈ P →
      ∃ (a b : Fin w.length), a.1 < b.1 ∧ dfaCtx DL DR w a = κ ∧ dfaCtx DL DR w b = κ := by
    intro κ hκ
    have h2 : 2 ≤ (Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ).card := by
      simpa only [ctxCount_eq_card] using hP κ hκ
    have hgt1 : 1 < (Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ).card := by
      omega
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.1 hgt1
    have hfa := (Finset.mem_filter.1 ha).2
    have hfb := (Finset.mem_filter.1 hb).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a, b, hlt, hfa, hfb⟩
    · exact ⟨b, a, hgt, hfb, hfa⟩
  -- For each index `i : Fin w.length`, attach a self-loop `y = (w.drop i).take (b - i)` if
  -- `∃ b > i` with `dfaCtx DL DR w b = dfaCtx DL DR w i`!
  let loopAt (i : Fin w.length) : List Γ :=
    if h : ∃ b : Fin w.length, i.1 < b.1 ∧ dfaCtx DL DR w b = dfaCtx DL DR w i then
      (w.drop i.1).take ((Classical.choose h).1 - i.1)
    else []
  -- Every `loopAt i` is a left-loop at `w.take i` and a right-loop at `(w.drop i).reverse`
  have hloop_props : ∀ i : Fin w.length,
      (loopAt i).length ≤ w.length ∧
      (loopAt i).foldl DL.step (DL.run (w.take i.1)) = DL.run (w.take i.1) ∧
      (loopAt i).reverse.foldl DR.step (DR.run (w.drop i.1).reverse) =
        DR.run (w.drop i.1).reverse ∧
      (loopAt i ≠ [] →
        ∃ (u : List Γ), loopAt i = w[i] :: u ∧
          u.reverse.foldl DR.step (DR.run (w.drop i.1).reverse) =
            DR.run (w.drop (i.1 + 1)).reverse) := by
    intro i
    dsimp only [loopAt]
    split_ifs with h
    · let b := Classical.choose h
      have hb : i.1 < b.1 ∧ dfaCtx DL DR w b = dfaCtx DL DR w i := Classical.choose_spec h
      have hbi : b.1 ≤ w.length := Nat.le_of_lt b.2
      have hlen_y : ((w.drop i.1).take (b.1 - i.1)).length = b.1 - i.1 := by
        rw [List.length_take, List.length_drop]; omega
      have htake_b : w.take i.1 ++ (w.drop i.1).take (b.1 - i.1) = w.take b.1 := by
        rw [← List.take_add, show i.1 + (b.1 - i.1) = b.1 by omega]
      have hL : ((w.drop i.1).take (b.1 - i.1)).foldl DL.step (DL.run (w.take i.1)) =
          DL.run (w.take i.1) := by
        rw [← SimpleDFA.run_append, htake_b]
        exact congrArg Prod.fst hb.2
      have hc_eq : w[b] = w[i] := congrArg (fun p => p.2.1) hb.2
      have hR_eq : DR.run (w.drop (b.1 + 1)).reverse = DR.run (w.drop (i.1 + 1)).reverse :=
        congrArg (fun p => p.2.2) hb.2
      -- Decompose `y = w[i] :: u` where `u = (w.drop (i + 1)).take (b - (i + 1))`
      let u := (w.drop (i.1 + 1)).take (b.1 - (i.1 + 1))
      have hy_cons : (w.drop i.1).take (b.1 - i.1) = w[i] :: u := by
        have hdrop_i : w.drop i.1 = w[i] :: w.drop (i.1 + 1) :=
          (List.cons_getElem_drop_succ (h := i.2)).symm
        rw [hdrop_i, show b.1 - i.1 = (b.1 - (i.1 + 1)) + 1 by omega, List.take_succ_cons]
      have hdrop_split : w.drop (i.1 + 1) = u ++ w[b] :: w.drop (b.1 + 1) := by
        have h1 := (List.take_append_drop (b.1 - (i.1 + 1)) (w.drop (i.1 + 1))).symm
        rw [List.drop_drop, show i.1 + 1 + (b.1 - (i.1 + 1)) = b.1 by omega,
          ← List.cons_getElem_drop_succ (h := b.2)] at h1
        exact h1
      have hdrop_i_eq : w.drop i.1 = w[i] :: w.drop (i.1 + 1) :=
        (List.cons_getElem_drop_succ (h := i.2)).symm
      have hR_u : u.reverse.foldl DR.step (DR.run (w.drop i.1).reverse) =
          DR.run (w.drop (i.1 + 1)).reverse := by
        have h1 : DR.run (w.drop i.1).reverse = DR.run (w[b] :: w.drop (b.1 + 1)).reverse := by
          rw [hdrop_i_eq, List.reverse_cons, List.reverse_cons, SimpleDFA.run_append_singleton,
            SimpleDFA.run_append_singleton, hR_eq, hc_eq]
        rw [h1, ← SimpleDFA.run_append, ← List.reverse_append, ← hdrop_split]
      have hR_y : ((w.drop i.1).take (b.1 - i.1)).reverse.foldl DR.step
          (DR.run (w.drop i.1).reverse) = DR.run (w.drop i.1).reverse := by
        rw [hy_cons, List.reverse_cons, List.foldl_append, hR_u, List.foldl_cons, List.foldl_nil]
        rw [hdrop_i_eq, List.reverse_cons, SimpleDFA.run_append_singleton]
      refine ⟨by rw [hlen_y]; omega, hL, hR_y, fun _ => ⟨u, hy_cons, hR_u⟩⟩
    · refine ⟨Nat.zero_le _, rfl, rfl, fun hne => absurd rfl hne⟩
  -- For `k ≤ w.length`, let `seg k` be the spliced output of `i < k`, and `tail k` of `i ≥ k`
  let chunk (n : ℕ) (i : Fin w.length) : List Γ := (List.replicate n (loopAt i)).flatten ++ [w[i]]
  have hL_pref : ∀ (n k : ℕ) (hk : k ≤ w.length),
      DL.run (((List.finRange w.length).take k).flatMap (chunk n)) = DL.run (w.take k) := by
    intro n k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < w.length := by omega
      have htk_fin : (List.finRange w.length).take (k + 1) =
          (List.finRange w.length).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]
        congr 2; exact Fin.ext (by simp)
      rw [htk_fin, List.flatMap_append, List.flatMap_singleton, SimpleDFA.run_append, ih (by omega)]
      dsimp only [chunk]
      rw [List.foldl_append,
        SimpleDFA.foldl_replicate_eq DL (hloop_props ⟨k, hk_lt⟩).2.1 n]
      rw [List.take_succ_eq_append_getElem hk_lt, SimpleDFA.run_append]
      rfl
  have hR_suf : ∀ (n d k : ℕ) (hk : k ≤ w.length) (hd : w.length - k = d),
      DR.run (((List.finRange w.length).drop k).flatMap (chunk n)).reverse =
        DR.run (w.drop k).reverse := by
    intro n d
    induction d with
    | zero =>
      intro k hk hd
      have hkw : k = w.length := by omega
      subst hkw
      simp [List.drop_eq_nil_of_le]
    | succ d ih =>
      intro k hk hd
      have hk_lt : k < w.length := by omega
      have hdr_fin : (List.finRange w.length).drop k =
          ⟨k, hk_lt⟩ :: (List.finRange w.length).drop (k + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp [hk_lt])]
        congr 1; exact Fin.ext (by simp)
      let kf : Fin w.length := ⟨k, hk_lt⟩
      rw [hdr_fin, List.flatMap_cons]
      change DR.run (((List.replicate n (loopAt kf)).flatten ++ [w[kf]] ++
        ((List.finRange w.length).drop (k + 1)).flatMap (chunk n)).reverse) =
        DR.run (w.drop k).reverse
      rw [List.append_assoc, List.reverse_append, SimpleDFA.run_append]
      have htail : DR.run (([w[kf]] ++ ((List.finRange w.length).drop (k + 1)).flatMap
          (chunk n)).reverse) = DR.run (w.drop k).reverse := by
        rw [List.singleton_append, List.reverse_cons, SimpleDFA.run_append_singleton,
          ih (k + 1) (by omega) (by omega),
          ← SimpleDFA.run_append_singleton, ← List.reverse_cons]
        exact congrArg (fun l => DR.run l.reverse) (List.cons_getElem_drop_succ (h := hk_lt))
      rw [htail]
      have hrep_rev : ∀ m : ℕ, ((List.replicate m (loopAt kf)).flatten).reverse =
          (List.replicate m (loopAt kf).reverse).flatten := fun m => by
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ihm,
            List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrep_rev n]
      exact SimpleDFA.foldl_replicate_eq DR (hloop_props kf).2.2.1 n
  refine ⟨fun n => spliceLoops w loopAt n, fun n hn => ?_⟩
  refine ⟨?_, ?_, fun κ' => ?_, fun κ hκ => ?_⟩
  · -- `DL.run (spliceLoops w loopAt n) = DL.run w`
    have h1 := hL_pref n w.length le_rfl
    rw [List.take_of_length_le (by simp), List.take_length] at h1
    exact h1
  · -- Length bound `≤ (w.length + 1)^2 * (n + 1)`
    rw [spliceLoops_length]
    have hsum : ∑ i : Fin w.length, (loopAt i).length ≤ w.length * w.length := by
      calc ∑ i : Fin w.length, (loopAt i).length
          ≤ ∑ _i : Fin w.length, w.length := Finset.sum_le_sum fun i _ => (hloop_props i).1
        _ = w.length * w.length := by simp
    have h1 : w.length + n * ∑ i : Fin w.length, (loopAt i).length ≤
        w.length + n * (w.length * w.length) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left n hsum) _
    nlinarith
  · -- Every original position `a : Fin w.length` embeds into `spliceLoops w loopAt n` with the
    -- exact same `(DL, c, DR)` context!
    let preLen (a : Fin w.length) : ℕ :=
      (((List.finRange w.length).take a.1).flatMap (chunk n)).length +
        ((List.replicate n (loopAt a)).flatten).length
    have hsplit_a : ∀ a : Fin w.length,
        spliceLoops w loopAt n =
          (((List.finRange w.length).take a.1).flatMap (chunk n) ++
            (List.replicate n (loopAt a)).flatten) ++
          w[a] :: ((List.finRange w.length).drop (a.1 + 1)).flatMap (chunk n) := fun a => by
      dsimp only [spliceLoops]
      have hfin : List.finRange w.length =
          (List.finRange w.length).take a.1 ++ [a] ++ (List.finRange w.length).drop (a.1 + 1) := by
        have h1 := List.take_append_drop a.1 (List.finRange w.length)
        have h2 : (List.finRange w.length).drop a.1 =
            a :: (List.finRange w.length).drop (a.1 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [a.2])]
          congr 1; exact Fin.ext (by simp)
        rw [h2] at h1
        simpa [List.append_assoc] using h1.symm
      conv_lhs => rw [hfin]
      simp [List.flatMap_append, chunk, List.append_assoc]
    have hpreLen_lt : ∀ a : Fin w.length, preLen a < (spliceLoops w loopAt n).length := fun a => by
      have := congrArg List.length (hsplit_a a)
      simp only [List.length_append, List.length_cons] at this
      dsimp only [preLen]; omega
    let origPos (a : Fin w.length) : Fin (spliceLoops w loopAt n).length :=
      ⟨preLen a, hpreLen_lt a⟩
    have horig_mono : StrictMono origPos := fun a b hab => by
      change preLen a < preLen b
      have htake_split : (List.finRange w.length).take b.1 =
          (List.finRange w.length).take a.1 ++ [a] ++
            ((List.finRange w.length).drop (a.1 + 1)).take (b.1 - (a.1 + 1)) := by
        have h1 := (List.take_add (i := a.1) (j := b.1 - a.1) (l := List.finRange w.length)).symm
        rw [show a.1 + (b.1 - a.1) = b.1 by omega] at h1
        have h2 : (List.finRange w.length).drop a.1 =
            a :: (List.finRange w.length).drop (a.1 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [a.2])]
          congr 1; exact Fin.ext (by simp)
        rw [h2, show b.1 - a.1 = (b.1 - (a.1 + 1)) + 1 by omega, List.take_succ_cons] at h1
        simpa [List.append_assoc] using h1.symm
      have hlen_b : (((List.finRange w.length).take b.1).flatMap (chunk n)).length ≥
          (((List.finRange w.length).take a.1).flatMap (chunk n)).length +
            ((List.replicate n (loopAt a)).flatten).length + 1 := by
        rw [htake_split, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
        simp only [List.length_append, chunk, List.length_singleton]
        omega
      dsimp only [preLen]; omega
    have horig_ctx : ∀ a : Fin w.length,
        dfaCtx DL DR (spliceLoops w loopAt n) (origPos a) = dfaCtx DL DR w a := fun a => by
      have hsp := hsplit_a a
      have hlenL : (((List.finRange w.length).take a.1).flatMap (chunk n) ++
          (List.replicate n (loopAt a)).flatten).length = preLen a := List.length_append
      have htk : (spliceLoops w loopAt n).take (origPos a).1 =
          ((List.finRange w.length).take a.1).flatMap (chunk n) ++
            (List.replicate n (loopAt a)).flatten := by
        change (spliceLoops w loopAt n).take (preLen a) = _
        rw [hsp, ← hlenL, List.take_left]
      have hgt : (spliceLoops w loopAt n)[origPos a] = w[a] := by
        have hopt := congrArg (·[preLen a]?) hsp
        rw [List.getElem?_eq_getElem (hpreLen_lt a)] at hopt
        rw [List.getElem?_append_right (by rw [hlenL]), hlenL, Nat.sub_self] at hopt
        exact Option.some.inj hopt
      have hdr : (spliceLoops w loopAt n).drop ((origPos a).1 + 1) =
          ((List.finRange w.length).drop (a.1 + 1)).flatMap (chunk n) := by
        change (spliceLoops w loopAt n).drop (preLen a + 1) = _
        have h1 : ((((List.finRange w.length).take a.1).flatMap (chunk n) ++
            (List.replicate n (loopAt a)).flatten) ++ [w[a]]).length = preLen a + 1 := by
          rw [List.length_append, hlenL, List.length_singleton]
        rw [hsp, ← List.singleton_append (x := w[a]), ← List.append_assoc, ← h1, List.drop_left]
      dsimp only [dfaCtx]
      refine Prod.ext ?_ (Prod.ext hgt ?_)
      · rw [htk, SimpleDFA.run_append, hL_pref n a.1 (Nat.le_of_lt a.2)]
        exact SimpleDFA.foldl_replicate_eq DL (hloop_props a).2.1 n
      · rw [hdr]
        exact hR_suf n (w.length - (a.1 + 1)) (a.1 + 1) a.2 rfl
    rw [ctxCount_eq_card, ctxCount_eq_card]
    calc (Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ').card
        = ((Finset.univ.filter fun j : Fin w.length => dfaCtx DL DR w j = κ').image origPos).card :=
          (Finset.card_image_of_injective _ horig_mono.injective).symm
      _ ≤ (Finset.univ.filter fun j : Fin (spliceLoops w loopAt n).length =>
            dfaCtx DL DR (spliceLoops w loopAt n) j = κ').card := by
          refine Finset.card_le_card fun j hj => ?_
          rcases Finset.mem_image.1 hj with ⟨a, ha, rfl⟩
          exact Finset.mem_filter.2
            ⟨Finset.mem_univ _, (horig_ctx a).trans (Finset.mem_filter.1 ha).2⟩
  · -- `n ≤ ctxCount DL DR (spliceLoops w loopAt n) κ`:
    -- At the `a`-th chunk, `loopAt a ≠ []`, so each of its `n` copies starts with context `κ`!
    obtain ⟨a, b, hab, haκ, hbκ⟩ := hex_ab κ hκ
    have hex_a : ∃ b' : Fin w.length, a.1 < b'.1 ∧ dfaCtx DL DR w b' = dfaCtx DL DR w a :=
      ⟨b, hab, hbκ.trans haκ.symm⟩
    have hloop_ne : loopAt a ≠ [] := by
      dsimp only [loopAt]
      split_ifs
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_take, List.length_drop, List.length_nil] at hlen
      have hspec := Classical.choose_spec hex_a
      have hb'_lt : (Classical.choose hex_a).1 < w.length := (Classical.choose hex_a).2
      have hlt_ab : a.1 < (Classical.choose hex_a).1 := hspec.1
      have hmin : min ((Classical.choose hex_a).1 - a.1) (w.length - a.1) = 0 := hlen
      omega
    obtain ⟨u, hloop_eq, hR_u⟩ := (hloop_props a).2.2.2 hloop_ne
    have hloop_pos : 0 < (loopAt a).length := List.length_pos_of_ne_nil hloop_ne
    -- Split `spliceLoops w loopAt n` around chunk `a`
    set pre := ((List.finRange w.length).take a.1).flatMap (chunk n) with hpre_def
    set suf := [w[a]] ++ ((List.finRange w.length).drop (a.1 + 1)).flatMap (chunk n) with hsuf_def
    have hsplit : spliceLoops w loopAt n = pre ++ (List.replicate n (loopAt a)).flatten ++ suf := by
      dsimp only [spliceLoops, pre, suf]
      have hfin : List.finRange w.length =
          (List.finRange w.length).take a.1 ++ [a] ++ (List.finRange w.length).drop (a.1 + 1) := by
        have h1 := List.take_append_drop a.1 (List.finRange w.length)
        have h2 : (List.finRange w.length).drop a.1 =
            a :: (List.finRange w.length).drop (a.1 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [a.2])]
          congr 1; exact Fin.ext (by simp)
        rw [h2] at h1
        simpa [List.append_assoc] using h1.symm
      conv_lhs => rw [hfin]
      simp [List.flatMap_append, chunk, List.append_assoc]
    have hL_pre : DL.run pre = DL.run (w.take a.1) := hL_pref n a.1 (Nat.le_of_lt a.2)
    have hR_suf_a : DR.run suf.reverse = DR.run (w.drop a.1).reverse := by
      dsimp only [suf]
      rw [List.singleton_append, List.reverse_cons, SimpleDFA.run_append_singleton,
        hR_suf n (w.length - (a.1 + 1)) (a.1 + 1) a.2 rfl,
        ← SimpleDFA.run_append_singleton, ← List.reverse_cons]
      exact congrArg (fun l => DR.run l.reverse) (List.cons_getElem_drop_succ (h := a.2))
    -- Exhibit `n` distinct indices `pos t := pre.length + t * (loopAt a).length` (`t : Fin n`)
    -- in `spliceLoops w loopAt n`, each having exact context `κ`!
    have hlen_spl : (spliceLoops w loopAt n).length =
        pre.length + n * (loopAt a).length + suf.length := by
      rw [hsplit, List.length_append, List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, smul_eq_mul]
    let posVal (t : Fin n) : ℕ := pre.length + t.1 * (loopAt a).length
    have hposVal_lt : ∀ t : Fin n, posVal t < (spliceLoops w loopAt n).length := fun t => by
      have ht : t.1 + 1 ≤ n := t.2
      have : t.1 * (loopAt a).length + (loopAt a).length ≤ n * (loopAt a).length := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ht
      dsimp only [posVal]; omega
    let pos (t : Fin n) : Fin (spliceLoops w loopAt n).length := ⟨posVal t, hposVal_lt t⟩
    have hpos_inj : Function.Injective pos := fun t₁ t₂ heq => by
      have hv := congrArg Fin.val heq
      dsimp only [pos, posVal] at hv
      have hm : t₁.1 * (loopAt a).length = t₂.1 * (loopAt a).length := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hloop_pos hm)
    have hpos_ctx : ∀ t : Fin n, dfaCtx DL DR (spliceLoops w loopAt n) (pos t) = κ := by
      intro t
      rw [← haκ]
      have hrep_split : (List.replicate n (loopAt a)).flatten =
          (List.replicate t.1 (loopAt a)).flatten ++ loopAt a ++
            (List.replicate (n - 1 - t.1) (loopAt a)).flatten := by
        have hn_eq : n = t.1 + (1 + (n - 1 - t.1)) := by omega
        conv_lhs => rw [hn_eq, List.replicate_add, List.replicate_add, List.flatten_append,
          List.flatten_append, List.replicate_one, List.flatten_singleton, ← List.append_assoc]
      have hfull : spliceLoops w loopAt n =
          (pre ++ (List.replicate t.1 (loopAt a)).flatten) ++
            w[a] :: (u ++ (List.replicate (n - 1 - t.1) (loopAt a)).flatten ++ suf) := by
        rw [hsplit, hrep_split, hloop_eq]
        simp [List.append_assoc]
      have hlen_left : (pre ++ (List.replicate t.1 (loopAt a)).flatten).length = posVal t := by
        simp [posVal, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      have htake_t : (spliceLoops w loopAt n).take (pos t).1 =
          pre ++ (List.replicate t.1 (loopAt a)).flatten := by
        change (spliceLoops w loopAt n).take (posVal t) = _
        rw [hfull, ← hlen_left, List.take_left]
      have hget_t : (spliceLoops w loopAt n)[pos t] = w[a] := by
        have hopt := congrArg (·[posVal t]?) hfull
        rw [List.getElem?_eq_getElem (hposVal_lt t)] at hopt
        rw [List.getElem?_append_right (by rw [hlen_left]), hlen_left, Nat.sub_self] at hopt
        exact Option.some.inj hopt
      have hdrop_t : (spliceLoops w loopAt n).drop ((pos t).1 + 1) =
          u ++ (List.replicate (n - 1 - t.1) (loopAt a)).flatten ++ suf := by
        change (spliceLoops w loopAt n).drop (posVal t + 1) = _
        have h1 : (pre ++ (List.replicate t.1 (loopAt a)).flatten ++ [w[a]]).length =
            posVal t + 1 := by
          rw [List.length_append, hlen_left, List.length_singleton]
        rw [hfull, ← List.singleton_append (x := w[a]), ← List.append_assoc, ← h1, List.drop_left]
      dsimp only [dfaCtx]
      refine Prod.ext ?_ (Prod.ext hget_t ?_)
      · rw [htake_t, SimpleDFA.run_append, hL_pre]
        exact SimpleDFA.foldl_replicate_eq DL (hloop_props a).2.1 t.1
      · rw [hdrop_t, List.append_assoc, List.reverse_append, SimpleDFA.run_append]
        have hmid_rev : ((List.replicate (n - 1 - t.1) (loopAt a)).flatten ++ suf).reverse =
            suf.reverse ++ (List.replicate (n - 1 - t.1) (loopAt a).reverse).flatten := by
          rw [List.reverse_append]
          congr 1
          generalize n - 1 - t.1 = m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ihm,
              List.replicate_succ', List.flatten_append, List.flatten_singleton]
        rw [hmid_rev, SimpleDFA.run_append, hR_suf_a,
          SimpleDFA.foldl_replicate_eq DR (hloop_props a).2.2.1 (n - 1 - t.1)]
        exact hR_u
    rw [ctxCount_eq_card]
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image pos).card := (Finset.card_image_of_injective _ hpos_inj).symm
      _ ≤ (Finset.univ.filter fun j : Fin (spliceLoops w loopAt n).length =>
            dfaCtx DL DR (spliceLoops w loopAt n) j = κ).card := by
        refine Finset.card_le_card fun j hj => ?_
        rcases Finset.mem_image.1 hj with ⟨t, _, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos_ctx t⟩

/-- Degree-drop lemma: if `F` is given by `evalCtxTerms DL DR terms`, `DL` recognizes `L`, and
`∀ w ∈ L, F w ≤ C * w.length ^ k`, then for every `w ∈ L` and every term `⟨d, c, vs⟩ ∈ terms`
with `0 < c (DL.run w)` and `∀ r : Fin d, 1 ≤ ctxCount DL DR w (vs r)`, the number of indices
`r : Fin d` with `2 ≤ ctxCount DL DR w (vs r)` is at most `k`. -/
theorem poly_active_pumpable_le {SL SR Γ : Type*} (DL : SimpleDFA SL Γ) (DR : SimpleDFA SR Γ)
    {L : Language Γ} (accL : SL → Bool) (hL : ∀ w, w ∈ L ↔ accL (DL.run w) = true)
    (terms : List (CtxTerm SL SR Γ)) (k C : ℕ)
    (hgrowth : ∀ w ∈ L, evalCtxTerms DL DR terms w ≤ C * w.length ^ k)
    {w : List Γ} (hw : w ∈ L) {d : ℕ} {c : SL → ℕ} {vs : Fin d → SL × Γ × SR}
    (hterm : (⟨d, c, vs⟩ : CtxTerm SL SR Γ) ∈ terms) (hc_pos : 0 < c (DL.run w))
    (hall_pos : ∀ r : Fin d, 1 ≤ ctxCount DL DR w (vs r)) :
    (Finset.univ.filter fun r : Fin d => 2 ≤ ctxCount DL DR w (vs r)).card ≤ k := by
  classical
  let R := Finset.univ.filter fun r : Fin d => 2 ≤ ctxCount DL DR w (vs r)
  by_contra hgt
  have hge : k + 1 ≤ R.card := by change ¬R.card ≤ k at hgt; omega
  let P : Finset (SL × Γ × SR) := R.image vs
  have hP : ∀ κ ∈ P, 2 ≤ ctxCount DL DR w κ := fun κ hκ => by
    rcases Finset.mem_image.1 hκ with ⟨r, hr, rfl⟩
    exact (Finset.mem_filter.1 hr).2
  obtain ⟨W, hW⟩ := simultaneous_splice DL DR w P hP
  let M : ℕ := (w.length + 1) ^ 2
  let n : ℕ := C * (2 * M) ^ k + 1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hDL, hlen, hmono, hcnt⟩ := hW n hn1
  have hWn_mem : W n ∈ L := by
    rw [hL, hDL]; exact (hL w).1 hw
  have hbound := hgrowth (W n) hWn_mem
  have hterm_le : c (DL.run (W n)) * ∏ r : Fin d, ctxCount DL DR (W n) (vs r) ≤
      evalCtxTerms DL DR terms (W n) := by
    dsimp only [evalCtxTerms]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.2 ⟨⟨d, c, vs⟩, hterm, rfl⟩)
  have hprod_ge : n ^ R.card ≤ ∏ r : Fin d, ctxCount DL DR (W n) (vs r) := by
    have hsplit : ∏ r : Fin d, ctxCount DL DR (W n) (vs r) =
        (∏ r ∈ R, ctxCount DL DR (W n) (vs r)) *
          (∏ r ∈ Finset.univ \ R, ctxCount DL DR (W n) (vs r)) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
        (Finset.subset_univ R)]
    rw [hsplit]
    have h1 : n ^ R.card ≤ ∏ r ∈ R, ctxCount DL DR (W n) (vs r) := by
      calc n ^ R.card = ∏ _r ∈ R, n := by simp
        _ ≤ ∏ r ∈ R, ctxCount DL DR (W n) (vs r) :=
          Finset.prod_le_prod fun r hr =>
            hcnt (vs r) (Finset.mem_image_of_mem vs hr)
    have h2 : 1 ≤ ∏ r ∈ Finset.univ \ R, ctxCount DL DR (W n) (vs r) :=
      Finset.one_le_prod fun r _ => (hall_pos r).trans (hmono (vs r))
    calc n ^ R.card = n ^ R.card * 1 := (mul_one _).symm
      _ ≤ (∏ r ∈ R, ctxCount DL DR (W n) (vs r)) *
          (∏ r ∈ Finset.univ \ R, ctxCount DL DR (W n) (vs r)) := Nat.mul_le_mul h1 h2
  have hpow_ge : n ^ (k + 1) ≤ n ^ R.card := Nat.pow_le_pow_right hn1 hge
  have hlow : n ^ (k + 1) ≤ evalCtxTerms DL DR terms (W n) := by
    calc n ^ (k + 1) ≤ 1 * n ^ R.card := by rw [one_mul]; exact hpow_ge
      _ ≤ c (DL.run (W n)) * ∏ r : Fin d, ctxCount DL DR (W n) (vs r) := by
        rw [hDL]; exact Nat.mul_le_mul hc_pos hprod_ge
      _ ≤ evalCtxTerms DL DR terms (W n) := hterm_le
  have hlen2 : (W n).length ≤ (2 * M) * n := by
    have : M * (n + 1) ≤ (2 * M) * n := by nlinarith
    exact hlen.trans this
  have hup : C * (W n).length ^ k ≤ C * (2 * M) ^ k * n ^ k := by
    calc C * (W n).length ^ k ≤ C * ((2 * M) * n) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen2 k)
      _ = C * (2 * M) ^ k * n ^ k := by rw [Nat.mul_pow]; ring
  have hstrict : C * (2 * M) ^ k * n ^ k < n ^ (k + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by dsimp only [n]; omega) (Nat.pow_pos hn1)
  omega

end Papers.arxiv_2301_09234
