module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.NonAdaptiveSchedule

import Cslib.Probability.PMF
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 (Part 2): Non-Adaptive Tester and Theorem `\ref{TH2}` (`≤ d`)

Couples the full-matrix tape execution `tapeLoopFull` on independent uniform tapes to the online
execution `adaptiveLoop` of `Adaptive-Test-Rank`, constructs `Non-Adaptive-Test-Rank` (Figure 2,
`main.tex:472-495`) via `Cslib.Code.nonadaptive`, proves exact distributional equivalence for all
`t ≥ 2` with `T = 4 * \binom{d}{\le s} * 2^d * t^2`, and establishes the rank-at-most-`d` half of
**Theorem `\ref{TH2}`** (`main.tex:130-132`).
-/

public section

namespace Papers.arxiv_2301_04406

open Cslib

/-! ### Exact distributional coupling between full-matrix tape execution and `Adaptive-Test-Rank` -/

private noncomputable def evalM {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) {α : Type}
    (prog : ProbOracleComp (entrySpec n m) α) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M)) prog

private theorem evalM_queryRow' {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (x : Fin n)
    (Y : List (Fin m)) : evalM M (queryRow x Y) = PMF.pure (rowBitsOf M Y x) := by
  induction Y with
  | nil => simp [evalM, queryRow_nil, rowBitsOf_eq, OracleComp.evalWith_pure]
  | cons y ys ih =>
      rw [evalM, queryRow_cons, rowBitsOf_eq, List.map_cons, ← rowBitsOf_eq,
        OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query, entryOracle_apply,
        PMF.pure_bind, OracleComp.evalWith_bind]
      change (evalM M (queryRow x ys)).bind _ = _
      rw [ih, PMF.pure_bind, OracleComp.evalWith_pure]

private theorem evalM_queryCol' {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℕ) (X : List (Fin n))
    (y : Fin m) : evalM M (queryCol X y) = PMF.pure (colBitsOf M X y) := by
  induction X with
  | nil => simp [evalM, queryCol_nil, colBitsOf_eq, OracleComp.evalWith_pure]
  | cons x xs ih =>
      rw [evalM, queryCol_cons, colBitsOf_eq, List.map_cons, ← colBitsOf_eq,
        OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query, entryOracle_apply,
        PMF.pure_bind, OracleComp.evalWith_bind]
      change (evalM M (queryCol xs y)).bind _ = _
      rw [ih, PMF.pure_bind, OracleComp.evalWith_pure]

private theorem evalM_searchPair' {n' m' : ℕ} (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1))
    (xs : List (Fin (n' + 1) × List Bool)) (ys : List (Fin (m' + 1) × List Bool)) :
    evalM M (searchPair st xs ys) = PMF.pure (tapeSearchPairFull M st xs ys) := by
  induction xs generalizing ys with
  | nil => simp [evalM, searchPair_nil_left, tapeSearchPairFull_nil_left, OracleComp.evalWith_pure]
  | cons p xs ih =>
      rcases p with ⟨x, rbits⟩
      cases ys with
      | nil =>
          simp [evalM, searchPair_nil_right, tapeSearchPairFull_nil_right, OracleComp.evalWith_pure]
      | cons q ys =>
          rcases q with ⟨y, cbits⟩
          simp only [evalM, searchPair_cons, tapeSearchPairFull_cons, OracleComp.evalWith_bind,
            ProbOracleComp.evalWith_sumHandler_query, entryOracle_apply, PMF.pure_bind]
          split_ifs
          · exact OracleComp.evalWith_pure _ _
          · exact ih ys

/-- Peeling one fresh coordinate `i` from a uniform tape when `g` ignores coordinate `i`. -/
private theorem uniformOfFintype_bind_peel {T : ℕ} {α γ : Type*} [Fintype α] [Nonempty α]
    (i : Fin T) (g : α → (Fin T → α) → PMF γ)
    (hind : ∀ x f₁ f₂, (∀ j, j ≠ i → f₁ j = f₂ j) → g x f₁ = g x f₂) :
    (Probability.PMF.uniformOfFintype (Fin T → α)).bind (fun f ↦ g (f i) f) =
      (Probability.PMF.uniformOfFintype α).bind fun x ↦
        (Probability.PMF.uniformOfFintype (Fin T → α)).bind fun f ↦ g x f := by
  rw [Probability.PMF.bind_uniformOfFintype_update i (fun f ↦ g (f i) f)]
  congr 1; funext x; congr 1; funext f
  rw [Function.update_self]
  exact hind x _ f fun j hj ↦ Function.update_of_ne hj x f

private theorem tapeSearchRowFull_bind_eq {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (st : SubmatrixState (n' + 1) (m' + 1))
    (remR : ℕ) :
    ∀ (k u : ℕ), u + k + remR ≤ T →
      ∀ (K : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) →
          ℕ → (Fin T → Fin (n' + 1)) → PMF Bool)
        (Q : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) → PMF Bool),
      (∀ res u', u' + remR ≤ T → ∀ R₁ R₂, (∀ i : Fin T, u' ≤ i.1 → R₁ i = R₂ i) →
        K res u' R₁ = K res u' R₂) →
      (∀ res u', u' + remR ≤ T →
        (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦ K res u' R) =
          Q res) →
      (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
        let p := tapeSearchRowFull hT M R st u k
        K p.1 p.2 R) =
      (evalM M (searchRow n' (m' + 1) st k)).bind Q := by
  intro k
  induction k with
  | zero =>
      intro u hu K Q _ hK_law
      simp only [tapeSearchRowFull_zero, searchRow_zero, evalM, OracleComp.evalWith_pure,
        PMF.pure_bind]
      exact hK_law (Sum.inr []) u hu
  | succ k ih =>
      intro u hu K Q hK_ind hK_law
      have huT : u < T := by omega
      let g : Fin (n' + 1) → (Fin T → Fin (n' + 1)) → PMF Bool := fun x R ↦
        let rbits := rowBitsOf M st.cols x
        if isNewRowBits st rbits then
          K (Sum.inl (x, rbits)) (u + 1) R
        else
          let p := tapeSearchRowFull hT M R st (u + 1) k
          match p.1 with
          | Sum.inl found => K (Sum.inl found) p.2 R
          | Sum.inr rest => K (Sum.inr ((x, rbits) :: rest)) p.2 R
      have hstep : (fun R : Fin T → Fin (n' + 1) ↦
          let p := tapeSearchRowFull hT M R st u (k + 1)
          K p.1 p.2 R) = fun R ↦ g (R ⟨u, huT⟩) R := by
        funext R
        simp only [tapeSearchRowFull_succ, readTape_of_lt hT R huT, g]
        split_ifs
        · rfl
        · cases tapeSearchRowFull hT M R st (u + 1) k with
          | mk r u' => cases r <;> rfl
      have hind : ∀ x R₁ R₂, (∀ j : Fin T, j ≠ ⟨u, huT⟩ → R₁ j = R₂ j) → g x R₁ = g x R₂ := by
        intro x R₁ R₂ hneq
        have hgt : ∀ j : Fin T, u + 1 ≤ j.1 → R₁ j = R₂ j := fun j hj ↦
          hneq j fun h ↦ by have : j.1 = u := congrArg Fin.val h; omega
        simp only [g]
        split_ifs
        · exact hK_ind _ (u + 1) (by omega) R₁ R₂ hgt
        · have hsr := tapeSearchRowFull_congr hT M st k (u + 1) R₁ R₂ (by omega) hgt
          rw [hsr.1]
          cases hr : tapeSearchRowFull hT M R₂ st (u + 1) k with
          | mk r u' =>
            have hu'_ge : u + 1 ≤ u' := by rw [hsr.1, hr] at hsr; exact hsr.2.1
            have hu'_le : u' ≤ u + 1 + k := by rw [hsr.1, hr] at hsr; exact hsr.2.2
            cases r with
            | inl found =>
                exact hK_ind _ u' (by omega) R₁ R₂ fun j hj ↦ hgt j (by omega)
            | inr rest =>
                exact hK_ind _ u' (by omega) R₁ R₂ fun j hj ↦ hgt j (by omega)
      rw [hstep, uniformOfFintype_bind_peel ⟨u, huT⟩ g hind]
      simp only [searchRow_succ, evalM, OracleComp.evalWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_unifFin,
        PMF.bind_bind]
      congr 1; funext x
      change _ = (evalM M (queryRow x st.cols)).bind _
      rw [evalM_queryRow', PMF.pure_bind]
      simp only [g]
      split_ifs with hnew
      · rw [OracleComp.evalWith_pure, PMF.pure_bind]
        exact hK_law _ (u + 1) (by omega)
      · rw [OracleComp.evalWith_bind, PMF.bind_bind]
        let K' : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) →
            ℕ → (Fin T → Fin (n' + 1)) → PMF Bool := fun r u' R ↦
          match r with
          | Sum.inl found => K (Sum.inl found) u' R
          | Sum.inr rest => K (Sum.inr ((x, rowBitsOf M st.cols x) :: rest)) u' R
        let Q' : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) → PMF Bool :=
          fun r ↦ match r with
          | Sum.inl found => Q (Sum.inl found)
          | Sum.inr rest => Q (Sum.inr ((x, rowBitsOf M st.cols x) :: rest))
        have hih := ih (u + 1) (by omega) K' Q'
          (fun res u' hu' R₁ R₂ hagree ↦ by cases res <;> exact hK_ind _ u' hu' R₁ R₂ hagree)
          (fun res u' hu' ↦ by cases res <;> exact hK_law _ u' hu')
        refine hih.trans ?_
        congr 1; funext r
        cases r <;> simp [Q', OracleComp.evalWith_pure, PMF.pure_bind]

private theorem tapeSearchColFull_bind_eq {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (st : SubmatrixState (n' + 1) (m' + 1))
    (remC : ℕ) :
    ∀ (k w : ℕ), w + k + remC ≤ T →
      ∀ (K : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) →
          ℕ → (Fin T → Fin (m' + 1)) → PMF Bool)
        (Q : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) → PMF Bool),
      (∀ res w', w' + remC ≤ T → ∀ C₁ C₂, (∀ j : Fin T, w' ≤ j.1 → C₁ j = C₂ j) →
        K res w' C₁ = K res w' C₂) →
      (∀ res w', w' + remC ≤ T →
        (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦ K res w' C) =
          Q res) →
      (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦
        let p := tapeSearchColFull hT M C st w k
        K p.1 p.2 C) =
      (evalM M (searchCol (n' + 1) m' st k)).bind Q := by
  intro k
  induction k with
  | zero =>
      intro w hw K Q _ hK_law
      simp only [tapeSearchColFull_zero, searchCol_zero, evalM, OracleComp.evalWith_pure,
        PMF.pure_bind]
      exact hK_law (Sum.inr []) w hw
  | succ k ih =>
      intro w hw K Q hK_ind hK_law
      have hwT : w < T := by omega
      let g : Fin (m' + 1) → (Fin T → Fin (m' + 1)) → PMF Bool := fun y C ↦
        let cbits := colBitsOf M st.rows y
        if isNewColBits st cbits then
          K (Sum.inl (y, cbits)) (w + 1) C
        else
          let p := tapeSearchColFull hT M C st (w + 1) k
          match p.1 with
          | Sum.inl found => K (Sum.inl found) p.2 C
          | Sum.inr rest => K (Sum.inr ((y, cbits) :: rest)) p.2 C
      have hstep : (fun C : Fin T → Fin (m' + 1) ↦
          let p := tapeSearchColFull hT M C st w (k + 1)
          K p.1 p.2 C) = fun C ↦ g (C ⟨w, hwT⟩) C := by
        funext C
        simp only [tapeSearchColFull_succ, readTape_of_lt hT C hwT, g]
        split_ifs
        · rfl
        · cases tapeSearchColFull hT M C st (w + 1) k with
          | mk r w' => cases r <;> rfl
      have hind : ∀ y C₁ C₂, (∀ j : Fin T, j ≠ ⟨w, hwT⟩ → C₁ j = C₂ j) → g y C₁ = g y C₂ := by
        intro y C₁ C₂ hneq
        have hgt : ∀ j : Fin T, w + 1 ≤ j.1 → C₁ j = C₂ j := fun j hj ↦
          hneq j fun h ↦ by have : j.1 = w := congrArg Fin.val h; omega
        simp only [g]
        split_ifs
        · exact hK_ind _ (w + 1) (by omega) C₁ C₂ hgt
        · have hsc := tapeSearchColFull_congr hT M st k (w + 1) C₁ C₂ (by omega) hgt
          rw [hsc.1]
          cases hc : tapeSearchColFull hT M C₂ st (w + 1) k with
          | mk r w' =>
            have hw'_ge : w + 1 ≤ w' := by rw [hsc.1, hc] at hsc; exact hsc.2.1
            have hw'_le : w' ≤ w + 1 + k := by rw [hsc.1, hc] at hsc; exact hsc.2.2
            cases r with
            | inl found =>
                exact hK_ind _ w' (by omega) C₁ C₂ fun j hj ↦ hgt j (by omega)
            | inr rest =>
                exact hK_ind _ w' (by omega) C₁ C₂ fun j hj ↦ hgt j (by omega)
      rw [hstep, uniformOfFintype_bind_peel ⟨w, hwT⟩ g hind]
      simp only [searchCol_succ, evalM, OracleComp.evalWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_unifFin,
        PMF.bind_bind]
      congr 1; funext y
      change _ = (evalM M (queryCol st.rows y)).bind _
      rw [evalM_queryCol', PMF.pure_bind]
      simp only [g]
      split_ifs with hnew
      · rw [OracleComp.evalWith_pure, PMF.pure_bind]
        exact hK_law _ (w + 1) (by omega)
      · rw [OracleComp.evalWith_bind, PMF.bind_bind]
        let K' : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) →
            ℕ → (Fin T → Fin (m' + 1)) → PMF Bool := fun r w' C ↦
          match r with
          | Sum.inl found => K (Sum.inl found) w' C
          | Sum.inr rest => K (Sum.inr ((y, colBitsOf M st.rows y) :: rest)) w' C
        let Q' : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) → PMF Bool :=
          fun r ↦ match r with
          | Sum.inl found => Q (Sum.inl found)
          | Sum.inr rest => Q (Sum.inr ((y, colBitsOf M st.rows y) :: rest))
        have hih := ih (w + 1) (by omega) K' Q'
          (fun res w' hw' C₁ C₂ hagree ↦ by cases res <;> exact hK_ind _ w' hw' C₁ C₂ hagree)
          (fun res w' hw' ↦ by cases res <;> exact hK_law _ w' hw')
        refine hih.trans ?_
        congr 1; funext r
        cases r <;> simp [Q', OracleComp.evalWith_pure, PMF.pure_bind]

/-- Exact distributional coupling between `tapeLoopFull` on uniform tapes `(R, C)` and
`adaptiveLoop` with fresh uniform draws. -/
private theorem tapeLoopFull_law_eq {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) :
    ∀ (fuel : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) (u w : ℕ),
      u + fuel * t ≤ T → w + fuel * t ≤ T →
      (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
        (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
          PMF.pure (tapeLoopFull hT d s t M R C fuel st u w)) =
      evalM M (adaptiveLoop n' m' d s t fuel st) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st u w _ _
      simp [tapeLoopFull_zero, adaptiveLoop_zero, evalM, OracleComp.evalWith_pure, PMF.bind_const]
  | succ fuel' ih =>
      intro st u w hu hw
      rw [adaptiveLoop_succ]
      simp only [tapeLoopFull_succ]
      split_ifs with hgt hsmall hge
      · simp [evalM, OracleComp.evalWith_pure, PMF.bind_const]
      · simp [evalM, OracleComp.evalWith_pure, PMF.bind_const]
      · -- Branch `st.rows.length ≥ st.cols.length`: row search first, then col search
        let K_row : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) →
            ℕ → (Fin T → Fin (n' + 1)) → PMF Bool := fun r u' R ↦
          (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
            match r with
            | Sum.inl (x, rbits) =>
                PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w)
            | Sum.inr xs =>
                match tapeSearchColFull hT M C st w t with
                | (Sum.inl (y, cbits), w') =>
                    PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u' w')
                | (Sum.inr ys, w') =>
                    match tapeSearchPairFull M st xs ys with
                    | some (x, rbits, y, cbits, v) =>
                        PMF.pure (tapeLoopFull hT d s t M R C fuel'
                          (st.addBoth x rbits y cbits v) u' w')
                    | none => PMF.pure true
        let Q_row : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) → PMF Bool :=
          fun r ↦ match r with
          | Sum.inl (x, rbits) => evalM M (adaptiveLoop n' m' d s t fuel' (st.addRow x rbits))
          | Sum.inr xs =>
              evalM M (do
                match ← searchCol (n' + 1) m' st t with
                | Sum.inl (y, cbits) => adaptiveLoop n' m' d s t fuel' (st.addCol y cbits)
                | Sum.inr ys =>
                    match ← searchPair st xs ys with
                    | some (x, rbits, y, cbits, v) =>
                        adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                    | none => pure true)
        refine Eq.trans (b := (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind
            (fun R ↦ let p := tapeSearchRowFull hT M R st u t; K_row p.1 p.2 R)) ?_ ?_
        · congr 1; funext R; congr 1; funext C
          cases tapeSearchRowFull hT M R st u t with
          | mk r u' =>
            cases r with
            | inl found => rfl
            | inr xs =>
              dsimp only
              cases tapeSearchColFull hT M C st w t with
              | mk c w' =>
                cases c with
                | inl found => rfl
                | inr ys => dsimp only; cases tapeSearchPairFull M st xs ys <;> rfl
        have hK_ind : ∀ r u', u' + fuel' * t ≤ T → ∀ R₁ R₂,
            (∀ i : Fin T, u' ≤ i.1 → R₁ i = R₂ i) → K_row r u' R₁ = K_row r u' R₂ := by
          intro r u' hu' R₁ R₂ hR
          dsimp only [K_row]
          congr 1; funext C
          cases r with
          | inl found =>
              exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w R₁ R₂ C C
                hu' (by nlinarith) hR fun _ _ ↦ rfl)
          | inr xs =>
              have hsc := tapeSearchColFull_congr hT M st t w C C (by nlinarith) fun _ _ ↦ rfl
              cases hc : tapeSearchColFull hT M C st w t with
              | mk c w' =>
                have hw'_le : w' ≤ w + t := by rw [hc] at hsc; exact hsc.2.2
                cases c with
                | inl found =>
                    exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R₁ R₂ C C
                      hu' (by nlinarith) hR fun _ _ ↦ rfl)
                | inr ys =>
                    dsimp only
                    cases tapeSearchPairFull M st xs ys with
                    | none => rfl
                    | some p =>
                        exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w'
                          R₁ R₂ C C hu' (by nlinarith) hR fun _ _ ↦ rfl)
        have hK_law : ∀ r u', u' + fuel' * t ≤ T →
            (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦ K_row r u' R) =
              Q_row r := by
          intro r u' hu'
          cases r with
          | inl found =>
              exact ih _ u' w hu' (by nlinarith)
          | inr xs =>
              dsimp only [K_row]
              rw [PMF.bind_comm]
              let K_col : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) →
                  ℕ → (Fin T → Fin (m' + 1)) → PMF Bool := fun c w' C ↦
                (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind fun R ↦
                  match c with
                  | Sum.inl (y, cbits) =>
                      PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u' w')
                  | Sum.inr ys =>
                      match tapeSearchPairFull M st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          PMF.pure (tapeLoopFull hT d s t M R C fuel'
                            (st.addBoth x rbits y cbits v) u' w')
                      | none => PMF.pure true
              let Q_col : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) →
                  PMF Bool := fun c ↦
                match c with
                | Sum.inl (y, cbits) =>
                    evalM M (adaptiveLoop n' m' d s t fuel' (st.addCol y cbits))
                | Sum.inr ys =>
                    evalM M (do
                      match ← searchPair st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                      | none => pure true)
              have hcol_lhs : (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind
                  (fun C ↦ (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind fun R ↦
                    match tapeSearchColFull hT M C st w t with
                    | (Sum.inl (y, cbits), w') =>
                        PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u' w')
                    | (Sum.inr ys, w') =>
                        match tapeSearchPairFull M st xs ys with
                        | some (x, rbits, y, cbits, v) =>
                            PMF.pure (tapeLoopFull hT d s t M R C fuel'
                              (st.addBoth x rbits y cbits v) u' w')
                        | none => PMF.pure true) =
                  (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦
                    let p := tapeSearchColFull hT M C st w t
                    K_col p.1 p.2 C) := by
                congr 1; funext C; congr 1; funext R
                cases tapeSearchColFull hT M C st w t with
                | mk c w' => cases c <;> rfl
              rw [hcol_lhs]
              have hcol := tapeSearchColFull_bind_eq hT M st (fuel' * t) t w (by nlinarith)
                K_col Q_col
                (fun c w' hw' C₁ C₂ hC ↦ by
                  dsimp only [K_col]
                  congr 1; funext R
                  cases c with
                  | inl found =>
                      exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R R
                        C₁ C₂ hu' hw' (fun _ _ ↦ rfl) hC)
                  | inr ys =>
                      dsimp only
                      cases tapeSearchPairFull M st xs ys with
                      | none => rfl
                      | some p =>
                          exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R R
                            C₁ C₂ hu' hw' (fun _ _ ↦ rfl) hC))
                (fun c w' hw' ↦ by
                  cases c with
                  | inl found =>
                      dsimp only [K_col, Q_col]
                      rw [PMF.bind_comm]
                      exact ih _ u' w' hu' hw'
                  | inr ys =>
                      simp only [K_col, Q_col, evalM, OracleComp.evalWith_bind]
                      change _ = (evalM M (searchPair st xs ys)).bind _
                      rw [evalM_searchPair', PMF.pure_bind]
                      cases tapeSearchPairFull M st xs ys with
                      | none => simp [OracleComp.evalWith_pure, PMF.bind_const]
                      | some p =>
                          rw [PMF.bind_comm]
                          exact ih _ u' w' hu' hw')
              refine hcol.trans ?_
              simp only [Q_row, evalM, OracleComp.evalWith_bind]
              congr 1; funext c
              cases c <;> rfl
        refine (tapeSearchRowFull_bind_eq hT M st (fuel' * t) t u (by nlinarith)
          K_row Q_row hK_ind hK_law).trans ?_
        simp only [evalM, OracleComp.evalWith_bind]
        congr 1; funext r
        cases r <;> rfl
      · -- Symmetric branch `st.rows.length < st.cols.length`: col search first, then row search
        rw [PMF.bind_comm]
        let K_col : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) →
            ℕ → (Fin T → Fin (m' + 1)) → PMF Bool := fun c w' C ↦
          (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind fun R ↦
            match c with
            | Sum.inl (y, cbits) =>
                PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u w')
            | Sum.inr ys =>
                match tapeSearchRowFull hT M R st u t with
                | (Sum.inl (x, rbits), u') =>
                    PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w')
                | (Sum.inr xs, u') =>
                    match tapeSearchPairFull M st xs ys with
                    | some (x, rbits, y, cbits, v) =>
                        PMF.pure (tapeLoopFull hT d s t M R C fuel'
                          (st.addBoth x rbits y cbits v) u' w')
                    | none => PMF.pure true
        let Q_col : (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) → PMF Bool :=
          fun c ↦ match c with
          | Sum.inl (y, cbits) => evalM M (adaptiveLoop n' m' d s t fuel' (st.addCol y cbits))
          | Sum.inr ys =>
              evalM M (do
                match ← searchRow n' (m' + 1) st t with
                | Sum.inl (x, rbits) => adaptiveLoop n' m' d s t fuel' (st.addRow x rbits)
                | Sum.inr xs =>
                    match ← searchPair st xs ys with
                    | some (x, rbits, y, cbits, v) =>
                        adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                    | none => pure true)
        refine Eq.trans (b := (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind
            (fun C ↦ let p := tapeSearchColFull hT M C st w t; K_col p.1 p.2 C)) ?_ ?_
        · congr 1; funext C; congr 1; funext R
          cases tapeSearchColFull hT M C st w t with
          | mk c w' =>
            cases c with
            | inl found => rfl
            | inr ys =>
              dsimp only
              cases tapeSearchRowFull hT M R st u t with
              | mk r u' =>
                cases r with
                | inl found => rfl
                | inr xs => dsimp only; cases tapeSearchPairFull M st xs ys <;> rfl
        have hK_ind : ∀ c w', w' + fuel' * t ≤ T → ∀ C₁ C₂,
            (∀ j : Fin T, w' ≤ j.1 → C₁ j = C₂ j) → K_col c w' C₁ = K_col c w' C₂ := by
          intro c w' hw' C₁ C₂ hC
          dsimp only [K_col]
          congr 1; funext R
          cases c with
          | inl found =>
              exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u w' R R C₁ C₂
                (by nlinarith) hw' (fun _ _ ↦ rfl) hC)
          | inr ys =>
              have hsr := tapeSearchRowFull_congr hT M st t u R R (by nlinarith) fun _ _ ↦ rfl
              cases hr : tapeSearchRowFull hT M R st u t with
              | mk r u' =>
                have hu'_le : u' ≤ u + t := by rw [hr] at hsr; exact hsr.2.2
                cases r with
                | inl found =>
                    exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R R C₁ C₂
                      (by nlinarith) hw' (fun _ _ ↦ rfl) hC)
                | inr xs =>
                    dsimp only
                    cases tapeSearchPairFull M st xs ys with
                    | none => rfl
                    | some p =>
                        exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R R
                          C₁ C₂ (by nlinarith) hw' (fun _ _ ↦ rfl) hC)
        have hK_law : ∀ c w', w' + fuel' * t ≤ T →
            (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦ K_col c w' C) =
              Q_col c := by
          intro c w' hw'
          cases c with
          | inl found =>
              dsimp only [K_col, Q_col]
              rw [PMF.bind_comm]
              exact ih _ u w' (by nlinarith) hw'
          | inr ys =>
              dsimp only [K_col]
              rw [PMF.bind_comm]
              let K_row : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) →
                  ℕ → (Fin T → Fin (n' + 1)) → PMF Bool := fun r u' R ↦
                (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
                  match r with
                  | Sum.inl (x, rbits) =>
                      PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w')
                  | Sum.inr xs =>
                      match tapeSearchPairFull M st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          PMF.pure (tapeLoopFull hT d s t M R C fuel'
                            (st.addBoth x rbits y cbits v) u' w')
                      | none => PMF.pure true
              let Q_row : (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) →
                  PMF Bool := fun r ↦
                match r with
                | Sum.inl (x, rbits) =>
                    evalM M (adaptiveLoop n' m' d s t fuel' (st.addRow x rbits))
                | Sum.inr xs =>
                    evalM M (do
                      match ← searchPair st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          adaptiveLoop n' m' d s t fuel' (st.addBoth x rbits y cbits v)
                      | none => pure true)
              have hrow_lhs : (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind
                  (fun R ↦ (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
                    match tapeSearchRowFull hT M R st u t with
                    | (Sum.inl (x, rbits), u') =>
                        PMF.pure (tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w')
                    | (Sum.inr xs, u') =>
                        match tapeSearchPairFull M st xs ys with
                        | some (x, rbits, y, cbits, v) =>
                            PMF.pure (tapeLoopFull hT d s t M R C fuel'
                              (st.addBoth x rbits y cbits v) u' w')
                        | none => PMF.pure true) =
                  (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
                    let p := tapeSearchRowFull hT M R st u t
                    K_row p.1 p.2 R) := by
                congr 1; funext R; congr 1; funext C
                cases tapeSearchRowFull hT M R st u t with
                | mk r u' => cases r <;> rfl
              rw [hrow_lhs]
              have hrow := tapeSearchRowFull_bind_eq hT M st (fuel' * t) t u (by nlinarith)
                K_row Q_row
                (fun r u' hu' R₁ R₂ hR ↦ by
                  dsimp only [K_row]
                  congr 1; funext C
                  cases r with
                  | inl found =>
                      exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R₁ R₂
                        C C hu' hw' hR fun _ _ ↦ rfl)
                  | inr xs =>
                      dsimp only
                      cases tapeSearchPairFull M st xs ys with
                      | none => rfl
                      | some p =>
                          exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M fuel' _ u' w' R₁ R₂
                            C C hu' hw' hR fun _ _ ↦ rfl))
                (fun r u' hu' ↦ by
                  cases r with
                  | inl found => exact ih _ u' w' hu' hw'
                  | inr xs =>
                      simp only [K_row, Q_row, evalM, OracleComp.evalWith_bind]
                      change _ = (evalM M (searchPair st xs ys)).bind _
                      rw [evalM_searchPair', PMF.pure_bind]
                      cases tapeSearchPairFull M st xs ys with
                      | none => simp [OracleComp.evalWith_pure, PMF.bind_const]
                      | some p => exact ih _ u' w' hu' hw')
              refine hrow.trans ?_
              simp only [Q_col, evalM, OracleComp.evalWith_bind]
              congr 1; funext r
              cases r <;> rfl
        refine (tapeSearchColFull_bind_eq hT M st (fuel' * t) t w (by nlinarith)
          K_col Q_col hK_ind hK_law).trans ?_
        simp only [evalM, OracleComp.evalWith_bind]
        congr 1; funext c
        cases c <;> rfl

/-! ### `Non-Adaptive-Test-Rank` via `Cslib.Code.nonadaptive` and Theorem `\ref{TH2}` (`≤ d`) -/

/-- Table size `T = 4 * \binom{d}{\le s} * 2^d * t^2` used by `Non-Adaptive-Test-Rank`
(Figure 2, `main.tex:474`). -/
def nonAdaptiveTableSize (d s t : ℕ) : ℕ :=
  4 * (binomLe d s * 2 ^ d) * t ^ 2

/-- Formula for `nonAdaptiveTableSize`. -/
theorem nonAdaptiveTableSize_eq (d s t : ℕ) :
    nonAdaptiveTableSize d s t = 4 * (binomLe d s * 2 ^ d) * t ^ 2 := by rfl

/-- Lookup table built from the answers to all queries in `hyperbolicPairs T`. -/
private noncomputable def hyperbolicLookup {T : ℕ}
    (answers : Fin (hyperbolicQueryCount T) → Bool) (i j : Fin T) : Bool :=
  if h : (i, j) ∈ hyperbolicPairs T then answers (hyperbolicEquiv T ⟨(i, j), h⟩) else false

/-- Core `Non-Adaptive-Test-Rank` algorithm (Figure 2, `main.tex:472-495`) constructed directly
through `Cslib.Code.nonadaptive`: samples independent uniform tapes `R : Fin T → Fin (n' + 1)` and
`C : Fin T → Fin (m' + 1)`, queries `M[R i, C j]` for all `(i, j) ∈ hyperbolicPairs T` in one
non-adaptive batch, and simulates `Adaptive-Test-Rank` purely from the returned table. -/
noncomputable def nonAdaptiveTestRankCore (n' m' d s t : ℕ) (ht : 1 ≤ t) :
    MatrixTester (n' + 1) (m' + 1) :=
  let T := nonAdaptiveTableSize d s t
  have hT : 0 < T := by
    have := binomLe_mul_two_pow_pos d s
    dsimp only [T, nonAdaptiveTableSize]; positivity
  Code.nonadaptive
    (do
      let R ← OracleComp.replicateFin T (ProbComp.unifFin n')
      let C ← OracleComp.replicateFin T (ProbComp.unifFin m')
      pure (R, C))
    (fun rc idx ↦
      let p := ((hyperbolicEquiv T).symm idx).1
      (rc.1 p.1, rc.2 p.2))
    (fun rc answers ↦
      let O := hyperbolicLookup answers
      let i₀ : Fin T := ⟨0, hT⟩
      let j₀ : Fin T := ⟨0, hT⟩
      tapeLoopTable hT d s t O rc.1 rc.2 (binomLe d s * 2 ^ d)
        (SubmatrixState.init (rc.1 i₀) (rc.2 j₀) (O i₀ j₀)) [i₀] [j₀] 1 1)

/-- `nonAdaptiveTestRankCore` is genuinely non-adaptive with exact query count
`hyperbolicQueryCount (nonAdaptiveTableSize d s t)`. -/
theorem isNonAdaptive_nonAdaptiveTestRankCore (n' m' d s t : ℕ) (ht : 1 ≤ t) :
    IsNonAdaptiveMatrixTester (nonAdaptiveTestRankCore n' m' d s t ht)
      (hyperbolicQueryCount (nonAdaptiveTableSize d s t)) :=
  isNonAdaptiveMatrixTester_iff.mpr
    ⟨(Fin (nonAdaptiveTableSize d s t) → Fin (n' + 1)) ×
      (Fin (nonAdaptiveTableSize d s t) → Fin (m' + 1)), _, _, _, rfl⟩

/-- **Exact distributional equivalence (`main.tex:565-570`)**: for every `t ≥ 2` and every matrix
`M`, `Non-Adaptive-Test-Rank` has the exact same acceptance probability as `Adaptive-Test-Rank`. -/
theorem acceptProb_nonAdaptiveTestRankCore_eq (n' m' d s t : ℕ) (ht : 2 ≤ t)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) :
    acceptProb (nonAdaptiveTestRankCore n' m' d s t (by omega)) M =
      acceptProb (adaptiveTestRankCore n' m' d s t) M := by
  set B := binomLe d s * 2 ^ d
  set T := nonAdaptiveTableSize d s t
  have hB : 1 ≤ B := binomLe_mul_two_pow_pos d s
  have hT : 0 < T := by dsimp only [T, nonAdaptiveTableSize]; positivity
  have hcoins : ProbComp.eval (do
      let R ← OracleComp.replicateFin T (ProbComp.unifFin n')
      let C ← OracleComp.replicateFin T (ProbComp.unifFin m')
      pure (R, C)) =
      (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
        (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).map fun C ↦ (R, C)) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_replicateFin, ProbComp.eval_unifFin,
      ProbComp.eval_pure, Probability.PMF.pi_uniformOfFintype]
    rfl
  have hdet : ∀ (R : Fin T → Fin (n' + 1)) (C : Fin T → Fin (m' + 1)),
      tapeLoopTable hT d s t
        (hyperbolicLookup fun idx ↦
          decide (M (R ((hyperbolicEquiv T).symm idx).1.1)
            (C ((hyperbolicEquiv T).symm idx).1.2) = 1))
        R C B
        (SubmatrixState.init (R ⟨0, hT⟩) (C ⟨0, hT⟩)
          (hyperbolicLookup (fun idx ↦
            decide (M (R ((hyperbolicEquiv T).symm idx).1.1)
              (C ((hyperbolicEquiv T).symm idx).1.2) = 1)) ⟨0, hT⟩ ⟨0, hT⟩))
        [⟨0, hT⟩] [⟨0, hT⟩] 1 1 =
      tapeLoopFull hT d s t M R C B
        (SubmatrixState.init (R ⟨0, hT⟩) (C ⟨0, hT⟩) (decide (M (R ⟨0, hT⟩) (C ⟨0, hT⟩) = 1)))
        1 1 := by
    intro R C
    set O : Fin T → Fin T → Bool := hyperbolicLookup fun idx ↦
      decide (M (R ((hyperbolicEquiv T).symm idx).1.1)
        (C ((hyperbolicEquiv T).symm idx).1.2) = 1)
    have hO : ∀ i j : Fin T, (i.1 + 1) * (j.1 + 1) ≤ T → O i j = decide (M (R i) (C j) = 1) := by
      intro i j hij
      have hmem : (i, j) ∈ hyperbolicPairs T := mem_hyperbolicPairs.mpr hij
      simp only [O, hyperbolicLookup, hmem, dite_true, Equiv.symm_apply_apply]
    have hO0 : O ⟨0, hT⟩ ⟨0, hT⟩ = decide (M (R ⟨0, hT⟩) (C ⟨0, hT⟩) = 1) :=
      hO ⟨0, hT⟩ ⟨0, hT⟩ (by dsimp only; omega)
    rw [hO0]
    exact tapeLoopTable_eq_full ht hO B _ [⟨0, hT⟩] [⟨0, hT⟩] 1 1
      (by simp) (by simp) (by simp only [SubmatrixState.init_rows]; rfl)
      (by simp only [SubmatrixState.init_cols]; rfl)
      (fun i hi ↦ by simp only [List.mem_singleton] at hi; subst hi; simp)
      (fun j hj ↦ by simp only [List.mem_singleton] at hj; subst hj; simp)
      (by simp) (by simp)
  have hlaw : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (entryOracle M))
      (nonAdaptiveTestRankCore n' m' d s t (by omega)) =
      evalM M (adaptiveTestRankCore n' m' d s t) := by
    rw [nonAdaptiveTestRankCore, evalWith_nonadaptive, hcoins]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hfun : (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
        (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
          PMF.pure (tapeLoopFull hT d s t M R C B
            (SubmatrixState.init (R ⟨0, hT⟩) (C ⟨0, hT⟩) (decide (M (R ⟨0, hT⟩) (C ⟨0, hT⟩) = 1)))
            1 1)) =
        evalM M (adaptiveTestRankCore n' m' d s t) := by
      have hbudget : 1 + B * t ≤ T := by
        have ht_sq : t ≤ t ^ 2 := by nlinarith
        have hbt : B * t ≤ B * t ^ 2 := Nat.mul_le_mul_left B ht_sq
        dsimp only [T, nonAdaptiveTableSize]
        change 1 + B * t ≤ 4 * B * t ^ 2
        nlinarith
      let gR : Fin (n' + 1) → (Fin T → Fin (n' + 1)) → PMF Bool := fun x₀ R ↦
        (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
          PMF.pure (tapeLoopFull hT d s t M R C B
            (SubmatrixState.init x₀ (C ⟨0, hT⟩) (decide (M x₀ (C ⟨0, hT⟩) = 1))) 1 1)
      have hpeelR := uniformOfFintype_bind_peel ⟨0, hT⟩ gR fun x₀ R₁ R₂ hneq ↦ by
        dsimp only [gR]
        congr 1; funext C
        exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M B _ 1 1 R₁ R₂ C C hbudget hbudget
          (fun i hi ↦ hneq i fun h ↦ by have : i.1 = 0 := congrArg Fin.val h; omega)
          (fun _ _ ↦ rfl))
      rw [show (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦
          (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind fun C ↦
            PMF.pure (tapeLoopFull hT d s t M R C B
              (SubmatrixState.init (R ⟨0, hT⟩) (C ⟨0, hT⟩)
                (decide (M (R ⟨0, hT⟩) (C ⟨0, hT⟩) = 1))) 1 1)) =
          (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind (fun R ↦ gR (R ⟨0, hT⟩) R)
          from rfl, hpeelR]
      rw [adaptiveTestRankCore_eq, evalM, OracleComp.evalWith_bind,
        ProbOracleComp.evalWith_sumHandler_unifOracle_sample, ProbComp.eval_unifFin]
      congr 1; funext x₀
      simp only [gR]
      rw [PMF.bind_comm]
      let gC : Fin (m' + 1) → (Fin T → Fin (m' + 1)) → PMF Bool := fun y₀ C ↦
        (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind fun R ↦
          PMF.pure (tapeLoopFull hT d s t M R C B
            (SubmatrixState.init x₀ y₀ (decide (M x₀ y₀ = 1))) 1 1)
      have hpeelC := uniformOfFintype_bind_peel ⟨0, hT⟩ gC fun y₀ C₁ C₂ hneq ↦ by
        dsimp only [gC]
        congr 1; funext R
        exact congrArg PMF.pure (tapeLoopFull_congr hT d s t M B _ 1 1 R R C₁ C₂ hbudget hbudget
          (fun _ _ ↦ rfl)
          (fun j hj ↦ hneq j fun h ↦ by have : j.1 = 0 := congrArg Fin.val h; omega))
      rw [show (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦
          (Probability.PMF.uniformOfFintype (Fin T → Fin (n' + 1))).bind fun R ↦
            PMF.pure (tapeLoopFull hT d s t M R C B
              (SubmatrixState.init x₀ (C ⟨0, hT⟩) (decide (M x₀ (C ⟨0, hT⟩) = 1))) 1 1)) =
          (Probability.PMF.uniformOfFintype (Fin T → Fin (m' + 1))).bind (fun C ↦ gC (C ⟨0, hT⟩) C)
          from rfl, hpeelC]
      rw [OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
        ProbComp.eval_unifFin]
      congr 1; funext y₀
      simp only [gC]
      rw [PMF.bind_comm, OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_query,
        entryOracle_apply, PMF.pure_bind]
      exact tapeLoopFull_law_eq hT d s t M B
        (SubmatrixState.init x₀ y₀ (decide (M x₀ y₀ = 1))) 1 1 hbudget hbudget
    rw [← hfun]
    congr 1; funext R
    rw [PMF.map]
    congr 1; funext C
    exact congrArg PMF.pure (hdet R C)
  rw [acceptProb_eq, acceptProb_eq]
  exact congrArg (fun p : PMF Bool ↦ (p true).toReal) hlaw

/-! ### Complete non-adaptive tester for `sBinaryRank M s ≤ d` (Theorem `\ref{TH2}`, `≤ d` part) -/

/-- `0`-query non-adaptive constant tester returning `b`. -/
def constNonAdaptiveTester (n m : ℕ) (b : Bool) : MatrixTester n m :=
  Code.nonadaptive (pure ()) (fun _ ↦ Fin.elim0) (fun _ _ ↦ b)

/-- `constNonAdaptiveTester` is a `0`-query non-adaptive matrix tester. -/
theorem isNonAdaptive_constNonAdaptiveTester (n m : ℕ) (b : Bool) :
    IsNonAdaptiveMatrixTester (constNonAdaptiveTester n m b) 0 :=
  isNonAdaptiveMatrixTester_iff.mpr ⟨Unit, _, _, _, rfl⟩

/-- Acceptance probability of `constNonAdaptiveTester`. -/
theorem acceptProb_constNonAdaptiveTester (n m : ℕ) (b : Bool) (M : Matrix (Fin n) (Fin m) ℕ) :
    acceptProb (constNonAdaptiveTester n m b) M = if b then 1 else 0 := by
  rw [acceptProb_eq, constNonAdaptiveTester, evalWith_nonadaptive]
  cases b <;> simp

/-- Trial parameter `t = max 2 ⌈9 * d / ε⌉` for `Non-Adaptive-Test-Rank`. -/
noncomputable def nonAdaptiveTrialCount (d : ℕ) (ε : ℝ) : ℕ :=
  max 2 (Nat.ceil (9 * (d : ℝ) / ε))

/-- Formula for `nonAdaptiveTrialCount`. -/
theorem nonAdaptiveTrialCount_eq (d : ℕ) (ε : ℝ) :
    nonAdaptiveTrialCount d ε = max 2 (Nat.ceil (9 * (d : ℝ) / ε)) := by rfl

/-- Exact worst-case query bound of `nonAdaptiveAtMostTester`. -/
noncomputable def nonAdaptiveAtMostQueryBound (d s : ℕ) (ε : ℝ) : ℕ :=
  if d = 0 then Nat.ceil (2 / ε)
  else hyperbolicQueryCount (nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε))

/-- Value of `nonAdaptiveAtMostQueryBound` for `d = 0`. -/
theorem nonAdaptiveAtMostQueryBound_zero (s : ℕ) (ε : ℝ) :
    nonAdaptiveAtMostQueryBound 0 s ε = Nat.ceil (2 / ε) := by
  simp [nonAdaptiveAtMostQueryBound]

/-- Value of `nonAdaptiveAtMostQueryBound` for `d ≠ 0`. -/
theorem nonAdaptiveAtMostQueryBound_of_ne_zero {d : ℕ} (hd : d ≠ 0) (s : ℕ) (ε : ℝ) :
    nonAdaptiveAtMostQueryBound d s ε =
      hyperbolicQueryCount (nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε)) := by
  simp [nonAdaptiveAtMostQueryBound, hd]

/-- Non-adaptive one-sided tester for `sBinaryRank M s ≤ d` covering all dimensions `n, m` and all
ranks `d` (`n = 0 ∨ m = 0` with `0` queries, `d = 0` via `zeroMatrixTester`, and `d ≥ 1` via
`Non-Adaptive-Test-Rank`). -/
noncomputable def nonAdaptiveAtMostTester (n m d s : ℕ) (ε : ℝ) : MatrixTester n m :=
  match n, m with
  | 0, m => constNonAdaptiveTester 0 m true
  | n' + 1, 0 => constNonAdaptiveTester (n' + 1) 0 true
  | n' + 1, m' + 1 =>
      if d = 0 then zeroMatrixTester n' m' (Nat.ceil (2 / ε))
      else nonAdaptiveTestRankCore n' m' d s (nonAdaptiveTrialCount d ε)
        (le_trans (by omega) (le_max_left 2 _))

/-- `nonAdaptiveAtMostTester` is non-adaptive with query complexity at most
`nonAdaptiveAtMostQueryBound d s ε`. -/
theorem isNonAdaptive_nonAdaptiveAtMostTester (n m d s : ℕ) (ε : ℝ) :
    ∃ q ≤ nonAdaptiveAtMostQueryBound d s ε,
      IsNonAdaptiveMatrixTester (nonAdaptiveAtMostTester n m d s ε) q := by
  cases n with
  | zero => exact ⟨0, Nat.zero_le _, isNonAdaptive_constNonAdaptiveTester 0 m true⟩
  | succ n' =>
      cases m with
      | zero => exact ⟨0, Nat.zero_le _, isNonAdaptive_constNonAdaptiveTester (n' + 1) 0 true⟩
      | succ m' =>
          by_cases hd0 : d = 0
          · subst hd0
            exact ⟨Nat.ceil (2 / ε), by simp [nonAdaptiveAtMostQueryBound],
              by simpa [nonAdaptiveAtMostTester] using isNonAdaptive_zeroMatrixTester n' m' _⟩
          · refine ⟨hyperbolicQueryCount (nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε)),
              by simp [nonAdaptiveAtMostQueryBound, hd0], ?_⟩
            simpa [nonAdaptiveAtMostTester, hd0] using
              isNonAdaptive_nonAdaptiveTestRankCore n' m' d s (nonAdaptiveTrialCount d ε)
                (le_trans (by omega) (le_max_left 2 _))

/-- **Theorem `\ref{TH2}` (`≤ d` part, `main.tex:130-132`)**: for all `n, m, d`, `s ≥ 1`, and
`ε > 0`, `nonAdaptiveAtMostTester` is a one-sided non-adaptive tester for `\br_s(M) ≤ d` with
query complexity `nonAdaptiveAtMostQueryBound d s ε` satisfying
`nonAdaptiveAtMostQueryBound d s ε ≤ T (1 + log T)` for `d ≥ 1` where
`T = 4 * \binom{d}{\le s} * 2^d * (max 2 ⌈9 d / ε⌉)^2 = O(\binom{d}{\le s} * 2^d * d^2 / ε^2)`. -/
theorem isOneSidedMatrixTester_nonAdaptiveAtMostTester (n m d s : ℕ) (hs : 1 ≤ s) {ε : ℝ}
    (hε : 0 < ε) :
    IsOneSidedMatrixTester (nonAdaptiveAtMostTester n m d s ε) (fun M ↦ sBinaryRank M s ≤ d) ε
      (nonAdaptiveAtMostQueryBound d s ε) := by
  cases n with
  | zero =>
      refine
        { queryBounded := (isNonAdaptive_constNonAdaptiveTester 0 m true).isQueryBounded.mono
            (Nat.zero_le _)
          accept := fun M _ _ ↦ by
            simp [nonAdaptiveAtMostTester, acceptProb_constNonAdaptiveTester]
          reject := fun M _ hfar ↦ by
            exfalso
            have h0 := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar 0 isZeroOne_zero
              (by simp)
            have hdist0 : matrixDist M 0 = 0 := by
              rw [matrixDist_eq_ncard]
              have hempty : ({p : Fin 0 × Fin m | M p.1 p.2 ≠ 0} : Set (Fin 0 × Fin m)) = ∅ := by
                ext p; exact Fin.elim0 p.1
              simp [hempty]
            simp [hdist0] at h0 }
  | succ n' =>
      cases m with
      | zero =>
          refine
            { queryBounded := (isNonAdaptive_constNonAdaptiveTester (n' + 1) 0 true)
                |>.isQueryBounded.mono (Nat.zero_le _)
              accept := fun M _ _ ↦ by
                simp [nonAdaptiveAtMostTester, acceptProb_constNonAdaptiveTester]
              reject := fun M _ hfar ↦ by
                exfalso
                have h0 := (isFar_iff M (fun H ↦ sBinaryRank H s ≤ d) ε).mp hfar 0 isZeroOne_zero
                  (by simp)
                have hdist0 : matrixDist M 0 = 0 := by
                  rw [matrixDist_eq_ncard]
                  have hempty : ({p : Fin (n' + 1) × Fin 0 | M p.1 p.2 ≠ 0} :
                      Set (Fin (n' + 1) × Fin 0)) = ∅ := by
                    ext p; exact Fin.elim0 p.2
                  simp [hempty]
                simp [hdist0] at h0 }
      | succ m' =>
          by_cases hd0 : d = 0
          · subst hd0
            simpa [nonAdaptiveAtMostTester, nonAdaptiveAtMostQueryBound] using
              isOneSidedMatrixTester_zeroMatrixTester n' m' s hs hε
          · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
            have ht2 : 2 ≤ nonAdaptiveTrialCount d ε := le_max_left 2 _
            have ht_ge : 9 * (d : ℝ) / ε ≤ (nonAdaptiveTrialCount d ε : ℝ) := by
              have hle : Nat.ceil (9 * (d : ℝ) / ε) ≤ nonAdaptiveTrialCount d ε := le_max_right _ _
              exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
            simp only [nonAdaptiveAtMostTester, nonAdaptiveAtMostQueryBound, hd0, ite_false]
            exact
              { queryBounded := (isNonAdaptive_nonAdaptiveTestRankCore n' m' d s _
                  (by omega)).isQueryBounded
                accept := fun M hM hrank ↦ by
                  rw [acceptProb_nonAdaptiveTestRankCore_eq n' m' d s _ ht2 M]
                  exact acceptProb_adaptiveTestRankCore_eq_one hM hs hrank
                reject := fun M hM hfar ↦ by
                  rw [acceptProb_nonAdaptiveTestRankCore_eq n' m' d s _ ht2 M]
                  exact acceptProb_adaptiveTestRankCore_le_one_third hd hs hε ht_ge hM hfar }

/-- Explicit asymptotic-style upper bound on `nonAdaptiveAtMostQueryBound d s ε` for `d ≥ 1`:
at most `T * (1 + log T)` where `T = 4 * \binom{d}{\le s} * 2^d * (max 2 ⌈9 d / ε⌉)^2`. -/
theorem nonAdaptiveAtMostQueryBound_le {d s : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    (nonAdaptiveAtMostQueryBound d s ε : ℝ) ≤
      (nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε) : ℝ) *
        (1 + Real.log (nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε))) := by
  have hd0 : d ≠ 0 := by omega
  simp only [nonAdaptiveAtMostQueryBound, hd0, ite_false]
  have hT : 1 ≤ nonAdaptiveTableSize d s (nonAdaptiveTrialCount d ε) := by
    have hB := binomLe_mul_two_pow_pos d s
    have ht : 2 ≤ nonAdaptiveTrialCount d ε := le_max_left 2 _
    dsimp only [nonAdaptiveTableSize]
    nlinarith
  exact hyperbolicQueryCount_le hT

end Papers.arxiv_2301_04406
