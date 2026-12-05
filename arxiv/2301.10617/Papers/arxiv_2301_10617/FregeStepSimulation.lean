module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v1, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.FregeConnectiveFlattening
import Papers.arxiv_2301_10617.FregeModPAxioms

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 4a): Single-Step Frege Line Translation in `InNSIdeal`

This module formalizes the single-step bounded-degree Nullstellensatz ideal invariant
(`Papers.arxiv_2301_10617.inNSIdeal_frege_step`) used in the proof of Theorem `\label{2.2}`
(`[BIKPRS, Thm. 6.7(1)]`) in Section 5 of Jan Krajíček, *"Extended Nullstellensatz proof
systems"* (`arXiv:2301.10617v1`), together with subformula-closure helpers.

## Main declarations

- `Papers.arxiv_2301_10617.inNSIdeal_frege_step`: single-step translation of hypothesis,
  $\mathrm{MOD}_p$-axiom, and Frege-rule lines multiplied by a prefix-annihilation polynomial.
- `Papers.arxiv_2301_10617.subformulasList_mem_size_le`,
  `Papers.arxiv_2301_10617.subformulasList_closed`,
  `Papers.arxiv_2301_10617.length_subformulasList_le`: size bound, subformula closure, and
  length bound for `subformulasList`.

## Source correspondence

- `main.tex` (Section 5, Theorem `\label{2.2}`, lines 831–850):
  inductive bounded-degree Nullstellensatz derivation along proof lines of an
  $F_\ell(\mathrm{MOD}_p)$-refutation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section StepSimulation

private lemma totalDegree_X_le_one'' {R : Type*} [CommRing R] {σ : Type*} (x : σ) :
    (MvPolynomial.X x : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : R)

private lemma totalDegree_pow_le'' {R : Type*} [CommRing R] {σ : Type*}
    (f : MvPolynomial σ R) (k : ℕ) :
    (f ^ k).totalDegree ≤ k * f.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih le_rfl)

private noncomputable def schemaPolyEval {R : Type*} [CommRing R] {σ : Type*} {M : ℕ}
    (u : Fin M → MvPolynomial σ R) : DeMorganSchema → MvPolynomial σ R
  | .const b => if b then 1 else 0
  | .var n => if hn : n < M then u ⟨n, hn⟩ else 0
  | .neg s => 1 - schemaPolyEval u s
  | .or s₁ s₂ =>
      schemaPolyEval u s₁ + schemaPolyEval u s₂ - schemaPolyEval u s₁ * schemaPolyEval u s₂
  | .and s₁ s₂ => schemaPolyEval u s₁ * schemaPolyEval u s₂

private lemma formulaPoly_const {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (b : Bool) :
    formulaPoly (h := h) F_vars idxOf (.const b) = if b then 1 else 0 := by
  cases b <;> simp

private lemma formulaPoly_var {p h N : ℕ} {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (x : σ) :
    formulaPoly (h := h) F_vars idxOf (.var x) =
      if x ∈ F_vars then MvPolynomial.X (Sum.inl x) else 0 := by
  simp

private lemma formulaPoly_neg {p h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N) (ψ : ModPFormula p σ) :
    formulaPoly (h := h) F_vars idxOf (.neg ψ) = 1 - formulaPoly F_vars idxOf ψ := by
  simp

private lemma formulaPoly_mod {p h N : ℕ} [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    (F_vars : Finset σ) (idxOf : ModPFormula p σ → Fin N)
    (i : ZMod p) (l : List (ModPFormula p σ)) :
    formulaPoly (h := h) F_vars idxOf (.mod i l) =
      1 - ((l.map (formulaPoly F_vars idxOf)).sum - MvPolynomial.C i) ^ (p - 1) := by
  simp

private lemma schemaSize_const (b : Bool) : schemaSize (.const b) = 1 := rfl
private lemma schemaSize_var (n : ℕ) : schemaSize (.var n) = 1 := rfl
private lemma schemaSize_neg (s : DeMorganSchema) : schemaSize (.neg s) = schemaSize s + 1 := rfl
private lemma schemaSize_or (s₁ s₂ : DeMorganSchema) :
    schemaSize (.or s₁ s₂) = schemaSize s₁ + schemaSize s₂ + 1 := rfl
private lemma schemaSize_and (s₁ s₂ : DeMorganSchema) :
    schemaSize (.and s₁ s₂) = schemaSize s₁ + schemaSize s₂ + 1 := rfl

private lemma schemaMaxVar_const (b : Bool) : schemaMaxVar (.const b) = 0 := rfl
private lemma schemaMaxVar_var (n : ℕ) : schemaMaxVar (.var n) = n + 1 := rfl
private lemma schemaMaxVar_neg (s : DeMorganSchema) :
    schemaMaxVar (.neg s) = schemaMaxVar s := rfl
private lemma schemaMaxVar_or (s₁ s₂ : DeMorganSchema) :
    schemaMaxVar (.or s₁ s₂) = max (schemaMaxVar s₁) (schemaMaxVar s₂) := rfl
private lemma schemaMaxVar_and (s₁ s₂ : DeMorganSchema) :
    schemaMaxVar (.and s₁ s₂) = max (schemaMaxVar s₁) (schemaMaxVar s₂) := rfl

private lemma inst_const {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (b : Bool) :
    (DeMorganSchema.const b).inst ρ = .const b := rfl
private lemma inst_var {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (n : ℕ) :
    (DeMorganSchema.var n).inst ρ = ρ n := rfl
private lemma inst_neg {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s : DeMorganSchema) :
    (DeMorganSchema.neg s).inst ρ = (s.inst ρ).neg := rfl
private lemma inst_or {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (DeMorganSchema.or s₁ s₂).inst ρ = (s₁.inst ρ).or (s₂.inst ρ) := rfl
private lemma inst_and {p : ℕ} {σ : Type*} (ρ : ℕ → ModPFormula p σ) (s₁ s₂ : DeMorganSchema) :
    (DeMorganSchema.and s₁ s₂).inst ρ = (s₁.inst ρ).and (s₂.inst ρ) := rfl

private lemma subformulas_const_eq {p : ℕ} {σ : Type*} (b : Bool) :
    subformulas (.const b : ModPFormula p σ) = [.const b] := rfl
private lemma subformulas_var_eq {p : ℕ} {σ : Type*} (x : σ) :
    subformulas (.var x : ModPFormula p σ) = [.var x] := rfl
private lemma subformulas_neg_eq {p : ℕ} {σ : Type*} (ψ : ModPFormula p σ) :
    subformulas (.neg ψ) = (.neg ψ) :: subformulas ψ := rfl
private lemma subformulas_or_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    subformulas (.or a b) = (.or a b) :: (subformulas a ++ subformulas b) := rfl
private lemma subformulas_and_eq {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    subformulas (.and a b) = (.and a b) :: (subformulas a ++ subformulas b) := rfl
private lemma subformulas_mod_eq {p : ℕ} {σ : Type*} (i : ZMod p) (l : List (ModPFormula p σ)) :
    subformulas (.mod i l) = (.mod i l) :: subformulasList l := rfl
private lemma subformulasList_nil_eq {p : ℕ} {σ : Type*} :
    subformulasList ([] : List (ModPFormula p σ)) = [] := rfl
private lemma subformulasList_cons_eq {p : ℕ} {σ : Type*}
    (c : ModPFormula p σ) (cs : List (ModPFormula p σ)) :
    subformulasList (c :: cs) = subformulas c ++ subformulasList cs := rfl

private lemma subformulas_size_le {p : ℕ} {σ : Type*} {φ : ModPFormula p σ} :
    ∀ (n : ℕ) (ψ : ModPFormula p σ), ψ.size = n → φ ∈ subformulas ψ → φ.size ≤ ψ.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ψ hψn hmem
    cases ψ with
    | const _ | var _ =>
      simp only [subformulas_const_eq, subformulas_var_eq, List.mem_singleton] at hmem
      subst hmem; exact le_rfl
    | neg ψ' =>
      simp only [subformulas_neg_eq, List.mem_cons, ModPFormula.size_neg] at hmem hψn ⊢
      rcases hmem with rfl | h
      · exact le_rfl
      · exact Nat.le_succ_of_le (ih ψ'.size (by omega) ψ' rfl h)
    | or a b | and a b =>
      simp only [subformulas_or_eq, subformulas_and_eq, List.mem_cons, List.mem_append,
          ModPFormula.size_or, ModPFormula.size_and] at hmem hψn ⊢
      rcases hmem with rfl | ha | hb
      · exact le_rfl
      · have := ih a.size (by omega) a rfl ha; omega
      · have := ih b.size (by omega) b rfl hb; omega
    | mod _ l =>
      simp only [subformulas_mod_eq, List.mem_cons, ModPFormula.size_mod] at hmem hψn ⊢
      rcases hmem with rfl | hl
      · exact le_rfl
      · suffices φ.size ≤ ModPFormula.sizeList l by omega
        have hl_lt : ModPFormula.sizeList l < n := by omega
        clear hψn
        induction l with
        | nil => simp only [subformulasList_nil_eq, List.not_mem_nil] at hl
        | cons c cs ihcs =>
          simp only [subformulasList_cons_eq, List.mem_append, ModPFormula.sizeList_cons]
              at hl hl_lt ⊢
          rcases hl with hc | hcs
          · exact le_trans (ih c.size (by omega) c rfl hc) (Nat.le_add_right _ _)
          · exact le_trans (ihcs hcs (by omega)) (Nat.le_add_left _ _)

private lemma subformulas_trans {p : ℕ} {σ : Type*} :
    ∀ (n : ℕ) (a b c : ModPFormula p σ),
      a.size = n → b ∈ subformulas a → c ∈ subformulas b → c ∈ subformulas a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c han hab hbc
    cases a with
    | const _ | var _ =>
      simp only [subformulas_const_eq, subformulas_var_eq, List.mem_singleton] at hab
      subst hab; exact hbc
    | neg a' =>
      simp only [subformulas_neg_eq, List.mem_cons, ModPFormula.size_neg] at hab han ⊢
      rcases hab with rfl | h
      · simpa using hbc
      · exact Or.inr (ih a'.size (by omega) a' b c rfl h hbc)
    | or a₁ a₂ | and a₁ a₂ =>
      simp only [subformulas_or_eq, subformulas_and_eq, List.mem_cons, List.mem_append,
          ModPFormula.size_or, ModPFormula.size_and] at hab han ⊢
      rcases hab with rfl | h1 | h2
      · simpa using hbc
      · exact Or.inr (Or.inl (ih a₁.size (by omega) a₁ b c rfl h1 hbc))
      · exact Or.inr (Or.inr (ih a₂.size (by omega) a₂ b c rfl h2 hbc))
    | mod i l =>
      simp only [subformulas_mod_eq, List.mem_cons, ModPFormula.size_mod] at hab han ⊢
      rcases hab with rfl | hl
      · simpa using hbc
      · refine Or.inr ?_
        have hl_lt : ModPFormula.sizeList l < n := by omega
        clear han
        induction l with
        | nil => simp only [subformulasList_nil_eq, List.not_mem_nil] at hl
        | cons d ds ihds =>
          simp only [subformulasList_cons_eq, List.mem_append, ModPFormula.sizeList_cons]
              at hl hl_lt ⊢
          rcases hl with hd | hds
          · exact Or.inl (ih d.size (by omega) d b c rfl hd hbc)
          · exact Or.inr (ihds hds (by omega))

/-- Single-step bounded-degree `InNSIdeal` simulation of a Frege proof line `π.lines[k]`
multiplied by a prefix annihilator `P` of degree at most `(h + 1) * transDegBound p h ℓ`.
Assuming `(1 - formulaPoly F_vars idxOf π.lines[j]) * P` lies in `InNSIdeal` at degree
`(h + 2) * transDegBound p h ℓ` for every earlier line `j < k`, `(1 - formulaPoly F_vars
idxOf π.lines[k]) * P` lies in `InNSIdeal` at step-free degree
`(d_F + 8 * p + 3 * K + 2 * h + 6) * transDegBound p h ℓ`. -/
theorem inNSIdeal_frege_step (F_calc : FregeCalculus) (p ℓ h : ℕ) [Fact p.Prime]
    {σ : Type*} [DecidableEq σ] (F : Finset (MvPolynomial σ (ZMod p)))
    (hF_bool : ∀ f ∈ F, ∀ x ∈ f.vars, booleanAxiom x ∈ F)
    (π : ModPFregeProof F_calc p
      (@Finset.image _ _ (Classical.decEq _) (polyToModPFormula p) F) ℓ)
    {N : ℕ} (F_vars : Finset σ) (hF_vars : F_vars = F.biUnion MvPolynomial.vars)
    (SubList : List (ModPFormula p σ)) (idxOf : ModPFormula p σ → Fin N)
    (levels : List (List (ExtensionBlock p σ (Fin N × Fin h × Fin N) h)))
    (hsub_closed : ∀ {ψ χ : ModPFormula p σ}, ψ ∈ SubList → χ ∈ subformulas ψ → χ ∈ SubList)
    (hmem_SubList : ∀ ψ ∈ π.lines, ψ ∈ SubList)
    (hdeg_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList →
      (formulaPoly (h := h) F_vars idxOf ψ).totalDegree ≤ transDegBound p h ψ.depth)
    (hbool_fp : ∀ (sz : ℕ) (ψ : ModPFormula p σ),
      ψ.size ≤ sz → ψ ∈ SubList → ψ.depth ≤ ℓ →
      InNSIdeal F levels (2 * transDegBound p h ℓ)
        (formulaPoly F_vars idxOf ψ ^ 2 - formulaPoly F_vars idxOf ψ))
    (hor_fp : ∀ (a b : ModPFormula p σ),
      a.or b ∈ SubList → (a.or b).depth ≤ ℓ →
      InNSIdeal F levels (4 * transDegBound p h ℓ)
        (formulaPoly F_vars idxOf (a.or b) -
          (formulaPoly F_vars idxOf a + formulaPoly F_vars idxOf b -
            formulaPoly F_vars idxOf a * formulaPoly F_vars idxOf b)))
    (hand_fp : ∀ (a b : ModPFormula p σ),
      a.and b ∈ SubList → (a.and b).depth ≤ ℓ →
      InNSIdeal F levels (4 * transDegBound p h ℓ)
        (formulaPoly F_vars idxOf (a.and b) -
          formulaPoly F_vars idxOf a * formulaPoly F_vars idxOf b))
    (P : MvPolynomial (σ ⊕ (Fin N × Fin h × Fin N)) (ZMod p))
    (hP_deg : P.totalDegree ≤ (h + 1) * transDegBound p h ℓ)
    (k : ℕ) (hk : k < π.lines.length)
    (hprev : ∀ (j : ℕ) (hj : j < k),
      InNSIdeal F levels ((h + 2) * transDegBound p h ℓ)
        ((1 - formulaPoly F_vars idxOf (π.lines[j]'(lt_trans hj hk))) * P)) :
    let K := calcMaxVar F_calc + calcSize F_calc
    let d_F := F.sup MvPolynomial.totalDegree
    let B := transDegBound p h ℓ
    InNSIdeal F levels ((d_F + 8 * p + 3 * K + 2 * h + 6) * B)
      ((1 - formulaPoly F_vars idxOf π.lines[k]) * P) := by
  classical
  intro K d_F B
  dsimp only [K, d_F, B]
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have h1B : 1 ≤ B := transDegBound_pos p h ℓ
  let τ := Fin N × Fin h × Fin N
  let D_step : ℕ := (d_F + 8 * p + 3 * K + 2 * h + 6) * B
  set φ := π.lines[k]
  have hφ_mem : φ ∈ π.lines := List.getElem_mem hk
  have hφ_sub : φ ∈ SubList := hmem_SubList φ hφ_mem
  have hφ_d : φ.depth ≤ ℓ := π.depth_le φ hφ_mem
  have hmul_P : ∀ {D₀ : ℕ} {f : MvPolynomial (σ ⊕ τ) (ZMod p)},
      D₀ ≤ (d_F + 8 * p + 3 * K + 4) * B → InNSIdeal F levels D₀ f →
      InNSIdeal F levels D_step (f * P) := by
    intro D₀ f hD₀ hf
    refine (InNSIdeal.mul_right P hf).mono ?_
    have hsum : D₀ + P.totalDegree ≤ (d_F + 8 * p + 3 * K + 4) * B + (h + 1) * B :=
      Nat.add_le_add hD₀ hP_deg
    have hstep : (d_F + 8 * p + 3 * K + 4) * B + (h + 1) * B ≤ D_step := by
      dsimp only [D_step]; nlinarith
    exact hsum.trans hstep
  rcases π.valid k hk with hhyp | hmod | ⟨r, hr_rules, ρ, hconcl, hprem⟩
  · obtain ⟨f, hf, hφ_eq⟩ := Finset.mem_image.mp hhyp
    have h1ℓ : 1 ≤ ℓ := by
      have : 1 ≤ (polyToModPFormula p f).depth := by rw [polyToModPFormula_def]; simp
      dsimp only [φ] at hφ_d; rw [← hφ_eq] at hφ_d; omega
    let l_f := (canonicalFinsetList f.support).flatMap fun m ↦
      List.replicate (f.coeff m).val (monomialToAnd p m)
    let S := (l_f.map (formulaPoly (h := h) F_vars idxOf)).sum
    have h1_eq : 1 - formulaPoly F_vars idxOf φ = S ^ (p - 1) := by
      have : φ = ModPFormula.mod 0 l_f := hφ_eq.symm
      rw [this]
      simp only [formulaPoly_mod, S, map_zero, sub_zero, sub_sub_cancel]
    have hS_deg : S.totalDegree ≤ B := by
      have : φ = ModPFormula.mod 0 l_f := hφ_eq.symm
      have hl_d : ModPFormula.depthList l_f ≤ ℓ := by
        rw [this, ModPFormula.depth_mod] at hφ_d; omega
      have hl_sub : ∀ c ∈ l_f, c ∈ SubList := by
        intro c hc
        have hφ_sub' := hφ_sub
        rw [this] at hφ_sub'
        exact hsub_closed hφ_sub' (by
          simp only [subformulas_mod_eq, List.mem_cons]
          exact Or.inr (mem_subformulasList_of_mem hc c (mem_subformulas_self c)))
      have hsum_deg : ∀ (l : List (ModPFormula p σ)),
          (∀ c ∈ l, c ∈ SubList) → ModPFormula.depthList l ≤ ℓ →
          (l.map (formulaPoly (h := h) F_vars idxOf)).sum.totalDegree ≤ B := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons c cs ihcs =>
          intro hsub_l hd_l
          simp only [List.map_cons, List.sum_cons]
          have hc_d : c.depth ≤ ℓ := by simp at hd_l; omega
          have hcs_d : ModPFormula.depthList cs ≤ ℓ := by simp at hd_l; omega
          exact (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((hdeg_fp _ c le_rfl (hsub_l c List.mem_cons_self)).trans
              (transDegBound_mono hc_d))
            (ihcs (fun z hz ↦ hsub_l z (List.mem_cons_of_mem _ hz)) hcs_d))
      exact hsum_deg l_f hl_sub hl_d
    have hbigAnd_diff : ∀ (xs : List σ),
        (∀ x ∈ xs, x ∈ F_vars) →
        ModPFormula.bigAnd (xs.map ModPFormula.var) ∈ SubList →
        InNSIdeal F levels (4 * B + xs.length)
          (formulaPoly F_vars idxOf (ModPFormula.bigAnd (xs.map ModPFormula.var)) -
            (xs.map fun x ↦
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod) := by
      intro xs
      induction xs with
      | nil =>
        intro _ _
        simp only [List.map_nil, ModPFormula.bigAnd_nil, formulaPoly_const, ↓reduceIte,
          List.prod_nil, sub_self]
        exact InNSIdeal.zero _
      | cons x rest ihrest =>
        intro hxs_v hxs_sub
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, ModPFormula.bigAnd_singleton,
            List.prod_singleton, formulaPoly_var, hxs_v x List.mem_cons_self, ↓reduceIte,
            sub_self]
          exact InNSIdeal.zero _
        | cons y ys =>
          have h_eq : ModPFormula.bigAnd ((x :: y :: ys).map (ModPFormula.var (p := p))) =
              (ModPFormula.var (p := p) x).and
                (ModPFormula.bigAnd ((y :: ys).map (ModPFormula.var (p := p)))) :=
            rfl
          rw [h_eq] at hxs_sub ⊢
          have hd_and : ((ModPFormula.var (p := p) x).and
              (ModPFormula.bigAnd ((y :: ys).map (ModPFormula.var (p := p))))).depth ≤ ℓ := by
            have hd_sub0 : ∀ (y₀ : σ) (ys₀ : List σ),
                (ModPFormula.bigAnd ((y₀ :: ys₀).map (ModPFormula.var (p := p)))).andSubdepth =
                  0 := by
              intro y₀ ys₀
              induction ys₀ generalizing y₀ with
              | nil => rfl
              | cons z zs ih =>
                rw [List.map_cons, List.map_cons, ModPFormula.bigAnd_cons_cons,
                  ModPFormula.andSubdepth_and, ModPFormula.andSubdepth_var, ← List.map_cons,
                  ih z]
                simp
            have hd2 : ((ModPFormula.var (p := p) x).and
                (ModPFormula.bigAnd ((y :: ys).map (ModPFormula.var (p := p))))).depth ≤ 1 := by
              rw [ModPFormula.depth_and, hd_sub0]; simp
            omega
          have hstep1 := hand_fp (.var x) (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var))
            hxs_sub hd_and
          have htail := ihrest (fun z hz ↦ hxs_v z (List.mem_cons_of_mem _ hz))
            (hsub_closed hxs_sub (by
              simp only [subformulas_and_eq, List.mem_cons, List.mem_append,
                mem_subformulas_self, or_true]))
          have hvar_x : formulaPoly (h := h) F_vars idxOf (.var x) =
              MvPolynomial.X (Sum.inl x) := by
            simp [hxs_v x List.mem_cons_self]
          have hprod_cons : ((x :: y :: ys).map fun z ↦
              (MvPolynomial.X (Sum.inl z) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod =
              MvPolynomial.X (Sum.inl x) * ((y :: ys).map fun z ↦
                (MvPolynomial.X (Sum.inl z) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod := by
            simp
          rw [hprod_cons]
          have hid_and : formulaPoly F_vars idxOf ((ModPFormula.var x).and
                (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var))) -
              MvPolynomial.X (Sum.inl x) * ((y :: ys).map fun z ↦
                (MvPolynomial.X (Sum.inl z) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod =
              (formulaPoly F_vars idxOf ((ModPFormula.var x).and
                (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var))) -
                formulaPoly F_vars idxOf (.var x) *
                  formulaPoly F_vars idxOf
                    (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var))) +
              MvPolynomial.X (Sum.inl x) *
                (formulaPoly F_vars idxOf (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var)) -
                  ((y :: ys).map fun z ↦
                    (MvPolynomial.X (Sum.inl z) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod) := by
            rw [hvar_x]; ring
          rw [hid_and]
          have htail_mul : InNSIdeal F levels (4 * B + (x :: y :: ys).length)
              (MvPolynomial.X (Sum.inl x) *
                (formulaPoly F_vars idxOf (ModPFormula.bigAnd ((y :: ys).map ModPFormula.var)) -
                  ((y :: ys).map fun z ↦
                    (MvPolynomial.X (Sum.inl z) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod)) := by
            refine (InNSIdeal.mul_left (MvPolynomial.X (Sum.inl x)) htail).mono ?_
            have := totalDegree_X_le_one'' (R := ZMod p) (Sum.inl x : σ ⊕ τ)
            simp only [List.length_cons]; omega
          simpa [B, max_self] using
            InNSIdeal.add (hstep1.mono (Nat.le_add_right _ (x :: y :: ys).length)) htail_mul
    have hmon_pow_diff : ∀ (m : σ →₀ ℕ), m ∈ f.support →
        InNSIdeal F levels (d_F + 2)
          ((∏ x ∈ m.support, (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) -
            (∏ x ∈ m.support,
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x)) := by
      intro m hm
      have hm_deg : m.sum (fun _ e ↦ e) ≤ d_F :=
        (MvPolynomial.le_totalDegree hm).trans (Finset.le_sup hf)
      have hpow_single : ∀ x ∈ m.support,
          InNSIdeal F levels (m x + 2)
            ((MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) -
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x) := by
        intro x hx
        have hmx_pos : 1 ≤ m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        have hxf : x ∈ f.vars := (MvPolynomial.mem_vars_iff_mem_support x).mpr ⟨m, hm, hx⟩
        have hbx : booleanAxiom x ∈ F := hF_bool f hf x hxf
        have htele : ∀ n : ℕ, (∑ j ∈ Finset.range n,
            (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ j) *
            ((MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ 2 -
              MvPolynomial.X (Sum.inl x)) =
            (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ (n + 1) -
              MvPolynomial.X (Sum.inl x) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            have hpow : (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ n *
                ((MvPolynomial.X (Sum.inl x)) ^ 2 - MvPolynomial.X (Sum.inl x)) =
                (MvPolynomial.X (Sum.inl x)) ^ (n + 2) -
                  (MvPolynomial.X (Sum.inl x)) ^ (n + 1) := by
              rw [show n + 2 = (n + 1) + 1 by omega,
                pow_succ
                  (a := (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) (n + 1),
                pow_succ (a := (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) n]
              ring
            rw [hpow]; ring
        have hid : (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) -
            (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x =
            (-(∑ j ∈ Finset.range (m x - 1),
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ j)) *
            MvPolynomial.rename Sum.inl (booleanAxiom x) := by
          have hren : MvPolynomial.rename Sum.inl (booleanAxiom x) =
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ 2 -
                MvPolynomial.X (Sum.inl x) := by simp [booleanAxiom_def]
          rw [hren, neg_mul, htele (m x - 1), Nat.sub_add_cancel hmx_pos]; ring
        rw [hid]
        have hq_deg : (-(∑ j ∈ Finset.range (m x - 1),
            (MvPolynomial.X (Sum.inl x) :
              MvPolynomial (σ ⊕ τ) (ZMod p)) ^ j)).totalDegree ≤ m x := by
          rw [MvPolynomial.totalDegree_neg]
          refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
          have hj_lt : j < m x - 1 := Finset.mem_range.mp hj
          calc ((MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ j).totalDegree
              ≤ j * (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree :=
                totalDegree_pow_le'' _ j
            _ ≤ j * 1 := Nat.mul_le_mul_left j (totalDegree_X_le_one'' _)
            _ ≤ m x := by omega
        refine (InNSIdeal.mul_left _ (InNSIdeal.of_mem_F (levels := levels) hbx)).mono ?_
        have hdeg_b : (booleanAxiom (R := ZMod p) x).totalDegree ≤ 2 := by
          rw [booleanAxiom_def]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_pow_le'' _ 2).trans (by
              have := totalDegree_X_le_one'' (R := ZMod p) x; omega)
          · exact (totalDegree_X_le_one'' (R := ZMod p) x).trans (by omega)
        omega
      have hsub_prod : ∀ s : Finset σ, s ⊆ m.support →
          InNSIdeal F levels ((s.sum fun x ↦ m x) + 2)
            ((∏ x ∈ s, (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) -
              (∏ x ∈ s,
                (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x)) := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.prod_empty, sub_self]
          exact InNSIdeal.zero _
        | insert a s ha ihs =>
          intro hs_sub
          have ha_m : a ∈ m.support := hs_sub (Finset.mem_insert_self a s)
          have hs_m : s ⊆ m.support := fun z hz ↦ hs_sub (Finset.mem_insert_of_mem hz)
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          let Xa : MvPolynomial (σ ⊕ τ) (ZMod p) := MvPolynomial.X (Sum.inl a)
          let Ps : MvPolynomial (σ ⊕ τ) (ZMod p) :=
            ∏ x ∈ s, MvPolynomial.X (Sum.inl x)
          let Qs : MvPolynomial (σ ⊕ τ) (ZMod p) :=
            ∏ x ∈ s, (MvPolynomial.X (Sum.inl x)) ^ m x
          have hid : Xa * Ps - Xa ^ m a * Qs =
              (Xa - Xa ^ m a) * Ps + Xa ^ m a * (Ps - Qs) := by ring
          rw [hid]
          have hPs_deg_aux : ∀ (t : Finset σ), t ⊆ m.support →
              (∏ x ∈ t, (MvPolynomial.X (Sum.inl x) :
                MvPolynomial (σ ⊕ τ) (ZMod p))).totalDegree ≤ t.sum fun x ↦ m x := by
            intro t; induction t using Finset.induction_on with
            | empty => intro _; simp
            | insert b t hb iht =>
              intro hbt
              rw [Finset.prod_insert hb, Finset.sum_insert hb]
              have h1 : 1 ≤ m b := Nat.pos_of_ne_zero
                (Finsupp.mem_support_iff.mp (hbt (Finset.mem_insert_self b t)))
              have hb_deg : (MvPolynomial.X (Sum.inl b) :
                  MvPolynomial (σ ⊕ τ) (ZMod p)).totalDegree ≤ m b :=
                (totalDegree_X_le_one'' _).trans h1
              have ht_deg := iht (fun z hz ↦ hbt (Finset.mem_insert_of_mem hz))
              exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
          have hPs_deg : Ps.totalDegree ≤ s.sum fun x ↦ m x := hPs_deg_aux s hs_m
          have hXa_deg : (Xa ^ m a).totalDegree ≤ m a :=
            (totalDegree_pow_le'' _ _).trans
              ((Nat.mul_le_mul_left _ (totalDegree_X_le_one'' _)).trans_eq (Nat.mul_one _))
          have hadd1 : m a + 2 + Ps.totalDegree ≤ m a + (s.sum fun x ↦ m x) + 2 := by omega
          have hadd2 : (Xa ^ m a).totalDegree + ((s.sum fun x ↦ m x) + 2) ≤
              m a + (s.sum fun x ↦ m x) + 2 := by omega
          have ht1 := (InNSIdeal.mul_right Ps (hpow_single a ha_m)).mono hadd1
          have ht2 := (InNSIdeal.mul_left (Xa ^ m a) (ihs hs_m)).mono hadd2
          simpa [max_self] using InNSIdeal.add ht1 ht2
      refine (hsub_prod m.support Finset.Subset.rfl).mono ?_
      have hsum_eq : (m.support.sum fun x ↦ m x) = m.sum (fun _ e ↦ e) := rfl
      omega
    have hS_diff : InNSIdeal F levels (4 * B + d_F + 2)
        (S - MvPolynomial.rename Sum.inl f) := by
      have hS_eq : S = ∑ m ∈ f.support,
          MvPolynomial.C (f.coeff m) * formulaPoly F_vars idxOf (monomialToAnd p m) := by
        have hlist : ∀ l : List (σ →₀ ℕ),
            (((l.flatMap fun m ↦ List.replicate (f.coeff m).val (monomialToAnd p m)).map
              (formulaPoly (h := h) F_vars idxOf)).sum) =
            (l.map fun m ↦ MvPolynomial.C (f.coeff m) *
              formulaPoly (h := h) F_vars idxOf (monomialToAnd p m)).sum := by
          intro l; induction l with
          | nil => simp
          | cons m ms ihms =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ihms]
            congr 1
            have hrep : ∀ n : ℕ,
                ((List.replicate n (monomialToAnd p m)).map
                  (formulaPoly (h := h) F_vars idxOf)).sum =
                (n : ZMod p) • formulaPoly (h := h) F_vars idxOf (monomialToAnd p m) := by
              intro n; induction n with
              | zero => simp
              | succ n ihn =>
                simp only [List.replicate_succ, List.map_cons, List.sum_cons, ihn, Nat.cast_add,
                  Nat.cast_one, add_smul, one_smul]
                exact add_comm _ _
            rw [hrep, ZMod.natCast_zmod_val, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        dsimp only [S, l_f]
        rw [hlist, ← List.sum_toFinset _ (canonicalFinsetList_nodup f.support)]
        congr 1; ext m; simp
      have hf_eq : MvPolynomial.rename (Sum.inl : σ → σ ⊕ τ) f =
          ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) *
            ∏ x ∈ m.support,
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x := by
        conv_lhs => rw [f.as_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C, map_finsuppProd]
        congr 1
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl fun x _ ↦ by simp
      rw [hS_eq, hf_eq, ← Finset.sum_sub_distrib]
      refine InNSIdeal.finset_sum f.support _ _ fun m hm ↦ ?_
      have h1 := hbigAnd_diff (canonicalFinsetList m.support)
        (fun x hx ↦ by
          rw [hF_vars]
          exact Finset.mem_biUnion.mpr ⟨f, hf, (MvPolynomial.mem_vars_iff_mem_support x).mpr
            ⟨m, hm, mem_canonicalFinsetList.mp hx⟩⟩)
        (by
          have hφ_sub' := hφ_sub
          dsimp only [φ] at hφ_sub'
          rw [← hφ_eq, polyToModPFormula_def] at hφ_sub'
          refine hsub_closed hφ_sub' ?_
          simp only [subformulas_mod_eq, List.mem_cons]
          refine Or.inr (mem_subformulasList_of_mem ?_ _ (mem_subformulas_self _))
          refine List.mem_flatMap.mpr ⟨m, mem_canonicalFinsetList.mpr hm, ?_⟩
          have hc_ne : f.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
          have hval_pos : 0 < (f.coeff m).val :=
            Nat.pos_of_ne_zero fun h0 ↦ hc_ne ((ZMod.val_eq_zero _).mp h0)
          exact List.mem_replicate.mpr ⟨by omega, rfl⟩)
      have hprod_eq : ((canonicalFinsetList m.support).map fun x ↦
          (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))).prod =
          ∏ x ∈ m.support, (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) := by
        rw [← List.prod_toFinset _ (canonicalFinsetList_nodup m.support)]
        congr 1; ext x; simp
      rw [hprod_eq] at h1
      have hlen_le : (canonicalFinsetList m.support).length ≤ d_F := by
        rw [length_canonicalFinsetList]
        calc m.support.card = ∑ _x ∈ m.support, 1 := by simp
          _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum fun x hx ↦
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
          _ = m.sum (fun _ e ↦ e) := rfl
          _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
          _ ≤ d_F := Finset.le_sup hf
      have h2 := hmon_pow_diff m hm
      have hcomb : MvPolynomial.C (f.coeff m) * formulaPoly F_vars idxOf (monomialToAnd p m) -
          MvPolynomial.C (f.coeff m) *
            ∏ x ∈ m.support,
              (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x =
          MvPolynomial.C (f.coeff m) *
            ((formulaPoly F_vars idxOf (monomialToAnd p m) -
              ∏ x ∈ m.support, (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) +
            ((∏ x ∈ m.support, (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p))) -
              ∏ x ∈ m.support,
                (MvPolynomial.X (Sum.inl x) : MvPolynomial (σ ⊕ τ) (ZMod p)) ^ m x)) := by
        ring
      rw [hcomb]
      refine (InNSIdeal.mul_left _ (InNSIdeal.add (h1.mono (by omega : 4 * B +
          (canonicalFinsetList m.support).length ≤ 4 * B + d_F + 2))
        (h2.mono (by omega : d_F + 2 ≤ 4 * B + d_F + 2)))).mono ?_
      simp
    have hS_in : InNSIdeal F levels (4 * B + d_F + 2) S := by
      rw [show S = (S - MvPolynomial.rename Sum.inl f) + MvPolynomial.rename Sum.inl f by ring]
      have hf_le_dF : f.totalDegree ≤ d_F := Finset.le_sup (f := MvPolynomial.totalDegree) hf
      simpa [max_self] using InNSIdeal.add hS_diff
        ((InNSIdeal.of_mem_F (levels := levels) hf).mono
          (by omega : f.totalDegree ≤ 4 * B + d_F + 2))
    have h1_in : InNSIdeal F levels ((d_F + 8 * p + 3 * K + 4) * B)
        (1 - formulaPoly F_vars idxOf φ) := by
      rw [h1_eq, show p - 1 = (p - 2) + 1 by omega, pow_succ]
      refine (InNSIdeal.mul_left (S ^ (p - 2)) hS_in).mono ?_
      have hSp2 : (S ^ (p - 2)).totalDegree ≤ (p - 2) * B :=
        (totalDegree_pow_le'' S (p - 2)).trans (Nat.mul_le_mul_left _ hS_deg)
      calc (S ^ (p - 2)).totalDegree + (4 * B + d_F + 2)
          ≤ (p - 2) * B + (4 * B + (d_F + 2) * 1) := by omega
        _ ≤ (p - 2) * B + (4 * B + (d_F + 2) * B) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1B) _) _
        _ = (d_F + (p - 2 + 4) + 2) * B := by ring
        _ ≤ (d_F + 8 * p + 3 * K + 4) * B := Nat.mul_le_mul_right B (by omega)
    exact hmul_P le_rfl h1_in
  · rcases hmod with h0 | ⟨i, hi, hneg⟩ | ⟨i, Γ, ψ, hform⟩
    · have h1p : 1 ≤ p - 1 := by omega
      have hφ0 : φ = ModPFormula.mod 0 [] := h0
      have hzero : InNSIdeal F levels ((d_F + 8 * p + 3 * K + 4) * B)
          (1 - formulaPoly F_vars idxOf φ) := by
        rw [hφ0]; simp [zero_pow (by omega : p - 1 ≠ 0), InNSIdeal.zero]
      exact hmul_P le_rfl hzero
    · have hci : (-i) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr hi)
      have heval : formulaPoly (h := h) F_vars idxOf ((ModPFormula.mod i []).neg) = 1 := by
        simp only [formulaPoly_neg, formulaPoly_mod, List.map_nil, List.sum_nil, zero_sub,
          ← map_neg, ← map_pow, hci, map_one, sub_self, sub_zero]
      have hφ_neg : φ = (ModPFormula.mod i []).neg := hneg
      have hzero : InNSIdeal F levels ((d_F + 8 * p + 3 * K + 4) * B)
          (1 - formulaPoly F_vars idxOf φ) := by
        rw [hφ_neg, heval, sub_self]; exact InNSIdeal.zero _
      exact hmul_P le_rfl hzero
    · have hmod_in : InNSIdeal F levels ((d_F + 8 * p + (0 + 1) * (3 * K + 4)) * B)
          (1 - formulaPoly F_vars idxOf φ) :=
        inNSIdeal_mod_axiom_line F F_vars SubList idxOf levels
          (@hsub_closed) hdeg_fp hbool_fp hor_fp hand_fp d_F 0 K hφ_sub hφ_d hform
      exact hmul_P (by rw [zero_add, one_mul]; exact le_of_eq (by ring)) hmod_in
  · let M := ruleMaxVar r
    have hMK : M + ruleSize r ≤ K :=
      Nat.add_le_add (ruleMaxVar_le_calcMaxVar hr_rules) (ruleSize_le_calcSize hr_rules)
    let u : Fin M → MvPolynomial (σ ⊕ τ) (ZMod p) := fun idx ↦
      if hok : ρ idx.1 ∈ SubList ∧ (ρ idx.1).depth ≤ ℓ then
        formulaPoly F_vars idxOf (ρ idx.1)
      else 0
    have hu_deg : ∀ idx : Fin M, (u idx).totalDegree ≤ B := fun idx ↦ by
      dsimp only [u]; split_ifs with hok
      · exact (hdeg_fp _ _ le_rfl hok.1).trans (transDegBound_mono hok.2)
      · simp
    have hu_bool : ∀ idx : Fin M, InNSIdeal F levels (2 * B) (u idx ^ 2 - u idx) := fun idx ↦ by
      dsimp only [u]; split_ifs with hok
      · exact hbool_fp _ _ le_rfl hok.1 hok.2
      · rw [sq, mul_zero, sub_zero]; exact InNSIdeal.zero _
    let evalS := schemaPolyEval u
    have heval_deg : ∀ s : DeMorganSchema, schemaMaxVar s ≤ M →
        (evalS s).totalDegree ≤ schemaSize s * B := by
      intro s; induction s with
      | const b =>
        intro _; cases b <;> simp [evalS, schemaPolyEval, schemaSize_const]
      | var n =>
        intro _; simp only [evalS, schemaPolyEval, schemaSize_var, one_mul]; split_ifs with hn
        · exact hu_deg ⟨n, hn⟩
        · simp
      | neg s ihs =>
        intro hs; rw [schemaMaxVar_neg] at hs
        simp only [evalS, schemaPolyEval, schemaSize_neg]
        exact (MvPolynomial.totalDegree_sub _ _).trans
          (max_le (by simp) ((ihs hs).trans (Nat.mul_le_mul_right B (by omega))))
      | or s₁ s₂ ih₁ ih₂ =>
        intro hs; rw [schemaMaxVar_or] at hs
        have h1 := ih₁ (le_trans (le_max_left _ _) hs)
        have h2 := ih₂ (le_trans (le_max_right _ _) hs)
        dsimp only [evalS] at h1 h2
        simp only [evalS, schemaPolyEval, schemaSize_or]
        have hle1 : schemaSize s₁ * B ≤ (schemaSize s₁ + schemaSize s₂ + 1) * B :=
          Nat.mul_le_mul_right B (by omega)
        have hle2 : schemaSize s₂ * B ≤ (schemaSize s₁ + schemaSize s₂ + 1) * B :=
          Nat.mul_le_mul_right B (by omega)
        have hle12 : schemaSize s₁ * B + schemaSize s₂ * B ≤
            (schemaSize s₁ + schemaSize s₂ + 1) * B := by nlinarith
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (h1.trans hle1) (h2.trans hle2)))
          ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      | and s₁ s₂ ih₁ ih₂ =>
        intro hs; rw [schemaMaxVar_and] at hs
        have h1 := ih₁ (le_trans (le_max_left _ _) hs)
        have h2 := ih₂ (le_trans (le_max_right _ _) hs)
        dsimp only [evalS] at h1 h2
        simp only [evalS, schemaPolyEval, schemaSize_and]
        have hle12 : schemaSize s₁ * B + schemaSize s₂ * B ≤
            (schemaSize s₁ + schemaSize s₂ + 1) * B := by nlinarith
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hschema_diff : ∀ s : DeMorganSchema, schemaMaxVar s ≤ M →
        s.inst ρ ∈ SubList → (s.inst ρ).depth ≤ ℓ →
        InNSIdeal F levels ((schemaSize s + 3) * B)
          (formulaPoly F_vars idxOf (s.inst ρ) - evalS s) := by
      have hsz_pos : ∀ s : DeMorganSchema, 1 ≤ schemaSize s := by
        intro s; cases s with
        | const _ => rw [schemaSize_const]
        | var _ => rw [schemaSize_var]
        | neg s => rw [schemaSize_neg]; omega
        | or s₁ s₂ => rw [schemaSize_or]; omega
        | and s₁ s₂ => rw [schemaSize_and]; omega
      intro s; induction s with
      | const b =>
        intro _ _ _
        cases b
        · simp only [inst_const, evalS, schemaPolyEval, formulaPoly_const, Bool.false_eq_true,
            ↓reduceIte, sub_self]
          exact InNSIdeal.zero _
        · simp only [inst_const, evalS, schemaPolyEval, formulaPoly_const, ↓reduceIte, sub_self]
          exact InNSIdeal.zero _
      | var n =>
        intro hs hsub hd
        have hn : n < M := by rw [schemaMaxVar_var] at hs; omega
        rw [inst_var] at hsub hd ⊢
        simp only [evalS, schemaPolyEval, u]
        split_ifs with hok
        · rw [sub_self]; exact InNSIdeal.zero _
        · exact absurd ⟨hsub, hd⟩ hok
      | neg s ihs =>
        intro hs hsub hd
        rw [inst_neg] at hsub hd ⊢
        simp only [evalS, schemaPolyEval]
        rw [show formulaPoly F_vars idxOf (s.inst ρ).neg - (1 - schemaPolyEval u s) =
          -(formulaPoly F_vars idxOf (s.inst ρ) - schemaPolyEval u s) by
          rw [formulaPoly_neg]; ring]
        refine (ihs hs (hsub_closed hsub (by
          simp only [subformulas_neg_eq, List.mem_cons, mem_subformulas_self, or_true]))
          (le_trans (Nat.le_succ _) hd)).neg.mono ?_
        exact Nat.mul_le_mul_right B (by rw [schemaSize_neg]; omega)
      | or s₁ s₂ ih₁ ih₂ =>
        intro hs hsub hd
        rw [schemaMaxVar_or] at hs
        rw [inst_or] at hsub hd ⊢
        have h_or_sub : ∀ ψ : ModPFormula p σ, ψ.depth ≤ ψ.orSubdepth + 1 := fun ψ ↦ by
          cases ψ <;> simp
        have h1d : (s₁.inst ρ).depth ≤ ℓ := by
          have := h_or_sub (s₁.inst ρ)
          have : ((s₁.inst ρ).or (s₂.inst ρ)).depth =
            max (s₁.inst ρ).orSubdepth (s₂.inst ρ).orSubdepth + 1 := rfl
          omega
        have h2d : (s₂.inst ρ).depth ≤ ℓ := by
          have := h_or_sub (s₂.inst ρ)
          have : ((s₁.inst ρ).or (s₂.inst ρ)).depth =
            max (s₁.inst ρ).orSubdepth (s₂.inst ρ).orSubdepth + 1 := rfl
          omega
        have h1 := ih₁ (le_trans (le_max_left _ _) hs)
          (hsub_closed hsub (by
            simp only [subformulas_or_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              true_or, or_true])) h1d
        have h2 := ih₂ (le_trans (le_max_right _ _) hs)
          (hsub_closed hsub (by
            simp only [subformulas_or_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              or_true])) h2d
        have hflat := hor_fp (s₁.inst ρ) (s₂.inst ρ) hsub hd
        have hf1_deg : (formulaPoly F_vars idxOf (s₁.inst ρ)).totalDegree ≤ B :=
          (hdeg_fp _ _ le_rfl (hsub_closed hsub (by
            simp only [subformulas_or_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              true_or, or_true]))).trans
            (transDegBound_mono h1d)
        have he2_deg : (evalS s₂).totalDegree ≤ schemaSize s₂ * B :=
          heval_deg s₂ (le_trans (le_max_right _ _) hs)
        have hid : formulaPoly F_vars idxOf ((s₁.inst ρ).or (s₂.inst ρ)) - evalS (s₁.or s₂) =
            (formulaPoly F_vars idxOf ((s₁.inst ρ).or (s₂.inst ρ)) -
              (formulaPoly F_vars idxOf (s₁.inst ρ) + formulaPoly F_vars idxOf (s₂.inst ρ) -
                formulaPoly F_vars idxOf (s₁.inst ρ) * formulaPoly F_vars idxOf (s₂.inst ρ))) +
            (1 - evalS s₂) * (formulaPoly F_vars idxOf (s₁.inst ρ) - evalS s₁) +
            (1 - formulaPoly F_vars idxOf (s₁.inst ρ)) *
              (formulaPoly F_vars idxOf (s₂.inst ρ) - evalS s₂) := by
          simp only [evalS, schemaPolyEval]; ring
        rw [hid]
        have hdeg1 : (1 - evalS s₂).totalDegree ≤ schemaSize s₂ * B :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) he2_deg)
        have hdeg2 : (1 - formulaPoly F_vars idxOf (s₁.inst ρ)).totalDegree ≤ B :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hf1_deg)
        have hs1_pos := hsz_pos s₁
        have hs2_pos := hsz_pos s₂
        have hflat' : InNSIdeal F levels ((schemaSize (s₁.or s₂) + 3) * B) _ :=
          hflat.mono (Nat.mul_le_mul_right B (by rw [schemaSize_or]; omega))
        have ht1 : InNSIdeal F levels ((schemaSize (s₁.or s₂) + 3) * B) _ :=
          (InNSIdeal.mul_left (1 - evalS s₂) h1).mono (by
            have hadd : schemaSize s₂ * B + (schemaSize s₁ + 3) * B =
                (schemaSize s₁ + schemaSize s₂ + 3) * B := by ring
            have hle : (schemaSize s₁ + schemaSize s₂ + 3) * B ≤
                (schemaSize (s₁.or s₂) + 3) * B :=
              Nat.mul_le_mul_right B (by rw [schemaSize_or]; omega)
            omega)
        have ht2 : InNSIdeal F levels ((schemaSize (s₁.or s₂) + 3) * B) _ :=
          (InNSIdeal.mul_left (1 - formulaPoly F_vars idxOf (s₁.inst ρ)) h2).mono (by
            have hadd : B + (schemaSize s₂ + 3) * B = (schemaSize s₂ + 4) * B := by ring
            have hle : (schemaSize s₂ + 4) * B ≤ (schemaSize (s₁.or s₂) + 3) * B :=
              Nat.mul_le_mul_right B (by rw [schemaSize_or]; omega)
            omega)
        simpa [max_self] using InNSIdeal.add (InNSIdeal.add hflat' ht1) ht2
      | and s₁ s₂ ih₁ ih₂ =>
        intro hs hsub hd
        rw [schemaMaxVar_and] at hs
        rw [inst_and] at hsub hd ⊢
        have h_and_sub : ∀ ψ : ModPFormula p σ, ψ.depth ≤ ψ.andSubdepth + 1 := fun ψ ↦ by
          cases ψ <;> simp
        have h1d : (s₁.inst ρ).depth ≤ ℓ := by
          have := h_and_sub (s₁.inst ρ)
          have : ((s₁.inst ρ).and (s₂.inst ρ)).depth =
            max (s₁.inst ρ).andSubdepth (s₂.inst ρ).andSubdepth + 1 := rfl
          omega
        have h2d : (s₂.inst ρ).depth ≤ ℓ := by
          have := h_and_sub (s₂.inst ρ)
          have : ((s₁.inst ρ).and (s₂.inst ρ)).depth =
            max (s₁.inst ρ).andSubdepth (s₂.inst ρ).andSubdepth + 1 := rfl
          omega
        have h1 := ih₁ (le_trans (le_max_left _ _) hs)
          (hsub_closed hsub (by
            simp only [subformulas_and_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              true_or, or_true])) h1d
        have h2 := ih₂ (le_trans (le_max_right _ _) hs)
          (hsub_closed hsub (by
            simp only [subformulas_and_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              or_true])) h2d
        have hflat := hand_fp (s₁.inst ρ) (s₂.inst ρ) hsub hd
        have hf1_deg : (formulaPoly F_vars idxOf (s₁.inst ρ)).totalDegree ≤ B :=
          (hdeg_fp _ _ le_rfl (hsub_closed hsub (by
            simp only [subformulas_and_eq, List.mem_cons, List.mem_append, mem_subformulas_self,
              true_or, or_true]))).trans
            (transDegBound_mono h1d)
        have he2_deg : (evalS s₂).totalDegree ≤ schemaSize s₂ * B :=
          heval_deg s₂ (le_trans (le_max_right _ _) hs)
        have hid : formulaPoly F_vars idxOf ((s₁.inst ρ).and (s₂.inst ρ)) - evalS (s₁.and s₂) =
            (formulaPoly F_vars idxOf ((s₁.inst ρ).and (s₂.inst ρ)) -
              formulaPoly F_vars idxOf (s₁.inst ρ) * formulaPoly F_vars idxOf (s₂.inst ρ)) +
            evalS s₂ * (formulaPoly F_vars idxOf (s₁.inst ρ) - evalS s₁) +
            formulaPoly F_vars idxOf (s₁.inst ρ) *
              (formulaPoly F_vars idxOf (s₂.inst ρ) - evalS s₂) := by
          simp only [evalS, schemaPolyEval]; ring
        rw [hid]
        have hs1_pos := hsz_pos s₁
        have hs2_pos := hsz_pos s₂
        have hflat' : InNSIdeal F levels ((schemaSize (s₁.and s₂) + 3) * B) _ :=
          hflat.mono (Nat.mul_le_mul_right B (by rw [schemaSize_and]; omega))
        have ht1 : InNSIdeal F levels ((schemaSize (s₁.and s₂) + 3) * B) _ :=
          (InNSIdeal.mul_left (evalS s₂) h1).mono (by
            have hadd : schemaSize s₂ * B + (schemaSize s₁ + 3) * B =
                (schemaSize s₁ + schemaSize s₂ + 3) * B := by ring
            have hle : (schemaSize s₁ + schemaSize s₂ + 3) * B ≤
                (schemaSize (s₁.and s₂) + 3) * B :=
              Nat.mul_le_mul_right B (by rw [schemaSize_and]; omega)
            omega)
        have ht2 : InNSIdeal F levels ((schemaSize (s₁.and s₂) + 3) * B) _ :=
          (InNSIdeal.mul_left (formulaPoly F_vars idxOf (s₁.inst ρ)) h2).mono (by
            have hadd : B + (schemaSize s₂ + 3) * B = (schemaSize s₂ + 4) * B := by ring
            have hle : (schemaSize s₂ + 4) * B ≤ (schemaSize (s₁.and s₂) + 3) * B :=
              Nat.mul_le_mul_right B (by rw [schemaSize_and]; omega)
            omega)
        simpa [max_self] using InNSIdeal.add (InNSIdeal.add hflat' ht1) ht2
    have hconcl_sub : r.conclusion.inst ρ ∈ SubList := hconcl ▸ hφ_sub
    have hconcl_d : (r.conclusion.inst ρ).depth ≤ ℓ := hconcl ▸ hφ_d
    have hconcl_schema := hschema_diff r.conclusion
      (schemaMaxVar_le_ruleMaxVar List.mem_cons_self) hconcl_sub hconcl_d
    have hconcl_deg : (1 - evalS r.conclusion).totalDegree ≤ schemaSize r.conclusion * B :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp)
          (heval_deg r.conclusion (schemaMaxVar_le_ruleMaxVar List.mem_cons_self)))
    have hsum_concl : InNSIdeal F levels D_step ((1 - evalS r.conclusion) * P) := by
      have h1eq : (1 - evalS r.conclusion) * P =
          ∑ v : Fin M → Bool, ((1 - evalS r.conclusion) * boolIndPoly u v) * P := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_boolIndPoly, mul_one]
      rw [h1eq]
      refine InNSIdeal.finset_sum Finset.univ _ _ fun v _ ↦ ?_
      let v' : ℕ → Bool := fun n ↦ if hn : n < M then v ⟨n, hn⟩ else false
      have hind_deg : (boolIndPoly u v).totalDegree ≤ M * B :=
        totalDegree_boolIndPoly_le hu_deg v
      by_cases hall_p : ∀ s ∈ r.premises, s.eval v' = true
      · have hcv : r.conclusion.eval v' = true := r.sound v' hall_p
        have hsc := schema_eval_mul_boolIndPoly (F := F) (levels := levels) (D := B)
          (d_b := 2 * B) hu_deg hu_bool v evalS
          (fun _ ↦ by simp [evalS, schemaPolyEval])
          (fun n hn ↦ by simp [evalS, schemaPolyEval, dite_eq_left hn])
          (fun _ ↦ by simp [evalS, schemaPolyEval])
          (fun _ _ ↦ by simp [evalS, schemaPolyEval])
          (fun _ _ ↦ by simp [evalS, schemaPolyEval]) heval_deg r.conclusion
          (schemaMaxVar_le_ruleMaxVar List.mem_cons_self)
        dsimp only at hsc
        rw [hcv] at hsc
        simp only [↓reduceIte, max_eq_left (by omega : B ≤ 2 * B)] at hsc
        rw [show ((1 - evalS r.conclusion) * boolIndPoly u v) * P =
          (-((evalS r.conclusion - 1) * boolIndPoly u v)) * P by ring]
        refine (InNSIdeal.mul_right P hsc.neg).mono ?_
        have hcsz : schemaSize r.conclusion ≤ ruleSize r :=
          schemaSize_le_ruleSize List.mem_cons_self
        have hmul : 2 * B + (M + schemaSize r.conclusion) * B + P.totalDegree ≤ D_step := by
          dsimp only [D_step]; nlinarith
        exact hmul
      · push Not at hall_p
        obtain ⟨s₀, hs₀_mem, hs₀_f⟩ := hall_p
        have hs₀_f' : s₀.eval v' = false := Bool.eq_false_iff.mpr hs₀_f
        obtain ⟨j, hjk, hj_eq⟩ := hprem s₀ hs₀_mem
        have hj_prev := hprev j hjk
        rw [hj_eq] at hj_prev
        have hs₀_sub : s₀.inst ρ ∈ SubList := by
          rw [← hj_eq]; exact hmem_SubList _ (List.getElem_mem _)
        have hs₀_d : (s₀.inst ρ).depth ≤ ℓ := by
          rw [← hj_eq]; exact π.depth_le _ (List.getElem_mem _)
        have hs₀_sc := hschema_diff s₀
          (schemaMaxVar_le_ruleMaxVar (List.mem_cons_of_mem _ hs₀_mem)) hs₀_sub hs₀_d
        have hssz : schemaSize s₀ ≤ ruleSize r :=
          schemaSize_le_ruleSize (List.mem_cons_of_mem _ hs₀_mem)
        have h1_s₀ : InNSIdeal F levels ((K + h + 4) * B) ((1 - evalS s₀) * P) := by
          rw [show (1 - evalS s₀) * P =
            (1 - formulaPoly F_vars idxOf (s₀.inst ρ)) * P +
              (formulaPoly F_vars idxOf (s₀.inst ρ) - evalS s₀) * P by ring]
          have hP_sc := InNSIdeal.mul_right P hs₀_sc
          have h1 : (h + 2) * B ≤ (K + h + 4) * B := Nat.mul_le_mul_right B (by omega)
          have h2 : (schemaSize s₀ + 3) * B + P.totalDegree ≤ (K + h + 4) * B := by nlinarith
          simpa [max_self] using InNSIdeal.add (hj_prev.mono h1) (hP_sc.mono h2)
        have hsc := schema_eval_mul_boolIndPoly (F := F) (levels := levels) (D := B)
          (d_b := 2 * B) hu_deg hu_bool v evalS
          (fun _ ↦ by simp [evalS, schemaPolyEval])
          (fun n hn ↦ by simp [evalS, schemaPolyEval, dite_eq_left hn])
          (fun _ ↦ by simp [evalS, schemaPolyEval])
          (fun _ _ ↦ by simp [evalS, schemaPolyEval])
          (fun _ _ ↦ by simp [evalS, schemaPolyEval]) heval_deg s₀
          (schemaMaxVar_le_ruleMaxVar (List.mem_cons_of_mem _ hs₀_mem))
        dsimp only at hsc
        rw [hs₀_f'] at hsc
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero,
          max_eq_left (by omega : B ≤ 2 * B)] at hsc
        have hid : ((1 - evalS r.conclusion) * boolIndPoly u v) * P =
            ((1 - evalS r.conclusion) * boolIndPoly u v) * ((1 - evalS s₀) * P) +
            ((1 - evalS r.conclusion) * (evalS s₀ * boolIndPoly u v)) * P := by ring
        rw [hid]
        have hcsz : schemaSize r.conclusion ≤ ruleSize r :=
          schemaSize_le_ruleSize List.mem_cons_self
        have ht1 : InNSIdeal F levels D_step
            (((1 - evalS r.conclusion) * boolIndPoly u v) * ((1 - evalS s₀) * P)) := by
          refine (InNSIdeal.mul_left ((1 - evalS r.conclusion) * boolIndPoly u v) h1_s₀).mono ?_
          have hleft : ((1 - evalS r.conclusion) * boolIndPoly u v).totalDegree ≤
              (M + schemaSize r.conclusion) * B :=
            (MvPolynomial.totalDegree_mul _ _).trans (by
              have h1 : schemaSize r.conclusion * B + M * B =
                  (M + schemaSize r.conclusion) * B := by ring
              omega)
          have hstep_le : (M + schemaSize r.conclusion) * B + (K + h + 4) * B ≤ D_step := by
            dsimp only [D_step]; nlinarith
          omega
        have ht2 : InNSIdeal F levels D_step
            (((1 - evalS r.conclusion) * (evalS s₀ * boolIndPoly u v)) * P) := by
          refine (InNSIdeal.mul_right P (InNSIdeal.mul_left (1 - evalS r.conclusion) hsc)).mono ?_
          have hstep_le : schemaSize r.conclusion * B +
              (2 * B + (M + schemaSize s₀) * B) + P.totalDegree ≤ D_step := by
            dsimp only [D_step]; nlinarith
          exact (Nat.add_le_add_right (Nat.add_le_add_right hconcl_deg _) _).trans hstep_le
        simpa [max_self] using InNSIdeal.add ht1 ht2
    have hconcl_eq : (1 - formulaPoly F_vars idxOf φ) * P =
        (1 - evalS r.conclusion) * P -
          (formulaPoly F_vars idxOf (r.conclusion.inst ρ) - evalS r.conclusion) * P := by
      dsimp only [φ]; rw [hconcl]; ring
    rw [hconcl_eq]
    have hcsz : schemaSize r.conclusion ≤ ruleSize r :=
      schemaSize_le_ruleSize List.mem_cons_self
    have hconcl_deg_le : (schemaSize r.conclusion + 3) * B + P.totalDegree ≤ D_step := by
      dsimp only [D_step]; nlinarith
    simpa [max_self] using
      InNSIdeal.sub hsum_concl ((InNSIdeal.mul_right P hconcl_schema).mono hconcl_deg_le)

/-- Every formula in `subformulasList l` has size at most `ModPFormula.sizeList l`. -/
theorem subformulasList_mem_size_le {p : ℕ} {σ : Type*} {φ : ModPFormula p σ}
    (l : List (ModPFormula p σ)) (hφ : φ ∈ subformulasList l) :
    φ.size ≤ ModPFormula.sizeList l := by
  induction l with
  | nil => simp at hφ
  | cons c cs ihcs =>
    simp only [subformulasList_cons_eq, List.mem_append, ModPFormula.sizeList_cons] at hφ ⊢
    rcases hφ with hc | hcs
    · exact le_trans (subformulas_size_le c.size c rfl hc) (Nat.le_add_right _ _)
    · exact le_trans (ihcs hcs) (Nat.le_add_left _ _)

/-- `subformulasList l` is closed under taking subformulas. -/
theorem subformulasList_closed {p : ℕ} {σ : Type*} {ψ χ : ModPFormula p σ}
    (l : List (ModPFormula p σ)) (hψ : ψ ∈ subformulasList l) (hχ : χ ∈ subformulas ψ) :
    χ ∈ subformulasList l := by
  induction l with
  | nil => simp at hψ
  | cons a cs ihl =>
    simp only [subformulasList_cons_eq, List.mem_append] at hψ ⊢
    rcases hψ with ha | hl
    · exact Or.inl (subformulas_trans a.size a ψ χ rfl ha hχ)
    · exact Or.inr (ihl hl)


end StepSimulation

end Papers.arxiv_2301_10617
