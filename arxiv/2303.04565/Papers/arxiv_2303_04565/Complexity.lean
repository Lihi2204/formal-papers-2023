module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2303_04565.ComplexityEncoding
public import Papers.arxiv_2303_04565.ComplexityTranslations
public import Papers.arxiv_2303_04565.ComplexityVerifier

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of Satisfiability and coNP-Completeness of Validity for Two-Layered Logics

Formalizes the complexity classification of Section 5 (`\label{sec:complexity}`,
`\label{theorem:npcompleteness}`, `main.tex` lines 418–492) for the
two-layered paraconsistent probability logics $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ and
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$:

1. Polynomial-time mutual Karp reductions between `prLuk2SatLanguage` and `fourLukProbSatLanguage`
   via positive negation normal form translation (`α ↦ α.posNNF.toFour`) and modal decomposition
   (`β ↦ β.toPrLuk2`), yielding $\mathrm{NP}$-membership `fourLukProbSatLanguage_inNP` from
   `prLuk2SatLanguage_inNP`.
2. A polynomial-time Karp reduction `threeSATToPrLuk2Form` from canonical 3-SAT
   (`Computability.threeSATLanguage`) into `prLuk2SatLanguage` using Baaz $\triangle$ Boolean-value
   constraints $\triangle(\mathrm{Pr}\,v \vee {\sim}\mathrm{Pr}\,v)$ and strong conjunction
   $\odot$, establishing unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of
   both `prLuk2SatLanguage` and `fourLukProbSatLanguage` (Theorem 5 of the paper).
3. $\mathrm{coNP}$-membership and $\mathrm{coNP}$-hardness of the validity languages
   `prLuk2ValidLanguage` and `fourLukProbValidLanguage` via the $\triangle$-negation duality
   $\models \alpha \iff {\sim}\triangle\alpha \notin \mathrm{SAT}$.
4. Concrete satisfiable/unsatisfiable and valid/invalid witness formulas establishing non-vacuity
   of all four decision languages.

## Main declarations

- `Papers.«arxiv-2303.04565».polyTimeManyOneReducible_prLuk2Sat_fourLukProbSat`,
  `Papers.«arxiv-2303.04565».polyTimeManyOneReducible_fourLukProbSat_prLuk2Sat`,
  `Papers.«arxiv-2303.04565».fourLukProbSatLanguage_inNP`: mutual polynomial-time reductions and
  $\mathrm{NP}$-membership of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$-satisfiability.
- `Papers.«arxiv-2303.04565».threeSATToPrLuk2Form`,
  `Papers.«arxiv-2303.04565».threeSATToPrLuk2Form_mem_iff`,
  `Papers.«arxiv-2303.04565».computableInPolyTime_threeSATToPrLuk2Form`,
  `Papers.«arxiv-2303.04565».polyTimeManyOneReducible_threeSAT_prLuk2Sat`,
  `Papers.«arxiv-2303.04565».prLuk2SatLanguage_isNPHard`,
  `Papers.«arxiv-2303.04565».prLuk2SatLanguage_isNPComplete`,
  `Papers.«arxiv-2303.04565».fourLukProbSatLanguage_isNPHard`,
  `Papers.«arxiv-2303.04565».fourLukProbSatLanguage_isNPComplete`: unconditional
  $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of satisfiability (Theorem 5).
- `Papers.«arxiv-2303.04565».prLuk2ValidLanguage_inCoNP`,
  `Papers.«arxiv-2303.04565».fourLukProbValidLanguage_inCoNP`,
  `Papers.«arxiv-2303.04565».prLuk2ValidLanguage_isCoNPHard`,
  `Papers.«arxiv-2303.04565».fourLukProbValidLanguage_isCoNPHard`: $\mathrm{coNP}$-membership and
  $\mathrm{coNP}$-hardness of validity.
- `Papers.«arxiv-2303.04565».complexity_languages_nonvacuous`: concrete separation witnesses for
  all four decision languages.

## Source correspondence

Formalizes Section 5 (`\label{sec:complexity}`, `\label{theorem:npcompleteness}`,
`main.tex` lines 418–492).

-/

@[expose] public section

namespace Papers.arxiv_2303_04565

open Computability

/-! ### Section 1: Mutual Karp Reductions Between `Pr^{Ł²}_△` and `4Pr^{Ł_△}` -/

/-- Polynomial-time many-one reduction from `prLuk2SatLanguage` to `fourLukProbSatLanguage` via
positive negation normal form and modal translation `α ↦ α.posNNF.toFour`. -/
theorem polyTimeManyOneReducible_prLuk2Sat_fourLukProbSat :
    PolyTimeManyOneReducible encodePrLuk2Form encodeFourLukProbForm
      prLuk2SatLanguage fourLukProbSatLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨fun α ↦ α.posNNF.toFour, computableInPolyTime_posNNF.comp computableInPolyTime_toFour,
      fun α ↦ prLuk2Satisfiable_iff_fourLukProbSatisfiable α⟩

/-- Polynomial-time many-one reduction from `fourLukProbSatLanguage` to `prLuk2SatLanguage` via
the modal decomposition `β ↦ β.toPrLuk2`. -/
theorem polyTimeManyOneReducible_fourLukProbSat_prLuk2Sat :
    PolyTimeManyOneReducible encodeFourLukProbForm encodePrLuk2Form
      fourLukProbSatLanguage prLuk2SatLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨FourLukProbForm.toPrLuk2, computableInPolyTime_toPrLuk2,
      fun β ↦ fourLukProbSatisfiable_iff_prLuk2Satisfiable β⟩

/-- Satisfiability of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ belongs to $\mathrm{NP}$. -/
theorem fourLukProbSatLanguage_inNP :
    InNP encodeFourLukProbForm fourLukProbSatLanguage :=
  prLuk2SatLanguage_inNP.of_manyOneReducible polyTimeManyOneReducible_fourLukProbSat_prLuk2Sat

/-! ### Section 2: Polynomial-Time Karp Reduction from 3-SAT -/

/-- Boolean-value constraint $\triangle(\mathrm{Pr}\,v \vee {\sim}\mathrm{Pr}\,v)$ forcing
$e_1(\mathrm{Pr}\,v) \in \{0, 1\}$. -/
def threeSATBoolAtom (v : ℕ) : PrLuk2NatForm :=
  .tri (.sup (.prob (.var v)) (.sim (.prob (.var v))))

/-- Literal formula in $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$: $\mathrm{Pr}\,v$ for positive
polarity and ${\sim}\mathrm{Pr}\,v$ for negative polarity. -/
def threeSATLitForm (v : ℕ) (pol : Bool) : PrLuk2NatForm :=
  if pol then .prob (.var v) else .sim (.prob (.var v))

/-- Clause formula $\triangle((L_1 \vee L_2) \vee L_3)$ encoding a 3-SAT clause. -/
def threeSATClauseForm {n : ℕ} (c : ThreeSATClause n) : PrLuk2NatForm :=
  .tri (.sup (.sup (threeSATLitForm c.1.1.1 c.1.2) (threeSATLitForm c.2.1.1.1 c.2.1.2))
    (threeSATLitForm c.2.2.1.1 c.2.2.2))

/-- Linear-size strong conjunction $\bigodot_{f \in \mathrm{fs}} f$ in
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ (with empty conjunction `Pr 0 → Pr 0`). -/
def threeSATMulConj : List PrLuk2NatForm → PrLuk2NatForm
  | [] => .imp (.prob (.var 0)) (.prob (.var 0))
  | f :: fs => .mul f (threeSATMulConj fs)

/-- Polynomial-time Karp reduction from `ThreeSATInstance` to `PrLuk2NatForm`. -/
def threeSATToPrLuk2Form (Φ : ThreeSATInstance) : PrLuk2NatForm :=
  threeSATMulConj ((List.range Φ.numVars).map threeSATBoolAtom ++ Φ.clauses.map threeSATClauseForm)

private lemma e1_threeSATMulConj_eq_one_iff {W : Type*} [Nonempty W] (M : PrLuk2Model ℕ W) :
    ∀ fs : List PrLuk2NatForm, M.e1 (threeSATMulConj fs) = 1 ↔ ∀ f ∈ fs, M.e1 f = 1
  | [] => by
      simp only [threeSATMulConj, List.not_mem_nil, false_implies, implies_true, iff_true]
      rw [M.e1_imp, lukImp_def]
      have hle : M.e1 (.prob (.var 0)) ≤ 1 := (M.e1_mem_Icc _).2
      have hge : 0 ≤ M.e1 (.prob (.var 0)) := (M.e1_mem_Icc _).1
      exact min_eq_left (by linarith)
  | f :: fs => by
      simp only [threeSATMulConj, List.mem_cons, forall_eq_or_imp]
      rw [M.e1_mul, lukMul_def]
      have hf1 : M.e1 f ≤ 1 := (M.e1_mem_Icc _).2
      have hfs1 : M.e1 (threeSATMulConj fs) ≤ 1 := (M.e1_mem_Icc _).2
      rw [← e1_threeSATMulConj_eq_one_iff M fs]
      constructor
      · intro h
        by_cases hsum : M.e1 f + M.e1 (threeSATMulConj fs) - 1 ≤ 0
        · rw [max_eq_left hsum] at h; linarith
        · rw [max_eq_right (le_of_not_ge hsum)] at h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; rw [h1, h2]; norm_num

private lemma e1_threeSATBoolAtom_eq_one_iff {W : Type*} [Nonempty W] (M : PrLuk2Model ℕ W)
    (v : ℕ) :
    M.e1 (threeSATBoolAtom v) = 1 ↔
      M.e1 (.prob (.var v)) = 0 ∨ M.e1 (.prob (.var v)) = 1 := by
  dsimp only [threeSATBoolAtom]
  rw [M.e1_tri, M.e1_sup, M.e1_sim, lukTri_def, lukSup_def, lukSim_def]
  set p := M.e1 (.prob (.var v))
  have hp0 : 0 ≤ p := (M.e1_mem_Icc _).1
  have hp1 : p ≤ 1 := (M.e1_mem_Icc _).2
  split_ifs with h
  · simp only [true_iff]
    rcases max_cases p (1 - p) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · right; linarith
    · left; linarith
  · simp only [zero_ne_one, false_iff]
    rintro (hp | hp) <;> apply h <;> rw [hp] <;> norm_num

private lemma e1_threeSATLitForm_of_bool {W : Type*} [Nonempty W] (M : PrLuk2Model ℕ W)
    (v : ℕ) (pol : Bool) (hb : M.e1 (.prob (.var v)) = 0 ∨ M.e1 (.prob (.var v)) = 1) :
    (M.e1 (threeSATLitForm v pol) = 0 ∨ M.e1 (threeSATLitForm v pol) = 1) ∧
      (M.e1 (threeSATLitForm v pol) = 1 ↔ decide (M.e1 (.prob (.var v)) = 1) = pol) := by
  dsimp only [threeSATLitForm]
  cases pol <;> rcases hb with hp | hp
  · simp [M.e1_sim, lukSim_def, hp]
  · simp [M.e1_sim, lukSim_def, hp]
  · simp [hp]
  · simp [hp]

private lemma lukSup_eq_one_iff_of_zero_one {x y : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    lukSup x y = 1 ↔ x = 1 ∨ y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [lukSup_def]

private lemma e1_threeSATClauseForm_eq_one_iff {W : Type*} [Nonempty W] (M : PrLuk2Model ℕ W)
    {n : ℕ} (c : ThreeSATClause n)
    (h1 : M.e1 (.prob (.var c.1.1.1)) = 0 ∨ M.e1 (.prob (.var c.1.1.1)) = 1)
    (h2 : M.e1 (.prob (.var c.2.1.1.1)) = 0 ∨ M.e1 (.prob (.var c.2.1.1.1)) = 1)
    (h3 : M.e1 (.prob (.var c.2.2.1.1)) = 0 ∨ M.e1 (.prob (.var c.2.2.1.1)) = 1) :
    M.e1 (threeSATClauseForm c) = 1 ↔
      c.Satisfies (fun i ↦ decide (M.e1 (.prob (.var i.1)) = 1)) := by
  obtain ⟨hb1, hi1⟩ := e1_threeSATLitForm_of_bool M c.1.1.1 c.1.2 h1
  obtain ⟨hb2, hi2⟩ := e1_threeSATLitForm_of_bool M c.2.1.1.1 c.2.1.2 h2
  obtain ⟨hb3, hi3⟩ := e1_threeSATLitForm_of_bool M c.2.2.1.1 c.2.2.2 h3
  have hb12 : lukSup (M.e1 (threeSATLitForm c.1.1.1 c.1.2))
      (M.e1 (threeSATLitForm c.2.1.1.1 c.2.1.2)) = 0 ∨
      lukSup (M.e1 (threeSATLitForm c.1.1.1 c.1.2))
        (M.e1 (threeSATLitForm c.2.1.1.1 c.2.1.2)) = 1 := by
    rcases hb1 with h' | h' <;> rcases hb2 with h'' | h'' <;>
      simp [lukSup_def, h', h'']
  dsimp only [threeSATClauseForm]
  rw [M.e1_tri, M.e1_sup, M.e1_sup, lukTri_def]
  split_ifs with h
  · simp only [true_iff, ThreeSATClause.satisfies_iff]
    rw [lukSup_eq_one_iff_of_zero_one hb12 hb3, lukSup_eq_one_iff_of_zero_one hb1 hb2] at h
    rcases h with (h | h) | h
    · exact Or.inl (hi1.mp h)
    · exact Or.inr (Or.inl (hi2.mp h))
    · exact Or.inr (Or.inr (hi3.mp h))
  · simp only [zero_ne_one, false_iff, ThreeSATClause.satisfies_iff]
    intro hsat; apply h
    rw [lukSup_eq_one_iff_of_zero_one hb12 hb3, lukSup_eq_one_iff_of_zero_one hb1 hb2]
    rcases hsat with h' | h' | h'
    · exact Or.inl (Or.inl (hi1.mpr h'))
    · exact Or.inl (Or.inr (hi2.mpr h'))
    · exact Or.inr (hi3.mpr h')

/-- Exact semantic faithfulness of `threeSATToPrLuk2Form`: a 3-SAT instance `Φ` is satisfiable iff
`threeSATToPrLuk2Form Φ` belongs to `prLuk2SatLanguage`. -/
theorem threeSATToPrLuk2Form_mem_iff (Φ : ThreeSATInstance) :
    Φ ∈ threeSATLanguage ↔ threeSATToPrLuk2Form Φ ∈ prLuk2SatLanguage := by
  simp only [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff,
    mem_prLuk2SatLanguage_iff, prLuk2Satisfiable_def]
  constructor
  · rintro ⟨τ, hτ⟩
    let M_bd : BDModel ℕ Unit :=
      { valPos := fun v ↦ {w : Unit | ∃ hv : v < Φ.numVars, τ ⟨v, hv⟩ = true}
        valNeg := fun _ ↦ ∅ }
    let C := ClassicalBDProbModel.ofFinWeight M_bd (fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (by simp)
    let M := C.toBDPMProbModel.toPrLuk2Model
    have he1_var : ∀ v : ℕ,
        M.e1 (.prob (.var v)) =
          if hv : v < Φ.numVars then (if τ ⟨v, hv⟩ = true then (1 : ℝ) else 0) else 0 := by
      intro v; classical
      rw [BDPMProbModel.toPrLuk2Model_e1, BDPMProbModel.eval₁_prob,
        ClassicalBDProbModel.toBDPMProbModel_mu, ClassicalBDProbModel.ofFinWeight_prob]
      have hpos : C.toBDPMProbModel.extPos (.var v) =
          {w : Unit | ∃ hv : v < Φ.numVars, τ ⟨v, hv⟩ = true} := rfl
      rw [hpos]
      by_cases hv : v < Φ.numVars
      · by_cases ht : τ ⟨v, hv⟩ = true
        · simp [hv, ht]
        · simp [hv, ht]
      · simp [hv]
    have hbool : ∀ v : ℕ, M.e1 (.prob (.var v)) = 0 ∨ M.e1 (.prob (.var v)) = 1 := by
      intro v; rw [he1_var v]; split_ifs <;> simp
    have hτ_eq : (fun i : Fin Φ.numVars ↦ decide (M.e1 (.prob (.var i.1)) = 1)) = τ := by
      funext i; simp only [he1_var i.1, i.2, ↓reduceDIte]; cases τ i <;> simp
    refine ⟨Unit, inferInstance, M, ?_⟩
    dsimp only [threeSATToPrLuk2Form]
    rw [e1_threeSATMulConj_eq_one_iff]
    intro f hf
    rw [List.mem_append, List.mem_map, List.mem_map] at hf
    rcases hf with ⟨v, _, rfl⟩ | ⟨c, hc, rfl⟩
    · exact (e1_threeSATBoolAtom_eq_one_iff M v).mpr (hbool v)
    · rw [e1_threeSATClauseForm_eq_one_iff M c (hbool _) (hbool _) (hbool _), hτ_eq]
      exact hτ c hc
  · rintro ⟨W, _, M, he1⟩
    dsimp only [threeSATToPrLuk2Form] at he1
    rw [e1_threeSATMulConj_eq_one_iff] at he1
    have hbool : ∀ i : Fin Φ.numVars,
        M.e1 (.prob (.var i.1)) = 0 ∨ M.e1 (.prob (.var i.1)) = 1 := fun i ↦
      (e1_threeSATBoolAtom_eq_one_iff M i.1).mp
        (he1 _ (List.mem_append_left _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)))
    refine ⟨fun i ↦ decide (M.e1 (.prob (.var i.1)) = 1), fun c hc ↦ ?_⟩
    exact (e1_threeSATClauseForm_eq_one_iff M c
      (hbool c.1.1) (hbool c.2.1.1) (hbool c.2.2.1)).mp
      (he1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))

private def threeSATBoolWrapTokens (v : ℕ) : List ℕ :=
  [1, 4, 3, 4, 4, 0, 0, v, 1, 0, 0, v, 1, 0, 0, v, 1]

private def threeSATLitTokens (v : ℕ) (pol : Bool) : List ℕ :=
  if pol then [0, 0, v] else [1, 0, 0, v]

private def threeSATClauseWrapTokens (v₁ : ℕ) (p₁ : Bool) (v₂ : ℕ) (p₂ : Bool)
    (v₃ : ℕ) (p₃ : Bool) : List ℕ :=
  [1, 4, 3, 4, 4, 4, 4] ++ threeSATLitTokens v₁ p₁ ++
    threeSATLitTokens v₂ p₂ ++ threeSATLitTokens v₂ p₂ ++
    threeSATLitTokens v₃ p₃ ++ threeSATLitTokens v₃ p₃ ++ [1]

private lemma prLuk2Form_sup_eq (α β : PrLuk2NatForm) :
    α.sup β = .imp (.imp α β) β := rfl

private lemma prLuk2Form_mul_eq (α β : PrLuk2NatForm) :
    α.mul β = .sim (.imp α (.sim β)) := rfl

private lemma prLuk2Tokens_threeSATBoolAtom (v : ℕ) :
    [1, 4] ++ prLuk2Tokens (threeSATBoolAtom v) ++ [1] = threeSATBoolWrapTokens v := by
  simp [threeSATBoolAtom, threeSATBoolWrapTokens, prLuk2Form_sup_eq]

private lemma prLuk2Tokens_threeSATLitForm (v : ℕ) (pol : Bool) :
    prLuk2Tokens (threeSATLitForm v pol) = threeSATLitTokens v pol := by
  cases pol <;> simp [threeSATLitForm, threeSATLitTokens]

private lemma prLuk2Tokens_threeSATClauseForm {n : ℕ} (c : ThreeSATClause n) :
    [1, 4] ++ prLuk2Tokens (threeSATClauseForm c) ++ [1] =
      threeSATClauseWrapTokens c.1.1.1 c.1.2 c.2.1.1.1 c.2.1.2 c.2.2.1.1 c.2.2.2 := by
  simp [threeSATClauseForm, prLuk2Form_sup_eq, prLuk2Tokens_threeSATLitForm,
    threeSATClauseWrapTokens]

private lemma prLuk2Tokens_threeSATMulConj :
    ∀ fs : List PrLuk2NatForm,
      prLuk2Tokens (threeSATMulConj fs) =
        fs.flatMap (fun f ↦ [1, 4] ++ prLuk2Tokens f ++ [1]) ++ [4, 0, 0, 0, 0, 0, 0]
  | [] => by simp [threeSATMulConj]
  | f :: fs => by
      simp only [threeSATMulConj, prLuk2Form_mul_eq, prLuk2Tokens_sim, prLuk2Tokens_imp,
        prLuk2Tokens_threeSATMulConj fs,
        List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]

private lemma flatMap_clauses_eq_range {n : ℕ} (g : ThreeSATClause n → List Bool) :
    ∀ cs : List (ThreeSATClause n),
      cs.flatMap g =
        (List.range cs.length).flatMap fun i ↦
          match cs[i]? with | some c => g c | none => []
  | [] => rfl
  | c :: cs => by
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_map, flatMap_clauses_eq_range g cs]
      rfl

private lemma flatMap_flatMap_eq {α β γ : Type*} (f : α → List β) (g : β → List γ) :
    ∀ xs : List α, (xs.flatMap f).flatMap g = xs.flatMap fun x ↦ (f x).flatMap g
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.flatMap_append, flatMap_flatMap_eq f g xs]

private lemma encodePrLuk2Form_threeSATToPrLuk2Form (Φ : ThreeSATInstance) :
    encodePrLuk2Form (threeSATToPrLuk2Form Φ) =
      ((List.range Φ.numVars).flatMap fun v ↦
        (threeSATBoolWrapTokens v).flatMap encodeUnaryNat) ++
      ((List.range Φ.clauses.length).flatMap fun i ↦
        (threeSATClauseWrapTokens (clauseLit1Var Φ i) (clauseLit1Pol Φ i)
          (clauseLit2Var Φ i) (clauseLit2Pol Φ i)
          (clauseLit3Var Φ i) (clauseLit3Pol Φ i)).flatMap encodeUnaryNat) ++
      ([4, 0, 0, 0, 0, 0, 0].flatMap encodeUnaryNat) := by
  have hvEq : (((List.range Φ.numVars).map threeSATBoolAtom).flatMap
      (fun f ↦ [1, 4] ++ prLuk2Tokens f ++ [1])).flatMap encodeUnaryNat =
      (List.range Φ.numVars).flatMap fun v ↦
        (threeSATBoolWrapTokens v).flatMap encodeUnaryNat := by
    rw [List.flatMap_map, flatMap_flatMap_eq]
    refine List.flatMap_congr fun v _ ↦ ?_
    rw [prLuk2Tokens_threeSATBoolAtom]
  rw [encodePrLuk2Form_def, threeSATToPrLuk2Form, prLuk2Tokens_threeSATMulConj,
    List.flatMap_append, List.flatMap_append, List.flatMap_append, hvEq, List.flatMap_map]
  congr 1; congr 1
  rw [flatMap_flatMap_eq, flatMap_clauses_eq_range]
  refine List.flatMap_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [List.getElem?_eq_getElem hi]
  dsimp only
  rw [prLuk2Tokens_threeSATClauseForm]
  simp [clauseLit1Var_of_lt hi, clauseLit1Pol_of_lt hi,
    clauseLit2Var_of_lt hi, clauseLit2Pol_of_lt hi,
    clauseLit3Var_of_lt hi, clauseLit3Pol_of_lt hi]

section ThreeSATPolyHelpers
variable {α αΓ : Type} {ea : α → List αΓ}
private lemma papp3 {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma penc3 (f : α → ℕ) (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea id (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat
end ThreeSATPolyHelpers

/-- `threeSATToPrLuk2Form` is computable in polynomial time from `encodeThreeSAT` to
`encodePrLuk2Form`. -/
theorem computableInPolyTime_threeSATToPrLuk2Form :
    ComputableInPolyTime encodeThreeSAT encodePrLuk2Form threeSATToPrLuk2Form := by
  let encVI := encodeProdList encodeThreeSAT unaryUnit
  have hv : ComputableInPolyTime encVI unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) :=
    computableInPolyTime_snd encodeThreeSAT unaryUnit
  have hvarChunk : ComputableInPolyTime encVI (id : List Bool → List Bool)
      (fun q : ThreeSATInstance × ℕ ↦ (threeSATBoolWrapTokens q.2).flatMap encodeUnaryNat) := by
    let pPre := computableInPolyTime_const encVI id ([1, 4, 3, 4, 4, 0, 0].flatMap encodeUnaryNat)
    let pMid := computableInPolyTime_const encVI id ([1, 0, 0].flatMap encodeUnaryNat)
    let pEnd := computableInPolyTime_const encVI id ([1].flatMap encodeUnaryNat)
    refine (papp3 (papp3 (papp3 (papp3 (papp3 (papp3 pPre (penc3 _ hv)) pMid) (penc3 _ hv))
      pMid) (penc3 _ hv)) pEnd).of_eq fun ⟨Φ, v⟩ ↦ ?_
    simp [threeSATBoolWrapTokens, List.append_assoc]
  have hvarsPart : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range Φ.numVars).flatMap fun v ↦
        (threeSATBoolWrapTokens v).flatMap encodeUnaryNat) :=
    computableInPolyTime_numVars_threeSAT.build_flatMap_bool hvarChunk
  have hlitPoly : ∀ (fv : ThreeSATInstance × ℕ → ℕ) (fp : ThreeSATInstance × ℕ → Bool),
      ComputableInPolyTime encVI unaryUnit fv →
      ComputableInPolyTime encVI encodeBool fp →
      ComputableInPolyTime encVI (id : List Bool → List Bool)
        (fun q ↦ (threeSATLitTokens (fv q) (fp q)).flatMap encodeUnaryNat) := by
    intro fv fp hfv hfp
    refine (ComputableInPolyTime.ite hfp
      (papp3 (computableInPolyTime_const encVI id ([0, 0].flatMap encodeUnaryNat)) (penc3 fv hfv))
      (papp3 (computableInPolyTime_const encVI id ([1, 0, 0].flatMap encodeUnaryNat))
        (penc3 fv hfv))).of_eq fun q ↦ ?_
    cases fp q <;> simp [threeSATLitTokens, List.append_assoc]
  have hl1 := hlitPoly _ _ computableInPolyTime_clauseLit1Var computableInPolyTime_clauseLit1Pol
  have hl2 := hlitPoly _ _ computableInPolyTime_clauseLit2Var computableInPolyTime_clauseLit2Pol
  have hl3 := hlitPoly _ _ computableInPolyTime_clauseLit3Var computableInPolyTime_clauseLit3Pol
  have hclChunk : ComputableInPolyTime encVI (id : List Bool → List Bool)
      (fun q : ThreeSATInstance × ℕ ↦
        (threeSATClauseWrapTokens (clauseLit1Var q.1 q.2) (clauseLit1Pol q.1 q.2)
          (clauseLit2Var q.1 q.2) (clauseLit2Pol q.1 q.2)
          (clauseLit3Var q.1 q.2) (clauseLit3Pol q.1 q.2)).flatMap encodeUnaryNat) := by
    let pPre := computableInPolyTime_const encVI id ([1, 4, 3, 4, 4, 4, 4].flatMap encodeUnaryNat)
    let pEnd := computableInPolyTime_const encVI id ([1].flatMap encodeUnaryNat)
    refine (papp3 (papp3 (papp3 (papp3 (papp3 (papp3 pPre hl1) hl2) hl2) hl3) hl3) pEnd).of_eq
      fun ⟨Φ, i⟩ ↦ ?_
    simp [threeSATClauseWrapTokens, List.append_assoc]
  have hclausesPart : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ (List.range Φ.clauses.length).flatMap fun i ↦
        (threeSATClauseWrapTokens (clauseLit1Var Φ i) (clauseLit1Pol Φ i)
          (clauseLit2Var Φ i) (clauseLit2Pol Φ i)
          (clauseLit3Var Φ i) (clauseLit3Pol Φ i)).flatMap encodeUnaryNat) :=
    computableInPolyTime_numClauses_threeSAT.build_flatMap_bool hclChunk
  let pTail := computableInPolyTime_const encodeThreeSAT id
    ([4, 0, 0, 0, 0, 0, 0].flatMap encodeUnaryNat)
  have hall : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) _ :=
    papp3 (papp3 hvarsPart hclausesPart) pTail
  exact hall.of_encode_eq encodePrLuk2Form_threeSATToPrLuk2Form

/-- Polynomial-time Karp reduction from `threeSATLanguage` to `prLuk2SatLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_prLuk2Sat :
    PolyTimeManyOneReducible encodeThreeSAT encodePrLuk2Form
      threeSATLanguage prLuk2SatLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToPrLuk2Form, computableInPolyTime_threeSATToPrLuk2Form, threeSATToPrLuk2Form_mem_iff⟩

/-! ### Section 3: Theorem 5 (`NP`-Completeness of SAT) and `coNP`-Completeness of Validity -/

/-- `prLuk2SatLanguage` is unconditionally $\mathrm{NP}$-hard under `encodePrLuk2Form`. -/
theorem prLuk2SatLanguage_isNPHard :
    IsNPHard encodePrLuk2Form prLuk2SatLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_prLuk2Sat

/-- **Theorem 5**: `prLuk2SatLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodePrLuk2Form`. -/
theorem prLuk2SatLanguage_isNPComplete :
    IsNPComplete encodePrLuk2Form prLuk2SatLanguage :=
  IsNPComplete.of_threeSAT_reducible prLuk2SatLanguage_inNP
    polyTimeManyOneReducible_threeSAT_prLuk2Sat

/-- Polynomial-time Karp reduction from `threeSATLanguage` to `fourLukProbSatLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_fourLukProbSat :
    PolyTimeManyOneReducible encodeThreeSAT encodeFourLukProbForm
      threeSATLanguage fourLukProbSatLanguage :=
  polyTimeManyOneReducible_threeSAT_prLuk2Sat.trans
    polyTimeManyOneReducible_prLuk2Sat_fourLukProbSat

/-- `fourLukProbSatLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeFourLukProbForm`. -/
theorem fourLukProbSatLanguage_isNPHard :
    IsNPHard encodeFourLukProbForm fourLukProbSatLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_fourLukProbSat

/-- **Theorem 5**: `fourLukProbSatLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeFourLukProbForm`. -/
theorem fourLukProbSatLanguage_isNPComplete :
    IsNPComplete encodeFourLukProbForm fourLukProbSatLanguage :=
  IsNPComplete.of_threeSAT_reducible fourLukProbSatLanguage_inNP
    polyTimeManyOneReducible_threeSAT_fourLukProbSat

private lemma computableInPolyTime_prLuk2SimTri :
    ComputableInPolyTime encodePrLuk2Form encodePrLuk2Form
      (fun α : PrLuk2NatForm ↦ PrLuk2Form.sim (.tri α)) := by
  let encId := (id : List Bool → List Bool)
  have hid := computableInPolyTime_id encId
  have hpre : ComputableInPolyTime encId encId
      (fun _ ↦ encodeUnaryNat 1 ++ encodeUnaryNat 3) :=
    computableInPolyTime_const encId encId _
  exact ((hpre.prodMk hid).comp computableInPolyTime_list_append).reencode fun α ↦ by
    simp only [Function.comp_def, id_eq]
    rw [encodePrLuk2Form_def, encodePrLuk2Form_def, prLuk2Tokens_sim, prLuk2Tokens_tri]
    simp [List.append_assoc]

private lemma computableInPolyTime_fourLukProbSimTri :
    ComputableInPolyTime encodeFourLukProbForm encodeFourLukProbForm
      (fun β : FourLukProbNatForm ↦ FourLukProbForm.sim (.tri β)) := by
  let encId := (id : List Bool → List Bool)
  have hid := computableInPolyTime_id encId
  have hpre : ComputableInPolyTime encId encId
      (fun _ ↦ encodeUnaryNat 4 ++ encodeUnaryNat 5) :=
    computableInPolyTime_const encId encId _
  exact ((hpre.prodMk hid).comp computableInPolyTime_list_append).reencode fun β ↦ by
    simp only [Function.comp_def, id_eq]
    rw [encodeFourLukProbForm_def, encodeFourLukProbForm_def,
      fourLukProbTokens_sim, fourLukProbTokens_tri]
    simp [List.append_assoc]

private lemma prLuk2Valid_sim_tri_iff_not_satisfiable (α : PrLuk2NatForm) :
    PrLuk2Valid (.sim (.tri α)) ↔ ¬ PrLuk2Satisfiable α := by
  rw [prLuk2Valid_iff_forall_e1_eq_one, prLuk2Satisfiable_def]
  push Not
  refine forall₃_congr fun W _ M ↦ ?_
  rw [M.e1_sim, M.e1_tri, lukSim_def, lukTri_def]
  split_ifs with h <;> simp [h]

private lemma fourLukProbValid_sim_tri_iff_not_satisfiable (β : FourLukProbNatForm) :
    FourLukProbValid (.sim (.tri β)) ↔ ¬ FourLukProbSatisfiable β := by
  rw [fourLukProbValid_def, fourLukProbSatisfiable_def]
  push Not
  refine forall₃_congr fun W _ M ↦ ?_
  rw [M.e_sim, M.e_tri, lukSim_def, lukTri_def]
  split_ifs with h <;> simp [h]

/-- Validity of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ (`prLuk2ValidLanguage`) belongs to
$\mathrm{coNP}$. -/
theorem prLuk2ValidLanguage_inCoNP :
    InCoNP encodePrLuk2Form prLuk2ValidLanguage := by
  have hred : PolyTimeManyOneReducible encodePrLuk2Form encodePrLuk2Form
      prLuk2ValidLanguage prLuk2SatLanguageᶜ :=
    polyTimeManyOneReducible_iff.mpr
      ⟨fun α ↦ .sim (.tri α), computableInPolyTime_prLuk2SimTri,
        fun α ↦ prLuk2Valid_iff_not_satisfiable_sim_tri α⟩
  have hcompl : InCoNP encodePrLuk2Form prLuk2SatLanguageᶜ :=
    inCoNP_iff_compl_inNP.mpr (by rw [compl_compl]; exact prLuk2SatLanguage_inNP)
  exact InCoNP.of_manyOneReducible hred hcompl

/-- Validity of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ (`fourLukProbValidLanguage`)
belongs to $\mathrm{coNP}$. -/
theorem fourLukProbValidLanguage_inCoNP :
    InCoNP encodeFourLukProbForm fourLukProbValidLanguage := by
  have hred : PolyTimeManyOneReducible encodeFourLukProbForm encodeFourLukProbForm
      fourLukProbValidLanguage fourLukProbSatLanguageᶜ :=
    polyTimeManyOneReducible_iff.mpr
      ⟨fun β ↦ .sim (.tri β), computableInPolyTime_fourLukProbSimTri,
        fun β ↦ fourLukProbValid_iff_not_satisfiable_sim_tri β⟩
  have hcompl : InCoNP encodeFourLukProbForm fourLukProbSatLanguageᶜ :=
    inCoNP_iff_compl_inNP.mpr (by rw [compl_compl]; exact fourLukProbSatLanguage_inNP)
  exact InCoNP.of_manyOneReducible hred hcompl

/-- Validity of $\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$ (`prLuk2ValidLanguage`) is
unconditionally $\mathrm{coNP}$-hard under `encodePrLuk2Form`. -/
theorem prLuk2ValidLanguage_isCoNPHard :
    ∀ L : Set PrLuk2NatForm, InCoNP encodePrLuk2Form L →
      PolyTimeManyOneReducible encodePrLuk2Form encodePrLuk2Form L prLuk2ValidLanguage := by
  intro L hL
  obtain ⟨f, hfP, hfL⟩ := polyTimeManyOneReducible_iff.mp
    (isNPHard_iff.mp prLuk2SatLanguage_isNPHard Lᶜ (inCoNP_iff_compl_inNP.mp hL))
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun α ↦ .sim (.tri (f α)), hfP.comp computableInPolyTime_prLuk2SimTri, fun α ↦ ?_⟩
  rw [mem_prLuk2ValidLanguage_iff, prLuk2Valid_sim_tri_iff_not_satisfiable]
  have hnot := not_congr (hfL α)
  simp only [Set.mem_compl_iff, not_not, mem_prLuk2SatLanguage_iff] at hnot
  exact hnot

/-- Validity of $\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$ (`fourLukProbValidLanguage`) is
unconditionally $\mathrm{coNP}$-hard under `encodeFourLukProbForm`. -/
theorem fourLukProbValidLanguage_isCoNPHard :
    ∀ L : Set FourLukProbNatForm, InCoNP encodeFourLukProbForm L →
      PolyTimeManyOneReducible encodeFourLukProbForm encodeFourLukProbForm
        L fourLukProbValidLanguage := by
  intro L hL
  obtain ⟨f, hfP, hfL⟩ := polyTimeManyOneReducible_iff.mp
    (isNPHard_iff.mp fourLukProbSatLanguage_isNPHard Lᶜ (inCoNP_iff_compl_inNP.mp hL))
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun β ↦ .sim (.tri (f β)), hfP.comp computableInPolyTime_fourLukProbSimTri, fun β ↦ ?_⟩
  rw [mem_fourLukProbValidLanguage_iff, fourLukProbValid_sim_tri_iff_not_satisfiable]
  have hnot := not_congr (hfL β)
  simp only [Set.mem_compl_iff, not_not, mem_fourLukProbSatLanguage_iff] at hnot
  exact hnot

/-! ### Section 4: Concrete Non-Vacuity Separation Witnesses -/

/-- Valid (and satisfiable) benchmark formula $\mathrm{Pr}\,0 \to \mathrm{Pr}\,0$ in
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
def prLuk2TautWitness : PrLuk2NatForm := .imp (.prob (.var 0)) (.prob (.var 0))

/-- Unsatisfiable (and invalid) benchmark formula ${\sim}(\mathrm{Pr}\,0 \to \mathrm{Pr}\,0)$ in
$\mathsf{Pr}^{\mathrm{\L}^2}_\triangle$. -/
def prLuk2ContraWitness : PrLuk2NatForm := .sim prLuk2TautWitness

/-- Valid (and satisfiable) benchmark formula $\mathsf{Bl}\,0 \to \mathsf{Bl}\,0$ in
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
def fourLukProbTautWitness : FourLukProbNatForm := .imp (.bl (.var 0)) (.bl (.var 0))

/-- Unsatisfiable (and invalid) benchmark formula ${\sim}(\mathsf{Bl}\,0 \to \mathsf{Bl}\,0)$ in
$\mathbf{4}\mathsf{Pr}^{\mathrm{\L}_\triangle}$. -/
def fourLukProbContraWitness : FourLukProbNatForm := .sim fourLukProbTautWitness

/-- Non-vacuity separation witness for all four decision languages (`prLuk2SatLanguage`,
`fourLukProbSatLanguage`, `prLuk2ValidLanguage`, `fourLukProbValidLanguage`). -/
theorem complexity_languages_nonvacuous :
    (prLuk2TautWitness ∈ prLuk2SatLanguage ∧ prLuk2ContraWitness ∉ prLuk2SatLanguage) ∧
    (fourLukProbTautWitness ∈ fourLukProbSatLanguage ∧
      fourLukProbContraWitness ∉ fourLukProbSatLanguage) ∧
    (prLuk2TautWitness ∈ prLuk2ValidLanguage ∧ prLuk2ContraWitness ∉ prLuk2ValidLanguage) ∧
    (fourLukProbTautWitness ∈ fourLukProbValidLanguage ∧
      fourLukProbContraWitness ∉ fourLukProbValidLanguage) := by
  let M1 : PrLuk2Model ℕ Unit :=
    (ClassicalBDProbModel.ofFinWeight
      { valPos := fun _ ↦ ∅, valNeg := fun _ ↦ ∅ }
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp)).toBDPMProbModel.toPrLuk2Model
  let M4 : FourLukProbModel ℕ Unit :=
    (ClassicalBDProbModel.ofFinWeight
      { valPos := fun _ ↦ ∅, valNeg := fun _ ↦ ∅ }
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (by simp)).toBDFourProbModel.toFourLukProbModel
  have h1Valid : PrLuk2Valid prLuk2TautWitness := by
    intro W _ M
    apply Prod.ext
    · change M.e1 (.imp (.prob (.var 0)) (.prob (.var 0))) = 1
      rw [M.e1_imp, lukImp_def]; have := (M.e1_mem_Icc (.prob (.var 0))).2
      exact min_eq_left (by linarith)
    · change M.e2 (.imp (.prob (.var 0)) (.prob (.var 0))) = 0
      rw [M.e2_imp, lukSub_def]
      exact max_eq_left (by linarith)
  have h4Valid : FourLukProbValid fourLukProbTautWitness := by
    intro W _ M
    change M.e (.imp (.bl (.var 0)) (.bl (.var 0))) = 1
    rw [M.e_imp, lukImp_def]; have := (M.e_mem_Icc (.bl (.var 0))).2
    exact min_eq_left (by linarith)
  refine ⟨⟨⟨Unit, inferInstance, M1, congrArg Prod.fst (h1Valid Unit M1)⟩, ?_⟩,
    ⟨⟨Unit, inferInstance, M4, h4Valid Unit M4⟩, ?_⟩,
    ⟨h1Valid, ?_⟩, ⟨h4Valid, ?_⟩⟩
  · rintro ⟨W, _, M, h⟩
    have ht1 : M.e1 prLuk2TautWitness = 1 := congrArg Prod.fst (h1Valid W M)
    change M.e1 (.sim prLuk2TautWitness) = 1 at h
    rw [M.e1_sim, ht1, lukSim_def] at h
    norm_num at h
  · rintro ⟨W, _, M, h⟩
    change M.e (.sim fourLukProbTautWitness) = 1 at h
    rw [M.e_sim, h4Valid W M, lukSim_def] at h
    norm_num at h
  · intro h
    have ht1 : M1.e1 prLuk2TautWitness = 1 := congrArg Prod.fst (h1Valid Unit M1)
    have h0 : M1.e1 (.sim prLuk2TautWitness) = 1 := congrArg Prod.fst (h Unit M1)
    rw [M1.e1_sim, ht1, lukSim_def] at h0
    norm_num at h0
  · intro h
    have h0 : M4.e (.sim fourLukProbTautWitness) = 1 := h Unit M4
    rw [M4.e_sim, h4Valid Unit M4, lukSim_def] at h0
    norm_num at h0

end Papers.arxiv_2303_04565
