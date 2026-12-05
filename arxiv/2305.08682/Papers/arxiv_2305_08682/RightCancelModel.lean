module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling,
   "Quantifier-free induction for lists", arXiv:2305.08682, https://arxiv.org/abs/2305.08682,
   DOI: https://doi.org/10.1007/s00153-024-00923-8. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Exponential
public import Papers.arxiv_2305_08682.NonstandardSequences
public import Papers.arxiv_2305_08682.Theories
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Non-Standard Model $M_2$ and Unprovability of Right Cancellation (`arXiv:2305.08682`)

Formalizes the transfinite concatenation model $M_2$ over $\omega^2$-bounded flattenings of
canonical non-standard $\omega$-sequences $\mathcal{N}$, closure under list constructors and
concatenation, satisfaction of the append list theory $T_1$, normal-form decomposition of unary
list terms, eventual stabilization of equations and quantifier-free formulas along finite suffixes,
satisfaction of quantifier-free $m$-step induction for all $m \ge 1$, the main unprovability
theorems for left-identity right cancellation and general right cancellation, the multivariate
big-step right-cancellation conjecture, and the corollary on unprovability of right decomposition,
from Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for lists*
(`arXiv:2305.08682`, Section 4), proved under standard Lean axioms.

## Main declarations

- **Structure $M_2$ and closure** (`Papers.arxiv_2305_08682`): `modelTwoSet`, `modelTwoCarrier`,
  `ofList_mem_modelTwoSet`, `empty_mem_modelTwoSet`, `singleton_mem_modelTwoSet`,
  `mem_modelTwoSet_of_mem_NonstandardN`, `tailSeq_mem_modelTwoSet`, `cons_mem_modelTwoSet`,
  `ofList_append_mem_modelTwoSet`, `append_mem_modelTwoSet`, `suffix_natCast_mem_modelTwoSet`,
  `repeat_omega0_tailSeq_mem_modelTwoSet`, `instNonemptyModelTwoSet`, `instNonemptyModelTwo`,
  `modelTwoFunMap`, `instMSStructureModelTwo`, `listNilVal_modelTwo`, `listConsVal_modelTwo`,
  `listAppendVal_modelTwo`, `consMultVal_modelTwo`, `modelTwoCarrier_models_theoryListAppend`.
- **Term decomposition & stabilization**: `interleaveSeq`, `exists_term_decomp_modelTwo_params`,
  `exists_term_decomp_modelTwo`, `equations_stabilize_modelTwo`,
  `equations_stabilize_suffix_modelTwo`, `open_formula_stabilize_modelTwo`,
  `exists_counterexample_open_formula_stabilize_standard`.
- **Big-step open induction, unprovability & conjecture**:
  `modelTwoCarrier_models_bigStepInductionSchema`, `not_models_leftIdRightCancelSentence`,
  `not_models_rightCancelSentence`, `not_hilbertProves_leftIdRightCancelSentence`,
  `not_hilbertProves_rightCancelSentence`, `multivarBigStepRightCancelConjecture`,
  `not_models_rightDecompSentence`, `not_hilbertProves_rightDecompSentence`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{def:right_canc:structure}`: `modelTwoSet`, `modelTwoCarrier`, `modelTwoFunMap`.
- `\label{lem:2}`: `empty_mem_modelTwoSet`, `cons_mem_modelTwoSet`, `append_mem_modelTwoSet`,
  `instMSStructureModelTwo`.
- `\label{lem:3}`: `modelTwoCarrier_models_theoryListAppend`.
- `\label{lem:4}`: `interleaveSeq`, `exists_term_decomp_modelTwo_params`,
  `exists_term_decomp_modelTwo`.
- `\label{lem:5}`: `equations_stabilize_modelTwo`.
- `\label{lem:7}`: `equations_stabilize_suffix_modelTwo`.
- `\label{lem:1}`: `open_formula_stabilize_modelTwo`,
  `exists_counterexample_open_formula_stabilize_standard`.
- `\label{pro:2}`: `modelTwoCarrier_models_bigStepInductionSchema`.
- `\label{thm:open_ind_not_proves_right_cancellation}`:
  `not_hilbertProves_leftIdRightCancelSentence`, `not_hilbertProves_rightCancelSentence`.
- `\label{con:double_induction_right_cancellation}`: `multivarBigStepRightCancelConjecture`.
- `\label{cor:1}`: `not_hilbertProves_rightDecompSentence`.

## Formalization Notes

- Statement discrepancy in `\label{lem:1}` (`paper.tex` line 1025): the displayed statement writes
  $\lambda \in \mathfrak{L}$ rather than $\lambda \in \mathfrak{L} \setminus \mathbb{N}^*$,
  although the preceding text (line 1021) restricts to non-standard elements and the proof (line
  1035) invokes `\label{lem:7}` which requires $\lambda \in \mathfrak{L} \setminus \mathbb{N}^*$.
  For standard $\lambda = \varepsilon \in \mathfrak{L}$ and $\varphi(X) := (X = \mathsf{nil})$,
  $\varepsilon \uparrow n = \varepsilon$ satisfies $\varphi$ for every $n \in \mathbb{N}$ while
  $(n) \neq \varepsilon$ falsifies $\varphi$
  (`exists_counterexample_open_formula_stabilize_standard`). Accordingly,
  `open_formula_stabilize_modelTwo` includes the intended non-standardness hypothesis
  `∀ w : List ℕ, l.1 ≠ Ordinal.Seq.ofList w`, matching its sole application in `\label{pro:2}`.
-/

public section

universe u v

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. The Transfinite Concatenation Structure $M_2$ and Closure Properties -/

section ModelTwoStructure

/-- Domain $\mathfrak{L}$ of the list sort in $M_2$: sequences of the form
$\mathrm{flatten}(f) \frown w$ for $\beta < \omega^2$, $f \in \mathcal{N}^\beta$, and
$w \in \mathbb{N}^*$. -/
def modelTwoSet : Set (Ordinal.Seq.{0, 0} ℕ) :=
  { s | ∃ (β : Ordinal.{0}) (_ : β < Ordinal.omega0 ^ (2 : Ordinal.{0}))
      (f : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)),
      f.len = β ∧ ∃ (hf : ∀ i hi, f.get i hi ∈ NonstandardN) (w : List ℕ),
        s = (Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f
          (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf i hi))).append
          (Ordinal.Seq.ofList w) }

/-- Definitional unfolding of `modelTwoSet`. -/
lemma modelTwoSet_def :
    modelTwoSet =
      { s | ∃ (β : Ordinal.{0}) (_ : β < Ordinal.omega0 ^ (2 : Ordinal.{0}))
          (f : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)),
          f.len = β ∧ ∃ (hf : ∀ i hi, f.get i hi ∈ NonstandardN) (w : List ℕ),
            s = (Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f
              (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf i hi))).append
              (Ordinal.Seq.ofList w) } := by
  rfl

/-- Membership characterization for `modelTwoSet`. -/
@[simp, grind =]
theorem mem_modelTwoSet_iff {s : Ordinal.Seq.{0, 0} ℕ} :
    s ∈ modelTwoSet ↔
      ∃ (β : Ordinal.{0}) (_ : β < Ordinal.omega0 ^ (2 : Ordinal.{0}))
        (f : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)),
        f.len = β ∧ ∃ (hf : ∀ i hi, f.get i hi ∈ NonstandardN) (w : List ℕ),
          s = (Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f
            (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf i hi))).append
            (Ordinal.Seq.ofList w) := Iff.rfl

/-- Sort-indexed carrier of $M_2$: `ULift.{1} ℕ` on `.elem` and `modelTwoSet` on `.list`. -/
abbrev modelTwoCarrier : ListSort → Type 1
  | .elem => ULift.{1} ℕ
  | .list => modelTwoSet

private lemma flatten_congr {α : Type u} (γ : Ordinal.{v}) (hγ : 0 < γ)
    {f g : Ordinal.Seq.{max u (v + 1), v} (Ordinal.Seq.{u, v} α)} (hfg : f = g)
    (hf : ∀ i hi, (f.get i hi).len = γ) (hg : ∀ i hi, (g.get i hi).len = γ) :
    Ordinal.Seq.flatten γ hγ f hf = Ordinal.Seq.flatten γ hγ g hg := by
  subst hfg; rfl

private lemma seq_eq_cons_get_zero_suffix_one {α : Type u} (a : Ordinal.Seq.{u, v} α)
    (ha : 0 < a.len) :
    a = Ordinal.Seq.cons (a.get 0 ha) (a.suffix 1) := by
  have h1 : (1 : Ordinal.{v}) ≤ a.len := Order.one_le_iff_pos.mpr ha
  have htake : a.take 1 = Ordinal.Seq.singleton (a.get 0 ha) := by
    apply Ordinal.Seq.ext (by rw [Ordinal.Seq.len_take, Ordinal.Seq.len_singleton, min_eq_left h1])
    intro i _ hi₂
    have hi0 : i = 0 := by
      rw [Ordinal.Seq.len_singleton] at hi₂
      by_contra hne
      exact (not_le_of_gt hi₂) (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne))
    rw [Ordinal.Seq.take_get, Ordinal.Seq.singleton_get]
    exact Ordinal.Seq.get_congr rfl hi0 _ ha
  calc a = (a.take 1).append (a.suffix 1) := (Ordinal.Seq.take_append_suffix a h1).symm
    _ = (Ordinal.Seq.singleton (a.get 0 ha)).append (a.suffix 1) := by rw [htake]
    _ = Ordinal.Seq.cons (a.get 0 ha) (a.suffix 1) := rfl

private lemma suffix_get_mem_NonstandardN {f : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)}
    (hf : ∀ i hi, f.get i hi ∈ NonstandardN) (β : Ordinal.{0}) :
    ∀ i hi, (f.suffix β).get i hi ∈ NonstandardN := by
  intro i hi
  rw [Ordinal.Seq.suffix_get]
  exact hf _ _

private lemma cons_get_mem_NonstandardN {x : Ordinal.Seq.{0, 0} ℕ}
    {g : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)} (hx : x ∈ NonstandardN)
    (hg : ∀ i hi, g.get i hi ∈ NonstandardN) :
    ∀ i hi, (Ordinal.Seq.cons x g).get i hi ∈ NonstandardN := by
  intro i hi
  by_cases hi0 : i = 0
  · have h0 : (0 : Ordinal.{0}) < (Ordinal.Seq.cons x g).len := hi0 ▸ hi
    rw [Ordinal.Seq.get_congr rfl hi0 hi h0, Ordinal.Seq.cons_get_zero]
    exact hx
  · rw [Ordinal.Seq.cons_get_of_pos x g (pos_iff_ne_zero.mpr hi0) hi]
    exact hg _ _

private lemma append_get_mem_NonstandardN
    {f g : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)}
    (hf : ∀ i hi, f.get i hi ∈ NonstandardN) (hg : ∀ i hi, g.get i hi ∈ NonstandardN) :
    ∀ i hi, (f.append g).get i hi ∈ NonstandardN := by
  intro i hi
  by_cases hlt : i < f.len
  · rw [Ordinal.Seq.append_get_left f g hlt]
    exact hf i hlt
  · rw [Ordinal.Seq.append_get_right f g (not_lt.mp hlt)]
    exact hg _ _

private lemma zero_lt_omega0_sq : (0 : Ordinal.{0}) < Ordinal.omega0 ^ (2 : Ordinal.{0}) :=
  Ordinal.opow_pos (2 : Ordinal.{0}) Ordinal.omega0_pos

private lemma omega0_lt_omega0_sq : Ordinal.omega0 < Ordinal.omega0 ^ (2 : Ordinal.{0}) := by
  calc Ordinal.omega0 = Ordinal.omega0 ^ (1 : Ordinal.{0}) :=
        (Ordinal.opow_one Ordinal.omega0).symm
    _ < Ordinal.omega0 ^ (2 : Ordinal.{0}) :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr one_lt_two

private lemma one_lt_omega0_sq : (1 : Ordinal.{0}) < Ordinal.omega0 ^ (2 : Ordinal.{0}) :=
  Ordinal.one_lt_omega0.trans omega0_lt_omega0_sq

/-- Every finite list embedding `Ordinal.Seq.ofList w` belongs to `modelTwoSet`. -/
theorem ofList_mem_modelTwoSet (w : List ℕ) : Ordinal.Seq.ofList w ∈ modelTwoSet :=
  ⟨0, zero_lt_omega0_sq, Ordinal.Seq.empty, rfl, fun _ hi ↦ (not_lt_bot hi).elim, w, by simp⟩

/-- The empty sequence belongs to `modelTwoSet`. -/
theorem empty_mem_modelTwoSet : (Ordinal.Seq.empty : Ordinal.Seq.{0, 0} ℕ) ∈ modelTwoSet :=
  Ordinal.Seq.ofList_nil ▸ ofList_mem_modelTwoSet []

/-- Every singleton sequence belongs to `modelTwoSet`. -/
theorem singleton_mem_modelTwoSet (n : ℕ) :
    (Ordinal.Seq.singleton n : Ordinal.Seq.{0, 0} ℕ) ∈ modelTwoSet := by
  have h : (Ordinal.Seq.ofList [n] : Ordinal.Seq.{0, 0} ℕ) = Ordinal.Seq.singleton n := by simp
  exact h ▸ ofList_mem_modelTwoSet [n]

/-- Every canonical non-standard $\omega$-sequence in `NonstandardN` belongs to `modelTwoSet`. -/
theorem mem_modelTwoSet_of_mem_NonstandardN {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ NonstandardN) :
    s ∈ modelTwoSet := by
  have hmem : ∀ i hi,
      ((Ordinal.Seq.singleton s : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ)).get i hi) ∈
        NonstandardN := by
    intro i hi
    rw [Ordinal.Seq.singleton_get]
    exact hs
  refine ⟨1, one_lt_omega0_sq, Ordinal.Seq.singleton s, rfl, hmem, [], ?_⟩
  simp

/-- Every tail sequence `tailSeq k` belongs to `modelTwoSet`. -/
theorem tailSeq_mem_modelTwoSet (k : ℕ) : tailSeq k ∈ modelTwoSet :=
  mem_modelTwoSet_of_mem_NonstandardN (tailSeq_mem_NonstandardN k)

/-- `modelTwoSet` is closed under prepending an element via `Ordinal.Seq.cons`. -/
theorem cons_mem_modelTwoSet (n : ℕ) {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ modelTwoSet) :
    Ordinal.Seq.cons n s ∈ modelTwoSet := by
  obtain ⟨β, hβ, f, hflen, hf, w, rfl⟩ := hs
  by_cases hf0 : f.len = 0
  · have hfe : f = Ordinal.Seq.empty := Ordinal.Seq.len_eq_zero_iff.mp hf0
    have hflat : Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f
        (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf i hi)) = Ordinal.Seq.empty := by
      rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfe _
        (fun _ hi ↦ (not_lt_bot hi).elim), Ordinal.Seq.flatten_empty]
    rw [hflat, Ordinal.Seq.empty_append, ← Ordinal.Seq.ofList_cons]
    exact ofList_mem_modelTwoSet (n :: w)
  · have hpos : 0 < f.len := pos_iff_ne_zero.mpr hf0
    let x₀ := f.get 0 hpos
    let f' := f.suffix 1
    have hx₀ : x₀ ∈ NonstandardN := hf 0 hpos
    have hf' : ∀ i hi, f'.get i hi ∈ NonstandardN := suffix_get_mem_NonstandardN hf 1
    have hfeq : f = Ordinal.Seq.cons x₀ f' := seq_eq_cons_get_zero_suffix_one f hpos
    have hcons_old : ∀ i hi, (Ordinal.Seq.cons x₀ f').get i hi ∈ NonstandardN :=
      cons_get_mem_NonstandardN hx₀ hf'
    have hcons_new : ∀ i hi,
        (Ordinal.Seq.cons (Ordinal.Seq.cons n x₀) f').get i hi ∈ NonstandardN :=
      cons_get_mem_NonstandardN (cons_mem_NonstandardN n hx₀) hf'
    have hlen_eq : (Ordinal.Seq.cons (Ordinal.Seq.cons n x₀) f').len = β := by
      rw [Ordinal.Seq.len_cons, Ordinal.Seq.len_suffix,
        Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr hpos), hflen]
    refine ⟨β, hβ, Ordinal.Seq.cons (Ordinal.Seq.cons n x₀) f', hlen_eq, hcons_new, w, ?_⟩
    rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfeq _
      (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hcons_old i hi)),
      Ordinal.Seq.cons_flatten, Ordinal.Seq.cons_flatten]
    simp only [Ordinal.Seq.cons_append]

/-- `modelTwoSet` is closed under prepending any finite list `Ordinal.Seq.ofList u`. -/
theorem ofList_append_mem_modelTwoSet (u : List ℕ) {s : Ordinal.Seq.{0, 0} ℕ}
    (hs : s ∈ modelTwoSet) : (Ordinal.Seq.ofList u).append s ∈ modelTwoSet := by
  induction u with
  | nil => simpa using hs
  | cons a u ih =>
    rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    exact cons_mem_modelTwoSet a ih

/-- `modelTwoSet` is closed under transfinite concatenation `Ordinal.Seq.append`. -/
theorem append_mem_modelTwoSet {s₁ s₂ : Ordinal.Seq.{0, 0} ℕ}
    (hs₁ : s₁ ∈ modelTwoSet) (hs₂ : s₂ ∈ modelTwoSet) :
    s₁.append s₂ ∈ modelTwoSet := by
  obtain ⟨β₁, hβ₁, f₁, hflen₁, hf₁, w₁, rfl⟩ := hs₁
  obtain ⟨β₂, hβ₂, f₂, hflen₂, hf₂, w₂, rfl⟩ := hs₂
  by_cases hf₂0 : f₂.len = 0
  · have hfe₂ : f₂ = Ordinal.Seq.empty := Ordinal.Seq.len_eq_zero_iff.mp hf₂0
    have hflat₂ : Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f₂
        (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf₂ i hi)) = Ordinal.Seq.empty := by
      rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfe₂ _
        (fun _ hi ↦ (not_lt_bot hi).elim), Ordinal.Seq.flatten_empty]
    rw [hflat₂, Ordinal.Seq.empty_append, Ordinal.Seq.append_assoc, ← Ordinal.Seq.ofList_append]
    exact ⟨β₁, hβ₁, f₁, hflen₁, hf₁, w₁ ++ w₂, rfl⟩
  · have hpos₂ : 0 < f₂.len := pos_iff_ne_zero.mpr hf₂0
    let x₂ := f₂.get 0 hpos₂
    let f₂' := f₂.suffix 1
    have hx₂ : x₂ ∈ NonstandardN := hf₂ 0 hpos₂
    have hf₂' : ∀ i hi, f₂'.get i hi ∈ NonstandardN := suffix_get_mem_NonstandardN hf₂ 1
    have hfeq₂ : f₂ = Ordinal.Seq.cons x₂ f₂' := seq_eq_cons_get_zero_suffix_one f₂ hpos₂
    have hcons₂_old : ∀ i hi, (Ordinal.Seq.cons x₂ f₂').get i hi ∈ NonstandardN :=
      cons_get_mem_NonstandardN hx₂ hf₂'
    let x₂_new := (Ordinal.Seq.ofList w₁).append x₂
    have hx₂_new : x₂_new ∈ NonstandardN := ofList_append_mem_NonstandardN w₁ hx₂
    let g₂ := Ordinal.Seq.cons x₂_new f₂'
    have hg₂ : ∀ i hi, g₂.get i hi ∈ NonstandardN := cons_get_mem_NonstandardN hx₂_new hf₂'
    let g := f₁.append g₂
    have hg : ∀ i hi, g.get i hi ∈ NonstandardN := append_get_mem_NonstandardN hf₁ hg₂
    have hglen : g.len = β₁ + β₂ := by
      dsimp only [g, g₂, f₂']
      rw [Ordinal.Seq.len_append, Ordinal.Seq.len_cons, Ordinal.Seq.len_suffix,
        Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr hpos₂), hflen₁, hflen₂]
    have hβ_sum : β₁ + β₂ < Ordinal.omega0 ^ (2 : Ordinal.{0}) :=
      (Ordinal.isPrincipal_add_omega0_opow (2 : Ordinal.{0})) hβ₁ hβ₂
    refine ⟨β₁ + β₂, hβ_sum, g, hglen, hg, w₂, ?_⟩
    rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfeq₂ _
      (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hcons₂_old i hi)),
      Ordinal.Seq.cons_flatten]
    dsimp only [g, g₂]
    rw [Ordinal.Seq.append_flatten, Ordinal.Seq.cons_flatten]
    simp only [x₂_new, Ordinal.Seq.append_assoc]

/-- Every non-standard element of `modelTwoSet` decomposes as `x₀.append r` with
`x₀ ∈ NonstandardN` and `r ∈ modelTwoSet`. -/
lemma exists_nonstandardN_append_of_ne_ofList {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ modelTwoSet)
    (hns : ∀ w : List ℕ, s ≠ Ordinal.Seq.ofList w) :
    ∃ x₀ r : Ordinal.Seq.{0, 0} ℕ, x₀ ∈ NonstandardN ∧ r ∈ modelTwoSet ∧ s = x₀.append r := by
  obtain ⟨β, hβ, f, hflen, hf, w, rfl⟩ := hs
  by_cases hf0 : f.len = 0
  · exfalso
    have hfe : f = Ordinal.Seq.empty := Ordinal.Seq.len_eq_zero_iff.mp hf0
    have hflat : Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f
        (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf i hi)) = Ordinal.Seq.empty := by
      rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfe _
        (fun _ hi ↦ (not_lt_bot hi).elim), Ordinal.Seq.flatten_empty]
    exact hns w (by rw [hflat, Ordinal.Seq.empty_append])
  · have hpos : 0 < f.len := pos_iff_ne_zero.mpr hf0
    let x₀ := f.get 0 hpos
    let f' := f.suffix 1
    have hx₀ : x₀ ∈ NonstandardN := hf 0 hpos
    have hf' : ∀ i hi, f'.get i hi ∈ NonstandardN := suffix_get_mem_NonstandardN hf 1
    have hfeq : f = Ordinal.Seq.cons x₀ f' := seq_eq_cons_get_zero_suffix_one f hpos
    have hcons_old : ∀ i hi, (Ordinal.Seq.cons x₀ f').get i hi ∈ NonstandardN :=
      cons_get_mem_NonstandardN hx₀ hf'
    have hf'lt : f'.len < Ordinal.omega0 ^ (2 : Ordinal.{0}) := by
      dsimp only [f']
      rw [Ordinal.Seq.len_suffix, hflen]
      exact (Ordinal.sub_le_self β 1).trans_lt hβ
    let r := (Ordinal.Seq.flatten Ordinal.omega0 Ordinal.omega0_pos f'
      (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hf' i hi))).append (Ordinal.Seq.ofList w)
    have hr : r ∈ modelTwoSet := ⟨f'.len, hf'lt, f', rfl, hf', w, rfl⟩
    refine ⟨x₀, r, hx₀, hr, ?_⟩
    rw [flatten_congr Ordinal.omega0 Ordinal.omega0_pos hfeq _
      (fun i hi ↦ len_eq_omega0_of_mem_NonstandardN (hcons_old i hi)),
      Ordinal.Seq.cons_flatten, Ordinal.Seq.append_assoc]

private lemma suffix_one_mem_modelTwoSet {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ modelTwoSet) :
    s.suffix 1 ∈ modelTwoSet := by
  classical
  by_cases hstd : ∃ w : List ℕ, s = Ordinal.Seq.ofList w
  · obtain ⟨w, rfl⟩ := hstd
    cases w with
    | nil =>
      rw [Ordinal.Seq.ofList_nil, Ordinal.Seq.suffix_of_le _ bot_le]
      exact empty_mem_modelTwoSet
    | cons a w' =>
      rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.suffix_cons_one]
      exact ofList_mem_modelTwoSet w'
  · push Not at hstd
    obtain ⟨x₀, r, hx₀, hr, rfl⟩ := exists_nonstandardN_append_of_ne_ofList hs hstd
    obtain ⟨u, k, rfl⟩ := hx₀
    cases u with
    | nil =>
      rw [Ordinal.Seq.ofList_nil, Ordinal.Seq.empty_append, ← cons_tailSeq_succ k,
        Ordinal.Seq.cons_append, Ordinal.Seq.suffix_cons_one]
      exact append_mem_modelTwoSet (tailSeq_mem_modelTwoSet (k + 1)) hr
    | cons a u' =>
      rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append, Ordinal.Seq.cons_append,
        Ordinal.Seq.suffix_cons_one]
      exact append_mem_modelTwoSet
        (mem_modelTwoSet_of_mem_NonstandardN ⟨u', k, rfl⟩) hr

/-- `modelTwoSet` is closed under taking finite-offset suffixes `s.suffix (n : Ordinal.{0})`. -/
theorem suffix_natCast_mem_modelTwoSet {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ modelTwoSet) :
    ∀ n : ℕ, s.suffix (n : Ordinal.{0}) ∈ modelTwoSet
  | 0 => by simpa using hs
  | n + 1 => by
    rw [Nat.cast_add_one, ← Ordinal.Seq.suffix_add]
    exact suffix_one_mem_modelTwoSet (suffix_natCast_mem_modelTwoSet hs n)

/-- For every `k : ℕ`, the $\omega$-fold repetition `(tailSeq k).repeat Ordinal.omega0` belongs to
`modelTwoSet`. -/
theorem repeat_omega0_tailSeq_mem_modelTwoSet (k : ℕ) :
    (tailSeq k).repeat Ordinal.omega0 ∈ modelTwoSet := by
  let f : Ordinal.Seq.{1, 0} (Ordinal.Seq.{0, 0} ℕ) :=
    Ordinal.Seq.ofFn (γ := Ordinal.omega0) fun _ _ ↦ tailSeq k
  have hf : ∀ i hi, f.get i hi ∈ NonstandardN := fun _ _ ↦ tailSeq_mem_NonstandardN k
  refine ⟨Ordinal.omega0, omega0_lt_omega0_sq, f, rfl, hf, [], ?_⟩
  rw [Ordinal.Seq.ofList_nil, Ordinal.Seq.append_empty, Ordinal.Seq.repeat_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (by rw [len_tailSeq]; exact Ordinal.omega0_pos))

/-- `modelTwoSet` is nonempty (witnessed by the empty sequence). -/
instance instNonemptyModelTwoSet : Nonempty modelTwoSet :=
  ⟨⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩⟩

/-- Every sort carrier of `modelTwoCarrier` is nonempty. -/
instance instNonemptyModelTwo (s : ListSort) : Nonempty (modelTwoCarrier s) :=
  match s with
  | .elem => ⟨ULift.up 0⟩
  | .list => instNonemptyModelTwoSet

/-- Interpretation of `ListAppendFunc` symbols on `modelTwoCarrier`. -/
noncomputable def modelTwoFunMap : ∀ {n : ℕ} {σ : Fin n → ListSort} {s : ListSort},
    ListAppendFunc n σ s → (∀ i, modelTwoCarrier (σ i)) → modelTwoCarrier s
  | _, _, _, .nil, _ => ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩
  | _, _, _, .cons, x =>
      ⟨Ordinal.Seq.cons (x 0).down (x 1).1, cons_mem_modelTwoSet (x 0).down (x 1).2⟩
  | _, _, _, .append, x =>
      ⟨(x 0).1.append (x 1).1, append_mem_modelTwoSet (x 0).2 (x 1).2⟩

/-- Canonical `listAppendLang`-structure on `modelTwoCarrier` ($M_2$). -/
noncomputable instance instMSStructureModelTwo :
    listAppendLang.MSStructure modelTwoCarrier where
  funMap := modelTwoFunMap
  relMap r := r.elim

@[simp, grind =]
theorem listNilVal_modelTwo :
    listNilVal lhomBaseAppend modelTwoCarrier = ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩ := by
  rfl

@[simp, grind =]
theorem listConsVal_modelTwo (a : ULift.{1} ℕ) (l : modelTwoSet) :
    listConsVal lhomBaseAppend modelTwoCarrier a l =
      ⟨Ordinal.Seq.cons a.down l.1, cons_mem_modelTwoSet a.down l.2⟩ := by
  rfl

@[simp, grind =]
theorem listAppendVal_modelTwo (l₁ l₂ : modelTwoSet) :
    listAppendVal modelTwoCarrier l₁ l₂ =
      ⟨l₁.1.append l₂.1, append_mem_modelTwoSet l₁.2 l₂.2⟩ := by
  rfl

@[simp, grind =]
theorem consMultVal_modelTwo :
    ∀ {k : ℕ} (as : Fin k → ULift.{1} ℕ) (l : modelTwoSet),
      consMultVal (listConsVal lhomBaseAppend modelTwoCarrier) as l =
        ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1,
          ofList_append_mem_modelTwoSet _ l.2⟩
  | 0, _, l => Subtype.ext (by simp)
  | _ + 1, as, l => by
    rw [consMultVal_cons, consMultVal_modelTwo (Fin.tail as) l, listConsVal_modelTwo]
    apply Subtype.ext
    change Ordinal.Seq.cons (as 0).down
      ((Ordinal.Seq.ofList (List.ofFn fun i ↦ (Fin.tail as i).down)).append l.1) =
      (Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1
    rw [List.ofFn_succ, Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    rfl

/-- $M_2$ satisfies the theory $T_1$ of list constructors and concatenation. -/
theorem modelTwoCarrier_models_theoryListAppend : modelTwoCarrier ⊨ theoryListAppend := by
  rw [models_theoryListAppend_iff]
  refine ⟨fun a l h ↦ ?_, fun a₁ a₂ l₁ l₂ h ↦ ?_, fun l ↦ ?_, fun a l₁ l₂ ↦ ?_⟩
  · exact Ordinal.Seq.cons_ne_empty a.down l.1 (congrArg Subtype.val h).symm
  · obtain ⟨ha, hl⟩ := Ordinal.Seq.cons_inj.mp (congrArg Subtype.val h)
    exact ⟨ULift.ext ha, Subtype.ext hl⟩
  · exact Subtype.ext (Ordinal.Seq.empty_append l.1)
  · exact Subtype.ext (Ordinal.Seq.cons_append a.down l₁.1 l₂.1)

end ModelTwoStructure

/-! ### 2. Normal-Form Term Decomposition and Equation Stabilization -/

section TermDecompAndStabilization

private noncomputable abbrev wcTwoStr :
    (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSStructure modelTwoCarrier :=
  MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x)

private abbrev wcTwoEnv (l : modelTwoCarrier .list) :
    ∀ r, Empty ⊕ BVar [.list] r → modelTwoCarrier r :=
  fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r)

/-- Alternating concatenation $l_0 \frown x \frown l_1 \frown \dots \frown x \frown l_n$ of
`n + 1` sequences `ls` separated by `n` copies of `x`. -/
noncomputable def interleaveSeq :
    ∀ {n : ℕ}, (Fin (n + 1) → Ordinal.Seq.{0, 0} ℕ) → Ordinal.Seq.{0, 0} ℕ →
      Ordinal.Seq.{0, 0} ℕ
  | 0, ls, _ => ls 0
  | _ + 1, ls, x => (ls 0).append (x.append (interleaveSeq (Fin.tail ls) x))

@[simp, grind =]
theorem interleaveSeq_zero (ls : Fin 1 → Ordinal.Seq.{0, 0} ℕ) (x : Ordinal.Seq.{0, 0} ℕ) :
    interleaveSeq ls x = ls 0 := by
  rfl

@[simp, grind =]
theorem interleaveSeq_succ {n : ℕ} (ls : Fin (n + 2) → Ordinal.Seq.{0, 0} ℕ)
    (x : Ordinal.Seq.{0, 0} ℕ) :
    interleaveSeq ls x = (ls 0).append (x.append (interleaveSeq (Fin.tail ls) x)) := by
  rfl

private lemma append_interleaveSeq :
    ∀ {n : ℕ} (p : Ordinal.Seq.{0, 0} ℕ) (ls : Fin (n + 1) → Ordinal.Seq.{0, 0} ℕ)
      (x : Ordinal.Seq.{0, 0} ℕ),
      p.append (interleaveSeq ls x) =
        interleaveSeq (Fin.cons (p.append (ls 0)) (Fin.tail ls)) x
  | 0, _, _, _ => rfl
  | _ + 1, p, ls, x => by
    simp only [interleaveSeq_succ, Fin.cons_zero, Fin.tail_cons, Ordinal.Seq.append_assoc]

private lemma interleaveSeq_append_exists :
    ∀ {n₁ n₂ : ℕ} (ls₁ : Fin (n₁ + 1) → modelTwoSet) (ls₂ : Fin (n₂ + 1) → modelTwoSet),
      ∃ (n : ℕ) (ls : Fin (n + 1) → modelTwoSet), ∀ x : Ordinal.Seq.{0, 0} ℕ,
        (interleaveSeq (fun i ↦ (ls₁ i).1) x).append (interleaveSeq (fun i ↦ (ls₂ i).1) x) =
          interleaveSeq (fun i ↦ (ls i).1) x
  | 0, n₂, ls₁, ls₂ => by
    refine ⟨n₂,
      Fin.cons ⟨(ls₁ 0).1.append (ls₂ 0).1, append_mem_modelTwoSet (ls₁ 0).2 (ls₂ 0).2⟩
        (Fin.tail ls₂), fun x ↦ ?_⟩
    rw [interleaveSeq_zero, append_interleaveSeq]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  | m + 1, n₂, ls₁, ls₂ => by
    obtain ⟨n', ls', ih⟩ := interleaveSeq_append_exists (Fin.tail ls₁) ls₂
    refine ⟨n' + 1, Fin.cons (ls₁ 0) ls', fun x ↦ ?_⟩
    have htail₁ : (Fin.tail fun i : Fin (m + 2) ↦ (ls₁ i).1) = fun i ↦ (Fin.tail ls₁ i).1 := rfl
    have htail₂ :
        (Fin.tail fun i : Fin (n' + 2) ↦
          (Fin.cons (α := fun _ ↦ modelTwoSet) (ls₁ 0) ls' i).1) = fun i ↦ (ls' i).1 :=
      funext fun _ ↦ rfl
    simp only [interleaveSeq_succ, Ordinal.Seq.append_assoc, Fin.cons_zero, htail₁, htail₂, ih x]

private lemma exists_term_decomp_params_aux {α : ListSort → Type*}
    (b : ∀ s, α s → modelTwoCarrier s) :
    ∀ {s : ListSort} (t : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s),
      match s with
      | .elem =>
        ∃ a : ULift.{1} ℕ, ∀ l : modelTwoCarrier .list,
          t.realize (fun r ↦ Sum.elim (b r)
            (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r)) = a
      | .list =>
        ∃ (n : ℕ) (ls : Fin (n + 1) → modelTwoSet), ∀ l : modelTwoCarrier .list,
          (t.realize (fun r ↦ Sum.elim (b r)
            (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))).1 =
            interleaveSeq (fun i ↦ (ls i).1) l.1 := by
  intro s t
  induction t with
  | @var s₀ x =>
    rcases x with a | u
    · cases s₀ with
      | elem => exact ⟨b .elem a, fun _ ↦ rfl⟩
      | list => exact ⟨0, fun _ ↦ b .list a, fun _ ↦ rfl⟩
    · cases u with
      | zero =>
        refine ⟨1, fun _ ↦ ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩, fun l ↦ ?_⟩
        simp [interleaveSeq, Fin.tail]
      | succ w => exact nomatch w
  | func f ts ih =>
    cases f with
    | nil =>
      exact ⟨0, fun _ ↦ ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩, fun _ ↦ rfl⟩
    | cons =>
      obtain ⟨a, ha⟩ := ih 0
      obtain ⟨n', ls', ih₁⟩ := ih 1
      refine ⟨n',
        Fin.cons ⟨Ordinal.Seq.cons a.down (ls' 0).1, cons_mem_modelTwoSet a.down (ls' 0).2⟩
          (Fin.tail ls'), fun l ↦ ?_⟩
      let env := fun r ↦ Sum.elim (b r) (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r)
      let t₀ : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .elem := ts 0
      let t₁ : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .list := ts 1
      have h0 : t₀.realize env = a := ha l
      have h1 : (t₁.realize env).1 = interleaveSeq (fun i ↦ (ls' i).1) l.1 := ih₁ l
      change Ordinal.Seq.cons (t₀.realize env).down (t₁.realize env).1 = _
      rw [h0, h1, Ordinal.Seq.cons_def, append_interleaveSeq]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    | append =>
      obtain ⟨n₁, ls₁, ih₀⟩ := ih 0
      obtain ⟨n₂, ls₂, ih₁⟩ := ih 1
      obtain ⟨n', ls', hmerge⟩ := interleaveSeq_append_exists ls₁ ls₂
      refine ⟨n', ls', fun l ↦ ?_⟩
      let env := fun r ↦ Sum.elim (b r) (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r)
      let t₀ : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .list := ts 0
      let t₁ : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .list := ts 1
      have h0 : (t₀.realize env).1 = interleaveSeq (fun i ↦ (ls₁ i).1) l.1 := ih₀ l
      have h1 : (t₁.realize env).1 = interleaveSeq (fun i ↦ (ls₂ i).1) l.1 := ih₁ l
      change (t₀.realize env).1.append (t₁.realize env).1 = _
      rw [h0, h1, hmerge l.1]

/-- Every `listAppendLang` list term `t(X, \vec{y})` evaluated at parameters `b` in $M_2$
decomposes as $l_0 \frown X \frown l_1 \frown \dots \frown l_{n-1} \frown X \frown l_n$ with
$l_0, \dots, l_n \in \mathfrak{L}$. -/
theorem exists_term_decomp_modelTwo_params {α : ListSort → Type*}
    (t : listAppendLang.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .list)
    (b : ∀ s, α s → modelTwoCarrier s) :
    ∃ (n : ℕ) (ls : Fin (n + 1) → modelTwoSet), ∀ l : modelTwoCarrier .list,
      (t.realize (fun r ↦ Sum.elim (b r)
        (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))).1 =
        interleaveSeq (fun i ↦ (ls i).1) l.1 :=
  exists_term_decomp_params_aux b t

private def stripConstTerm {s : ListSort}
    (t : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) s) :
    listAppendLang.MSTerm (fun r ↦ modelTwoCarrier r ⊕ BVar [.list] r) s :=
  (MSTerm.constantsVarsEquiv t).relabel fun ⦃_⦄ x ↦
    match x with
    | .inl a => .inl a
    | .inr (.inl e) => e.elim
    | .inr (.inr v) => .inr v

private lemma realize_stripConstTerm {s : ListSort}
    (t : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) s)
    (l : modelTwoCarrier .list) :
    (stripConstTerm t).realize
      (fun r ↦ Sum.elim id (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r)) =
    @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
      modelTwoCarrier wcTwoStr _ (wcTwoEnv l) s t := by
  dsimp only [stripConstTerm]
  rw [MSTerm.realize_relabel, ← MSTerm.realize_constantsVarsEquiv
    (L := listAppendLang) (M := modelTwoCarrier) (fun _ x ↦ x) (wcTwoEnv l) t]
  congr 1
  funext r x
  rcases x with a | (e | v)
  · rfl
  · exact e.elim
  · rfl

private lemma exists_const_elem_term_modelTwo
    (t : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) .elem) :
    ∃ a : ULift.{1} ℕ, ∀ l : modelTwoCarrier .list,
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier wcTwoStr _ (wcTwoEnv l) .elem t = a := by
  obtain ⟨a, ha⟩ := exists_term_decomp_params_aux (fun _ x ↦ x) (stripConstTerm t)
  exact ⟨a, fun l ↦ (realize_stripConstTerm t l).symm.trans (ha l)⟩

/-- Every unary list term over $\mathcal{L}_1(M_2)$ decomposes in $M_2$ as an alternating
concatenation $l_0 \frown X \frown l_1 \frown \dots \frown l_{n-1} \frown X \frown l_n$ with
$l_0, \dots, l_n \in \mathfrak{L}$. -/
theorem exists_term_decomp_modelTwo
    (t : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) .list) :
    ∃ (n : ℕ) (ls : Fin (n + 1) → modelTwoSet), ∀ l : modelTwoCarrier .list,
      (@MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))
        .list t).1 = interleaveSeq (fun i ↦ (ls i).1) l.1 := by
  obtain ⟨n, ls, hls⟩ := exists_term_decomp_modelTwo_params (stripConstTerm t) (fun _ x ↦ x)
  exact ⟨n, ls, fun l ↦ (congrArg Subtype.val (realize_stripConstTerm t l)).symm.trans (hls l)⟩

private noncomputable def interleaveRest :
    ∀ {n : ℕ}, (Fin (n + 1) → Ordinal.Seq.{0, 0} ℕ) → Ordinal.Seq.{0, 0} ℕ →
      Ordinal.Seq.{0, 0} ℕ
  | 0, _, _ => Ordinal.Seq.empty
  | _ + 1, ls, x => x.append (interleaveSeq (Fin.tail ls) x)

private lemma interleaveSeq_eq_head_append_rest :
    ∀ {n : ℕ} (ls : Fin (n + 1) → Ordinal.Seq.{0, 0} ℕ) (x : Ordinal.Seq.{0, 0} ℕ),
      interleaveSeq ls x = (ls 0).append (interleaveRest ls x)
  | 0, ls, _ => (Ordinal.Seq.append_empty (ls 0)).symm
  | _ + 1, _, _ => rfl

private lemma interleaveRest_cons_ne_of_pos {b : Ordinal.Seq.{0, 0} ℕ} (hb : 0 < b.len)
    {n₁ : ℕ} (ls₁ : Fin (n₁ + 1) → Ordinal.Seq.{0, 0} ℕ)
    {n : ℕ} (hn : b.get 0 hb < n) (l : Ordinal.Seq.{0, 0} ℕ)
    (r₂ : Ordinal.Seq.{0, 0} ℕ) :
    interleaveRest ls₁ (Ordinal.Seq.cons n l) ≠ b.append r₂ := by
  intro heq
  have h0b : (0 : Ordinal.{0}) < (b.append r₂).len := hb.trans_le le_self_add
  cases n₁ with
  | zero =>
    dsimp only [interleaveRest] at heq
    rw [← heq, Ordinal.Seq.len_empty] at h0b
    exact not_lt_bot h0b
  | succ k₁ =>
    dsimp only [interleaveRest] at heq
    rw [Ordinal.Seq.cons_append] at heq
    have h0L : (0 : Ordinal.{0}) <
        (Ordinal.Seq.cons n (l.append (interleaveSeq (Fin.tail ls₁) (Ordinal.Seq.cons n l)))).len :=
      by rw [Ordinal.Seq.len_cons]; exact zero_lt_one.trans_le le_self_add
    have hidx := Ordinal.Seq.get_congr heq rfl h0L h0b
    rw [Ordinal.Seq.cons_get_zero, Ordinal.Seq.append_get_left b r₂ hb] at hidx
    omega

private lemma interleaveSeq_stabilize :
    ∀ {n₁ n₂ : ℕ} (ls₁ : Fin (n₁ + 1) → Ordinal.Seq.{0, 0} ℕ)
      (ls₂ : Fin (n₂ + 1) → Ordinal.Seq.{0, 0} ℕ) {x₀ : Ordinal.Seq.{0, 0} ℕ},
      interleaveSeq ls₁ x₀ ≠ interleaveSeq ls₂ x₀ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : Ordinal.Seq.{0, 0} ℕ,
        interleaveSeq ls₁ (Ordinal.Seq.cons n l) ≠
          interleaveSeq ls₂ (Ordinal.Seq.cons n l)
  | n₁, n₂, ls₁, ls₂, x₀, hne => by
    classical
    by_cases h0 : ls₁ 0 = ls₂ 0
    · cases n₁ with
      | zero =>
        cases n₂ with
        | zero => exact False.elim (hne (by simpa using h0))
        | succ k₂ =>
          refine ⟨0, fun n _ l heq ↦ ?_⟩
          rw [interleaveSeq_eq_head_append_rest ls₁, interleaveSeq_eq_head_append_rest ls₂,
            h0] at heq
          have hrest := Ordinal.Seq.append_left_cancel heq
          dsimp only [interleaveRest] at hrest
          rw [Ordinal.Seq.cons_append] at hrest
          exact Ordinal.Seq.cons_ne_empty n _ hrest.symm
      | succ k₁ =>
        cases n₂ with
        | zero =>
          refine ⟨0, fun n _ l heq ↦ ?_⟩
          rw [interleaveSeq_eq_head_append_rest ls₁, interleaveSeq_eq_head_append_rest ls₂,
            h0] at heq
          have hrest := Ordinal.Seq.append_left_cancel heq
          dsimp only [interleaveRest] at hrest
          rw [Ordinal.Seq.cons_append] at hrest
          exact Ordinal.Seq.cons_ne_empty n _ hrest
        | succ k₂ =>
          have htail_ne : interleaveSeq (Fin.tail ls₁) x₀ ≠ interleaveSeq (Fin.tail ls₂) x₀ := by
            intro htail_eq
            apply hne
            simp only [interleaveSeq_succ, h0, htail_eq]
          obtain ⟨N, hN⟩ := interleaveSeq_stabilize (Fin.tail ls₁) (Fin.tail ls₂) htail_ne
          refine ⟨N, fun n hn l heq ↦ hN n hn l ?_⟩
          simp only [interleaveSeq_succ, h0] at heq
          exact Ordinal.Seq.append_left_cancel (Ordinal.Seq.append_left_cancel heq)
    · obtain ⟨p, a', b', ha', hb', hsplit⟩ := Ordinal.Seq.exists_common_prefix_split h0
      rcases hsplit with ⟨rfl, hb_pos⟩ | ⟨rfl, ha_pos⟩ | ⟨ha_pos, hb_pos, hget_ne⟩
      · refine ⟨b'.get 0 hb_pos + 1, fun n hn l heq ↦ ?_⟩
        rw [interleaveSeq_eq_head_append_rest ls₁, interleaveSeq_eq_head_append_rest ls₂,
          ha', hb', Ordinal.Seq.append_empty, Ordinal.Seq.append_assoc] at heq
        exact interleaveRest_cons_ne_of_pos hb_pos ls₁ (by omega) l _
          (Ordinal.Seq.append_left_cancel heq)
      · refine ⟨a'.get 0 ha_pos + 1, fun n hn l heq ↦ ?_⟩
        rw [interleaveSeq_eq_head_append_rest ls₁, interleaveSeq_eq_head_append_rest ls₂,
          ha', hb', Ordinal.Seq.append_empty, Ordinal.Seq.append_assoc] at heq
        exact interleaveRest_cons_ne_of_pos ha_pos ls₂ (by omega) l _
          (Ordinal.Seq.append_left_cancel heq).symm
      · refine ⟨0, fun n _ l heq ↦ ?_⟩
        rw [interleaveSeq_eq_head_append_rest ls₁, interleaveSeq_eq_head_append_rest ls₂,
          ha', hb', Ordinal.Seq.append_assoc, Ordinal.Seq.append_assoc] at heq
        have hsub := Ordinal.Seq.append_left_cancel heq
        have h0L : (0 : Ordinal.{0}) <
            (a'.append (interleaveRest ls₁ (Ordinal.Seq.cons n l))).len :=
          ha_pos.trans_le le_self_add
        have h0R : (0 : Ordinal.{0}) <
            (b'.append (interleaveRest ls₂ (Ordinal.Seq.cons n l))).len :=
          hb_pos.trans_le le_self_add
        have hidx := Ordinal.Seq.get_congr hsub rfl h0L h0R
        rw [Ordinal.Seq.append_get_left a' _ ha_pos,
          Ordinal.Seq.append_get_left b' _ hb_pos] at hidx
        exact hget_ne hidx

/-- Stabilization of non-valid unary $\mathcal{L}_1(M_2)$ equations along prepended elements:
if $M_2 \not\models t_1(X) = t_2(X)$, there exists $N \in \mathbb{N}$ such that
$M_2 \not\models t_1((n) \frown l) = t_2((n) \frown l)$ for all $n \ge N$ and $l \in \mathfrak{L}$.
-/
theorem equations_stabilize_modelTwo {s : ListSort}
    (t₁ t₂ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) s)
    (hne : ¬ ∀ l : modelTwoCarrier .list,
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))
        s t₁ =
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))
        s t₂) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ l : modelTwoSet,
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list []
          ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩ BVar.elimNil r)) s t₁ ≠
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list []
          ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩ BVar.elimNil r)) s t₂ := by
  push Not at hne
  obtain ⟨l₀, hl₀⟩ := hne
  cases s with
  | elem =>
    obtain ⟨a₁, ha₁⟩ := exists_const_elem_term_modelTwo t₁
    obtain ⟨a₂, ha₂⟩ := exists_const_elem_term_modelTwo t₂
    have hne_a : a₁ ≠ a₂ := by rwa [ha₁ l₀, ha₂ l₀] at hl₀
    refine ⟨0, fun n _ l heq ↦ hne_a ?_⟩
    rw [← ha₁ ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩,
      ← ha₂ ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩]
    exact heq
  | list =>
    obtain ⟨n₁, ls₁, hls₁⟩ := exists_term_decomp_modelTwo t₁
    obtain ⟨n₂, ls₂, hls₂⟩ := exists_term_decomp_modelTwo t₂
    have hseq_ne :
        interleaveSeq (fun i ↦ (ls₁ i).1) l₀.1 ≠ interleaveSeq (fun i ↦ (ls₂ i).1) l₀.1 := by
      intro hseq_eq
      apply hl₀
      apply Subtype.ext
      rw [hls₁ l₀, hls₂ l₀, hseq_eq]
    obtain ⟨N, hN⟩ := interleaveSeq_stabilize (fun i ↦ (ls₁ i).1) (fun i ↦ (ls₂ i).1) hseq_ne
    refine ⟨N, fun n hn l heq ↦ hN n hn l.1 ?_⟩
    have hval := congrArg Subtype.val heq
    rwa [hls₁ ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩,
      hls₂ ⟨Ordinal.Seq.cons n l.1, cons_mem_modelTwoSet n l.2⟩] at hval

/-- Stabilization of non-valid unary $\mathcal{L}_1(M_2)$ equations along finite suffixes of any
non-standard $\lambda \in \mathfrak{L} \setminus \mathbb{N}^*$. -/
theorem equations_stabilize_suffix_modelTwo {s : ListSort}
    (t₁ t₂ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) s)
    (hne : ¬ ∀ l : modelTwoCarrier .list,
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))
        s t₁ =
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list [] l BVar.elimNil r))
        s t₂)
    (l : modelTwoSet) (hl : ∀ w : List ℕ, l.1 ≠ Ordinal.Seq.ofList w) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list []
          ⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩ BVar.elimNil r))
        s t₁ ≠
      @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ modelTwoCarrier .list []
          ⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩ BVar.elimNil r))
        s t₂ := by
  obtain ⟨m₀, hm₀⟩ := equations_stabilize_modelTwo t₁ t₂ hne
  obtain ⟨x₀, r, hx₀, hr, hlr⟩ := exists_nonstandardN_append_of_ne_ofList l.2 hl
  obtain ⟨u, k₀, rfl⟩ := hx₀
  let q := m₀ - k₀
  let v := List.ofFn fun i : Fin q ↦ k₀ + i.val
  let w₀ := u ++ v
  let K₀ := k₀ + q
  have hx₀_eq :
      (Ordinal.Seq.ofList u).append (tailSeq k₀) =
        (Ordinal.Seq.ofList w₀).append (tailSeq K₀) := by
    dsimp only [w₀, K₀, v]
    rw [Ordinal.Seq.ofList_append, Ordinal.Seq.append_assoc, tailSeq_split]
  refine ⟨w₀.length, fun n hn ↦ ?_⟩
  let d := n - w₀.length
  have hn_eq : w₀.length + d = n := Nat.add_sub_cancel' hn
  have hle_x :
      (n : Ordinal.{0}) ≤ ((Ordinal.Seq.ofList w₀).append (tailSeq K₀)).len := by
    rw [Ordinal.Seq.len_append, Ordinal.Seq.len_ofList, len_tailSeq, Ordinal.natCast_add_omega0]
    exact (Ordinal.natCast_lt_omega0 n).le
  have hsuf_tail : (tailSeq K₀).suffix (d : Ordinal.{0}) = tailSeq (K₀ + d) := by
    conv_lhs => rw [← tailSeq_split K₀ d]
    have hlen_d :
        (Ordinal.Seq.ofList (List.ofFn fun i : Fin d ↦ K₀ + i.val)).len = (d : Ordinal.{0}) := by
      rw [Ordinal.Seq.len_ofList, List.length_ofFn]
    rw [← hlen_d, Ordinal.Seq.suffix_append_right _ _ le_rfl, Ordinal.sub_self,
      Ordinal.Seq.suffix_zero]
  have hsuf_eq :
      l.1.suffix (n : Ordinal.{0}) =
        Ordinal.Seq.cons (K₀ + d) ((tailSeq (K₀ + d + 1)).append r) := by
    rw [hlr, hx₀_eq, Ordinal.Seq.suffix_append_left _ r hle_x]
    have hle_w : (Ordinal.Seq.ofList w₀).len ≤ (n : Ordinal.{0}) := by
      rw [Ordinal.Seq.len_ofList]; exact Nat.cast_le.mpr hn
    have hsub_n : (n : Ordinal.{0}) - (Ordinal.Seq.ofList w₀).len = (d : Ordinal.{0}) := by
      rw [Ordinal.Seq.len_ofList]
      exact Ordinal.sub_eq_of_add_eq (by rw [← Nat.cast_add, hn_eq])
    rw [Ordinal.Seq.suffix_append_right _ _ hle_w, hsub_n, hsuf_tail,
      ← cons_tailSeq_succ (K₀ + d), Ordinal.Seq.cons_append]
  let l_tail : modelTwoSet :=
    ⟨(tailSeq (K₀ + d + 1)).append r, append_mem_modelTwoSet (tailSeq_mem_modelTwoSet _) hr⟩
  have hsub_eq :
      (⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩ : modelTwoSet) =
        ⟨Ordinal.Seq.cons (K₀ + d) l_tail.1, cons_mem_modelTwoSet (K₀ + d) l_tail.2⟩ :=
    Subtype.ext hsuf_eq
  rw [hsub_eq]
  exact hm₀ (K₀ + d) (by dsimp only [K₀, q]; omega) l_tail

end TermDecompAndStabilization

/-! ### 3. Quantifier-Free Formula Synchronization, Counterexample, and Big-Step Induction -/

section OpenFormulaStabilizationAndInduction

/-- Synchronization of quantifier-free $\mathcal{L}_1(M_2)$ formulas on finite suffixes of any
non-standard $\lambda \in \mathfrak{L} \setminus \mathbb{N}^*$ with singleton lists $(n)$. -/
theorem open_formula_stabilize_modelTwo
    (ψ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSBoundedFormula
      (fun _ ↦ Empty) [.list])
    (hψ : ψ.IsQF) (l : modelTwoSet) (hl : ∀ w : List ℕ, l.1 ≠ Ordinal.Seq.ofList w) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (@MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ [.list] ψ (fun _ ↦ Empty.elim)
        (BVar.cons ⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩
          BVar.elimNil) ↔
      @MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
        modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
        _ [.list] ψ (fun _ ↦ Empty.elim)
        (BVar.cons ⟨Ordinal.Seq.singleton n, singleton_mem_modelTwoSet n⟩ BVar.elimNil)) := by
  have haux :
      ∀ {Γ : List ListSort}
        (φ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSBoundedFormula (fun _ ↦ Empty) Γ),
        φ.IsQF →
        match Γ with
        | [.list] =>
          ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
            (@MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
              modelTwoCarrier wcTwoStr _ [.list] φ (fun _ ↦ Empty.elim)
              (BVar.cons ⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩
                BVar.elimNil) ↔
            @MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
              modelTwoCarrier wcTwoStr _ [.list] φ (fun _ ↦ Empty.elim)
              (BVar.cons ⟨Ordinal.Seq.singleton n, singleton_mem_modelTwoSet n⟩ BVar.elimNil))
        | _ => True := by
    classical
    intro Γ φ hφ
    induction φ with
    | @falsum Γ₀ =>
      match Γ₀ with
      | [.list] => exact ⟨0, fun _ _ ↦ Iff.rfl⟩
      | [] | .elem :: _ | .list :: _ :: _ => trivial
    | @equal Γ₀ s t₁ t₂ =>
      match Γ₀ with
      | [.list] =>
        by_cases heq : ∀ x : modelTwoCarrier .list,
            @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
              modelTwoCarrier wcTwoStr _ (wcTwoEnv x) s t₁ =
            @MSTerm.realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
              modelTwoCarrier wcTwoStr _ (wcTwoEnv x) s t₂
        · exact ⟨0, fun _ _ ↦ ⟨fun _ ↦ heq _, fun _ ↦ heq _⟩⟩
        · obtain ⟨N₁, hN₁⟩ := equations_stabilize_suffix_modelTwo t₁ t₂ heq l hl
          obtain ⟨N₂, hN₂⟩ := equations_stabilize_modelTwo t₁ t₂ heq
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          have hsng :
              (⟨Ordinal.Seq.singleton n, singleton_mem_modelTwoSet n⟩ : modelTwoSet) =
                ⟨Ordinal.Seq.cons n Ordinal.Seq.empty,
                  cons_mem_modelTwoSet n empty_mem_modelTwoSet⟩ :=
            Subtype.ext (Ordinal.Seq.cons_empty n).symm
          refine ⟨fun hL ↦ False.elim (hN₁ n ((le_max_left _ _).trans hn) hL), fun hR ↦ ?_⟩
          rw [hsng] at hR
          exact False.elim
            (hN₂ n ((le_max_right _ _).trans hn) ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩ hR)
      | [] | .elem :: _ | .list :: _ :: _ => trivial
    | @rel Γ₀ _ _ R _ =>
      match Γ₀ with
      | [.list] => cases R with | inl r => exact r.elim | inr e => exact e.elim
      | [] | .elem :: _ | .list :: _ :: _ => trivial
    | @imp Γ₀ _ _ ih₁ ih₂ =>
      rw [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at hφ
      have h1 := ih₁ hφ.1
      have h2 := ih₂ hφ.2
      match Γ₀ with
      | [.list] =>
        obtain ⟨n₁, hn₁⟩ := h1
        obtain ⟨n₂, hn₂⟩ := h2
        refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
        simp only [MSBoundedFormula.realize_imp]
        exact imp_congr (hn₁ n ((le_max_left _ _).trans hn))
          (hn₂ n ((le_max_right _ _).trans hn))
      | [] | .elem :: _ | .list :: _ :: _ => trivial
    | all s _ => exact absurd hφ (MSBoundedFormula.not_all_isQF s _)
  exact haux ψ hψ

/-- Genuine-carrier counterexample showing `open_formula_stabilize_modelTwo` fails when the
non-standardness hypothesis on $\lambda$ is omitted: for standard
$\lambda = \mathsf{nil}^{M_2}$ (`listNilVal lhomBaseAppend modelTwoCarrier`) and quantifier-free
$\psi(X) := (X = \mathsf{nil})$, $\lambda \uparrow n = \varepsilon$ satisfies $\psi$ for every $n$
while $(n) \neq \varepsilon$ never satisfies $\psi$. -/
theorem exists_counterexample_open_formula_stabilize_standard :
    ∃ ψ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSBoundedFormula
        (fun _ ↦ Empty) [.list],
      ψ = MSBoundedFormula.equal (.var (.inr .zero))
        (nilTerm ((listAppendLang.lhomWithConstants (fun r ↦ modelTwoCarrier r)).comp
          lhomBaseAppend)) ∧
      ψ.IsQF ∧
      ¬ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (@MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
          modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
          _ [.list] ψ (fun _ ↦ Empty.elim)
          (BVar.cons ⟨(listNilVal lhomBaseAppend modelTwoCarrier).1.suffix (n : Ordinal.{0}),
            suffix_natCast_mem_modelTwoSet (listNilVal lhomBaseAppend modelTwoCarrier).2 n⟩
            BVar.elimNil) ↔
        @MSBoundedFormula.Realize _ (listAppendLang[[fun r ↦ modelTwoCarrier r]])
          modelTwoCarrier (MSStructure.withConstants (L := listAppendLang) (fun _ x ↦ x))
          _ [.list] ψ (fun _ ↦ Empty.elim)
          (BVar.cons ⟨Ordinal.Seq.singleton n, singleton_mem_modelTwoSet n⟩ BVar.elimNil)) := by
  let _ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSStructure modelTwoCarrier := wcTwoStr
  have _ : (listAppendLang.lhomWithConstants (fun r ↦ modelTwoCarrier r)).IsExpansionOn
      modelTwoCarrier := LHom.isExpansionOn_withConstants (L := listAppendLang) (fun _ x ↦ x)
  let ψ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSBoundedFormula
      (fun _ ↦ Empty) [.list] :=
    MSBoundedFormula.equal (.var (.inr .zero))
      (nilTerm ((listAppendLang.lhomWithConstants (fun r ↦ modelTwoCarrier r)).comp
        lhomBaseAppend))
  refine ⟨ψ, rfl, rfl, ?_⟩
  rintro ⟨n₀, hn₀⟩
  have hiff := hn₀ n₀ le_rfl
  simp only [ψ, MSBoundedFormula.realize_equal, realize_nilTerm, listNilVal_comp,
    listNilVal_modelTwo, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero] at hiff
  have hL :
      (⟨Ordinal.Seq.empty.suffix (n₀ : Ordinal.{0}),
        suffix_natCast_mem_modelTwoSet empty_mem_modelTwoSet n₀⟩ : modelTwoSet) =
        ⟨Ordinal.Seq.empty, empty_mem_modelTwoSet⟩ :=
    Subtype.ext (Ordinal.Seq.suffix_of_le Ordinal.Seq.empty bot_le)
  have hR := hiff.mp hL
  exact Ordinal.Seq.singleton_ne_empty n₀ (congrArg Subtype.val hR)

private lemma realize_ofList_of_bigStep_modelTwo {m : ℕ} (hm : 1 ≤ m)
    (P : modelTwoCarrier .list → Prop)
    (hbase : ∀ (k : Fin m) (as : Fin k.val → ULift.{1} ℕ),
      P ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append Ordinal.Seq.empty,
        ofList_append_mem_modelTwoSet _ empty_mem_modelTwoSet⟩)
    (hstep : ∀ (l : modelTwoCarrier .list) (as : Fin m → ULift.{1} ℕ), P l →
      P ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1,
        ofList_append_mem_modelTwoSet _ l.2⟩) :
    ∀ w : List ℕ, P ⟨Ordinal.Seq.ofList w, ofList_mem_modelTwoSet w⟩ := by
  intro w
  suffices hN : ∀ n : ℕ, ∀ w : List ℕ, w.length = n →
      P ⟨Ordinal.Seq.ofList w, ofList_mem_modelTwoSet w⟩ from hN w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn
    subst hn
    by_cases hlt : w.length < m
    · have h0 := hbase ⟨w.length, hlt⟩ (fun i ↦ ULift.up.{1} w[i.val])
      have hfn : List.ofFn (fun i : Fin w.length ↦ (ULift.up.{1} w[i.val]).down) = w :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have heq :
          (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin w.length ↦
              (ULift.up.{1} w[i.val]).down)).append Ordinal.Seq.empty,
            ofList_append_mem_modelTwoSet _ empty_mem_modelTwoSet⟩ : modelTwoCarrier .list) =
            ⟨Ordinal.Seq.ofList w, ofList_mem_modelTwoSet w⟩ :=
        Subtype.ext (by simp [hfn])
      exact heq ▸ h0
    · have hmle : m ≤ w.length := le_of_not_gt hlt
      have hdrop : (w.drop m).length < w.length := by rw [List.length_drop]; omega
      have hid := ih (w.drop m).length hdrop (w.drop m) rfl
      let as : Fin m → ULift.{1} ℕ :=
        fun i ↦ ULift.up (w[i.val]'(lt_of_lt_of_le i.isLt hmle))
      have hstep1 := hstep ⟨Ordinal.Seq.ofList (w.drop m), ofList_mem_modelTwoSet _⟩ as hid
      have htake : List.ofFn (fun i : Fin m ↦ (as i).down) = w.take m :=
        List.ext_getElem (by simp [hmle]) fun _ _ _ ↦ by simp [as]
      have heq :
          (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ (as i).down)).append
              (Ordinal.Seq.ofList (w.drop m)),
            ofList_append_mem_modelTwoSet _ (ofList_mem_modelTwoSet _)⟩ : modelTwoCarrier .list) =
            ⟨Ordinal.Seq.ofList w, ofList_mem_modelTwoSet w⟩ := by
        apply Subtype.ext
        change (Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ (as i).down)).append
          (Ordinal.Seq.ofList (w.drop m)) = Ordinal.Seq.ofList w
        rw [htake, ← Ordinal.Seq.ofList_append, List.take_append_drop]
      exact heq ▸ hstep1

private lemma suffix_natCast_eq_ofList_append {s : Ordinal.Seq.{0, 0} ℕ}
    (hω : Ordinal.omega0 ≤ s.len) (k : ℕ) :
    ∀ m : ℕ,
      s.suffix (k : Ordinal.{0}) =
        (Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦
          s.get ((k + i.val : ℕ) : Ordinal.{0})
            ((Ordinal.natCast_lt_omega0 _).trans_le hω))).append
          (s.suffix (((k + m : ℕ) : Ordinal.{0})))
  | 0 => by simp
  | m + 1 => by
    have hk : (k : Ordinal.{0}) < s.len := (Ordinal.natCast_lt_omega0 k).trans_le hω
    have hpos : 0 < (s.suffix (k : Ordinal.{0})).len := by
      rw [Ordinal.Seq.len_suffix, Ordinal.lt_sub, add_zero]; exact hk
    have h1 := seq_eq_cons_get_zero_suffix_one (s.suffix (k : Ordinal.{0})) hpos
    have hhead : (s.suffix (k : Ordinal.{0})).get 0 hpos = s.get (k : Ordinal.{0}) hk := by
      rw [Ordinal.Seq.suffix_get]
      exact Ordinal.Seq.get_congr rfl (add_zero _) _ hk
    have htail :
        (s.suffix (k : Ordinal.{0})).suffix 1 = s.suffix (((k + 1 : ℕ) : Ordinal.{0})) := by
      rw [Ordinal.Seq.suffix_add, Nat.cast_add_one]
    rw [hhead, htail] at h1
    rw [h1, suffix_natCast_eq_ofList_append hω (k + 1) m, List.ofFn_succ,
      Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have hfn :
        (List.ofFn fun i : Fin m ↦
            s.get ((k + 1 + i.val : ℕ) : Ordinal.{0})
              ((Ordinal.natCast_lt_omega0 _).trans_le hω)) =
          List.ofFn fun i : Fin m ↦
            s.get ((k + (i.val + 1) : ℕ) : Ordinal.{0})
              ((Ordinal.natCast_lt_omega0 _).trans_le hω) :=
      congrArg List.ofFn (funext fun i ↦
        Ordinal.Seq.get_congr rfl (congrArg Nat.cast (by omega)) _ _)
    have hsuf_add :
        s.suffix (((k + 1 + m : ℕ) : Ordinal.{0})) =
          s.suffix (((k + (m + 1) : ℕ) : Ordinal.{0})) :=
      congrArg (fun n : ℕ ↦ s.suffix (n : Ordinal.{0})) (by omega)
    rw [hfn, hsuf_add]

/-- For every $m \ge 1$, $M_2$ satisfies quantifier-free $m$-step list induction over
$\mathcal{L}_1$. -/
theorem modelTwoCarrier_models_bigStepInductionSchema (m : ℕ) (hm : 1 ≤ m) :
    modelTwoCarrier ⊨
      listBigStepInductionSchema lhomBaseAppend m (openFormulas listAppendLang) := by
  rw [models_listBigStepInductionSchema_open_iff_constants]
  intro ψ hψ
  let _ : (listAppendLang[[fun r ↦ modelTwoCarrier r]]).MSStructure modelTwoCarrier := wcTwoStr
  have _ : (listAppendLang.lhomWithConstants (fun r ↦ modelTwoCarrier r)).IsExpansionOn
      modelTwoCarrier := LHom.isExpansionOn_withConstants (L := listAppendLang) (fun _ x ↦ x)
  rw [MSSentence.realize_iff, realize_listBigStepInductionAxiom_iff]
  simp only [listNilVal_comp, listConsVal_comp, listNilVal_modelTwo, consMultVal_modelTwo]
  rintro ⟨hbase, hstep⟩
  let P (l : modelTwoCarrier .list) : Prop :=
    ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil)
  change ∀ l : modelTwoCarrier .list, P l
  have hstd := realize_ofList_of_bigStep_modelTwo hm P hbase hstep
  intro l
  classical
  by_cases hstd_l : ∃ w : List ℕ, l.1 = Ordinal.Seq.ofList w
  · obtain ⟨w, hw⟩ := hstd_l
    exact (Subtype.ext hw : l = ⟨Ordinal.Seq.ofList w, ofList_mem_modelTwoSet w⟩) ▸ hstd w
  · push Not at hstd_l
    obtain ⟨n₀, hn₀⟩ := open_formula_stabilize_modelTwo ψ hψ l hstd_l
    have hsuf : ∀ n : ℕ, n₀ ≤ n →
        P ⟨l.1.suffix (n : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 n⟩ := by
      intro n hn
      have hsng :
          (⟨Ordinal.Seq.singleton n, singleton_mem_modelTwoSet n⟩ : modelTwoCarrier .list) =
            ⟨Ordinal.Seq.ofList [n], ofList_mem_modelTwoSet [n]⟩ :=
        Subtype.ext (by simp)
      exact (hn₀ n hn).mpr (hsng ▸ hstd [n])
    obtain ⟨x₀, r, hx₀, _, hlr⟩ := exists_nonstandardN_append_of_ne_ofList l.2 hstd_l
    have hω : Ordinal.omega0 ≤ l.1.len := by
      rw [hlr, Ordinal.Seq.len_append, len_eq_omega0_of_mem_NonstandardN hx₀]
      exact le_self_add
    have hback : ∀ d : ℕ, d ≤ n₀ + m →
        P ⟨l.1.suffix (((n₀ + m - d : ℕ) : Ordinal.{0})),
          suffix_natCast_mem_modelTwoSet l.2 (n₀ + m - d)⟩ := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd_le
        by_cases hdm : d ≤ m
        · exact hsuf (n₀ + m - d) (by omega)
        · have hm_lt : m < d := not_le.mp hdm
          let k := n₀ + m - d
          have hk_add : n₀ + m - (d - m) = k + m := by dsimp only [k]; omega
          have ih_prev := ih (d - m) (by omega) (by omega)
          rw [hk_add] at ih_prev
          let as : Fin m → ULift.{1} ℕ := fun i ↦
            ULift.up (l.1.get ((k + i.val : ℕ) : Ordinal.{0})
              ((Ordinal.natCast_lt_omega0 _).trans_le hω))
          have hstep1 := hstep
            ⟨l.1.suffix (((k + m : ℕ) : Ordinal.{0})),
              suffix_natCast_mem_modelTwoSet l.2 (k + m)⟩
            as ih_prev
          have heq :
              (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ (as i).down)).append
                  (l.1.suffix (((k + m : ℕ) : Ordinal.{0}))),
                ofList_append_mem_modelTwoSet _
                  (suffix_natCast_mem_modelTwoSet l.2 (k + m))⟩ : modelTwoCarrier .list) =
                ⟨l.1.suffix (k : Ordinal.{0}), suffix_natCast_mem_modelTwoSet l.2 k⟩ :=
            Subtype.ext (suffix_natCast_eq_ofList_append hω k m).symm
          exact heq ▸ hstep1
    have hzero := hback (n₀ + m) le_rfl
    have heq_l :
        (⟨l.1.suffix (((n₀ + m - (n₀ + m) : ℕ) : Ordinal.{0})),
          suffix_natCast_mem_modelTwoSet l.2 (n₀ + m - (n₀ + m))⟩ : modelTwoCarrier .list) = l := by
      apply Subtype.ext
      simp
    exact heq_l ▸ hzero

end OpenFormulaStabilizationAndInduction

/-! ### 4. Unprovability of Right Cancellation, Multivariate Conjecture, and Right Decomposition -/

section UnprovabilityAndConjecture

/-- $M_2$ falsifies left-identity right cancellation $\forall X\, \forall Y\,
(Y \frown X = X \to Y = \mathsf{nil})$, witnessed by $Y = N_0$ and $X = N_0^\omega$. -/
theorem not_models_leftIdRightCancelSentence :
    ¬ (modelTwoCarrier ⊨ leftIdRightCancelSentence) := by
  rw [realize_leftIdRightCancelSentence_iff]
  intro h
  let l₁ : modelTwoSet :=
    ⟨(tailSeq 0).repeat Ordinal.omega0, repeat_omega0_tailSeq_mem_modelTwoSet 0⟩
  let l₂ : modelTwoSet := ⟨tailSeq 0, tailSeq_mem_modelTwoSet 0⟩
  have heq : listAppendVal modelTwoCarrier l₂ l₁ = l₁ :=
    Subtype.ext (Ordinal.Seq.append_repeat_omega0 (tailSeq 0))
  have hl₂ := congrArg (fun x : modelTwoSet ↦ x.1.len) (h l₁ l₂ heq)
  simp only [l₂, listNilVal_modelTwo, len_tailSeq, Ordinal.Seq.len_empty] at hl₂
  exact Ordinal.omega0_pos.ne' hl₂

/-- $M_2$ falsifies general right cancellation $\forall X\, \forall Y\, \forall Z\,
(Y \frown X = Z \frown X \to Y = Z)$. -/
theorem not_models_rightCancelSentence :
    ¬ (modelTwoCarrier ⊨ rightCancelSentence) := by
  rw [realize_rightCancelSentence_iff]
  intro h
  let l₁ : modelTwoSet :=
    ⟨(tailSeq 0).repeat Ordinal.omega0, repeat_omega0_tailSeq_mem_modelTwoSet 0⟩
  let l₂ : modelTwoSet := ⟨tailSeq 0, tailSeq_mem_modelTwoSet 0⟩
  let l₃ : modelTwoSet := listNilVal lhomBaseAppend modelTwoCarrier
  have heq : listAppendVal modelTwoCarrier l₂ l₁ = listAppendVal modelTwoCarrier l₃ l₁ := by
    apply Subtype.ext
    change (tailSeq 0).append ((tailSeq 0).repeat Ordinal.omega0) =
      Ordinal.Seq.empty.append ((tailSeq 0).repeat Ordinal.omega0)
    rw [Ordinal.Seq.append_repeat_omega0, Ordinal.Seq.empty_append]
  have hl₂ := congrArg (fun x : modelTwoSet ↦ x.1.len) (h l₁ l₂ l₃ heq)
  simp only [l₂, l₃, listNilVal_modelTwo, len_tailSeq, Ordinal.Seq.len_empty] at hl₂
  exact Ordinal.omega0_pos.ne' hl₂

private lemma modelTwoCarrier_models_theory_and_all_bigStep :
    modelTwoCarrier ⊨
      (theoryListAppend ∪
        ⋃ m : ℕ, listBigStepInductionSchema lhomBaseAppend (m + 1)
          (openFormulas listAppendLang)) := by
  rw [MSTheory.models_union]
  refine ⟨modelTwoCarrier_models_theoryListAppend, fun σ hσ ↦ ?_⟩
  simp only [Set.mem_iUnion] at hσ
  obtain ⟨m, hmσ⟩ := hσ
  exact modelTwoCarrier_models_bigStepInductionSchema (m + 1) (Nat.le_add_left 1 m) σ hmσ

/-- Main unprovability theorem of Section 4 (`arXiv:2305.08682`): $T_1$ together with
quantifier-free $(m + 1)$-step list induction for all $m \in \mathbb{N}$ does not prove
$Y \frown X = X \to Y = \mathsf{nil}$. -/
theorem not_hilbertProves_leftIdRightCancelSentence :
    ¬ (theoryListAppend ∪
        ⋃ m : ℕ, listBigStepInductionSchema lhomBaseAppend (m + 1)
          (openFormulas listAppendLang)).HilbertProves
      leftIdRightCancelSentence := by
  intro hprov
  exact not_models_leftIdRightCancelSentence
    (hprov.sound modelTwoCarrier modelTwoCarrier_models_theory_and_all_bigStep BVar.elimNil)

/-- $T_1$ together with quantifier-free $(m + 1)$-step list induction for all $m \in \mathbb{N}$
does not prove right cancellation $Y \frown X = Z \frown X \to Y = Z$. -/
theorem not_hilbertProves_rightCancelSentence :
    ¬ (theoryListAppend ∪
        ⋃ m : ℕ, listBigStepInductionSchema lhomBaseAppend (m + 1)
          (openFormulas listAppendLang)).HilbertProves
      rightCancelSentence := by
  intro hprov
  exact not_models_rightCancelSentence
    (hprov.sound modelTwoCarrier modelTwoCarrier_models_theory_and_all_bigStep BVar.elimNil)

/-- Conjecture that $T_1$ augmented with multivariate heterogeneous quantifier-free big-step list
induction does not prove right cancellation $Y \frown X = Z \frown X \to Y = Z$. -/
def multivarBigStepRightCancelConjecture : Prop :=
  ¬ (theoryListAppend ∪
      listMultivarBigStepSchema lhomBaseAppend (openFormulas listAppendLang)).HilbertProves
    rightCancelSentence

/-- Definitional unfolding of `multivarBigStepRightCancelConjecture`. -/
lemma multivarBigStepRightCancelConjecture_def :
    multivarBigStepRightCancelConjecture =
      ¬ (theoryListAppend ∪
          listMultivarBigStepSchema lhomBaseAppend (openFormulas listAppendLang)).HilbertProves
        rightCancelSentence := by
  rfl

/-- Equivalence characterization of `multivarBigStepRightCancelConjecture`. -/
@[simp, grind =]
theorem multivarBigStepRightCancelConjecture_iff :
    multivarBigStepRightCancelConjecture ↔
      ¬ (theoryListAppend ∪
          listMultivarBigStepSchema lhomBaseAppend (openFormulas listAppendLang)).HilbertProves
        rightCancelSentence := Iff.rfl

/-- $M_2$ falsifies right decomposition
$\forall X\, (X = \mathsf{nil} \vee \exists x'\, \exists X'\, X = X' \frown \mathrm{cons}(x',
\mathsf{nil}))$, witnessed by $X = N_0$ of limit length $\omega$. -/
theorem not_models_rightDecompSentence :
    ¬ (modelTwoCarrier ⊨ rightDecompSentence) := by
  rw [realize_rightDecompSentence_iff]
  intro h
  rcases h ⟨tailSeq 0, tailSeq_mem_modelTwoSet 0⟩ with hnil | ⟨a, l', hdecomp⟩
  · have hlen := congrArg (fun x : modelTwoSet ↦ x.1.len) hnil
    simp only [listNilVal_modelTwo, len_tailSeq, Ordinal.Seq.len_empty] at hlen
    exact Ordinal.omega0_pos.ne' hlen
  · have hlen := congrArg (fun x : modelTwoSet ↦ x.1.len) hdecomp
    simp only [listAppendVal_modelTwo, listConsVal_modelTwo, listNilVal_modelTwo, len_tailSeq,
      Ordinal.Seq.len_append, Ordinal.Seq.len_cons, Ordinal.Seq.len_empty, add_zero] at hlen
    rcases lt_or_ge l'.1.len Ordinal.omega0 with hlt | hge
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
      have hlt' : l'.1.len + 1 < Ordinal.omega0 := by
        rw [hn, ← Nat.cast_add_one]
        exact Ordinal.natCast_lt_omega0 (n + 1)
      exact hlt'.ne hlen.symm
    · have hgt : Ordinal.omega0 < l'.1.len + 1 :=
        hge.trans_lt ((lt_add_iff_pos_right l'.1.len).mpr zero_lt_one)
      exact hgt.ne' hlen.symm

/-- $T_1$ together with quantifier-free $m$-step list induction for all $m \ge 1$ does not prove
right decomposition of lists. -/
theorem not_hilbertProves_rightDecompSentence :
    ¬ (theoryListAppend ∪
        ⋃ m ≥ 1, listBigStepInductionSchema lhomBaseAppend m
          (openFormulas listAppendLang)).HilbertProves
      rightDecompSentence := by
  intro hprov
  have hmod : modelTwoCarrier ⊨
      (theoryListAppend ∪
        ⋃ m ≥ 1, listBigStepInductionSchema lhomBaseAppend m
          (openFormulas listAppendLang)) := by
    rw [MSTheory.models_union]
    refine ⟨modelTwoCarrier_models_theoryListAppend, fun σ hσ ↦ ?_⟩
    simp only [Set.mem_iUnion, exists_prop] at hσ
    obtain ⟨m, hm, hmσ⟩ := hσ
    exact modelTwoCarrier_models_bigStepInductionSchema m hm σ hmσ
  exact not_models_rightDecompSentence (hprov.sound modelTwoCarrier hmod BVar.elimNil)

end UnprovabilityAndConjecture

end Papers.arxiv_2305_08682
