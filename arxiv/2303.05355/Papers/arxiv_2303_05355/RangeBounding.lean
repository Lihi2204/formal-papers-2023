module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.BaireContinuity
public import Papers.arxiv_2303_05355.Introduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Range Characteristic and Bounding Functionals for Type-1 Functions

This module formalizes all definitions and propositions of Section 3 ("Bounding calculations of
type 1 functions") of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order reverse
mathematics* (`main.tex`, `arXiv:2303.05355v1`, lines 330–476):

1. **Range characteristic and bounding predicates ($\rho$ and $\beta$)**: `IsRangeChar` (second
   order, pairing with `IsRangeBound` from `Introduction`) together with the finite-type
   counterparts `IsRangeChar1` and `IsRangeBound1`.
2. **Pointwise second-order equivalence (`Proposition \ref{prop:trans1}`)**: in $\mathsf{RCA}_0^*$
   and $\mathsf{RCA}_0$, for every coded function $f : M_0 \to M_0$, the existence of a coded range
   characteristic function $\rho(f, g)$ is equivalent to the existence of a coded range-bounding
   function $\beta(f, h)$ (`exists_isRangeChar_iff_exists_isRangeBound_of_rca0Star`,
   `exists_isRangeChar_iff_exists_isRangeBound`).
3. **Sequential second-order equivalence**: in $\mathsf{RCA}_0^*$ and $\mathsf{RCA}_0$, for every
   coded sequence $f_i(n) = F(\langle i, n \rangle)$, the existence of a coded sequence of range
   characteristic functions is equivalent to the existence of a coded sequence of range-bounding
   functions (`exists_seq_isRangeChar_iff_exists_seq_isRangeBound_of_rca0Star`,
   `exists_seq_isRangeChar_iff_exists_seq_isRangeBound`).
4. **Uniform $\beta \to \rho$ translation in $\mathsf{RCA}_0^\omega$**: there exists a type-$2$
   translating functional $T_{\beta \to \rho}$ converting any range-bounding function for $f$ into a
   range characteristic function for $f$ (`boundToCharTranslator`,
   `isRangeChar1_boundToCharTranslator`, `exists_boundToCharTranslator`).
5. **Reversal of uniform $\rho \to \beta$ translation to $(\exists^2)$**: over
   $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to the existence of a type-$2$
   translating functional $T_{\rho \to \beta}$ converting range characteristic functions into
   range-bounding functions, proved via $\varepsilon$-$\delta$ discontinuity on interleaved inputs
   $\langle f(0), g(0), f(1), g(1), \dots \rangle$
   (`modelsExists2_iff_exists_charToBoundTranslator`).

## Main declarations

- `IsRangeChar`, `isRangeChar_def`, `isRangeChar_iff`, `IsRangeChar1`, `isRangeChar1_def`,
  `isRangeChar1_iff`, `IsRangeBound1`, `isRangeBound1_def`, `isRangeBound1_iff`.
- `exists_isRangeBound_of_isRangeChar`, `exists_isRangeChar_of_isRangeBound`,
  `exists_isRangeChar_iff_exists_isRangeBound_of_rca0Star`,
  `exists_isRangeChar_iff_exists_isRangeBound`.
- `exists_seq_isRangeBound_of_isRangeChar`, `exists_seq_isRangeChar_of_isRangeBound`,
  `exists_seq_isRangeChar_iff_exists_seq_isRangeBound_of_rca0Star`,
  `exists_seq_isRangeChar_iff_exists_seq_isRangeBound`.
- `boundToCharTranslator`, `isRangeChar1_boundToCharTranslator`, `exists_boundToCharTranslator`.
- `exists_charToBoundTranslator_of_modelsExists2`,
  `modelsExists2_of_exists_charToBoundTranslator`,
  `modelsExists2_iff_exists_charToBoundTranslator`.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 3):
  - Formula $\rho(f, g)$ (lines 334–336): `IsRangeChar`, `IsRangeChar1`.
  - Formula $\beta(f, g)$ (lines 338–342): `IsRangeBound`, `IsRangeBound1`.
  - `Proposition \ref{prop:trans1}` (lines 347–367):
    `exists_isRangeChar_iff_exists_isRangeBound_of_rca0Star`,
    `exists_isRangeChar_iff_exists_isRangeBound`.
  - `Proposition` (lines 372–398):
    `exists_seq_isRangeChar_iff_exists_seq_isRangeBound_of_rca0Star`,
    `exists_seq_isRangeChar_iff_exists_seq_isRangeBound`.
  - `Proposition` (lines 411–431): `boundToCharTranslator`, `isRangeChar1_boundToCharTranslator`,
    `exists_boundToCharTranslator`.
  - `Proposition` (`\ref{K4.4.1}`–`\ref{K4.4.2}`, lines 434–465):
    `modelsExists2_iff_exists_charToBoundTranslator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

open scoped SimpleType
open TypeStructure

section RangePredicates

/-- Range-characteristic predicate $\rho(f, g)$: $n$ lies in the range of $f$ if and only if
$g(n) > 0$. -/
@[expose] def IsRangeChar {M₀ : Type*} [Zero M₀] [LT M₀] (f g : M₀ → M₀) : Prop :=
  ∀ n : M₀, (∃ m : M₀, f m = n) ↔ 0 < g n

/-- Definitional unfolding of `IsRangeChar`. -/
theorem isRangeChar_def {M₀ : Type*} [Zero M₀] [LT M₀] (f g : M₀ → M₀) :
    IsRangeChar f g = (∀ n : M₀, (∃ m : M₀, f m = n) ↔ 0 < g n) := rfl

@[simp, grind =]
theorem isRangeChar_iff {M₀ : Type*} [Zero M₀] [LT M₀] {f g : M₀ → M₀} :
    IsRangeChar f g ↔ ∀ n : M₀, (∃ m : M₀, f m = n) ↔ 0 < g n := Iff.rfl

/-- Higher-order range-characteristic predicate $\rho(f, g)$ for type-$1$ elements in `M`. -/
@[expose] def IsRangeChar1 (M : TypeStructure) (f g : M.carrier (.base ⇒ .base)) : Prop :=
  IsRangeChar (M.evalNat1 f) (M.evalNat1 g)

/-- Definitional unfolding of `IsRangeChar1`. -/
theorem isRangeChar1_def (M : TypeStructure) (f g : M.carrier (.base ⇒ .base)) :
    IsRangeChar1 M f g = IsRangeChar (M.evalNat1 f) (M.evalNat1 g) := rfl

@[simp, grind =]
theorem isRangeChar1_iff {M : TypeStructure} {f g : M.carrier (.base ⇒ .base)} :
    IsRangeChar1 M f g ↔
      ∀ n : M.natCarrier, (∃ m : M.natCarrier, M.evalNat1 f m = n) ↔ 0 < M.evalNat1 g n := Iff.rfl

/-- Higher-order range-bounding predicate $\beta(f, g)$ for type-$1$ elements in `M`. -/
@[expose] def IsRangeBound1 (M : TypeStructure) (f g : M.carrier (.base ⇒ .base)) : Prop :=
  IsRangeBound (M.evalNat1 f) (M.evalNat1 g)

/-- Definitional unfolding of `IsRangeBound1`. -/
theorem isRangeBound1_def (M : TypeStructure) (f g : M.carrier (.base ⇒ .base)) :
    IsRangeBound1 M f g = IsRangeBound (M.evalNat1 f) (M.evalNat1 g) := rfl

@[simp, grind =]
theorem isRangeBound1_iff {M : TypeStructure} {f g : M.carrier (.base ⇒ .base)} :
    IsRangeBound1 M f g ↔
      ∀ n : M.natCarrier,
        (∃ m : M.natCarrier, M.evalNat1 f m = n) ↔
          ∃ t ≤ M.evalNat1 g n, M.evalNat1 f t = n := Iff.rfl

end RangePredicates

section SecondOrderTranslations

private def fv {n : ℕ} (i : ℕ) (h : i < n := by omega) : L2Term n := .var ⟨i, h⟩

private theorem eval_fv {M₀ : Type*} [ExpArith M₀] {n : ℕ} (i : ℕ) (h : i < n)
    (v : Fin n → M₀) : (fv i h).eval v = v ⟨i, h⟩ := rfl

private theorem snoc_mk_lt {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {i : ℕ}
    {h : i < m + 1} (hi : i < m) : Fin.snoc (α := fun _ ↦ α) v x ⟨i, h⟩ = v ⟨i, hi⟩ := by
  have heq : (⟨i, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
  rw [heq, Fin.snoc_castSucc]

private theorem snoc_mk_last {α : Type*} {m : ℕ} (v : Fin m → α) (x : α) {h : m < m + 1} :
    Fin.snoc (α := fun _ ↦ α) v x ⟨m, h⟩ = x := by
  have heq : (⟨m, h⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [heq, Fin.snoc_last]

private def map₂ {n : ℕ} (a b : Fin n) : Fin 2 → Fin n
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private theorem map₂_0 {n : ℕ} (a b : Fin n) {h : 0 < 2} : map₂ a b ⟨0, h⟩ = a := rfl
private theorem map₂_1 {n : ℕ} (a b : Fin n) {h : 1 < 2} : map₂ a b ⟨1, h⟩ = b := rfl

private theorem mPair_graph_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (f : M₀ → M₀) (x y : M₀) :
    ExpArith.mPair x y ∈ {p : M₀ | ∃ a : M₀, p = ExpArith.mPair a (f a)} ↔ f x = y := by
  rw [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 ha; rfl,
    fun h ↦ ⟨x, by rw [h]⟩⟩

private theorem mPair_le_bound {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (x y : M₀) :
    ExpArith.mPair x y ≤ (x + y) * (x + y + 1) + y := by
  rw [ExpArith.mPair_def]
  have h2 : (0 : M₀) < 2 := by
    rw [← one_add_one_eq_two]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one 1)
  exact add_le_add (ExpArith.divM_le hI0 h2) le_rfl

/-- $\Sigma^0_0$ formula expressing $F(\langle t_i, t_x \rangle) = t_y$ via set parameter $j$
representing the graph of $F$. -/
private def appPairEqF {m k : ℕ} (j : Fin k) (ti tx ty : L2Term m) : L2Formula m k :=
  let sumIX := L2Term.add ti tx
  let bnd := L2Term.add (.mul sumIX (.add sumIX .one)) tx
  L2Formula.bdExLe bnd
    (.and (ExpArith.mPairEqFormula ti.lift tx.lift (.var (Fin.last m)))
      (ExpArith.mPairMemFormula j (.var (Fin.last m)) ty.lift))

private theorem isSigma0_appPairEqF {m k : ℕ} (j : Fin k) (ti tx ty : L2Term m) :
    (appPairEqF j ti tx ty).IsSigma0 :=
  .bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
    (ExpArith.isSigma0_mPairMemFormula _ _ _))

private theorem holds_appPairEqF_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {m k : ℕ} (j : Fin k) (ti tx ty : L2Term m)
    (v : Fin m → M₀) (S : Fin k → Set M₀) (F : M₀ → M₀)
    (hF : S j = {p : M₀ | ∃ a : M₀, p = ExpArith.mPair a (F a)}) :
    (appPairEqF j ti tx ty).Holds v S ↔
      F (ExpArith.mPair (ti.eval v) (tx.eval v)) = ty.eval v := by
  simp only [appPairEqF, L2Formula.holds_bdExLe, L2Formula.holds_and,
    ExpArith.holds_mPairEqFormula_iff hI0, ExpArith.holds_mPairMemFormula_iff hI0]
  set i := ti.eval v
  set x := tx.eval v
  set y := ty.eval v
  have hbnd : (L2Term.add (L2Term.mul (L2Term.add ti tx) (L2Term.add (L2Term.add ti tx) .one))
      tx).eval v = (i + x) * (i + x + 1) + x := rfl
  rw [hbnd]
  refine ⟨fun ⟨q, _, hq, hmem⟩ ↦ ?_, fun hFeq ↦ ⟨ExpArith.mPair i x, mPair_le_bound hI0 i x, ?_⟩⟩
  · rw [L2Term.eval_lift, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last] at hq
    rw [L2Term.eval_var, Fin.snoc_last, L2Term.eval_lift, hF, ← hq, mPair_graph_iff hI0] at hmem
    exact hmem
  · rw [L2Term.eval_lift, L2Term.eval_lift, L2Term.eval_var, Fin.snoc_last, L2Term.eval_lift,
      hF, mPair_graph_iff hI0]
    exact ⟨rfl, hFeq⟩

/-- In $\mathsf{RCA}_0^*$, a coded range characteristic function $g$ for $f$ yields the coded
range-bounding function $h(n) = (\mu t)(g(n) = 0 \lor f(t) = n)$. -/
theorem exists_isRangeBound_of_isRangeChar {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0Star M₀ 𝒮) {f g : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f)
    (hg : IsCodedFun M₀ 𝒮 g) (hchar : IsRangeChar f g) :
    ∃ h : M₀ → M₀, IsCodedFun M₀ 𝒮 h ∧ IsRangeBound f h := by
  classical
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1
  let Gf := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (f x)}
  let Gg := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (g x)}
  have hS : ∀ j : Fin 2, (![Gf, Gg] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hf; exact hg]
  let θ : L2Formula 2 2 :=
    (ExpArith.mPairMemFormula 1 (fv 0) .zero).or (ExpArith.mPairMemFormula 0 (fv 1) (fv 0))
  have hθ_sig0 : θ.IsSigma0 :=
    .or (ExpArith.isSigma0_mPairMemFormula _ _ _) (ExpArith.isSigma0_mPairMemFormula _ _ _)
  have hθ_iff : ∀ n t : M₀,
      θ.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![Gf, Gg] ↔ g n = 0 ∨ f t = n := fun n t ↦ by
    simp only [θ, L2Formula.holds_or, ExpArith.holds_mPairMemFormula_iff hI0, eval_fv,
      L2Term.eval_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    have h0 : (![Gf, Gg] : Fin 2 → Set M₀) 0 = Gf := rfl
    have h1 : (![Gf, Gg] : Fin 2 → Set M₀) 1 = Gg := rfl
    rw [h0, h1, mPair_graph_iff hI0, mPair_graph_iff hI0]
  let gr : L2Formula 2 2 := θ.and
    (L2Formula.bdAllLt (fv 1) (θ.renameVars (map₂ ⟨0, by omega⟩ ⟨2, by omega⟩)).not)
  have hgr_iff : ∀ n t : M₀,
      gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![Gf, Gg] ↔
        (g n = 0 ∨ f t = n) ∧ ∀ s < t, ¬ (g n = 0 ∨ f s = n) := fun n t ↦ by
    have hvec (s : M₀) : (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) t) s ∘
        map₂ ⟨0, by omega⟩ ⟨2, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 n) s := by
      ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
        snoc_mk_lt, snoc_mk_last]
    simp only [gr, L2Formula.holds_and, L2Formula.holds_bdAllLt, L2Formula.holds_not,
      L2Formula.holds_renameVars, eval_fv]
    simp (discharger := omega) only [snoc_mk_last]
    simp only [hvec, hθ_iff]
  have hex : ∀ n : M₀, ∃ t : M₀, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![Gf, Gg] :=
    fun n ↦ by
      have h1 : ∃ t : M₀, θ.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) t) ![Gf, Gg] := by
        by_cases hgn : g n = 0
        · exact ⟨0, (hθ_iff n 0).mpr (Or.inl hgn)⟩
        · obtain ⟨t, ht⟩ := (hchar n).mpr (lt_of_le_of_ne zero_le (Ne.symm hgn))
          exact ⟨t, (hθ_iff n t).mpr (Or.inr ht)⟩
      obtain ⟨t, ht, hmin⟩ := exists_least_sigma0 hI0 θ hθ_sig0 (Fin.snoc Fin.elim0 n)
        ![Gf, Gg] hS h1
      exact ⟨t, (hgr_iff n t).mpr ⟨(hθ_iff n t).mp ht,
        fun s hs hPs ↦ hmin s hs ((hθ_iff n s).mpr hPs)⟩⟩
  let h : M₀ → M₀ := fun n ↦ Classical.choose (hex n)
  have hh_spec : ∀ n : M₀, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) (h n)) ![Gf, Gg] :=
    fun n ↦ Classical.choose_spec (hex n)
  refine ⟨h, hRCA.isCodedFun_of_isSigma0 gr
      (.and hθ_sig0 (.bdAllLt _ (hθ_sig0.renameVars _).not)) Fin.elim0 ![Gf, Gg] hS h
      (fun n t ↦ ⟨fun ht ↦ ?_, fun heq ↦ heq ▸ hh_spec n⟩), fun n ↦ ?_⟩
  · obtain ⟨hht, hmin_h⟩ := (hgr_iff n (h n)).mp (hh_spec n)
    obtain ⟨htt, hmin_t⟩ := (hgr_iff n t).mp ht
    rcases lt_trichotomy (h n) t with hlt | heq | hgt
    · exact absurd hht (hmin_t (h n) hlt)
    · exact heq
    · exact absurd htt (hmin_h t hgt)
  · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
    have hpos : 0 < g n := (hchar n).mp ⟨m, hm⟩
    exact ⟨h n, le_rfl, ((hgr_iff n (h n)).mp (hh_spec n)).1.resolve_left (ne_of_gt hpos)⟩

/-- In $\mathsf{RCA}_0^*$, a coded range-bounding function $h$ for $f$ yields the coded $\{0, 1\}$
range characteristic function $g(n) = \mathbf{1}_{\exists t \le h(n),\, f(t) = n}$. -/
theorem exists_isRangeChar_of_isRangeBound {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0Star M₀ 𝒮) {f h : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f)
    (hh : IsCodedFun M₀ 𝒮 h) (hbound : IsRangeBound f h) :
    ∃ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g ∧ IsRangeChar f g := by
  classical
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1
  let Gf := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (f x)}
  let Gh := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (h x)}
  have hS : ∀ j : Fin 2, (![Gf, Gh] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hf; exact hh]
  let g : M₀ → M₀ := fun n ↦ if ∃ t ≤ h n, f t = n then 1 else 0
  let cond : L2Formula 3 2 := L2Formula.bdExLe (fv 2) (ExpArith.mPairMemFormula 0 (fv 3) (fv 0))
  let body : L2Formula 3 2 :=
    (cond.and (.eq (fv 1) .one)).or (cond.not.and (.eq (fv 1) .zero))
  let φ : L2Formula 2 2 := ((ExpArith.mPairMemFormula 1 (fv 0) (fv 2)).and body).ex
  let ψ : L2Formula 2 2 := (L2Formula.imp (ExpArith.mPairMemFormula 1 (fv 0) (fv 2)) body).all
  have hcond_sig0 : cond.IsSigma0 := .bdExLe _ (ExpArith.isSigma0_mPairMemFormula _ _ _)
  have hbody_sig0 : body.IsSigma0 :=
    .or (.and hcond_sig0 (.eq _ _)) (.and hcond_sig0.not (.eq _ _))
  have h0 : (![Gf, Gh] : Fin 2 → Set M₀) 0 = Gf := rfl
  have h1 : (![Gf, Gh] : Fin 2 → Set M₀) 1 = Gh := rfl
  have hbody_iff : ∀ n y u : M₀,
      body.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 n) y) u) ![Gf, Gh] ↔
        ((∃ t ≤ u, f t = n) ∧ y = 1) ∨ ((¬ ∃ t ≤ u, f t = n) ∧ y = 0) := fun n y u ↦ by
    simp only [body, cond, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_not,
      L2Formula.holds_eq, L2Formula.holds_bdExLe, ExpArith.holds_mPairMemFormula_iff hI0,
      eval_fv, L2Term.eval_one, L2Term.eval_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h0]; simp only [Gf, mPair_graph_iff hI0]
  have hφ_iff : ∀ n y : M₀,
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) y) ![Gf, Gh] ↔ g n = y := fun n y ↦ by
    simp only [φ, L2Formula.holds_ex, L2Formula.holds_and,
      ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, hbody_iff]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h1]; simp only [Gh, mPair_graph_iff hI0]
    refine ⟨fun ⟨u, hu, hdisj⟩ ↦ ?_, fun hgy ↦ ⟨h n, rfl, ?_⟩⟩
    · subst hu
      dsimp only [g]
      split_ifs with hex
      · exact hdisj.elim (fun h' ↦ h'.2.symm) (fun h' ↦ absurd hex h'.1)
      · exact hdisj.elim (fun h' ↦ absurd h'.1 hex) (fun h' ↦ h'.2.symm)
    · subst hgy
      dsimp only [g]
      split_ifs with hex
      · exact Or.inl ⟨hex, rfl⟩
      · exact Or.inr ⟨hex, rfl⟩
  have hψ_iff : ∀ n y : M₀,
      ψ.Holds (Fin.snoc (Fin.snoc Fin.elim0 n) y) ![Gf, Gh] ↔ g n = y := fun n y ↦ by
    simp only [ψ, L2Formula.holds_all, L2Formula.holds_imp,
      ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, hbody_iff]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h1]; simp only [Gh, mPair_graph_iff hI0]
    refine ⟨fun hall ↦ ?_, fun hgy u hu ↦ ?_⟩
    · have hdisj := hall (h n) rfl
      dsimp only [g]
      split_ifs with hex
      · exact hdisj.elim (fun h' ↦ h'.2.symm) (fun h' ↦ absurd hex h'.1)
      · exact hdisj.elim (fun h' ↦ absurd h'.1 hex) (fun h' ↦ h'.2.symm)
    · subst hu hgy
      dsimp only [g]
      split_ifs with hex
      · exact Or.inl ⟨hex, rfl⟩
      · exact Or.inr ⟨hex, rfl⟩
  have hg_coded : IsCodedFun M₀ 𝒮 g :=
    hRCA.isCodedFun_of_delta1 φ ψ (.ex_isSigma0 (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
        hbody_sig0))
      (.all_isSigma0 (.imp (ExpArith.isSigma0_mPairMemFormula _ _ _) hbody_sig0))
      Fin.elim0 ![Gf, Gh] hS g hφ_iff (fun n y ↦ (hφ_iff n y).trans (hψ_iff n y).symm)
  refine ⟨g, hg_coded, fun n ↦ (hbound n).trans ?_⟩
  dsimp only [g]
  split_ifs with hex
  · exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ hex⟩
  · exact ⟨fun h' ↦ absurd h' hex, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩

/-- Over $\mathsf{RCA}_0^*$, for any coded function $f$, $(\exists g)\, \rho(f, g)$ is equivalent to
$(\exists h)\, \beta(f, h)$. -/
theorem exists_isRangeChar_iff_exists_isRangeBound_of_rca0Star {M₀ : Type*} [ExpArith M₀]
    {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0Star M₀ 𝒮) {f : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f) :
    (∃ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g ∧ IsRangeChar f g) ↔
      (∃ h : M₀ → M₀, IsCodedFun M₀ 𝒮 h ∧ IsRangeBound f h) :=
  ⟨fun ⟨_, hg, hchar⟩ ↦ exists_isRangeBound_of_isRangeChar hRCA hf hg hchar,
    fun ⟨_, hh, hbound⟩ ↦ exists_isRangeChar_of_isRangeBound hRCA hf hh hbound⟩

/-- Over $\mathsf{RCA}_0$, for any coded function $f$, $(\exists g)\, \rho(f, g)$ is equivalent to
$(\exists h)\, \beta(f, h)$ (`Proposition \ref{prop:trans1}`). -/
theorem exists_isRangeChar_iff_exists_isRangeBound {M₀ : Type*} [ExpArith M₀]
    {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮) {f : M₀ → M₀} (hf : IsCodedFun M₀ 𝒮 f) :
    (∃ g : M₀ → M₀, IsCodedFun M₀ 𝒮 g ∧ IsRangeChar f g) ↔
      (∃ h : M₀ → M₀, IsCodedFun M₀ 𝒮 h ∧ IsRangeBound f h) :=
  exists_isRangeChar_iff_exists_isRangeBound_of_rca0Star hRCA.1 hf

/-- Sequential translation $\rho \to \beta$ in $\mathsf{RCA}_0^*$: given coded $F$ and $G$
satisfying $\forall i,\, \rho(f_i, g_i)$, the function
$H(\langle i, n \rangle) = (\mu t)(G(\langle i, n \rangle) = 0 \lor F(\langle i, t \rangle) = n)$ is
coded and satisfies $\forall i,\, \beta(f_i, h_i)$. -/
theorem exists_seq_isRangeBound_of_isRangeChar {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0Star M₀ 𝒮) {F G : M₀ → M₀} (hF : IsCodedFun M₀ 𝒮 F)
    (hG : IsCodedFun M₀ 𝒮 G)
    (hchar : ∀ i : M₀,
      IsRangeChar (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ G (ExpArith.mPair i n))) :
    ∃ H : M₀ → M₀, IsCodedFun M₀ 𝒮 H ∧
      ∀ i : M₀,
        IsRangeBound (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ H (ExpArith.mPair i n)) := by
  classical
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1
  let GF := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (F x)}
  let GG := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (G x)}
  have hS : ∀ j : Fin 2, (![GF, GG] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hF; exact hG]
  have h0 : (![GF, GG] : Fin 2 → Set M₀) 0 = GF := rfl
  have h1 : (![GF, GG] : Fin 2 → Set M₀) 1 = GG := rfl
  let θ : L2Formula 2 2 :=
    (ExpArith.mPairMemFormula 1 (fv 0) .zero).or
      (L2Formula.bdExLe (fv 0) <| L2Formula.bdExLe (fv 0) <|
        (ExpArith.mPairEqFormula (fv 2) (fv 3) (fv 0)).and
          (appPairEqF 0 (fv 2) (fv 1) (fv 3)))
  have hθ_sig0 : θ.IsSigma0 :=
    .or (ExpArith.isSigma0_mPairMemFormula _ _ _)
      (.bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (isSigma0_appPairEqF _ _ _ _))))
  have hθ_iff : ∀ p t : M₀,
      θ.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) t) ![GF, GG] ↔
        G p = 0 ∨ F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p := fun p t ↦ by
    simp only [θ, L2Formula.holds_or, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairMemFormula_iff hI0, ExpArith.holds_mPairEqFormula_iff hI0,
      holds_appPairEqF_iff hI0 _ _ _ _ _ _ F h0, eval_fv, L2Term.eval_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h1, mPair_graph_iff hI0]
    refine or_congr_right ⟨fun ⟨i, _, n, _, hin, hFeq⟩ ↦ ?_, fun hFeq ↦ ?_⟩
    · rw [← hin, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      exact hFeq
    · obtain ⟨i, n, hi, hn, hin⟩ := ExpArith.exists_mPair_eq hI0 p
      refine ⟨i, hi, n, hn, hin, ?_⟩
      rwa [← hin, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hFeq
  let gr : L2Formula 2 2 := θ.and
    (L2Formula.bdAllLt (fv 1) (θ.renameVars (map₂ ⟨0, by omega⟩ ⟨2, by omega⟩)).not)
  have hgr_iff : ∀ p t : M₀,
      gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) t) ![GF, GG] ↔
        (G p = 0 ∨ F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p) ∧
          ∀ s < t, ¬ (G p = 0 ∨
            F (ExpArith.mPair (ExpArith.mUnpair1 p) s) = ExpArith.mUnpair2 p) := fun p t ↦ by
    have hvec (s : M₀) : (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) t) s ∘
        map₂ ⟨0, by omega⟩ ⟨2, by omega⟩) = Fin.snoc (Fin.snoc Fin.elim0 p) s := by
      ext i; fin_cases i <;> simp (discharger := omega) only [Function.comp_def, map₂_0, map₂_1,
        snoc_mk_lt, snoc_mk_last]
    simp only [gr, L2Formula.holds_and, L2Formula.holds_bdAllLt, L2Formula.holds_not,
      L2Formula.holds_renameVars, eval_fv]
    simp (discharger := omega) only [snoc_mk_last]
    simp only [hvec, hθ_iff]
  have hex : ∀ p : M₀, ∃ t : M₀, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) t) ![GF, GG] :=
    fun p ↦ by
      have h1' : ∃ t : M₀, θ.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) t) ![GF, GG] := by
        by_cases hGp : G p = 0
        · exact ⟨0, (hθ_iff p 0).mpr (Or.inl hGp)⟩
        · have hp_eq := ExpArith.mPair_mUnpair hI0 p
          have hpos : 0 < G (ExpArith.mPair (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)) := by
            rw [hp_eq]; exact lt_of_le_of_ne zero_le (Ne.symm hGp)
          obtain ⟨t, ht⟩ := (hchar (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)).mpr hpos
          exact ⟨t, (hθ_iff p t).mpr (Or.inr ht)⟩
      obtain ⟨t, ht, hmin⟩ := exists_least_sigma0 hI0 θ hθ_sig0 (Fin.snoc Fin.elim0 p)
        ![GF, GG] hS h1'
      exact ⟨t, (hgr_iff p t).mpr ⟨(hθ_iff p t).mp ht,
        fun s hs hPs ↦ hmin s hs ((hθ_iff p s).mpr hPs)⟩⟩
  let H : M₀ → M₀ := fun p ↦ Classical.choose (hex p)
  have hH_spec : ∀ p : M₀, gr.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) (H p)) ![GF, GG] :=
    fun p ↦ Classical.choose_spec (hex p)
  refine ⟨H, hRCA.isCodedFun_of_isSigma0 gr
      (.and hθ_sig0 (.bdAllLt _ (hθ_sig0.renameVars _).not)) Fin.elim0 ![GF, GG] hS H
      (fun p t ↦ ⟨fun ht ↦ ?_, fun heq ↦ heq ▸ hH_spec p⟩), fun i n ↦ ?_⟩
  · obtain ⟨hHt, hmin_H⟩ := (hgr_iff p (H p)).mp (hH_spec p)
    obtain ⟨htt, hmin_t⟩ := (hgr_iff p t).mp ht
    rcases lt_trichotomy (H p) t with hlt | heq | hgt
    · exact absurd hHt (hmin_t (H p) hlt)
    · exact heq
    · exact absurd htt (hmin_H t hgt)
  · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
    let p := ExpArith.mPair i n
    have hpos : 0 < G p := (hchar i n).mp ⟨m, hm⟩
    have hdisj := ((hgr_iff p (H p)).mp (hH_spec p)).1.resolve_left (ne_of_gt hpos)
    simp only [p, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hdisj
    exact ⟨H p, le_rfl, hdisj⟩

/-- Sequential translation $\beta \to \rho$ in $\mathsf{RCA}_0^*$: given coded $F$ and $H$
satisfying $\forall i,\, \beta(f_i, h_i)$, the function
$G(\langle i, n \rangle) = \mathbf{1}_{\exists t \le H(\langle i, n \rangle),\,
F(\langle i, t \rangle) = n}$ is coded and satisfies $\forall i,\, \rho(f_i, g_i)$. -/
theorem exists_seq_isRangeChar_of_isRangeBound {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hRCA : ModelsRCA0Star M₀ 𝒮) {F H : M₀ → M₀} (hF : IsCodedFun M₀ 𝒮 F)
    (hH : IsCodedFun M₀ 𝒮 H)
    (hbound : ∀ i : M₀,
      IsRangeBound (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ H (ExpArith.mPair i n))) :
    ∃ G : M₀ → M₀, IsCodedFun M₀ 𝒮 G ∧
      ∀ i : M₀,
        IsRangeChar (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ G (ExpArith.mPair i n)) := by
  classical
  have hI0 : ModelsISigma 0 M₀ 𝒮 := hRCA.1
  let GF := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (F x)}
  let GH := {p : M₀ | ∃ x : M₀, p = ExpArith.mPair x (H x)}
  have hS : ∀ j : Fin 2, (![GF, GH] j) ∈ 𝒮 := fun j ↦ by fin_cases j <;> [exact hF; exact hH]
  have h0 : (![GF, GH] : Fin 2 → Set M₀) 0 = GF := rfl
  have h1 : (![GF, GH] : Fin 2 → Set M₀) 1 = GH := rfl
  let G : M₀ → M₀ := fun p ↦
    if ∃ t ≤ H p, F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p then 1 else 0
  let cond : L2Formula 3 2 :=
    L2Formula.bdExLe (fv 0) <| L2Formula.bdExLe (fv 0) <|
      (ExpArith.mPairEqFormula (fv 3) (fv 4) (fv 0)).and
        (L2Formula.bdExLe (fv 2) (appPairEqF 0 (fv 3) (fv 5) (fv 4)))
  let body : L2Formula 3 2 :=
    (cond.and (.eq (fv 1) .one)).or (cond.not.and (.eq (fv 1) .zero))
  let φ : L2Formula 2 2 := ((ExpArith.mPairMemFormula 1 (fv 0) (fv 2)).and body).ex
  let ψ : L2Formula 2 2 := (L2Formula.imp (ExpArith.mPairMemFormula 1 (fv 0) (fv 2)) body).all
  have hcond_sig0 : cond.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (.bdExLe _ (isSigma0_appPairEqF _ _ _ _))))
  have hbody_sig0 : body.IsSigma0 :=
    .or (.and hcond_sig0 (.eq _ _)) (.and hcond_sig0.not (.eq _ _))
  have hcond_iff : ∀ p y u : M₀,
      cond.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) y) u) ![GF, GH] ↔
        ∃ t ≤ u, F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p :=
    fun p y u ↦ by
      simp only [cond, L2Formula.holds_bdExLe, L2Formula.holds_and,
        ExpArith.holds_mPairEqFormula_iff hI0, holds_appPairEqF_iff hI0 _ _ _ _ _ _ F h0, eval_fv]
      simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
      refine ⟨fun ⟨i, _, n, _, hin, t, htu, hFeq⟩ ↦ ?_, fun ⟨t, htu, hFeq⟩ ↦ ?_⟩
      · rw [← hin, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
        exact ⟨t, htu, hFeq⟩
      · obtain ⟨i, n, hi, hn, hin⟩ := ExpArith.exists_mPair_eq hI0 p
        refine ⟨i, hi, n, hn, hin, t, htu, ?_⟩
        rwa [← hin, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hFeq
  have hbody_iff : ∀ p y u : M₀,
      body.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 p) y) u) ![GF, GH] ↔
        ((∃ t ≤ u, F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p) ∧ y = 1) ∨
          ((¬ ∃ t ≤ u, F (ExpArith.mPair (ExpArith.mUnpair1 p) t) = ExpArith.mUnpair2 p) ∧
            y = 0) := fun p y u ↦ by
    simp only [body, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_not,
      L2Formula.holds_eq, hcond_iff, eval_fv, L2Term.eval_one, L2Term.eval_zero]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
  have hφ_iff : ∀ p y : M₀,
      φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) y) ![GF, GH] ↔ G p = y := fun p y ↦ by
    simp only [φ, L2Formula.holds_ex, L2Formula.holds_and,
      ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, hbody_iff]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h1]; simp only [GH, mPair_graph_iff hI0]
    refine ⟨fun ⟨u, hu, hdisj⟩ ↦ ?_, fun hGy ↦ ⟨H p, rfl, ?_⟩⟩
    · subst hu; dsimp only [G]
      split_ifs with hex
      · exact hdisj.elim (fun h' ↦ h'.2.symm) (fun h' ↦ absurd hex h'.1)
      · exact hdisj.elim (fun h' ↦ absurd h'.1 hex) (fun h' ↦ h'.2.symm)
    · subst hGy; dsimp only [G]
      split_ifs with hex
      · exact Or.inl ⟨hex, rfl⟩
      · exact Or.inr ⟨hex, rfl⟩
  have hψ_iff : ∀ p y : M₀,
      ψ.Holds (Fin.snoc (Fin.snoc Fin.elim0 p) y) ![GF, GH] ↔ G p = y := fun p y ↦ by
    simp only [ψ, L2Formula.holds_all, L2Formula.holds_imp,
      ExpArith.holds_mPairMemFormula_iff hI0, eval_fv, hbody_iff]
    simp (discharger := omega) only [snoc_mk_lt, snoc_mk_last]
    rw [h1]; simp only [GH, mPair_graph_iff hI0]
    refine ⟨fun hall ↦ ?_, fun hGy u hu ↦ ?_⟩
    · have hdisj := hall (H p) rfl
      dsimp only [G]
      split_ifs with hex
      · exact hdisj.elim (fun h' ↦ h'.2.symm) (fun h' ↦ absurd hex h'.1)
      · exact hdisj.elim (fun h' ↦ absurd h'.1 hex) (fun h' ↦ h'.2.symm)
    · subst hu hGy; dsimp only [G]
      split_ifs with hex
      · exact Or.inl ⟨hex, rfl⟩
      · exact Or.inr ⟨hex, rfl⟩
  have hG_coded : IsCodedFun M₀ 𝒮 G :=
    hRCA.isCodedFun_of_delta1 φ ψ (.ex_isSigma0 (.and (ExpArith.isSigma0_mPairMemFormula _ _ _)
        hbody_sig0))
      (.all_isSigma0 (.imp (ExpArith.isSigma0_mPairMemFormula _ _ _) hbody_sig0))
      Fin.elim0 ![GF, GH] hS G hφ_iff (fun p y ↦ (hφ_iff p y).trans (hψ_iff p y).symm)
  refine ⟨G, hG_coded, fun i n ↦ (hbound i n).trans ?_⟩
  dsimp only [G]
  simp only [ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
  split_ifs with hex
  · exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ hex⟩
  · exact ⟨fun h' ↦ absurd h' hex, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩

/-- Sequential equivalence between range characteristic functions and range-bounding functions over
$\mathsf{RCA}_0^*$. -/
theorem exists_seq_isRangeChar_iff_exists_seq_isRangeBound_of_rca0Star {M₀ : Type*} [ExpArith M₀]
    {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0Star M₀ 𝒮) {F : M₀ → M₀} (hF : IsCodedFun M₀ 𝒮 F) :
    (∃ G : M₀ → M₀, IsCodedFun M₀ 𝒮 G ∧
      ∀ i : M₀, IsRangeChar (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ G (ExpArith.mPair i n))) ↔
    (∃ H : M₀ → M₀, IsCodedFun M₀ 𝒮 H ∧
      ∀ i : M₀,
        IsRangeBound (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ H (ExpArith.mPair i n))) :=
  ⟨fun ⟨_, hG, hchar⟩ ↦ exists_seq_isRangeBound_of_isRangeChar hRCA hF hG hchar,
    fun ⟨_, hH, hbound⟩ ↦ exists_seq_isRangeChar_of_isRangeBound hRCA hF hH hbound⟩

/-- Sequential equivalence between range characteristic functions and range-bounding functions over
$\mathsf{RCA}_0$. -/
theorem exists_seq_isRangeChar_iff_exists_seq_isRangeBound {M₀ : Type*} [ExpArith M₀]
    {𝒮 : Set (Set M₀)} (hRCA : ModelsRCA0 M₀ 𝒮) {F : M₀ → M₀} (hF : IsCodedFun M₀ 𝒮 F) :
    (∃ G : M₀ → M₀, IsCodedFun M₀ 𝒮 G ∧
      ∀ i : M₀, IsRangeChar (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ G (ExpArith.mPair i n))) ↔
    (∃ H : M₀ → M₀, IsCodedFun M₀ 𝒮 H ∧
      ∀ i : M₀,
        IsRangeBound (fun n ↦ F (ExpArith.mPair i n)) (fun n ↦ H (ExpArith.mPair i n))) :=
  exists_seq_isRangeChar_iff_exists_seq_isRangeBound_of_rca0Star hRCA.1 hF

end SecondOrderTranslations

section HigherOrderTranslators

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hne.symm))

/-- Explicit uniform translating functional $T_{\beta \to \rho}$ in `M`, returning
$\lambda n.\, \mathbf{1}_{\exists t \le g(n),\, f(t) = n}$. -/
noncomputable def boundToCharTranslator {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  let predT : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 .here)) CombTerm.v1)
  (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
    .app (.app (.val (opBddEx hC hA)) predT) (.app CombTerm.v1 .here)).compile

/-- Correctness of `boundToCharTranslator` over `HasCombinators`, `HasArithOps`, and `ModelsQFIA`.
-/
theorem isRangeChar1_boundToCharTranslator {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {f g : M.carrier (.base ⇒ .base)}
    (hbound : IsRangeBound1 M f g) :
    IsRangeChar1 M f (M.app (M.app (boundToCharTranslator hC hA) f) g) := by
  intro n
  refine (hbound n).trans ?_
  rw [M.evalNat1_def (M.app (M.app (boundToCharTranslator hC hA) f) g) n]
  simp only [boundToCharTranslator, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val,
    CombTerm.eval_here, CombTerm.eval_v1]
  have hg_rw : M.app g (M.ofNat n) = M.ofNat (M.evalNat1 g n) :=
    (M.ofNat_toNat (M.app g (M.ofNat n))).symm
  rw [hg_rw]
  let P := (CombTerm.lam hC (.app (.val (opNot01 hC hA))
    (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 .here)) CombTerm.v1))).eval
    ((M.ofNat n, g, f, PUnit.unit) : CombEnv M [.base, .base ⇒ .base, .base ⇒ .base])
  have hP_iff : ∀ t : M.natCarrier, M.evalNat1 P t = 0 ↔ M.evalNat1 f t = n := fun t ↦ by
    rw [M.evalNat1_def]
    simp only [P, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      CombTerm.eval_v1, CombTerm.eval_v3]
    have hf_rw : M.app f (M.ofNat t) = M.ofNat (M.evalNat1 f t) :=
      (M.ofNat_toNat (M.app f (M.ofNat t))).symm
    rw [hf_rw, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    exact ⟨fun hnz ↦ (eval_opEqInd_eq_one_iff hA _ _).mp
        (eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _) hnz),
      fun heq ↦ by rw [(eval_opEqInd_eq_one_iff hA _ _).mpr heq]; exact one_ne_zero⟩
  have hle := toNat_app_opBddEx_le hC hA P (M.evalNat1 g n)
  have h1 := toNat_app_opBddEx_eq_one_iff hC hA hQF P (M.evalNat1 g n)
  change (∃ t ≤ M.evalNat1 g n, M.evalNat1 f t = n) ↔
    0 < M.toNat (M.app (M.app (opBddEx hC hA) P) (M.ofNat (M.evalNat1 g n)))
  refine ⟨fun ⟨t, htg, hft⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · rw [h1.mpr ⟨t, htg, (hP_iff t).mpr hft⟩]; exact zero_lt_one
  · obtain ⟨t, htg, hPt⟩ := h1.mp (eq_one_of_le_one_of_ne_zero hle (ne_of_gt hpos))
    exact ⟨t, htg, (hP_iff t).mp hPt⟩

/-- Over $\mathsf{RCA}_0^\omega$, there exists a uniform type-$2$ functional $T_{\beta \to \rho}$
translating range-bounding functions into range characteristic functions. -/
theorem exists_boundToCharTranslator {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ∃ T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
      ∀ f g : M.carrier (.base ⇒ .base),
        IsRangeBound1 M f g → IsRangeChar1 M f (M.app (M.app T f) g) := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  exact ⟨boundToCharTranslator hC hA, fun _ _ ↦ isRangeChar1_boundToCharTranslator hC hA hQF⟩

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ constructs a uniform translating
functional $T_{\rho \to \beta}$ via Feferman's $\mu$ functional
$T_{\rho \to \beta}(f, g)(n) = \mu(\lambda t.\, \mathbf{1}_{f(t) \neq n})$. -/
theorem exists_charToBoundTranslator_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hE2 : M.ModelsExists2) :
    ∃ T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
      ∀ f g : M.carrier (.base ⇒ .base),
        IsRangeChar1 M f g → IsRangeBound1 M f (M.app (M.app T f) g) := by
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  obtain ⟨μ, hμ⟩ := hRCA.modelsExists2_iff_modelsMu.mp hE2
  let predT : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base] (.base ⇒ .base) :=
    CombTerm.lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.val (opEqInd hA)) (.app CombTerm.v3 .here)) CombTerm.v1)
  let T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val μ) predT).compile
  refine ⟨T, fun f g _ n ↦ ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩⟩
  let P := predT.eval
    ((M.ofNat n, g, f, PUnit.unit) : CombEnv M [.base, .base ⇒ .base, .base ⇒ .base])
  have hP_iff : ∀ t : M.natCarrier, M.evalNat1 P t = 0 ↔ M.evalNat1 f t = n := fun t ↦ by
    rw [M.evalNat1_def]
    simp only [P, predT, CombTerm.eval_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here, CombTerm.eval_v1, CombTerm.eval_v3]
    have hf_rw : M.app f (M.ofNat t) = M.ofNat (M.evalNat1 f t) :=
      (M.ofNat_toNat (M.app f (M.ofNat t))).symm
    rw [hf_rw, ← M.ofNat_toNat (M.app (M.app (opEqInd hA) _) _), ← M.evalNat1_def,
      evalNat1_opNot01_eq_zero_iff]
    exact ⟨fun hnz ↦ (eval_opEqInd_eq_one_iff hA _ _).mp
        (eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _) hnz),
      fun heq ↦ by rw [(eval_opEqInd_eq_one_iff hA _ _).mpr heq]; exact one_ne_zero⟩
  have hT_eval : M.evalNat1 (M.app (M.app T f) g) n = M.evalApp2 μ P := by
    rw [M.evalNat1_def, M.evalApp2_def]
    simp only [T, CombTerm.compile_lam3, CombTerm.eval_app, CombTerm.eval_val]; rfl
  rw [hT_eval]
  have hμ0 := (hμ P ⟨m, (hP_iff m).mpr hm⟩).1
  exact ⟨M.evalApp2 μ P, le_rfl, (hP_iff _).mp hμ0⟩

/-- Reversal: over $\mathsf{RCA}_0^\omega$, any uniform translating functional
$T_{\rho \to \beta}$ fails $\varepsilon$-$\delta$ continuity on interleaved Baire inputs
$\langle f(0), g(0), f(1), g(1), \dots \rangle$, and therefore implies $(\exists^2)$. -/
theorem modelsExists2_of_exists_charToBoundTranslator {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hex : ∃ T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
      ∀ f g : M.carrier (.base ⇒ .base),
        IsRangeChar1 M f g → IsRangeBound1 M f (M.app (M.app T f) g)) :
    M.ModelsExists2 := by
  obtain ⟨T, hT⟩ := hex
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have h2_pos : (0 : M.natCarrier) < 2 := by
    rw [← one_add_one_eq_two]; exact lt_of_le_of_lt zero_le (ExpArith.lt_add_one 1)
  have h1_lt_2 : (1 : M.natCarrier) < 2 := by
    rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  let evenProj : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app CombTerm.v1 (.app (.app (.val (opMul hA)) (.val (M.ofNat 2))) .here)).compile
  let oddProj : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app CombTerm.v1 (.app (.app (.val (opAdd hA))
        (.app (.app (.val (opMul hA)) (.val (M.ofNat 2))) .here)) (.val (M.ofNat 1)))).compile
  let interleave : M.carrier (.base ⇒ .base) → M.carrier (.base ⇒ .base) →
      M.carrier (.base ⇒ .base) := fun f g ↦
    (CombTerm.lam hC <|
      .app (.app (.app (.val (opIte01 hC hA)) (.app (.val (opMod2 hC hA)) .here))
        (.app (.val g) (.app (.val (opDiv2 hC hA)) .here)))
        (.app (.val f) (.app (.val (opDiv2 hC hA)) .here))).compile
  have hinterleave_eval : ∀ (f g : M.carrier (.base ⇒ .base)) (i : M.natCarrier),
      M.evalNat1 (interleave f g) i =
        if ExpArith.modM i 2 = 0 then M.evalNat1 f (ExpArith.divM i 2)
        else M.evalNat1 g (ExpArith.divM i 2) := fun f g i ↦ by
    classical
    rw [M.evalNat1_def]
    simp only [interleave, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val,
      CombTerm.eval_here]
    have hmod : M.app (opMod2 hC hA) (M.ofNat i) = M.ofNat (ExpArith.modM i 2) :=
      M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opMod2 hC hA hQF, M.toNat_ofNat])
    have hdiv : M.app (opDiv2 hC hA) (M.ofNat i) = M.ofNat (ExpArith.divM i 2) :=
      M.toNat_inj.mp (by rw [← M.evalNat1_def, evalNat1_opDiv2 hC hA hQF, M.toNat_ofNat])
    have hg_rw : M.app g (M.ofNat (ExpArith.divM i 2)) =
        M.ofNat (M.evalNat1 g (ExpArith.divM i 2)) :=
      (M.ofNat_toNat (M.app g (M.ofNat (ExpArith.divM i 2)))).symm
    have hf_rw : M.app f (M.ofNat (ExpArith.divM i 2)) =
        M.ofNat (M.evalNat1 f (ExpArith.divM i 2)) :=
      (M.ofNat_toNat (M.app f (M.ofNat (ExpArith.divM i 2)))).symm
    rw [hmod, hdiv, hg_rw, hf_rw]
    split_ifs with hm0
    · rw [hm0, toNat_app_opIte01_zero]
    · rw [toNat_app_opIte01_of_ne_zero hC hA hm0]
  have heven_interleave : ∀ f g, M.app evenProj (interleave f g) = f := fun f g ↦ by
    refine M.ext_evalNat1 fun n ↦ ?_
    have hev : M.evalNat1 (M.app evenProj (interleave f g)) n =
        M.evalNat1 (interleave f g) (2 * n) := by
      rw [M.evalNat1_def, M.evalNat1_def]
      simp only [evenProj, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, app_opMul]
    obtain ⟨hd, hm⟩ := ExpArith.divM_eq_and_modM_eq (a := 2 * n) (b := 2) (q := n) (r := 0)
      (add_zero (2 * n)).symm h2_pos
    rw [hev, hinterleave_eval, hm, hd, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hodd_interleave : ∀ f g, M.app oddProj (interleave f g) = g := fun f g ↦ by
    refine M.ext_evalNat1 fun n ↦ ?_
    have hev : M.evalNat1 (M.app oddProj (interleave f g)) n =
        M.evalNat1 (interleave f g) (2 * n + 1) := by
      rw [M.evalNat1_def, M.evalNat1_def]
      simp only [oddProj, CombTerm.compile_lam2, CombTerm.eval_app, CombTerm.eval_val,
        CombTerm.eval_here, CombTerm.eval_v1, app_opMul, app_opAdd]
    obtain ⟨hd, hm⟩ := ExpArith.divM_eq_and_modM_eq (a := 2 * n + 1) (b := 2) (q := n) (r := 1)
      rfl h1_lt_2
    rw [hev, hinterleave_eval, hm, hd, ite_eq_right_iff.mpr fun h10 ↦ absurd h10 one_ne_zero]
  let C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <|
      .app (.app (.val T) (.app (.val evenProj) .here)) (.app (.val oddProj) .here)).compile
  have hC_interleave : ∀ f g, M.app C (interleave f g) = M.app (M.app T f) g := fun f g ↦ by
    simp only [C, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here,
      heven_interleave, hodd_interleave]
  refine hRCA.modelsExists2_iff_exists_not_isEpsDeltaCont.mpr ⟨C, fun hED ↦ ?_⟩
  let f₁ : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 1)
  have hf₁_eval : ∀ t, M.evalNat1 f₁ t = 1 := fun t ↦ by
    rw [M.evalNat1_def, app_combK, M.toNat_ofNat]
  let g₂ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opLeInd hA)) .here) (.val (M.ofNat 1))).compile
  have hg₂_pos_iff : ∀ n, 0 < M.evalNat1 g₂ n ↔ n ≤ 1 := fun n ↦ by
    rw [M.evalNat1_def]
    simp only [g₂, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    have hle := eval_opLeInd_le hA n 1
    exact ⟨fun hpos ↦ (eval_opLeInd_eq_one_iff hA n 1).mp
        (eq_one_of_le_one_of_ne_zero hle (ne_of_gt hpos)),
      fun hn1 ↦ by rw [(eval_opLeInd_eq_one_iff hA n 1).mpr hn1]; exact zero_lt_one⟩
  let p₀ := interleave f₁ g₂
  let b : M.natCarrier := M.evalNat1 (M.app (M.app T f₁) g₂) 0
  obtain ⟨N, hN⟩ := hED p₀ 1
  let B : M.natCarrier := max b N
  let f₂ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <| .app (.app (.val (opLeInd hA)) .here) (.val (M.ofNat B))).compile
  have hf₂_le : ∀ t, M.evalNat1 f₂ t ≤ 1 := fun t ↦ by
    rw [M.evalNat1_def]
    simp only [f₂, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    exact eval_opLeInd_le hA t B
  have hf₂_eq_one : ∀ t, t ≤ B → M.evalNat1 f₂ t = 1 := fun t htB ↦ by
    rw [M.evalNat1_def]
    simp only [f₂, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    exact (eval_opLeInd_eq_one_iff hA t B).mpr htB
  have hf₂_eq_zero : ∀ t, B < t → M.evalNat1 f₂ t = 0 := fun t htB ↦ by
    rw [M.evalNat1_def]
    simp only [f₂, CombTerm.compile_lam, CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here]
    exact eq_zero_of_le_one_of_ne_one (eval_opLeInd_le hA t B)
      (mt (eval_opLeInd_eq_one_iff hA t B).mp (not_le_of_gt htB))
  let p' := interleave f₂ g₂
  have hagree : ∀ i < N, M.evalNat1 p₀ i = M.evalNat1 p' i := fun i hiN ↦ by
    dsimp only [p₀, p']
    rw [hinterleave_eval, hinterleave_eval]
    split_ifs
    · have hdiv_le : ExpArith.divM i 2 ≤ B :=
        le_trans (ExpArith.divM_le hI0 h2_pos) (le_trans (le_of_lt hiN) (le_max_right b N))
      rw [hf₁_eval, hf₂_eq_one _ hdiv_le]
    · rfl
  have hCb : M.evalNat1 (M.app (M.app T f₂) g₂) 0 = b := by
    have heq := hN p' hagree 0 zero_lt_one
    dsimp only [p₀, p'] at heq
    rw [hC_interleave, hC_interleave] at heq
    exact heq.symm
  have hchar₂ : IsRangeChar1 M f₂ g₂ := fun n ↦ by
    rw [hg₂_pos_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ hf₂_le m, fun hn1 ↦ ?_⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with rfl | hpos
    · exact ⟨B + 1, hf₂_eq_zero (B + 1) (ExpArith.lt_add_one B)⟩
    · have hn_eq : n = 1 := eq_one_of_le_one_of_ne_zero hn1 (ne_of_gt hpos)
      subst hn_eq
      exact ⟨0, hf₂_eq_one 0 zero_le⟩
  have hbound₂ := (hT f₂ g₂ hchar₂ 0).mp ⟨B + 1, hf₂_eq_zero (B + 1) (ExpArith.lt_add_one B)⟩
  rw [hCb] at hbound₂
  obtain ⟨t, htb, hft0⟩ := hbound₂
  exact one_ne_zero ((hf₂_eq_one t (le_trans htb (le_max_left b N))).symm.trans hft0)

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to the existence of a
uniform translating functional $T_{\rho \to \beta}$ converting range characteristic functions into
range-bounding functions. -/
theorem modelsExists2_iff_exists_charToBoundTranslator {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔
      ∃ T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
        ∀ f g : M.carrier (.base ⇒ .base),
          IsRangeChar1 M f g → IsRangeBound1 M f (M.app (M.app T f) g) :=
  ⟨exists_charToBoundTranslator_of_modelsExists2 hRCA,
    modelsExists2_of_exists_charToBoundTranslator hRCA⟩

end HigherOrderTranslators

end Papers.arxiv_2303_05355
