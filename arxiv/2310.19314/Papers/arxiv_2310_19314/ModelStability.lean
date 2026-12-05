module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Holzman,
   "The minimax property in infinite two-person win-lose games",
   arXiv:2310.19314 (v1), https://arxiv.org/abs/2310.19314v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19314.TotallyMinimax
public import PaperLib.ModelTheory.Classification.Stability

/-!
# Game-Theoretic Characterization of Stable First-Order Theories (Section 4.4)

This module formalizes Section 4.4 of Ron Holzman, *"The minimax property in infinite two-person
win-lose games"* (`arXiv:2310.19314v1`), showing that a first-order theory $T$ in a language
$\mathcal{L}$ is stable if and only if the evaluation win-lose game
$G(\mathcal{L}, T, \varphi, \mathcal{M})$ is totally minimax for every partitioned formula
$\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ and every model $\mathcal{M} \models T$.

## Main declarations

- `WinLoseGame.Arxiv231019314.HasOrderPropertyGEIn`: the $i \ge j$ order property of a
  partitioned formula $\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ in an $\mathcal{L}$-structure
  $\mathcal{M}$.
- `WinLoseGame.Arxiv231019314.HasOrderPropertyGE`: the $i \ge j$ order property of $\varphi$
  over a first-order theory $T$.
- `WinLoseGame.Arxiv231019314.hasOrderPropertyGE_iff_hasOrderProperty`: equivalence between the
  $i \ge j$ order property and the standard $i < j$ order property `Theory.HasOrderProperty`.
- `WinLoseGame.Arxiv231019314.formulaGame`: the evaluation win-lose game
  $G(\mathcal{L}, T, \varphi, \mathcal{M})$ on $m$-tuples vs. $n$-tuples in $\mathcal{M}$.
- `WinLoseGame.Arxiv231019314.formulaGame_isTotallyMinimax_of_isStable`: stability of $T$ implies
  that $G(\mathcal{L}, T, \varphi, \mathcal{M})$ is totally minimax in every model universe.
- `WinLoseGame.Arxiv231019314.isStable_iff_forall_formulaGame_isTotallyMinimax`: $T$ is stable if
  and only if $G(\mathcal{L}, T, \varphi, \mathcal{M})$ is totally minimax for every partitioned
  formula $\varphi$ and every model $\mathcal{M} \models T$.

## Source correspondence

- `\label{def:48}`: `WinLoseGame.Arxiv231019314.HasOrderPropertyGEIn`,
  `WinLoseGame.Arxiv231019314.HasOrderPropertyGE`.
- `\label{thm:49}`: `WinLoseGame.Arxiv231019314.formulaGame`,
  `WinLoseGame.Arxiv231019314.formulaGame_isTotallyMinimax_of_isStable`,
  `WinLoseGame.Arxiv231019314.isStable_iff_forall_formulaGame_isTotallyMinimax`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace WinLoseGame.Arxiv231019314

universe u v w

/-- A partitioned first-order formula $\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ has the
*order property* ($i \ge j$ form) in $\mathcal{M}$ if there exist sequences
$(\mathbf{a}_i)_{i \in \mathbb{N}}$ of $m$-tuples and $(\mathbf{b}_j)_{j \in \mathbb{N}}$ of
$n$-tuples in $\mathcal{M}$ such that $\mathcal{M} \models \varphi(\mathbf{a}_i; \mathbf{b}_j)
\iff j \le i$. -/
def HasOrderPropertyGEIn {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (a : ℕ → Fin m → M) (b : ℕ → Fin n → M),
    ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ j ≤ i

/-- Definitional unfolding of `HasOrderPropertyGEIn`. -/
lemma hasOrderPropertyGEIn_def {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] :
    HasOrderPropertyGEIn φ M =
      (∃ (a : ℕ → Fin m → M) (b : ℕ → Fin n → M),
        ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ j ≤ i) := rfl

/-- The $i \ge j$ order property of $\varphi$ in $\mathcal{M}$ is equivalent to the $i < j$
order property of $\neg \varphi$ in $\mathcal{M}$. -/
theorem hasOrderPropertyGEIn_iff_not {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] :
    HasOrderPropertyGEIn φ M ↔ Formula.HasOrderPropertyIn (∼φ) M := by
  rw [hasOrderPropertyGEIn_def, Formula.hasOrderPropertyIn_iff]
  refine exists₂_congr fun a b ↦ forall₂_congr fun i j ↦ ?_
  rw [Formula.realize_not, ← not_le]
  tauto

/-- A partitioned formula $\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ has the *order property*
($i \ge j$ form) over a theory $T$ if there exists a nonempty model $\mathcal{M} \models T$ in
which $\varphi$ has the order property. -/
def HasOrderPropertyGE {L : FirstOrder.Language.{u, v}} (T : L.Theory) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    HasOrderPropertyGEIn φ M

/-- Definitional unfolding of `HasOrderPropertyGE`. -/
lemma hasOrderPropertyGE_def {L : FirstOrder.Language.{u, v}} (T : L.Theory) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) :
    HasOrderPropertyGE T φ =
      (∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
        HasOrderPropertyGEIn φ M) := rfl

/-- Over any theory $T$, the $i \ge j$ order property of $\varphi$ coincides with the standard
$i < j$ order property `Theory.HasOrderProperty T φ`. -/
theorem hasOrderPropertyGE_iff_hasOrderProperty {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) :
    HasOrderPropertyGE T φ ↔ T.HasOrderProperty φ := by
  rw [← Theory.hasOrderProperty_not_iff (T := T) (φ := φ), hasOrderPropertyGE_def,
    Theory.hasOrderProperty_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hS, hN, hM, hGE⟩
    let _ : L.Structure M := hS
    exact ⟨M, hS, hN, hM, (hasOrderPropertyGEIn_iff_not φ M).mp hGE⟩
  · rintro ⟨M, hS, hN, hM, hNot⟩
    let _ : L.Structure M := hS
    exact ⟨M, hS, hN, hM, (hasOrderPropertyGEIn_iff_not φ M).mpr hNot⟩

/-- Universe-polymorphic introduction rule for `HasOrderPropertyGE`. -/
theorem hasOrderPropertyGE_of_model {L : FirstOrder.Language.{u, v}} {T : L.Theory}
    {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)} {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] (h : HasOrderPropertyGEIn φ M) :
    HasOrderPropertyGE T φ := by
  rw [hasOrderPropertyGE_iff_hasOrderProperty, ← Theory.hasOrderProperty_not_iff (T := T) (φ := φ)]
  exact Theory.HasOrderProperty.of_model ((hasOrderPropertyGEIn_iff_not φ M).mp h)

/-- The win-lose evaluation game $G(\mathcal{L}, T, \varphi, \mathcal{M})$ associated with a
partitioned formula $\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ and an $\mathcal{L}$-structure
$\mathcal{M}$: player 1 chooses an $m$-tuple $\mathbf{a} \in \mathcal{M}^m$, player 2 chooses an
$n$-tuple $\mathbf{b} \in \mathcal{M}^n$, and player 1 wins iff
$\mathcal{M} \models \varphi(\mathbf{a}; \mathbf{b})$. -/
noncomputable def formulaGame {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] :
    Game (Fin m → M) (Fin n → M) where
  payoff a b := by
    classical
    exact if φ.Realize (Sum.elim a b) then 1 else 0

/-- Payoff evaluation in `formulaGame φ M`. -/
@[simp]
theorem formulaGame_payoff {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M]
    (a : Fin m → M) (b : Fin n → M) :
    (formulaGame φ M).payoff a b = by
      classical
      exact if φ.Realize (Sum.elim a b) then 1 else 0 := rfl

/-- The formula game $G(\mathcal{L}, T, \varphi, \mathcal{M})$ is LNG-free if and only if
$\varphi$ does not have the order property in $\mathcal{M}$. -/
theorem formulaGame_isLNGFree_iff {L : FirstOrder.Language.{u, v}} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] :
    (formulaGame φ M).IsLNGFree ↔ ¬ HasOrderPropertyGEIn φ M := by
  classical
  rw [(formulaGame φ M).isLNGFree_iff_not_exists_seq, hasOrderPropertyGEIn_def]
  refine not_congr (exists₂_congr fun a b ↦ forall₂_congr fun i j ↦ ?_)
  simp only [formulaGame_payoff]
  by_cases hrel : φ.Realize (Sum.elim (a i) (b j))
  · by_cases hji : j ≤ i <;> simp [hrel, hji]
  · by_cases hji : j ≤ i <;> simp [hrel, hji]

/-- If a first-order theory $T$ is stable, then $G(\mathcal{L}, T, \varphi, \mathcal{M})$ is
totally minimax for every partitioned formula $\varphi$ and every model $\mathcal{M} \models T$ in
any universe. -/
theorem formulaGame_isTotallyMinimax_of_isStable {L : FirstOrder.Language.{u, v}}
    {T : L.Theory} (hT : T.IsStable) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    (M : Type w) [L.Structure M] [M ⊨ T] :
    (formulaGame φ M).IsTotallyMinimax := by
  rw [isTotallyMinimax_iff_isLNGFree, formulaGame_isLNGFree_iff]
  intro hGE
  by_cases hM : Nonempty M
  · have hOrd : T.HasOrderProperty φ :=
      (hasOrderPropertyGE_iff_hasOrderProperty T φ).mp
        (hasOrderPropertyGE_of_model hGE)
    exact hT m n φ hOrd
  · rcases hGE with ⟨a, b, hab⟩
    have hm0 : m = 0 := by
      by_contra hm_ne
      exact hM ⟨a 0 ⟨0, Nat.pos_of_ne_zero hm_ne⟩⟩
    subst hm0
    have h1 := hab 0 1
    have h2 := hab 1 1
    have heq : (Sum.elim (a 0) (b 1) : Fin 0 ⊕ Fin n → M) = Sum.elim (a 1) (b 1) := by
      funext z
      rcases z with i | j
      · exact i.elim0
      · rfl
    rw [heq] at h1
    have h10 : 1 ≤ 0 := h1.mp (h2.mpr le_rfl)
    omega

/-- A first-order theory $T$ in a language $\mathcal{L}$ is stable if and only if for every
$m, n \in \mathbb{N}$, every partitioned formula $\varphi(x_1, \dots, x_m; y_1, \dots, y_n)$ in
$\mathcal{L}$, and every nonempty model $\mathcal{M} \models T$, the associated win-lose game
$G(\mathcal{L}, T, \varphi, \mathcal{M})$ is totally minimax. -/
theorem isStable_iff_forall_formulaGame_isTotallyMinimax {L : FirstOrder.Language.{u, v}}
    (T : L.Theory) :
    T.IsStable ↔
      ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type (max u v))
        [L.Structure M] [Nonempty M] [M ⊨ T], (formulaGame φ M).IsTotallyMinimax := by
  refine ⟨fun hT m n φ M _ _ _ ↦ formulaGame_isTotallyMinimax_of_isStable hT φ M, fun hall ↦ ?_⟩
  rw [Theory.isStable_iff]
  intro m n φ
  rw [Theory.isStableFormula_iff, ← hasOrderPropertyGE_iff_hasOrderProperty,
    hasOrderPropertyGE_def]
  rintro ⟨M, hS, hNe, hM, hGE⟩
  let _ : L.Structure M := hS
  have : Nonempty M := hNe
  have : M ⊨ T := hM
  have hmin : (formulaGame φ M).IsTotallyMinimax := hall m n φ M
  rw [isTotallyMinimax_iff_isLNGFree, formulaGame_isLNGFree_iff] at hmin
  exact hmin hGE

end WinLoseGame.Arxiv231019314
