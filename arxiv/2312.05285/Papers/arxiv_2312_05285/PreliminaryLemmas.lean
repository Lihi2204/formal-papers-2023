module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Ajebbar, Elhoucien Elqorachi, "A
   generalization of the Cosine-Sine functional equation on a semigroup", arXiv:2312.05285 (v1),
   https://arxiv.org/abs/2312.05285. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05285.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Links with Fundamental Functional Equations for Generalized Cosine–Sine Solutions

Formalizes Section 3.3 of Omar Ajebbar and
Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on a semigroup*,
`arXiv:2312.05285v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_05285.lem_3_5`:
  structural reduction when $f^e \neq 0$ on $S^2$ and $h^e = \lambda f^e$.
- `Papers.arxiv_2312_05285.lem_3_6`:
  structural reduction when $f^e \neq 0$, $f^e = 0$ on $S^2$, and $h^e = \lambda f^e$.
- `Papers.arxiv_2312_05285.lem_3_7`:
  trichotomy when $\{f^e, h^e\}$ is linearly independent.
- `Papers.arxiv_2312_05285.lem_3_7_counterexample`:
  witness on a 3-element semigroup showing that in `\label{lem4}`(1) (`arXiv:2312.05285v1`,
  line 225) $\{f, g, h\}$ need not be linearly independent when $f^o = 0$ arises from Subcase B1.

## Source correspondence

- `A_generalization_of_cosine-sine.tex` (`arXiv:2312.05285v1`):
  - Section 3.3, `\label{lem2}` (lines 170–201): `lem_3_5`.
  - Section 3.3, `\label{lem3}` (lines 202–222): `lem_3_6`.
  - Section 3.3, `\label{lem4}` (lines 224–300): `lem_3_7`, `lem_3_7_counterexample`.

## Formalization Notes

- In `arXiv:2312.05285v1`, Section 3.3, Lemma 3.7 (`\label{lem4}`, line 225 and line 284),
  part (1) asserts that $\{f, g, h\}$ is linearly independent. In Subcase B1 (line 284), when
  $2\alpha \neq \beta^2$ and $f^o = 0$, the functions $f, g, h$ are even and satisfy
  (`eq17`), while $g = \alpha f + \beta h$ is linearly dependent on $\{f, h\}$. Formalized in
  `lem_3_7` without the spurious linear independence conjunct in (1), with witness in
  `lem_3_7_counterexample`.
-/

public section

namespace Papers.arxiv_2312_05285

open Function

section Helpers

private theorem oddPart_mul_involution_comm {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) (x y : S) :
    oddPart σ f (y * σ x) = oddPart σ f (x * σ y) := by
  have hodd := isInvolutionOdd_oddPart hσ f (y * σ x)
  rw [map_mul, hσ x] at hodd
  have hsk := lem_3_3_oddPart_skew hσ heq (σ y) x
  linear_combination hodd - hsk

private theorem linearIndependent_pair_iff {S : Type*} (u v : S → ℂ) :
    LinearIndependent ℂ ![u, v] ↔ ∀ a b : ℂ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli a b hab
    have hsum : ∑ i : Fin 2, ![a, b] i • ![u, v] i = 0 := by
      simpa [Fin.sum_univ_two] using hab
    have hall := hli ![a, b] hsum
    exact ⟨hall 0, hall 1⟩
  · intro h c hc
    have hsum : c 0 • u + c 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hc
    obtain ⟨hc0, hc1⟩ := h (c 0) (c 1) hsum
    intro i
    fin_cases i
    · exact hc0
    · exact hc1

private theorem linearIndependent_triple_iff {S : Type*} (u v w : S → ℂ) :
    LinearIndependent ℂ ![u, v, w] ↔
      ∀ a b c : ℂ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli a b c habc
    have hsum : ∑ i : Fin 3, ![a, b, c] i • ![u, v, w] i = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using habc
    have hall := hli ![a, b, c] hsum
    exact ⟨hall 0, hall 1, hall 2⟩
  · intro h g hg
    have hsum : g 0 • u + g 1 • v + g 2 • w = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    obtain ⟨hg0, hg1, hg2⟩ := h (g 0) (g 1) (g 2) hsum
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2

private theorem linearIndependent_add_smul_right {S : Type*} {u v : S → ℂ}
    (hli : LinearIndependent ℂ ![u, v]) (β : ℂ) :
    LinearIndependent ℂ ![u, β • u + v] := by
  rw [linearIndependent_pair_iff] at hli ⊢
  intro a b hab
  have hab' : (a + b * β) • u + b • v = 0 := by
    ext x
    have hx := congrFun hab x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  obtain ⟨h1, h2⟩ := hli (a + b * β) b hab'
  refine ⟨?_, h2⟩
  linear_combination h1 - β * h2

private theorem exists_det_ne_zero_of_linearIndependent_pair {S : Type*} {u v : S → ℂ}
    (hli : LinearIndependent ℂ ![u, v]) :
    ∃ z₁ z₂ : S, u z₁ * v z₂ - u z₂ * v z₁ ≠ 0 := by
  rw [linearIndependent_pair_iff] at hli
  by_contra! hdet
  have hu_ne : ∃ z₁ : S, u z₁ ≠ 0 := by
    by_contra! hu0
    have h1 := (hli 1 0 (by ext x; simp [hu0 x])).1
    exact one_ne_zero h1
  obtain ⟨z₁, hz₁⟩ := hu_ne
  have hcomb : v z₁ • u + (-u z₁) • v = 0 := by
    ext z₂
    have hd := hdet z₁ z₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hd
  have h0 := (hli (v z₁) (-u z₁) hcomb).2
  exact hz₁ (neg_eq_zero.mp h0)

end Helpers

private lemma isGenCosineSine_evenOdd {S : Type*} [Mul S] (σ : S → S) {f g h : S → ℂ}
    (heq : IsGenCosineSine σ f g h) (x y : S) :
    evenPart σ f (x * σ y) + oddPart σ f (x * σ y) =
      (evenPart σ f x + oddPart σ f x) * (evenPart σ g y + oddPart σ g y) +
      (evenPart σ g x + oddPart σ g x) * (evenPart σ f y + oddPart σ f y) +
      (evenPart σ h x + oddPart σ h x) * (evenPart σ h y + oddPart σ h y) := by
  have h1 := heq x y
  rw [← evenPart_add_oddPart σ f (x * σ y), ← evenPart_add_oddPart σ f x,
    ← evenPart_add_oddPart σ f y, ← evenPart_add_oddPart σ g x,
    ← evenPart_add_oddPart σ g y, ← evenPart_add_oddPart σ h x,
    ← evenPart_add_oddPart σ h y] at h1
  exact h1

section Section3_3

/-- **Lemma 3.5**: Let `(f, g, h)` be a solution of such that
`evenPart σ f` does not vanish identically on $S^2$ and `evenPart σ h = lam • evenPart σ f`.
Then there exists `mu : ℂ` with `oddPart σ g + lam • oddPart σ h = mu • oddPart σ f` such that
either `oddPart σ f = 0` and
`(evenPart σ f, evenPart σ g + (lam ^ 2 / 2) • evenPart σ f, oddPart σ h)`
satisfies the cosine–sine identity with minus sign, or
`evenPart σ g = (-mu) • evenPart σ f`
with `EqOnMulSquare (oddPart σ f)` and identities,. -/
theorem lem_3_5 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hfe_sq : ¬EqOnMulSquare (evenPart σ f)) {lam : ℂ}
    (hhe : evenPart σ h = lam • evenPart σ f) :
    ∃ mu : ℂ,
      (oddPart σ g + lam • oddPart σ h = mu • oddPart σ f) ∧
      ((oddPart σ f = 0 ∧ oddPart σ g = (-lam) • oddPart σ h ∧
        ∀ x y : S, evenPart σ f (x * y) =
          evenPart σ f x * (evenPart σ g y + (lam ^ 2 / 2) * evenPart σ f y) +
          evenPart σ f y * (evenPart σ g x + (lam ^ 2 / 2) * evenPart σ f x) -
          oddPart σ h x * oddPart σ h y) ∨
       (evenPart σ g = (-mu) • evenPart σ f ∧ EqOnMulSquare (oddPart σ f) ∧
        (∀ x y : S, evenPart σ f (x * y) + evenPart σ f (σ y * x) =
          2 * (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y) ∧
        (∀ x y : S, evenPart σ f (x * σ y) =
          (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y +
          2 * mu * oddPart σ f x * oddPart σ f y -
          lam * oddPart σ f x * oddPart σ h y -
          lam * oddPart σ h x * oddPart σ f y +
          oddPart σ h x * oddPart σ h y))) := by
  have heq02 : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) =
        2 * oddPart σ f x * evenPart σ g y +
        2 * (oddPart σ g x + lam * oddPart σ h x) * evenPart σ f y := by
    intro x y
    have h2 := lem_3_3_oddPart_eq hσ heq x y
    rw [hhe] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    linear_combination h2
  have hrel_sq : ∀ x y z : S,
      oddPart σ f x * evenPart σ g (y * z) +
        (oddPart σ g x + lam * oddPart σ h x) * evenPart σ f (y * z) = 0 := by
    intro x y z
    have h1 := heq02 x (y * z)
    have ht1 : oddPart σ f (x * (y * z)) = 0 := by
      rw [← mul_assoc]
      exact lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * σ (y * z)) = 0 := by
      rw [map_mul, ← mul_assoc]
      exact lem_3_3_oddPart_triple_eq_zero hσ heq x (σ y) (σ z)
    rw [ht1, ht2] at h1
    linear_combination -h1 / 2
  have hex_fe : ∃ y₀ z₀ : S, evenPart σ f (y₀ * z₀) ≠ 0 := by
    by_contra! h0
    exact hfe_sq h0
  obtain ⟨y₀, z₀, hy₀z₀⟩ := hex_fe
  let mu : ℂ := -(evenPart σ g (y₀ * z₀) / evenPart σ f (y₀ * z₀))
  have heq000 : oddPart σ g + lam • oddPart σ h = mu • oddPart σ f := by
    ext x
    have hr := hrel_sq x y₀ z₀
    dsimp only [mu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hy₀z₀]
    linear_combination hr
  have heq03 : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) =
        2 * oddPart σ f x * (evenPart σ g y + mu * evenPart σ f y) := by
    intro x y
    have h1 := heq02 x y
    have hm := congrFun heq000 x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
    linear_combination h1 + 2 * evenPart σ f y * hm
  have hprod_sq : ∀ x y z : S,
      oddPart σ f (x * y) * (evenPart σ g z + mu * evenPart σ f z) = 0 := by
    intro x y z
    have h1 := heq03 (x * y) z
    have ht1 : oddPart σ f (x * y * z) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * y * σ z) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z)
    rw [ht1, ht2] at h1
    linear_combination -h1 / 2
  refine ⟨mu, heq000, ?_⟩
  by_cases hge_mu : evenPart σ g = (-mu) • evenPart σ f
  · right
    have hfo_symm : ∀ x y : S, oddPart σ f (x * y) + oddPart σ f (x * σ y) = 0 := by
      intro x y
      have h1 := heq03 x y
      rw [hge_mu] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      linear_combination h1
    have heq14_aux : ∀ x y : S,
        evenPart σ f (x * y) + evenPart σ f (x * σ y) =
          2 * (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y := by
      intro x y
      have h3 := lem_3_3_evenPart_eq hσ heq x y
      rw [hge_mu, hhe] at h3
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      linear_combination h3
    have heq14 : ∀ x y : S,
        evenPart σ f (x * y) + evenPart σ f (σ y * x) =
          2 * (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y := by
      intro x y
      have hc := lem_3_3_evenPart_central hσ heq x (σ y)
      rw [← hc]
      exact heq14_aux x y
    have heq014 : ∀ x y : S,
        f (x * y) + f (x * σ y) =
          2 * (lam ^ 2 - 2 * mu) * evenPart σ f x * evenPart σ f y := by
      intro x y
      have h1 := hfo_symm x y
      have h2 := heq14_aux x y
      have hd1 := evenPart_add_oddPart σ f (x * y)
      have hd2 := evenPart_add_oddPart σ f (x * σ y)
      linear_combination h1 + h2 - hd1 - hd2
    have hf_central : ∀ x y : S, f (x * y) = f (y * x) := by
      intro x y
      have hxy := heq014 x y
      have hyx := heq014 y x
      have hsymm : f (x * σ y) = f (y * σ x) := by
        rw [heq x y, heq y x]
        ring
      linear_combination hxy - hyx - hsymm
    have hfo_sq : EqOnMulSquare (oddPart σ f) := by
      intro x y
      have hsk := lem_3_3_oddPart_skew hσ heq x y
      have hd1 := evenPart_add_oddPart σ f (x * y)
      have hd2 := evenPart_add_oddPart σ f (y * x)
      have hc1 := hf_central x y
      have hc2 := lem_3_3_evenPart_central hσ heq x y
      have htwo : (2 : ℂ) * oddPart σ f (x * y) = 0 := by
        linear_combination hsk + hd1 - hd2 + hc1 - hc2
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
    refine ⟨hge_mu, hfo_sq, heq14, ?_⟩
    intro x y
    have h1 := isGenCosineSine_evenOdd σ heq x y
    have hfo_zero : oddPart σ f (x * σ y) = 0 := hfo_sq x (σ y)
    have hgx_e := congrFun hge_mu x
    have hgy_e := congrFun hge_mu y
    have hhx_e := congrFun hhe x
    have hhy_e := congrFun hhe y
    have hgx_o := congrFun heq000 x
    have hgy_o := congrFun heq000 y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgx_e hgy_e hhx_e hhy_e hgx_o hgy_o
    rw [hfo_zero, hgx_e, hgy_e, hhx_e, hhy_e] at h1
    linear_combination
      h1 + (evenPart σ f y + oddPart σ f y) * hgx_o + (evenPart σ f x + oddPart σ f x) * hgy_o
  · left
    have hex_z : ∃ z₁ : S, evenPart σ g z₁ + mu * evenPart σ f z₁ ≠ 0 := by
      by_contra! h0
      apply hge_mu
      ext z
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination h0 z
    obtain ⟨z₁, hz₁⟩ := hex_z
    have hfo_sq : ∀ x y : S, oddPart σ f (x * y) = 0 := by
      intro x y
      exact (mul_eq_zero.mp (hprod_sq x y z₁)).resolve_right hz₁
    have hfo_zero : oddPart σ f = 0 := by
      ext x
      have h1 := heq03 x z₁
      rw [hfo_sq x z₁, hfo_sq x (σ z₁), add_zero] at h1
      have h2 : (2 * (evenPart σ g z₁ + mu * evenPart σ f z₁)) * oddPart σ f x = 0 := by
        linear_combination -h1
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hz₁)
    have hgo_eq : oddPart σ g = (-lam) • oddPart σ h := by
      ext x
      have hm := congrFun heq000 x
      rw [hfo_zero] at hm
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero] at hm ⊢
      linear_combination hm
    refine ⟨hfo_zero, hgo_eq, ?_⟩
    have hf_even : f = evenPart σ f := by
      have hd := evenPart_add_oddPart_fun σ f
      rw [hfo_zero, add_zero] at hd
      exact hd.symm
    have hfe_inv : ∀ u : S, evenPart σ f (σ u) = evenPart σ f u :=
      isInvolutionEven_evenPart hσ f
    have hdiff : ∀ x y : S,
        evenPart σ f (x * y) - evenPart σ f (x * σ y) = -2 * oddPart σ h x * oddPart σ h y := by
      intro x y
      have h1 := heq x y
      have h2 : f (x * y) = f x * g (σ y) + g x * f (σ y) + h x * h (σ y) := by
        simpa [hσ y] using heq x (σ y)
      rw [hf_even] at h1 h2
      rw [hfe_inv y] at h2
      have hgy_o := congrFun hgo_eq y
      have hhx_e := congrFun hhe x
      simp only [Pi.smul_apply, smul_eq_mul, oddPart_apply, evenPart_apply] at hgy_o hhx_e
      rw [hf_even, hfe_inv x] at hhx_e
      have hgy_sub : g y - g (σ y) = -lam * (h y - h (σ y)) := by linear_combination 2 * hgy_o
      have hhx_add : h x + h (σ x) = 2 * lam * evenPart σ f x := by linear_combination 2 * hhx_e
      have hsub : evenPart σ f (x * y) - evenPart σ f (x * σ y) =
          evenPart σ f x * (g (σ y) - g y) + h x * (h (σ y) - h y) := by
        linear_combination h2 - h1
      have hcalc : (evenPart σ f x * (g (σ y) - g y) + h x * (h (σ y) - h y)) +
          2 * ((h x - h (σ x)) / 2) * ((h y - h (σ y)) / 2) = 0 := by
        linear_combination -evenPart σ f x * hgy_sub - ((h y - h (σ y)) / 2) * hhx_add
      simp only [oddPart_apply]
      linear_combination hsub + hcalc
    intro x y
    have h3 := lem_3_3_evenPart_eq hσ heq x y
    have hd := hdiff x y
    rw [hhe] at h3
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    linear_combination (h3 + hd) / 2

/-- **Lemma 3.6**: Let `(f, g, h)` be a solution of such that
`evenPart σ f ≠ 0`, `EqOnMulSquare (evenPart σ f)`, and `evenPart σ h = lam • evenPart σ f`.
Setting `k := (-(lam ^ 2 / 2)) • oddPart σ f + oddPart σ g + lam • oddPart σ h`, we have
`evenPart σ g = (-(lam ^ 2 / 2)) • evenPart σ f`,
`oddPart σ f (x * σ y) = k x * evenPart σ f y + evenPart σ f x * k y`, and
`oddPart σ f x * oddPart σ g y + oddPart σ g x * oddPart σ f y +
oddPart σ h x * oddPart σ h y = 0`. -/
theorem lem_3_6 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hfe_ne : evenPart σ f ≠ 0) (hfe_sq : EqOnMulSquare (evenPart σ f)) {lam : ℂ}
    (hhe : evenPart σ h = lam • evenPart σ f) :
    let k : S → ℂ := (-(lam ^ 2 / 2)) • oddPart σ f + oddPart σ g + lam • oddPart σ h
    evenPart σ g = (-(lam ^ 2 / 2)) • evenPart σ f ∧
    (∀ x y : S, oddPart σ f (x * σ y) = k x * evenPart σ f y + evenPart σ f x * k y) ∧
    (∀ x y : S,
      oddPart σ f x * oddPart σ g y + oddPart σ g x * oddPart σ f y +
      oddPart σ h x * oddPart σ h y = 0) := by
  intro k
  have hge_eq : evenPart σ g = (-(lam ^ 2 / 2)) • evenPart σ f := by
    have hsymm : ∀ x y : S,
        evenPart σ f x * (evenPart σ g y + (lam ^ 2 / 2) * evenPart σ f y) +
        (evenPart σ g x + (lam ^ 2 / 2) * evenPart σ f x) * evenPart σ f y = 0 := by
      intro x y
      have h3 := lem_3_3_evenPart_eq hσ heq x y
      rw [hfe_sq x y, hfe_sq x (σ y), hhe] at h3
      simp only [Pi.smul_apply, smul_eq_mul] at h3
      linear_combination -h3 / 2
    rcases eq_zero_of_mul_add_mul_symm_eq_zero hsymm with h0 | h1
    · exact absurd h0 hfe_ne
    · ext y
      have hy := congrFun h1 y
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy ⊢
      linear_combination hy
  have heq160 : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) = 2 * k x * evenPart σ f y := by
    intro x y
    have h2 := lem_3_3_oddPart_eq hσ heq x y
    rw [hge_eq, hhe] at h2
    simp only [k, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination h2
  have heq15 : ∀ x y : S,
      oddPart σ f (x * σ y) = k x * evenPart σ f y + evenPart σ f x * k y := by
    intro x y
    have hxy := heq160 x y
    have hyx := heq160 y x
    have hsk := lem_3_3_oddPart_skew hσ heq x y
    have hcomm := oddPart_mul_involution_comm hσ heq x y
    linear_combination (hxy + hyx - hsk - hcomm) / 2
  refine ⟨hge_eq, heq15, ?_⟩
  intro x y
  have h1 := isGenCosineSine_evenOdd σ heq x y
  have h15 := heq15 x y
  have hfe_0 : evenPart σ f (x * σ y) = 0 := hfe_sq x (σ y)
  have hgx_e := congrFun hge_eq x
  have hgy_e := congrFun hge_eq y
  have hhx_e := congrFun hhe x
  have hhy_e := congrFun hhe y
  simp only [Pi.smul_apply, smul_eq_mul] at hgx_e hgy_e hhx_e hhy_e
  rw [hfe_0, hgx_e, hgy_e, hhx_e, hhy_e] at h1
  dsimp only [k, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h15
  linear_combination -h1 + h15

private theorem lem_3_7_case_indep_even {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli3 : LinearIndependent ℂ ![evenPart σ f, evenPart σ g, evenPart σ h]) :
    IsInvolutionEven σ f ∧ IsInvolutionEven σ g ∧ IsInvolutionEven σ h ∧
      LinearIndependent ℂ ![f, g, h] ∧ IsCosineSineAddition f g h := by
  have hli_iff :=
    (linearIndependent_triple_iff (evenPart σ f) (evenPart σ g) (evenPart σ h)).mp hli3
  have hfo_sq : ∀ x y : S, oddPart σ f (x * y) = 0 := by
    intro x y
    have hcomb :
        oddPart σ g (x * y) • evenPart σ f +
        oddPart σ f (x * y) • evenPart σ g +
        oddPart σ h (x * y) • evenPart σ h = 0 := by
      ext z
      have h2 := lem_3_3_oddPart_eq hσ heq (x * y) z
      have ht1 : oddPart σ f (x * y * z) = 0 :=
        lem_3_3_oddPart_triple_eq_zero hσ heq x y z
      have ht2 : oddPart σ f (x * y * σ z) = 0 :=
        lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z)
      rw [ht1, ht2] at h2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h2 / 2
    exact (hli_iff _ _ _ hcomb).2.1
  have hodd_zero : oddPart σ f = 0 ∧ oddPart σ g = 0 ∧ oddPart σ h = 0 := by
    have hall : ∀ x : S, oddPart σ g x = 0 ∧ oddPart σ f x = 0 ∧ oddPart σ h x = 0 := by
      intro x
      have hcomb :
          oddPart σ g x • evenPart σ f +
          oddPart σ f x • evenPart σ g +
          oddPart σ h x • evenPart σ h = 0 := by
        ext y
        have h2 := lem_3_3_oddPart_eq hσ heq x y
        rw [hfo_sq x y, hfo_sq x (σ y)] at h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linear_combination -h2 / 2
      exact hli_iff _ _ _ hcomb
    exact ⟨funext fun x ↦ (hall x).2.1, funext fun x ↦ (hall x).1, funext fun x ↦ (hall x).2.2⟩
  obtain ⟨hfo0, hgo0, hho0⟩ := hodd_zero
  have hf_even : IsInvolutionEven σ f := (oddPart_eq_zero_iff σ f).mp hfo0
  have hg_even : IsInvolutionEven σ g := (oddPart_eq_zero_iff σ g).mp hgo0
  have hh_even : IsInvolutionEven σ h := (oddPart_eq_zero_iff σ h).mp hho0
  have hf_eq : evenPart σ f = f := (evenPart_eq_self_iff σ f).mpr hf_even
  have hg_eq : evenPart σ g = g := (evenPart_eq_self_iff σ g).mpr hg_even
  have hh_eq : evenPart σ h = h := (evenPart_eq_self_iff σ h).mpr hh_even
  have hli_fgh : LinearIndependent ℂ ![f, g, h] := by
    rw [← hf_eq, ← hg_eq, ← hh_eq]
    exact hli3
  refine ⟨hf_even, hg_even, hh_even, hli_fgh, ?_⟩
  intro x y
  have h1 := heq x (σ y)
  rw [hσ y, hf_even y, hg_even y, hh_even y] at h1
  exact h1

private theorem lem_3_7_subcase_B1 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    {alpha beta : ℂ}
    (hge : evenPart σ g = alpha • evenPart σ f + beta • evenPart σ h)
    (hgo : oddPart σ g = (-alpha) • oddPart σ f)
    (hho : oddPart σ h = (-beta) • oddPart σ f)
    (hfo_symm : ∀ x y : S, oddPart σ f (x * y) + oddPart σ f (x * σ y) = 0) :
    (IsInvolutionEven σ f ∧ IsInvolutionEven σ g ∧ IsInvolutionEven σ h ∧
      IsCosineSineAddition f g h) ∨
    (∃ beta' : ℂ, IsCosineSineAddition (evenPart σ f) (evenPart σ g) (evenPart σ h) ∧
      EqOnMulSquare (oddPart σ f) ∧
      evenPart σ g = (beta' ^ 2 / 2) • evenPart σ f + beta' • evenPart σ h ∧
      oddPart σ g = (-(beta' ^ 2 / 2)) • oddPart σ f ∧
      oddPart σ h = (-beta') • oddPart σ f) := by
  have hfo_sq : EqOnMulSquare (oddPart σ f) := by
    intro x y
    have hxy := hfo_symm x y
    have hyx := hfo_symm y x
    have hsk := lem_3_3_oddPart_skew hσ heq x y
    have hcomm := oddPart_mul_involution_comm hσ heq x y
    have htwo : (2 : ℂ) * oddPart σ f (x * y) = 0 := by
      linear_combination hxy - hyx + hsk + hcomm
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  let H : S → ℂ := beta • evenPart σ f + evenPart σ h
  let c : ℂ := 2 * alpha - beta ^ 2
  have heq27_inv : ∀ x y : S,
      evenPart σ f (x * σ y) =
        c * evenPart σ f x * evenPart σ f y + H x * H y -
        c * oddPart σ f x * oddPart σ f y := by
    intro x y
    have h1 := isGenCosineSine_evenOdd σ heq x y
    have hfo0 : oddPart σ f (x * σ y) = 0 := hfo_sq x (σ y)
    have hgx_e := congrFun hge x
    have hgy_e := congrFun hge y
    have hgx_o := congrFun hgo x
    have hgy_o := congrFun hgo y
    have hhx_o := congrFun hho x
    have hhy_o := congrFun hho y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgx_e hgy_e hgx_o hgy_o hhx_o hhy_o
    rw [hfo0, hgx_e, hgy_e, hgx_o, hgy_o, hhx_o, hhy_o] at h1
    dsimp only [H, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h1
  have hH_even : IsInvolutionEven σ H :=
    (isInvolutionEven_evenPart hσ f).smul beta |>.add (isInvolutionEven_evenPart hσ h)
  have heq27 : ∀ x y : S,
      evenPart σ f (x * y) =
        c * evenPart σ f x * evenPart σ f y + H x * H y +
        c * oddPart σ f x * oddPart σ f y := by
    intro x y
    have h1 := heq27_inv x (σ y)
    rw [hσ y, isInvolutionEven_evenPart hσ f y, hH_even y,
      isInvolutionOdd_oddPart hσ f y] at h1
    linear_combination h1
  have hassoc_H : ∀ x y z : S,
      c * evenPart σ f (x * y) * evenPart σ f z + H (x * y) * H z =
        c * evenPart σ f (z * x) * evenPart σ f y + H (z * x) * H y := by
    intro x y z
    have h1 := heq27 (x * y) z
    have h2 := heq27 (z * x) y
    rw [hfo_sq x y] at h1
    rw [hfo_sq z x] at h2
    have hfe_c : evenPart σ f ((x * y) * z) = evenPart σ f ((z * x) * y) := by
      rw [mul_assoc, lem_3_3_evenPart_central hσ heq x (y * z), mul_assoc,
        lem_3_3_evenPart_central hσ heq y (z * x)]
    linear_combination -h1 + h2 + hfe_c
  have hli_H : LinearIndependent ℂ ![evenPart σ f, H] :=
    linearIndependent_add_smul_right hli beta
  obtain ⟨z₁, z₂, hdet⟩ := exists_det_ne_zero_of_linearIndependent_pair hli_H
  have hc_fe_even : ∀ x y : S, c * evenPart σ f (x * y) = c * evenPart σ f (x * σ y) := by
    intro x y
    have h1 := hassoc_H x y z₁
    have h2 := hassoc_H x y z₂
    have h1' := hassoc_H x (σ y) z₁
    have h2' := hassoc_H x (σ y) z₂
    have hfe_y := isInvolutionEven_evenPart hσ f y
    have hH_y := hH_even y
    have hid :
        (evenPart σ f z₁ * H z₂ - evenPart σ f z₂ * H z₁) *
          (c * evenPart σ f (x * y) - c * evenPart σ f (x * σ y)) = 0 := by
      linear_combination
        H z₂ * (h1 - h1') - H z₁ * (h2 - h2') -
        (c * evenPart σ f (z₁ * x) * H z₂ - c * evenPart σ f (z₂ * x) * H z₁) * hfe_y -
        (H (z₁ * x) * H z₂ - H (z₂ * x) * H z₁) * hH_y
    have hsub0 := (mul_eq_zero.mp hid).resolve_left hdet
    exact sub_eq_zero.mp hsub0
  have hc_fo : ∀ x : S, c * oddPart σ f x = 0 := by
    intro x
    have h1 := hc_fe_even x x
    have h2 := heq27 x x
    have h3 := heq27_inv x x
    have htwo : 2 * (c * oddPart σ f x) * (c * oddPart σ f x) = 0 := by
      linear_combination h1 - c * h2 + c * h3
    have hsq0 : (c * oddPart σ f x) * (c * oddPart σ f x) = 0 := by
      linear_combination htwo / 2
    exact mul_self_eq_zero.mp hsq0
  by_cases hc0 : c = 0
  · right
    have halpha : alpha = beta ^ 2 / 2 := by
      dsimp only [c] at hc0
      linear_combination hc0 / 2
    refine ⟨beta, ?_, hfo_sq, ?_, ?_, hho⟩
    · intro x y
      have h1 := heq27 x y
      simp only [hc0, zero_mul, zero_add, add_zero] at h1
      have hgx_e := congrFun hge x
      have hgy_e := congrFun hge y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, halpha] at hgx_e hgy_e
      dsimp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      linear_combination h1 - evenPart σ f x * hgy_e - evenPart σ f y * hgx_e
    · rw [hge, halpha]
    · rw [hgo, halpha]
  · left
    have hfo0 : oddPart σ f = 0 := by
      ext x
      exact (mul_eq_zero.mp (hc_fo x)).resolve_left hc0
    have hgo0 : oddPart σ g = 0 := by
      rw [hgo, hfo0, smul_zero]
    have hho0 : oddPart σ h = 0 := by
      rw [hho, hfo0, smul_zero]
    have hf_even : IsInvolutionEven σ f := (oddPart_eq_zero_iff σ f).mp hfo0
    have hg_even : IsInvolutionEven σ g := (oddPart_eq_zero_iff σ g).mp hgo0
    have hh_even : IsInvolutionEven σ h := (oddPart_eq_zero_iff σ h).mp hho0
    refine ⟨hf_even, hg_even, hh_even, ?_⟩
    intro x y
    have h1 := heq x (σ y)
    rw [hσ y, hf_even y, hg_even y, hh_even y] at h1
    exact h1

private theorem lem_3_7_subcase_B2 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    {alpha beta lam : ℂ}
    (hge : evenPart σ g = alpha • evenPart σ f + beta • evenPart σ h)
    (heq18 : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) =
        2 * (beta • oddPart σ f + oddPart σ h) x *
          (lam * evenPart σ f y + evenPart σ h y))
    (heq22 : ∀ x y z : S,
      (alpha • oddPart σ f + oddPart σ g) x * evenPart σ f (y * z) +
        (beta • oddPart σ f + oddPart σ h) x * evenPart σ h (y * z) = 0)
    (heq23 : ∀ x y : S,
      oddPart σ g (x * y) = -alpha * oddPart σ f (x * y) ∧
      oddPart σ h (x * y) = -beta * oddPart σ f (x * y))
    (hF₂_ne : beta • oddPart σ f + oddPart σ h ≠ 0) :
    ∃ beta' : ℂ,
      beta' • oddPart σ f + oddPart σ h ≠ 0 ∧
      g = (beta' ^ 2 / 2) • f + beta' • h ∧
      ∀ x y : S, f (x * σ y) = (beta' * f x + h x) * (beta' * f y + h y) := by
  have hex_a : ∃ a₀ : S, (beta • oddPart σ f + oddPart σ h) a₀ ≠ 0 := by
    by_contra! h0
    exact hF₂_ne (funext h0)
  obtain ⟨a₀, ha₀⟩ := hex_a
  have hhe_central : ∀ y z : S, evenPart σ h (y * z) = evenPart σ h (z * y) := by
    intro y z
    have h1 := heq22 a₀ y z
    have h2 := heq22 a₀ z y
    have hfe_c := lem_3_3_evenPart_central hσ heq y z
    have hm :
        (beta • oddPart σ f + oddPart σ h) a₀ *
          (evenPart σ h (y * z) - evenPart σ h (z * y)) = 0 := by
      linear_combination h1 - h2 - (alpha • oddPart σ f + oddPart σ g) a₀ * hfe_c
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha₀)
  have hge_central : ∀ y z : S, evenPart σ g (y * z) = evenPart σ g (z * y) := by
    intro y z
    have h1 := congrFun hge (y * z)
    have h2 := congrFun hge (z * y)
    have hfe_c := lem_3_3_evenPart_central hσ heq y z
    have hhe_c := hhe_central y z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    linear_combination h1 - h2 + alpha * hfe_c + beta * hhe_c
  let phi : S → ℂ := alpha • f - g + beta • h
  have hphi_mul : ∀ x y z : S,
      evenPart σ f (x * y * z) - evenPart σ f (x * z * y) =
        2 * phi x * oddPart σ f (y * z) := by
    intro x y z
    have h1 := heq x (σ (y * z))
    rw [hσ (y * z), ← mul_assoc] at h1
    have h2 := heq x (σ (z * y))
    rw [hσ (z * y), ← mul_assoc] at h2
    have hfd1 := evenPart_add_oddPart σ f (x * y * z)
    have hfd2 := evenPart_add_oddPart σ f (x * z * y)
    have ht1 : oddPart σ f (x * y * z) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * z * y) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x z y
    have hf_sub1 := evenPart_sub_oddPart σ f (y * z)
    have hf_sub2 := evenPart_sub_oddPart σ f (z * y)
    have hg_sub1 := evenPart_sub_oddPart σ g (y * z)
    have hg_sub2 := evenPart_sub_oddPart σ g (z * y)
    have hh_sub1 := evenPart_sub_oddPart σ h (y * z)
    have hh_sub2 := evenPart_sub_oddPart σ h (z * y)
    have hfe_c := lem_3_3_evenPart_central hσ heq y z
    have hge_c := hge_central y z
    have hhe_c := hhe_central y z
    have hfo_sk := lem_3_3_oddPart_skew hσ heq y z
    obtain ⟨hgo1, hho1⟩ := heq23 y z
    obtain ⟨hgo2, hho2⟩ := heq23 z y
    have hf_diff : f (σ (y * z)) - f (σ (z * y)) = -2 * oddPart σ f (y * z) := by
      linear_combination -hf_sub1 + hf_sub2 + hfe_c + hfo_sk
    have hg_diff : g (σ (y * z)) - g (σ (z * y)) = 2 * alpha * oddPart σ f (y * z) := by
      linear_combination -hg_sub1 + hg_sub2 + hge_c - hgo1 + hgo2 - alpha * hfo_sk
    have hh_diff : h (σ (y * z)) - h (σ (z * y)) = 2 * beta * oddPart σ f (y * z) := by
      linear_combination -hh_sub1 + hh_sub2 + hhe_c - hho1 + hho2 - beta * hfo_sk
    dsimp only [phi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      h1 - h2 + hfd1 - hfd2 - ht1 + ht2 +
      f x * hg_diff + g x * hf_diff + h x * hh_diff
  have heq28 : ∀ x y z : S,
      phi x * oddPart σ f (y * z) = -phi z * oddPart σ f (y * x) := by
    intro x y z
    have h1 := hphi_mul x y z
    have h2 := hphi_mul z x y
    have hfe_c1 : evenPart σ f (x * y * z) = evenPart σ f (z * x * y) := by
      rw [lem_3_3_evenPart_central hσ heq (x * y) z, ← mul_assoc]
    have hfe_c2 : evenPart σ f (x * z * y) = evenPart σ f (z * y * x) := by
      rw [mul_assoc, lem_3_3_evenPart_central hσ heq x (z * y)]
    have hsk := lem_3_3_oddPart_skew hσ heq x y
    have htwo : 2 * (phi x * oddPart σ f (y * z) + phi z * oddPart σ f (y * x)) = 0 := by
      linear_combination -h1 + h2 + hfe_c1 - hfe_c2 + 2 * phi z * hsk
    have hsum0 := (mul_eq_zero.mp htwo).resolve_left two_ne_zero
    linear_combination hsum0
  have hex_fo : ∃ u₀ v₀ : S, oddPart σ f (u₀ * v₀) ≠ 0 := by
    by_contra! hfo0
    have hlin : lam • evenPart σ f + (1 : ℂ) • evenPart σ h = 0 := by
      ext y
      have h1 := heq18 a₀ y
      rw [hfo0 a₀ y, hfo0 a₀ (σ y), add_zero] at h1
      have hm : (2 * (beta • oddPart σ f + oddPart σ h) a₀) *
          (lam * evenPart σ f y + evenPart σ h y) = 0 := by
        linear_combination -h1
      have hy := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero two_ne_zero ha₀)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      exact hy
    have h1 := ((linearIndependent_pair_iff _ _).mp hli lam 1 hlin).2
    exact one_ne_zero h1
  obtain ⟨u₀, v₀, huv₀⟩ := hex_fo
  have hphi_v₀ : phi v₀ = 0 := by
    have h1 := heq28 v₀ u₀ v₀
    have htwo : (2 * oddPart σ f (u₀ * v₀)) * phi v₀ = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp htwo).resolve_left (mul_ne_zero two_ne_zero huv₀)
  have hphi_zero : phi = 0 := by
    ext x
    have h1 := heq28 x u₀ v₀
    rw [hphi_v₀] at h1
    simp only [neg_zero, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right huv₀
  have hg_eq : g = alpha • f + beta • h := by
    ext x
    have hx := congrFun hphi_zero x
    dsimp only [phi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination -hx
  have halpha : alpha = beta ^ 2 / 2 := by
    have hgo_uv : oddPart σ g (u₀ * v₀) =
        alpha * oddPart σ f (u₀ * v₀) + beta * oddPart σ h (u₀ * v₀) := by
      have hg_o := congrArg (oddPart σ) hg_eq
      rw [oddPart_add, oddPart_smul, oddPart_smul] at hg_o
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg_o (u₀ * v₀)
    obtain ⟨hgo1, hho1⟩ := heq23 u₀ v₀
    have hm : (2 * alpha - beta ^ 2) * oddPart σ f (u₀ * v₀) = 0 := by
      linear_combination -hgo_uv + hgo1 - beta * hho1
    have hc0 := (mul_eq_zero.mp hm).resolve_right huv₀
    linear_combination hc0 / 2
  refine ⟨beta, hF₂_ne, ?_, ?_⟩
  · rw [hg_eq, halpha]
  · intro x y
    have h1 := heq x y
    have hgx := congrFun hg_eq x
    have hgy := congrFun hg_eq y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, halpha] at hgx hgy
    rw [hgx, hgy] at h1
    linear_combination h1

private theorem lem_3_7_case_dep_even {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    (hdep3 : ¬LinearIndependent ℂ ![evenPart σ f, evenPart σ g, evenPart σ h]) :
    (IsInvolutionEven σ f ∧ IsInvolutionEven σ g ∧ IsInvolutionEven σ h ∧
      IsCosineSineAddition f g h) ∨
    (∃ beta : ℂ, IsCosineSineAddition (evenPart σ f) (evenPart σ g) (evenPart σ h) ∧
      EqOnMulSquare (oddPart σ f) ∧
      evenPart σ g = (beta ^ 2 / 2) • evenPart σ f + beta • evenPart σ h ∧
      oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f ∧
      oddPart σ h = (-beta) • oddPart σ f) ∨
    (∃ beta : ℂ, beta • oddPart σ f + oddPart σ h ≠ 0 ∧
      g = (beta ^ 2 / 2) • f + beta • h ∧
      ∀ x y : S, f (x * σ y) = (beta * f x + h x) * (beta * f y + h y)) := by
  rw [linearIndependent_triple_iff] at hdep3
  push Not at hdep3
  obtain ⟨a, b, c, habc, habc_ne⟩ := hdep3
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hac : a • evenPart σ f + c • evenPart σ h = 0 := by
      simpa [hb0] using habc
    obtain ⟨ha0, hc0⟩ := (linearIndependent_pair_iff _ _).mp hli a c hac
    exact habc_ne ha0 hb0 hc0
  let alpha : ℂ := -a / b
  let beta : ℂ := -c / b
  have hge : evenPart σ g = alpha • evenPart σ f + beta • evenPart σ h := by
    ext x
    have hx := congrFun habc x
    dsimp only [alpha, beta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    field_simp [hb_ne]
    linear_combination hx
  let F₁ : S → ℂ := alpha • oddPart σ f + oddPart σ g
  let F₂ : S → ℂ := beta • oddPart σ f + oddPart σ h
  have heq18_raw : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) =
        2 * F₁ x * evenPart σ f y + 2 * F₂ x * evenPart σ h y := by
    intro x y
    have h2 := lem_3_3_oddPart_eq hσ heq x y
    rw [hge] at h2
    dsimp only [F₁, F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    linear_combination h2
  have heq20 : ∀ x y : S,
      evenPart σ f (x * y) + evenPart σ f (x * σ y) =
        2 * (2 * alpha * evenPart σ f x * evenPart σ f y +
          beta * (evenPart σ f x * evenPart σ h y + evenPart σ h x * evenPart σ f y) +
          evenPart σ h x * evenPart σ h y) := by
    intro x y
    have h3 := lem_3_3_evenPart_eq hσ heq x y
    rw [hge] at h3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h3
    dsimp only [alpha, beta] at h3 ⊢
    linear_combination h3
  have heq21 : ∀ x y z : S,
      F₁ (x * y) * evenPart σ f z + F₂ (x * y) * evenPart σ h z = 0 := by
    intro x y z
    have h1 := heq18_raw (x * y) z
    have ht1 : oddPart σ f (x * y * z) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * y * σ z) = 0 :=
      lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z)
    rw [ht1, ht2] at h1
    linear_combination -h1 / 2
  have heq22 : ∀ x y z : S,
      F₁ x * evenPart σ f (y * z) + F₂ x * evenPart σ h (y * z) = 0 := by
    intro x y z
    have h1 := heq18_raw x (y * z)
    have ht1 : oddPart σ f (x * (y * z)) = 0 := by
      rw [← mul_assoc]
      exact lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * σ (y * z)) = 0 := by
      rw [map_mul, ← mul_assoc]
      exact lem_3_3_oddPart_triple_eq_zero hσ heq x (σ y) (σ z)
    rw [ht1, ht2] at h1
    linear_combination -h1 / 2
  have heq23 : ∀ x y : S,
      oddPart σ g (x * y) = -alpha * oddPart σ f (x * y) ∧
      oddPart σ h (x * y) = -beta * oddPart σ f (x * y) := by
    intro x y
    have hcomb : F₁ (x * y) • evenPart σ f + F₂ (x * y) • evenPart σ h = 0 := by
      ext z
      exact heq21 x y z
    obtain ⟨hF1, hF2⟩ := (linearIndependent_pair_iff _ _).mp hli (F₁ (x * y)) (F₂ (x * y)) hcomb
    dsimp only [F₁, F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hF1 hF2
    exact ⟨by linear_combination hF1, by linear_combination hF2⟩
  have hex_fe : ∃ y₀ z₀ : S, evenPart σ f (y₀ * z₀) ≠ 0 := by
    by_contra! hfe0
    have hbilin : ∀ x y : S,
        2 * alpha * evenPart σ f x * evenPart σ f y +
          beta * (evenPart σ f x * evenPart σ h y + evenPart σ h x * evenPart σ f y) +
          evenPart σ h x * evenPart σ h y = 0 := by
      intro x y
      have h1 := heq20 x y
      rw [hfe0 x y, hfe0 x (σ y), add_zero] at h1
      linear_combination -h1 / 2
    by_cases hdisc : 2 * alpha = beta ^ 2
    · have hlin : beta • evenPart σ f + (1 : ℂ) • evenPart σ h = 0 := by
        ext x
        have h1 := hbilin x x
        have hsq : (beta * evenPart σ f x + evenPart σ h x) *
            (beta * evenPart σ f x + evenPart σ h x) = 0 := by
          linear_combination h1 - evenPart σ f x * evenPart σ f x * hdisc
        have hx := mul_self_eq_zero.mp hsq
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
        exact hx
      have h1 := ((linearIndependent_pair_iff _ _).mp hli beta 1 hlin).2
      exact one_ne_zero h1
    · obtain ⟨x₁, x₂, hdet⟩ := exists_det_ne_zero_of_linearIndependent_pair hli
      have hdisc_ne : 2 * alpha - beta ^ 2 ≠ 0 := sub_ne_zero.mpr hdisc
      have hfe_zero : evenPart σ f = 0 := by
        ext x
        have h1 := hbilin x x₁
        have h2 := hbilin x x₂
        have hm :
            ((2 * alpha - beta ^ 2) *
              (evenPart σ f x₁ * evenPart σ h x₂ - evenPart σ f x₂ * evenPart σ h x₁)) *
              evenPart σ f x = 0 := by
          linear_combination
            (beta * evenPart σ f x₂ + evenPart σ h x₂) * h1 -
            (beta * evenPart σ f x₁ + evenPart σ h x₁) * h2
        exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hdisc_ne hdet)
      have h1 := ((linearIndependent_pair_iff _ _).mp hli 1 0
        (by rw [hfe_zero]; simp)).1
      exact one_ne_zero h1
  obtain ⟨y₀, z₀, hy₀z₀⟩ := hex_fe
  let lam : ℂ := -(evenPart σ h (y₀ * z₀) / evenPart σ f (y₀ * z₀))
  have heq24 : F₁ = lam • F₂ := by
    ext x
    have h1 := heq22 x y₀ z₀
    dsimp only [lam, Pi.smul_apply, smul_eq_mul]
    field_simp [hy₀z₀]
    linear_combination h1
  by_cases hF₂ : F₂ = 0
  · have hF₁ : F₁ = 0 := by
      rw [heq24, hF₂, smul_zero]
    have hgo : oddPart σ g = (-alpha) • oddPart σ f := by
      ext x
      have hx := congrFun hF₁ x
      dsimp only [F₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    have hho : oddPart σ h = (-beta) • oddPart σ f := by
      ext x
      have hx := congrFun hF₂ x
      dsimp only [F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    have hfo_symm : ∀ x y : S, oddPart σ f (x * y) + oddPart σ f (x * σ y) = 0 := by
      intro x y
      have h1 := heq18_raw x y
      rw [hF₁, hF₂] at h1
      simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero] using h1
    rcases lem_3_7_subcase_B1 hσ heq hli hge hgo hho hfo_symm with hB1 | hB2
    · exact Or.inl hB1
    · exact Or.inr (Or.inl hB2)
  · right
    right
    have heq18 : ∀ x y : S,
        oddPart σ f (x * y) + oddPart σ f (x * σ y) =
          2 * (beta • oddPart σ f + oddPart σ h) x *
            (lam * evenPart σ f y + evenPart σ h y) := by
      intro x y
      have h1 := heq18_raw x y
      rw [heq24] at h1
      dsimp only [F₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linear_combination h1
    exact lem_3_7_subcase_B2 hσ heq hli hge heq18 heq22 heq23 hF₂

/-- **Lemma 3.7**: Let `(f, g, h)` be a solution of such that
`evenPart σ f` and `evenPart σ h` are linearly independent over `ℂ`. Then one of three structural
alternatives holds:
1. `f`, `g`, `h` are `σ`-even and `(f, g, h)` satisfies the cosine–sine addition law;
2. `(evenPart σ f, evenPart σ g, evenPart σ h)` satisfies the cosine–sine addition law,
`EqOnMulSquare (oddPart σ f)`, and for some `beta : ℂ`,
   `evenPart σ g = (beta ^ 2 / 2) • evenPart σ f + beta • evenPart σ h`,
   `oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f`, and `oddPart σ h = (-beta) • oddPart σ f`;
3. for some `beta : ℂ`, `beta • oddPart σ f + oddPart σ h ≠ 0`,
   `g = (beta ^ 2 / 2) • f + beta • h`,
   and `f (x * σ y) = (beta * f x + h x) * (beta * f y + h y)`. -/
theorem lem_3_7 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h]) :
    (IsInvolutionEven σ f ∧ IsInvolutionEven σ g ∧ IsInvolutionEven σ h ∧
      IsCosineSineAddition f g h) ∨
    (∃ beta : ℂ, IsCosineSineAddition (evenPart σ f) (evenPart σ g) (evenPart σ h) ∧
      EqOnMulSquare (oddPart σ f) ∧
      evenPart σ g = (beta ^ 2 / 2) • evenPart σ f + beta • evenPart σ h ∧
      oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f ∧
      oddPart σ h = (-beta) • oddPart σ f) ∨
    (∃ beta : ℂ, beta • oddPart σ f + oddPart σ h ≠ 0 ∧
      g = (beta ^ 2 / 2) • f + beta • h ∧
      ∀ x y : S, f (x * σ y) = (beta * f x + h x) * (beta * f y + h y)) := by
  by_cases hli3 : LinearIndependent ℂ ![evenPart σ f, evenPart σ g, evenPart σ h]
  · left
    obtain ⟨hf, hg, hh, _, hcs⟩ := lem_3_7_case_indep_even hσ heq hli3
    exact ⟨hf, hg, hh, hcs⟩
  · exact lem_3_7_case_dep_even hσ heq hli hli3

private def fin3IdemMul (x y : Fin 3) : Fin 3 :=
  if x = y then x else 0

@[instance_reducible]
private def fin3IdemSemigroup : Semigroup (Fin 3) where
  mul := fin3IdemMul
  mul_assoc x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Explicit witness on a 3-element semigroup with identity involution showing that in
`\label{lem4}` (`arXiv:2312.05285v1`, line 225), part (1) can hold with `{f, g, h}` linearly
dependent while parts (2) and (3) fail. -/
theorem lem_3_7_counterexample :
    ∃ (inst : Semigroup (Fin 3)) (σ : @MulHom (Fin 3) (Fin 3) inst.toMul inst.toMul)
      (f g h : Fin 3 → ℂ),
      Function.Involutive σ ∧
      @IsGenCosineSine (Fin 3) ℂ inst.toMul _ σ f g h ∧
      LinearIndependent ℂ ![evenPart σ f, evenPart σ h] ∧
      ¬LinearIndependent ℂ ![f, g, h] ∧
      ¬(∃ beta : ℂ,
          @IsCosineSineAddition (Fin 3) ℂ inst.toMul _
            (evenPart σ f) (evenPart σ g) (evenPart σ h) ∧
          @EqOnMulSquare (Fin 3) ℂ inst.toMul _ (oddPart σ f) ∧
          evenPart σ g = (beta ^ 2 / 2) • evenPart σ f + beta • evenPart σ h ∧
          oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f ∧
          oddPart σ h = (-beta) • oddPart σ f) ∧
      ¬(∃ beta : ℂ, beta • oddPart σ f + oddPart σ h ≠ 0 ∧
          g = (beta ^ 2 / 2) • f + beta • h ∧
          ∀ x y : Fin 3,
            f (@HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) inst.toMul) x (σ y)) =
              (beta * f x + h x) * (beta * f y + h y)) := by
  let σ : @MulHom (Fin 3) (Fin 3) fin3IdemSemigroup.toMul fin3IdemSemigroup.toMul :=
    @MulHom.mk (Fin 3) (Fin 3) fin3IdemSemigroup.toMul fin3IdemSemigroup.toMul id
      (fun _ _ ↦ rfl)
  let f : Fin 3 → ℂ := ![0, 1, -(4 / 3)]
  let g : Fin 3 → ℂ := ![0, 1 / 2, 2 / 3]
  let h : Fin 3 → ℂ := ![0, 0, 2 / 3]
  have hfe : evenPart σ f = f := by
    ext x
    fin_cases x <;> simp [evenPart_apply, σ, f]
  have hge : evenPart σ g = g := by
    ext x
    fin_cases x <;> simp [evenPart_apply, σ, g]
  have hhe : evenPart σ h = h := by
    ext x
    fin_cases x <;> simp [evenPart_apply, σ, h]
  have hfo : oddPart σ f = 0 := by
    ext x
    fin_cases x <;> simp [oddPart_apply, σ, f]
  have hho : oddPart σ h = 0 := by
    ext x
    fin_cases x <;> simp [oddPart_apply, σ, h]
  refine ⟨fin3IdemSemigroup, σ, f, g, h, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    change f (fin3IdemMul x y) = f x * g y + g x * f y + h x * h y
    fin_cases x <;> fin_cases y <;>
      simp [f, g, h, fin3IdemMul] <;> norm_num
  · rw [hfe, hhe, linearIndependent_pair_iff]
    intro a b hab
    have h1 : a = 0 := by
      have h1' := congrFun hab 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f, h,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero, add_zero] at h1'
      exact h1'
    have h2 : -(a * (4 / 3)) + b * (2 / 3) = 0 := by
      have h2' := congrFun hab 2
      simpa [f, h] using h2'
    refine ⟨h1, by linear_combination 2 * h1 + (3 / 2) * h2⟩
  · rw [linearIndependent_triple_iff]
    push Not
    refine ⟨1 / 2, -1, 2, ?_, ?_⟩
    · ext x
      fin_cases x <;> simp [f, g, h]
      norm_num
    · intro _ hneg _
      norm_num at hneg
  · rintro ⟨beta, _, _, hge_beta, _, _⟩
    rw [hfe, hge, hhe] at hge_beta
    have h1 : 1 / 2 = beta ^ 2 / 2 := by
      have h1' := congrFun hge_beta 1
      simpa [f, g, h] using h1'
    have h2 : 2 / 3 = -(beta ^ 2 / 2 * (4 / 3)) + beta * (2 / 3) := by
      have h2' := congrFun hge_beta 2
      simpa [f, g, h] using h2'
    have hb2 : beta = 2 := by linear_combination -(3 / 2) * h2 - 2 * h1
    subst hb2
    norm_num at h1
  · rintro ⟨beta, hne, _, _⟩
    apply hne
    rw [hfo, hho, smul_zero, add_zero]

end Section3_3

end Papers.arxiv_2312_05285
