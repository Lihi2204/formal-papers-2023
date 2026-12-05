module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_14682.CliqueClassification
public import Papers.arxiv_2306_14682.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1.3 (`thm:K5`): Subpolynomial Upper Bound for $f(n, K_5)$

This module formalizes Section 4 (`sec:FormalProof`) of Ge, Xu, and Zhang (`arXiv:2306.14682v1`),
refuting all five canonical `(2, 2, 2, 2, 2)` colorings of $K_5$ from Figure 3.2 (`fig:possibleK5`)
under the three-level edge coloring $\psi_\beta$, proving that every copy of $K_5$ in
$K_{2^{\beta^3}}$ meets at least one color class of $\psi_\beta$ in an odd number of edges, and
deriving **Theorem 1.3 (`thm:K5`)** together with its subpolynomial and graph-code density
corollaries.

## Main declarations

- `Papers.«arxiv-2306.14682».refute_fig32ZeroStars`,
  `Papers.«arxiv-2306.14682».refute_fig32FiveStars`,
  `Papers.«arxiv-2306.14682».refute_fig32OneStar`,
  `Papers.«arxiv-2306.14682».refute_fig32ThreeStars`,
  `Papers.«arxiv-2306.14682».refute_fig32FourStars`: Subsections 4.1–4.5 refuting each Figure 3.2
  configuration under $\psi_\beta$.
- `Papers.«arxiv-2306.14682».hasOddColorClassFor_k5_psi`: every copy of $K_5$ in $K_{2^{\beta^3}}$
  has an odd color class under $\psi_\beta$.
- `Papers.«arxiv-2306.14682».oddColorRamseyNumber_two_pow_cube_k5_le`: explicit bound
  $f(2^{\beta^3}, K_5) \le 2^{7\beta^2 + 3\beta} (\beta + 1)^{\beta^2}$ for $\beta \ge 2$.
- `Papers.«arxiv-2306.14682».oddColorRamseyNumber_k5_le_exp`,
  `Papers.«arxiv-2306.14682».log_oddColorRamseyNumber_k5_isBigO`: **Theorem 1.3 (`thm:K5`)**,
  $f(n, K_5) \le e^{O((\log n)^{2/3} \log \log n)}$.
- `Papers.«arxiv-2306.14682».oddColorRamseyNumber_k5_subpolynomial`: verification of the $p = 5$
  case of Conjecture 2 (`conj:cliques`, $f(n, K_5) = n^{o(1)}$).
- `Papers.«arxiv-2306.14682».graphCodeDensity_k5_lower_bound`: $K_5$-code density lower bound
  $d_{K_5}(n) \ge 2^{-\exp(O((\log n)^{2/3} \log \log n))}$.

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Section 1 Theorem 1.3 `thm:K5`
  and Section 4 `sec:FormalProof`, Subsections 4.1–4.5).
-/

public section

namespace Papers.arxiv_2306_14682

open Filter Finset SimpleGraph

/-! ### Shared level-2 block and orientation helpers for Section 4 -/

section RefutationHelpers

private lemma sym2_snd_of_fst {α : Type*} {a b x y : α} (hab : a ≠ b)
    (hp : s(a, b) = s(x, y)) (ha : a = x) : b = y := by
  rcases Sym2.eq_iff.mp hp with ⟨_, hby⟩ | ⟨hay, hbx⟩
  · exact hby
  · exact absurd (ha.trans hbx.symm) hab

private lemma eta2_lt_of_ne_and_eq {β : ℕ} {u₁ v₁ u₂ v₂ : Fin (β ^ 3) → Bool}
    {k i : Fin β} {p : Sym2 (Fin (β ^ 2) → Bool)}
    (he₁ : eta β 2 u₁ v₁ = some (k, p))
    (he₂ : eta β 2 u₂ v₂ = some (k, p))
    (hdiff : blk2 β u₁ i ≠ blk2 β v₁ i)
    (hsame : blk2 β u₂ i = blk2 β v₂ i) : k < i := by
  have hle : k ≤ i := by
    by_contra hgt
    push Not at hgt
    rw [eta2_eq_some_iff] at he₁
    exact hdiff (he₁.1 i hgt)
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  rw [eta2_eq_some_iff] at he₂
  exact he₂.2.1 hsame

private lemma eta2_le_of_mid_diff {β : ℕ} {u w v : Fin (β ^ 3) → Bool}
    {j l : Fin β} {x y : Fin (β ^ 2) → Bool}
    (he₁ : eta β 2 u w = some (j, s(x, y)))
    (he₂ : eta β 2 w v = some (j, s(x, y)))
    (huv : blk2 β u l ≠ blk2 β v l) : j ≤ l := by
  by_cases huw : blk2 β u l = blk2 β w l
  · exact eta2_idx_le_of_blk2_ne he₂ (huw ▸ huv)
  · exact eta2_idx_le_of_blk2_ne he₁ huw

private lemma star_leaves_eq_at_idx {β : ℕ} {b c e : Fin (β ^ 3) → Bool}
    {j : Fin β} {x y : Fin (β ^ 2) → Bool}
    (he₁ : eta β 2 b c = some (j, s(x, y)))
    (he₂ : eta β 2 c e = some (j, s(x, y))) :
    blk2 β b j = blk2 β e j ∧ blk2 β b j ≠ blk2 β c j := by
  have hu₁ := eta2_some_unpack he₁
  have hu₂ := eta2_some_unpack he₂
  refine ⟨?_, hu₁.2.1⟩
  have hp : s(blk2 β b j, blk2 β c j) = s(blk2 β e j, blk2 β c j) :=
    hu₁.2.2.trans (hu₂.2.2.symm.trans Sym2.eq_swap)
  rcases Sym2.eq_iff.mp hp with ⟨hbe, _⟩ | ⟨hbc, _⟩
  · exact hbe
  · exact absurd hbc hu₁.2.1

/-- Common contradiction when `j < i` in Subsections 4.3, 4.4, and 4.5. -/
private lemma no_j_lt_i {β : ℕ} {a b c d e u v : Fin (β ^ 3) → Bool}
    {i j : Fin β} {x₁ y₁ x₂ y₂ : Fin (β ^ 2) → Bool}
    (heab : eta β 2 a b = some (i, s(x₁, y₁)))
    (hecd : eta β 2 c d = some (i, s(x₁, y₁)))
    (hebc : eta β 2 b c = some (j, s(x₂, y₂)))
    (hece : eta β 2 c e = some (j, s(x₂, y₂)))
    (hbe_ne : b ≠ e)
    (huv_psi : psiVal β u v = psiVal β b e)
    (huv_cases : (u = a ∧ v = d) ∨ (u = d ∧ v = e) ∨ (u = b ∧ v = d))
    (hji : j < i) : False := by
  have haj : blk2 β a j = blk2 β b j := (eta2_some_unpack heab).1 j hji
  have hcj : blk2 β c j = blk2 β d j := (eta2_some_unpack hecd).1 j hji
  obtain ⟨hbej, hbcj_ne⟩ := star_leaves_eq_at_idx hebc hece
  have huv_j_ne : blk2 β u j ≠ blk2 β v j := by
    rcases huv_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun had ↦ hbcj_ne (haj.symm.trans (had.trans hcj.symm))
    · exact fun hde ↦ hbcj_ne (hbej.trans (hde.symm.trans hcj.symm))
    · exact fun hbd ↦ hbcj_ne (hbd.trans hcj.symm)
  obtain ⟨l, x₄, y₄, hebe, _, hbel_ne, _⟩ := exists_eta2_some hbe_ne
  have heuv : eta β 2 u v = some (l, s(x₄, y₄)) := (psiVal_eq_eta2 huv_psi).trans hebe
  have hlj : l < j := eta2_lt_of_ne_and_eq heuv hebe huv_j_ne hbej
  exact not_le_of_gt hlj (eta2_le_of_mid_diff hebc hece hbel_ne)

/-- Common elimination of `blk2 β e i ≠ y₁` (Subcases 1.1 and 2.1 of Subsections 4.3–4.5). -/
private lemma no_ei_ne_y1 {β : ℕ} {a b c d e u v : Fin (β ^ 3) → Bool}
    {i j : Fin β} {x₁ y₁ x₂ y₂ : Fin (β ^ 2) → Bool}
    (heab : eta β 2 a b = some (i, s(x₁, y₁)))
    (hecd : eta β 2 c d = some (i, s(x₁, y₁)))
    (hebc : eta β 2 b c = some (j, s(x₂, y₂)))
    (hece : eta β 2 c e = some (j, s(x₂, y₂)))
    (hbi : blk2 β b i = y₁) (hx₁y₁ : x₁ ≠ y₁)
    (hbe_ne : b ≠ e)
    (huv_psi : psiVal β u v = psiVal β b e)
    (huv_cases : (u = a ∧ v = d) ∨ (u = d ∧ v = e) ∨ (u = b ∧ v = d))
    (hei : blk2 β e i ≠ y₁) : False := by
  have hpcd := (eta2_some_unpack hecd).2.2
  rcases Sym2.eq_iff.mp hpcd with ⟨hci, _⟩ | ⟨hci, _⟩
  · have hji_le : j ≤ i := eta2_idx_le_of_blk2_ne hebc (by
      rw [hbi, hci]
      exact hx₁y₁.symm)
    have hji : j < i := by
      refine lt_of_le_of_ne hji_le ?_
      rintro rfl
      obtain ⟨hbei, _⟩ := star_leaves_eq_at_idx hebc hece
      exact hei (hbei.symm.trans hbi)
    exact no_j_lt_i heab hecd hebc hece hbe_ne huv_psi huv_cases hji
  · have hji_le : j ≤ i := eta2_idx_le_of_blk2_ne hece (hci ▸ hei.symm)
    have hji : j < i := by
      refine lt_of_le_of_ne hji_le ?_
      rintro rfl
      exact (eta2_some_unpack hebc).2.1 (hbi.trans hci.symm)
    exact no_j_lt_i heab hecd hebc hece hbe_ne huv_psi huv_cases hji

private lemma edge_psi_eq {β : ℕ} {g : Fin 5 → (Fin (β ^ 3) → Bool)}
    {hg : Function.Injective g} {M : (⊤ : SimpleGraph (Fin 5)).edgeSet → Fin 5}
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔ M e₁ = M e₂)
    {u₁ v₁ u₂ v₂ : Fin 5} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂)
    (hM : M ⟨s(u₁, v₁), h₁⟩ = M ⟨s(u₂, v₂), h₂⟩) :
    psiVal β (g u₁) (g v₁) = psiVal β (g u₂) (g v₂) := by
  have h := (hiff ⟨s(u₁, v₁), h₁⟩ ⟨s(u₂, v₂), h₂⟩).mpr hM
  rwa [inducedPsiLabeling_mk_ne, inducedPsiLabeling_mk_ne] at h

/-! ### Subsection 4.1: Refutation of `fig32ZeroStars` ($k = 0$) -/

private lemma refute_zero_at_min (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    {i j l h : Fin β} {x₁ y₁ x₂ y₂ x₄ y₄ x₅ y₅ : Fin (β ^ 2) → Bool}
    (hece : eta β 2 c e = some (i, s(x₁, y₁)))
    (heac : eta β 2 a c = some (j, s(x₂, y₂)))
    (hede : eta β 2 d e = some (j, s(x₂, y₂)))
    (heae : eta β 2 a e = some (l, s(x₄, y₄)))
    (hebd : eta β 2 b d = some (l, s(x₄, y₄)))
    (hebe : eta β 2 b e = some (h, s(x₅, y₅)))
    (hecd : eta β 2 c d = some (h, s(x₅, y₅)))
    (hai : blk2 β a i = x₁) (hbi : blk2 β b i = y₁) (hx₁y₁ : x₁ ≠ y₁)
    (hil : i ≤ l) (hij : i ≤ j) (hih : i ≤ h) : False := by
  rcases Sym2.eq_iff.mp (eta2_some_unpack hece).2.2 with ⟨hci, hei⟩ | ⟨hci, hei⟩
  · have haei_ne : blk2 β a i ≠ blk2 β e i := by
      rw [hai, hei]
      exact hx₁y₁
    have hli : l = i := le_antisymm (eta2_idx_le_of_blk2_ne heae haei_ne) hil
    rw [hli] at heae hebd
    have hp4 : s(x₁, y₁) = s(x₄, y₄) := by
      rw [← hai, ← hei]
      exact (eta2_some_unpack heae).2.2
    have hdi : blk2 β d i = x₁ := by
      have hpbd : s(blk2 β b i, blk2 β d i) = s(y₁, x₁) :=
        (eta2_some_unpack hebd).2.2.trans (hp4.symm.trans Sym2.eq_swap)
      exact sym2_snd_of_fst (eta2_some_unpack hebd).2.1 hpbd hbi
    have hdei_ne : blk2 β d i ≠ blk2 β e i := by
      rw [hdi, hei]
      exact hx₁y₁
    have hji : j = i := le_antisymm (eta2_idx_le_of_blk2_ne hede hdei_ne) hij
    rw [hji] at heac
    exact (eta2_some_unpack heac).2.1 (hai.trans hci.symm)
  · have hbei_ne : blk2 β b i ≠ blk2 β e i := by
      rw [hbi, hei]
      exact hx₁y₁.symm
    have hhi : h = i := le_antisymm (eta2_idx_le_of_blk2_ne hebe hbei_ne) hih
    rw [hhi] at hebe hecd
    have hp5 : s(y₁, x₁) = s(x₅, y₅) := by
      rw [← hbi, ← hei]
      exact (eta2_some_unpack hebe).2.2
    have hdi : blk2 β d i = x₁ := by
      have hpcd : s(blk2 β c i, blk2 β d i) = s(y₁, x₁) :=
        (eta2_some_unpack hecd).2.2.trans hp5.symm
      exact sym2_snd_of_fst (eta2_some_unpack hecd).2.1 hpcd hci
    have haci_ne : blk2 β a i ≠ blk2 β c i := by
      rw [hai, hci]
      exact hx₁y₁
    have hji : j = i := le_antisymm (eta2_idx_le_of_blk2_ne heac haci_ne) hij
    rw [hji] at hede
    exact (eta2_some_unpack hede).2.1 (hdi.trans hei.symm)

/-- **Subsection 4.1**: `fig32ZeroStars` (`k = 0` monochromatic copies of $K_{1,2}$) cannot appear
under $\psi_\beta$. -/
theorem refute_fig32ZeroStars (β : ℕ) (g : Fin 5 → (Fin (β ^ 3) → Bool))
    (hg : Function.Injective g)
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔
        fig32ZeroStars e₁ = fig32ZeroStars e₂) : False := by
  have hp0 : psiVal β (g 0) (g 1) = psiVal β (g 2) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp1 : psiVal β (g 0) (g 2) = psiVal β (g 3) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp2 : psiVal β (g 0) (g 3) = psiVal β (g 1) (g 2) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp3 : psiVal β (g 0) (g 4) = psiVal β (g 1) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp4 : psiVal β (g 1) (g 4) = psiVal β (g 2) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  obtain ⟨i₀, x₀, y₀, he01, _, hne0, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 1))
  obtain ⟨i₁, x₁, y₁, he02, _, hne1, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 2))
  obtain ⟨i₂, x₂, y₂, he03, _, hne2, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 3))
  obtain ⟨i₃, x₃, y₃, he04, _, hne3, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 4))
  obtain ⟨i₄, x₄, y₄, he14, _, hne4, _⟩ := exists_eta2_some (hg.ne (by decide : (1 : Fin 5) ≠ 4))
  have he24 : eta β 2 (g 2) (g 4) = some (i₀, s(x₀, y₀)) := (psiVal_eq_eta2 hp0).symm.trans he01
  have he34 : eta β 2 (g 3) (g 4) = some (i₁, s(x₁, y₁)) := (psiVal_eq_eta2 hp1).symm.trans he02
  have he12 : eta β 2 (g 1) (g 2) = some (i₂, s(x₂, y₂)) := (psiVal_eq_eta2 hp2).symm.trans he03
  have he13 : eta β 2 (g 1) (g 3) = some (i₃, s(x₃, y₃)) := (psiVal_eq_eta2 hp3).symm.trans he04
  have he23 : eta β 2 (g 2) (g 3) = some (i₄, s(x₄, y₄)) := (psiVal_eq_eta2 hp4).symm.trans he14
  have hpack : ∀ {u v : Fin (β ^ 3) → Bool} {idx : Fin β} {x y : Fin (β ^ 2) → Bool},
      eta β 2 u v = some (idx, s(x, y)) →
      eta β 2 u v = some (idx, s(blk2 β u idx, blk2 β v idx)) ∧ blk2 β u idx ≠ blk2 β v idx := by
    intro u v idx x y he
    have hu := eta2_some_unpack he
    exact ⟨hu.2.2 ▸ he, hu.2.1⟩
  have hmin : (i₀ ≤ i₃ ∧ i₀ ≤ i₁ ∧ i₀ ≤ i₄) ∨
      (i₂ ≤ i₀ ∧ i₂ ≤ i₃ ∧ i₂ ≤ i₁) ∨
      (i₄ ≤ i₂ ∧ i₄ ≤ i₀ ∧ i₄ ≤ i₃) ∨
      (i₁ ≤ i₄ ∧ i₁ ≤ i₂ ∧ i₁ ≤ i₀) ∨
      (i₃ ≤ i₁ ∧ i₃ ≤ i₄ ∧ i₃ ≤ i₂) := by omega
  rcases hmin with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨_, hb01⟩ := hpack he01
    have he24' : eta β 2 (g 2) (g 4) = some (i₀, s(blk2 β (g 0) i₀, blk2 β (g 1) i₀)) :=
      (eta2_some_unpack he01).2.2 ▸ he24
    exact refute_zero_at_min β he24' he02 he34 he04 he13 he14 he23 rfl rfl hb01 h1 h2 h3
  · obtain ⟨_, hb12⟩ := hpack he12
    have he30' : eta β 2 (g 3) (g 0) = some (i₂, s(blk2 β (g 1) i₂, blk2 β (g 2) i₂)) :=
      (eta_symm β 2 (g 3) (g 0)).trans ((eta2_some_unpack he12).2.2 ▸ he03)
    exact refute_zero_at_min β he30' he13 ((eta_symm β 2 _ _).trans he04)
      ((eta_symm β 2 _ _).trans he01) he24
      ((eta_symm β 2 _ _).trans he02) he34 rfl rfl hb12 h1 h2 h3
  · obtain ⟨_, hb23⟩ := hpack he23
    have he41' : eta β 2 (g 4) (g 1) = some (i₄, s(blk2 β (g 2) i₄, blk2 β (g 3) i₄)) :=
      (eta_symm β 2 (g 4) (g 1)).trans ((eta2_some_unpack he23).2.2 ▸ he14)
    exact refute_zero_at_min β he41' he24 he01
      ((eta_symm β 2 _ _).trans he12) ((eta_symm β 2 _ _).trans he03)
      ((eta_symm β 2 _ _).trans he13) ((eta_symm β 2 _ _).trans he04) rfl rfl hb23 h1 h2 h3
  · obtain ⟨_, hb34⟩ := hpack he34
    have he02' : eta β 2 (g 0) (g 2) = some (i₁, s(blk2 β (g 3) i₁, blk2 β (g 4) i₁)) :=
      (eta2_some_unpack he34).2.2 ▸ he02
    exact refute_zero_at_min β he02' ((eta_symm β 2 _ _).trans he03) he12
      ((eta_symm β 2 _ _).trans he23) ((eta_symm β 2 _ _).trans he14)
      ((eta_symm β 2 _ _).trans he24) he01 rfl rfl hb34 h1 h2 h3
  · obtain ⟨_, hb40⟩ := hpack ((eta_symm β 2 (g 4) (g 0)).trans he04)
    have he13' : eta β 2 (g 1) (g 3) = some (i₃, s(blk2 β (g 4) i₃, blk2 β (g 0) i₃)) :=
      (eta2_some_unpack ((eta_symm β 2 (g 4) (g 0)).trans he04)).2.2 ▸ he13
    exact refute_zero_at_min β he13' ((eta_symm β 2 _ _).trans he14) he23
      ((eta_symm β 2 _ _).trans he34) he02 he03 he12
      rfl rfl hb40 h1 h2 h3

/-! ### Subsection 4.2: Refutation of `fig32FiveStars` ($k = 5$) -/

private lemma refute_five_at_min (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    {i j l h : Fin β} {x₁ y₁ x₂ y₂ x₄ y₄ x₅ y₅ : Fin (β ^ 2) → Bool}
    (heac : eta β 2 a c = some (i, s(x₁, y₁)))
    (head : eta β 2 a d = some (j, s(x₂, y₂)))
    (hede : eta β 2 d e = some (j, s(x₂, y₂)))
    (hebc : eta β 2 b c = some (l, s(x₄, y₄)))
    (hecd : eta β 2 c d = some (l, s(x₄, y₄)))
    (hebe : eta β 2 b e = some (h, s(x₅, y₅)))
    (hebd : eta β 2 b d = some (h, s(x₅, y₅)))
    (hai : blk2 β a i = x₁) (hbi : blk2 β b i = y₁) (hx₁y₁ : x₁ ≠ y₁)
    (hil : i ≤ l) (hij : i ≤ j) (hih : i ≤ h) : False := by
  have hci : blk2 β c i = y₁ :=
    sym2_snd_of_fst (eta2_some_unpack heac).2.1 (eta2_some_unpack heac).2.2 hai
  have hdi : blk2 β d i = y₁ := by
    by_contra hdi_ne
    have hli : l = i := le_antisymm (eta2_idx_le_of_blk2_ne hecd (hci ▸ Ne.symm hdi_ne)) hil
    rw [hli] at hebc
    exact (eta2_some_unpack hebc).2.1 (hbi.trans hci.symm)
  have hei_ne : blk2 β e i ≠ y₁ := by
    intro hei
    have hadi_ne : blk2 β a i ≠ blk2 β d i := by
      rw [hai, hdi]
      exact hx₁y₁
    have hji : j = i := le_antisymm (eta2_idx_le_of_blk2_ne head hadi_ne) hij
    rw [hji] at hede
    exact (eta2_some_unpack hede).2.1 (hdi.trans hei.symm)
  have hhi : h = i := le_antisymm (eta2_idx_le_of_blk2_ne hebe (hbi ▸ hei_ne.symm)) hih
  rw [hhi] at hebd
  exact (eta2_some_unpack hebd).2.1 (hbi.trans hdi.symm)

/-- **Subsection 4.2**: `fig32FiveStars` (`k = 5` monochromatic copies of $K_{1,2}$) cannot appear
under $\psi_\beta$. -/
theorem refute_fig32FiveStars (β : ℕ) (g : Fin 5 → (Fin (β ^ 3) → Bool))
    (hg : Function.Injective g)
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔
        fig32FiveStars e₁ = fig32FiveStars e₂) : False := by
  have hp0 : psiVal β (g 0) (g 1) = psiVal β (g 0) (g 2) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp1 : psiVal β (g 0) (g 3) = psiVal β (g 3) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp2 : psiVal β (g 0) (g 4) = psiVal β (g 2) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp3 : psiVal β (g 1) (g 2) = psiVal β (g 2) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp4 : psiVal β (g 1) (g 3) = psiVal β (g 1) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  obtain ⟨i₀, x₀, y₀, he01, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 1))
  obtain ⟨i₁, x₁, y₁, he03, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 3))
  obtain ⟨i₂, x₂, y₂, he04, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 4))
  obtain ⟨i₃, x₃, y₃, he12, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (1 : Fin 5) ≠ 2))
  obtain ⟨i₄, x₄, y₄, he13, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (1 : Fin 5) ≠ 3))
  have he02 : eta β 2 (g 0) (g 2) = some (i₀, s(x₀, y₀)) := (psiVal_eq_eta2 hp0).symm.trans he01
  have he34 : eta β 2 (g 3) (g 4) = some (i₁, s(x₁, y₁)) := (psiVal_eq_eta2 hp1).symm.trans he03
  have he24 : eta β 2 (g 2) (g 4) = some (i₂, s(x₂, y₂)) := (psiVal_eq_eta2 hp2).symm.trans he04
  have he23 : eta β 2 (g 2) (g 3) = some (i₃, s(x₃, y₃)) := (psiVal_eq_eta2 hp3).symm.trans he12
  have he14 : eta β 2 (g 1) (g 4) = some (i₄, s(x₄, y₄)) := (psiVal_eq_eta2 hp4).symm.trans he13
  have hpack : ∀ {u v : Fin (β ^ 3) → Bool} {idx : Fin β} {x y : Fin (β ^ 2) → Bool},
      eta β 2 u v = some (idx, s(x, y)) →
      eta β 2 u v = some (idx, s(blk2 β u idx, blk2 β v idx)) ∧ blk2 β u idx ≠ blk2 β v idx := by
    intro u v idx x y he
    have hu := eta2_some_unpack he
    exact ⟨hu.2.2 ▸ he, hu.2.1⟩
  have hmin : (i₀ ≤ i₃ ∧ i₀ ≤ i₁ ∧ i₀ ≤ i₄) ∨
      (i₃ ≤ i₄ ∧ i₃ ≤ i₂ ∧ i₃ ≤ i₁) ∨
      (i₄ ≤ i₁ ∧ i₄ ≤ i₀ ∧ i₄ ≤ i₂) ∨
      (i₁ ≤ i₂ ∧ i₁ ≤ i₃ ∧ i₁ ≤ i₀) ∨
      (i₂ ≤ i₀ ∧ i₂ ≤ i₄ ∧ i₂ ≤ i₃) := by omega
  -- Cyclic symmetry `(0, 1, 2, 3, 4) ↦ (2, 3, 1, 4, 0)` of the regular 5-tournament
  rcases hmin with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨_, hb01⟩ := hpack he01
    have he02' := (eta2_some_unpack he01).2.2 ▸ he02
    exact refute_five_at_min β he02' he03 he34 he12 he23 he14 he13 rfl rfl hb01 h1 h2 h3
  · obtain ⟨_, hb23⟩ := hpack he23
    have he21' := (eta_symm β 2 (g 2) (g 1)).trans ((eta2_some_unpack he23).2.2 ▸ he12)
    exact refute_five_at_min β he21' he24 ((eta_symm β 2 _ _).trans he04)
      ((eta_symm β 2 _ _).trans he13) he14 ((eta_symm β 2 _ _).trans he03) he34
      rfl rfl hb23 h1 h2 h3
  · obtain ⟨_, hb14⟩ := hpack he14
    have he13' := (eta2_some_unpack he14).2.2 ▸ he13
    exact refute_five_at_min β he13' ((eta_symm β 2 _ _).trans he01) he02
      ((eta_symm β 2 _ _).trans he34) ((eta_symm β 2 _ _).trans he03)
      ((eta_symm β 2 _ _).trans he24) ((eta_symm β 2 _ _).trans he04) rfl rfl hb14 h1 h2 h3
  · obtain ⟨_, hb30⟩ := hpack ((eta_symm β 2 (g 3) (g 0)).trans he03)
    have he34' := (eta2_some_unpack ((eta_symm β 2 (g 3) (g 0)).trans he03)).2.2 ▸ he34
    exact refute_five_at_min β he34' ((eta_symm β 2 _ _).trans he23)
      ((eta_symm β 2 _ _).trans he12) he04 ((eta_symm β 2 _ _).trans he24)
      he01 he02 rfl rfl hb30 h1 h2 h3
  · obtain ⟨_, hb42⟩ := hpack ((eta_symm β 2 (g 4) (g 2)).trans he24)
    have he40' := (eta2_some_unpack ((eta_symm β 2 (g 4) (g 2)).trans he24)).2.2 ▸
      ((eta_symm β 2 (g 4) (g 0)).trans he04)
    exact refute_five_at_min β he40' ((eta_symm β 2 _ _).trans he14) he13
      ((eta_symm β 2 _ _).trans he02) he01 he23 ((eta_symm β 2 _ _).trans he12)
      rfl rfl hb42 h1 h2 h3

/-! ### Subsection 4.3: Refutation of `fig32OneStar` ($k = 1$) -/

private lemma refute_one_oriented (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    (hbc_ne : b ≠ c) (hae_ne : a ≠ e) (hbe_ne : b ≠ e) (hac_ne : a ≠ c)
    (hp0 : psiVal β a b = psiVal β c d)
    (hp1 : psiVal β b c = psiVal β c e)
    (hp2 : psiVal β a e = psiVal β b d)
    (hp3 : psiVal β a d = psiVal β b e)
    (hp4 : psiVal β a c = psiVal β d e)
    {i : Fin β} (heab : eta β 2 a b = some (i, s(blk2 β a i, blk2 β b i)))
    (hx₁y₁_lt : lexLt (blk2 β a i) (blk2 β b i)) : False := by
  set x₁ := blk2 β a i
  set y₁ := blk2 β b i
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ lexLt_irrefl x₁ (h ▸ hx₁y₁_lt)
  have hecd : eta β 2 c d = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 hp0).symm.trans heab
  obtain ⟨j, x₂, y₂, hebc, _, _, _⟩ := exists_eta2_some hbc_ne
  have hece : eta β 2 c e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 hp1).symm.trans hebc
  by_cases hei : blk2 β e i = y₁
  · rcases Sym2.eq_iff.mp (eta2_some_unpack hecd).2.2 with ⟨hci, hdi⟩ | ⟨hci, hdi⟩
    · -- Subcase 1.2: `c_i = x₁`, `d_i = y₁`, `e_i = y₁`
      have hji_le : j ≤ i := eta2_idx_le_of_blk2_ne hebc (hci ▸ hx₁y₁.symm)
      have hji_eq : j = i := by
        by_contra hne
        exact no_j_lt_i heab hecd hebc hece hbe_ne hp3 (Or.inl ⟨rfl, rfl⟩)
          (lt_of_le_of_ne hji_le hne)
      subst hji_eq
      obtain ⟨k, x₃, y₃, heae, _, _, _⟩ := exists_eta2_some hae_ne
      have hebd : eta β 2 b d = some (k, s(x₃, y₃)) := (psiVal_eq_eta2 hp2).symm.trans heae
      have hkj : k < j := eta2_lt_of_ne_and_eq heae hebd (hei ▸ hx₁y₁) hdi.symm
      have hak : blk2 β a k = blk2 β b k := (eta2_some_unpack heab).1 k hkj
      have hck : blk2 β c k = blk2 β d k := (eta2_some_unpack hecd).1 k hkj
      have hbdk_ne : blk2 β b k ≠ blk2 β d k := (eta2_some_unpack hebd).2.1
      have hbck_ne : blk2 β b k ≠ blk2 β c k := fun h ↦ hbdk_ne (h.trans hck)
      exact not_le_of_gt hkj (eta2_idx_le_of_blk2_ne hebc hbck_ne)
    · -- Subcase 2.2: `c_i = y₁`, `d_i = x₁`, `e_i = y₁`
      have hji_ne : i ≠ j := by
        rintro rfl
        exact (eta2_some_unpack hebc).2.1 hci.symm
      have hij : i < j := by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hlt
        · exact absurd rfl hji_ne
        · exact absurd hgt fun h ↦ no_j_lt_i heab hecd hebc hece hbe_ne hp3 (Or.inl ⟨rfl, rfl⟩) h
      obtain ⟨l, x₄', y₄', hebe, _, hbel_ne, _⟩ := exists_eta2_some hbe_ne
      have head : eta β 2 a d = some (l, s(x₄', y₄')) := (psiVal_eq_eta2 hp3).trans hebe
      have hjl_le : j ≤ l := eta2_le_of_mid_diff hebc hece hbel_ne
      obtain ⟨hbej, _⟩ := star_leaves_eq_at_idx hebc hece
      have hjl : j < l := by
        refine lt_of_le_of_ne hjl_le ?_
        rintro rfl
        exact hbel_ne hbej
      obtain ⟨h, x₅, y₅, heac, _, _, _⟩ := exists_eta2_some hac_ne
      have hede : eta β 2 d e = some (h, s(x₅, y₅)) := (psiVal_eq_eta2 hp4).symm.trans heac
      have hhi_le : h ≤ i := eta2_idx_le_of_blk2_ne heac (hci ▸ hx₁y₁)
      have hhi_eq : h = i := by
        refine le_antisymm hhi_le ?_
        by_contra hlt
        push Not at hlt
        have hah : blk2 β a h = blk2 β b h := (eta2_some_unpack heab).1 h hlt
        have hbh : blk2 β b h = blk2 β c h := (eta2_some_unpack hebc).1 h (lt_trans hlt hij)
        exact (eta2_some_unpack heac).2.1 (hah.trans hbh)
      subst hhi_eq
      have hlex_ab : lexLt a b := lexLt_of_blk2_first (eta2_some_unpack heab).1 hx₁y₁_lt
      have hlex_dc : lexLt d c := lexLt_of_blk2_first
        (fun t ht ↦ ((eta2_some_unpack hecd).1 t ht).symm)
        (by
          rw [hdi, hci]
          exact hx₁y₁_lt)
      have hlex_ac : lexLt a c := lexLt_of_blk2_first (eta2_some_unpack heac).1
        (hci ▸ hx₁y₁_lt)
      have hlex_de : lexLt d e := lexLt_of_blk2_first (eta2_some_unpack hede).1
        (by
          rw [hdi, hei]
          exact hx₁y₁_lt)
      -- Orient `{x₄', y₄'}` as `x₄ ≺ y₄`
      have h4_ne : blk2 β b l ≠ blk2 β e l := hbel_ne
      have hex4 : ∃ x₄ y₄ : Fin (β ^ 2) → Bool, lexLt x₄ y₄ ∧
          s(blk2 β a l, blk2 β d l) = s(x₄, y₄) ∧
          s(blk2 β b l, blk2 β e l) = s(x₄, y₄) := by
        have hsame_pair : s(blk2 β a l, blk2 β d l) = s(blk2 β b l, blk2 β e l) :=
          (eta2_some_unpack head).2.2.trans (eta2_some_unpack hebe).2.2.symm
        rcases lexLt_trichotomy (blk2 β b l) (blk2 β e l) with hlt4 | heq4 | hgt4
        · exact ⟨blk2 β b l, blk2 β e l, hlt4, hsame_pair, rfl⟩
        · exact absurd heq4 h4_ne
        · exact ⟨blk2 β e l, blk2 β b l, hgt4, hsame_pair.trans Sym2.eq_swap, Sym2.eq_swap⟩
      obtain ⟨x₄, y₄, hx₄y₄_lt, hpad_l, hpbe_l⟩ := hex4
      have hx₄y₄ : x₄ ≠ y₄ := fun h ↦ lexLt_irrefl x₄ (h ▸ hx₄y₄_lt)
      rcases Sym2.eq_iff.mp hpad_l with ⟨hal, hdl⟩ | ⟨hal, hdl⟩
      · rcases Sym2.eq_iff.mp hpbe_l with ⟨hbl, hel⟩ | ⟨hbl, hel⟩
        · -- `a_l = x₄, d_l = y₄, b_l = x₄, e_l = y₄`
          have hd_ab : deltaCoord β l a b = .eq := deltaCoord_eq_eq_iff.mpr (hal.trans hbl.symm)
          have hd_cd : deltaCoord β l c d = .eq := (psiVal_eq_deltaCoord hp0 l).symm.trans hd_ab
          have hcl : blk2 β c l = y₄ := (deltaCoord_eq_eq_iff.mp hd_cd).trans hdl
          have hd_ce : deltaCoord β l c e = .eq := deltaCoord_eq_eq_iff.mpr (hcl.trans hel.symm)
          have hd_bc : deltaCoord β l b c = .eq := (psiVal_eq_deltaCoord hp1 l).trans hd_ce
          exact hx₄y₄ (hbl.symm.trans ((deltaCoord_eq_eq_iff.mp hd_bc).trans hcl))
        · -- `a_l = x₄, d_l = y₄, b_l = y₄, e_l = x₄`
          have hd_ab : deltaCoord β l a b = .lt :=
            deltaCoord_eq_lt_of_lexLt hlex_ab (by
              rw [hal, hbl]
              exact hx₄y₄_lt)
          have hd_dc : deltaCoord β l d c = .lt :=
            (deltaCoord_symm β l d c).trans ((psiVal_eq_deltaCoord hp0 l).symm.trans hd_ab)
          have hdl_lt_cl : lexLt y₄ (blk2 β c l) :=
            hdl ▸ (deltaCoord_eq_lt_iff_of_lexLt hlex_dc).mp hd_dc
          have hd_ac : deltaCoord β l a c = .lt :=
            deltaCoord_eq_lt_of_lexLt hlex_ac (hal ▸ lexLt_trans hx₄y₄_lt hdl_lt_cl)
          have hd_de : deltaCoord β l d e = .gt :=
            deltaCoord_eq_gt_of_lexLt hlex_de (by
              rw [hel, hdl]
              exact hx₄y₄_lt)
          have heq_ord : Ordering.lt = Ordering.gt :=
            hd_ac.symm.trans ((psiVal_eq_deltaCoord hp4 l).trans hd_de)
          cases heq_ord
      · rcases Sym2.eq_iff.mp hpbe_l with ⟨hbl, hel⟩ | ⟨hbl, hel⟩
        · -- `a_l = y₄, d_l = x₄, b_l = x₄, e_l = y₄`
          have hd_ab : deltaCoord β l a b = .gt :=
            deltaCoord_eq_gt_of_lexLt hlex_ab (by
              rw [hbl, hal]
              exact hx₄y₄_lt)
          have hd_dc : deltaCoord β l d c = .gt :=
            (deltaCoord_symm β l d c).trans ((psiVal_eq_deltaCoord hp0 l).symm.trans hd_ab)
          have hcl_lt_dl : lexLt (blk2 β c l) x₄ :=
            hdl ▸ (deltaCoord_eq_gt_iff_of_lexLt hlex_dc).mp hd_dc
          have hd_ac : deltaCoord β l a c = .gt :=
            deltaCoord_eq_gt_of_lexLt hlex_ac (hal ▸ lexLt_trans hcl_lt_dl hx₄y₄_lt)
          have hd_de : deltaCoord β l d e = .lt :=
            deltaCoord_eq_lt_of_lexLt hlex_de (by
              rw [hdl, hel]
              exact hx₄y₄_lt)
          have heq_ord : Ordering.gt = Ordering.lt :=
            hd_ac.symm.trans ((psiVal_eq_deltaCoord hp4 l).trans hd_de)
          cases heq_ord
        · -- `a_l = y₄, d_l = x₄, b_l = y₄, e_l = x₄`
          have hd_ab : deltaCoord β l a b = .eq := deltaCoord_eq_eq_iff.mpr (hal.trans hbl.symm)
          have hd_cd : deltaCoord β l c d = .eq := (psiVal_eq_deltaCoord hp0 l).symm.trans hd_ab
          have hcl : blk2 β c l = x₄ := (deltaCoord_eq_eq_iff.mp hd_cd).trans hdl
          have hd_ce : deltaCoord β l c e = .eq := deltaCoord_eq_eq_iff.mpr (hcl.trans hel.symm)
          have hd_bc : deltaCoord β l b c = .eq := (psiVal_eq_deltaCoord hp1 l).trans hd_ce
          exact hx₄y₄.symm (hbl.symm.trans ((deltaCoord_eq_eq_iff.mp hd_bc).trans hcl))
  · exact no_ei_ne_y1 heab hecd hebc hece rfl hx₁y₁ hbe_ne hp3 (Or.inl ⟨rfl, rfl⟩) hei

/-- **Subsection 4.3**: `fig32OneStar` (`k = 1` monochromatic copy of $K_{1,2}$) cannot appear
under $\psi_\beta$. -/
theorem refute_fig32OneStar (β : ℕ) (g : Fin 5 → (Fin (β ^ 3) → Bool))
    (hg : Function.Injective g)
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔
        fig32OneStar e₁ = fig32OneStar e₂) : False := by
  have hp0 : psiVal β (g 0) (g 1) = psiVal β (g 2) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp1 : psiVal β (g 1) (g 2) = psiVal β (g 2) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp2 : psiVal β (g 0) (g 4) = psiVal β (g 1) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp3 : psiVal β (g 0) (g 3) = psiVal β (g 1) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp4 : psiVal β (g 0) (g 2) = psiVal β (g 3) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  obtain ⟨i, x₁, y₁, he01, hprev, hne, hpair⟩ :=
    exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 1))
  have he01' : eta β 2 (g 0) (g 1) = some (i, s(blk2 β (g 0) i, blk2 β (g 1) i)) := hpair ▸ he01
  rcases lexLt_trichotomy (blk2 β (g 0) i) (blk2 β (g 1) i) with hlt | heq | hgt
  · exact refute_one_oriented β (hg.ne (by decide)) (hg.ne (by decide))
      (hg.ne (by decide)) (hg.ne (by decide)) hp0 hp1 hp2 hp3 hp4 he01' hlt
  · exact hne heq
  · let g' : Fin 5 → (Fin (β ^ 3) → Bool) := fun r ↦ bitFlip (g r)
    have hg' : Function.Injective g' := bitFlip_involutive.injective.comp hg
    have hlt' : lexLt (blk2 β (g' 0) i) (blk2 β (g' 1) i) := by
      simp only [g', bitFlip_blk2]
      exact (bitFlip_lexLt_iff _ _).mpr hgt
    have he01_bf : eta β 2 (g' 0) (g' 1) = some (i, s(blk2 β (g' 0) i, blk2 β (g' 1) i)) := by
      rw [eta2_eq_some_iff]
      refine ⟨fun t ht ↦ ?_, fun h ↦ lexLt_irrefl _ (h ▸ hlt'), rfl⟩
      simp only [g', bitFlip_blk2, hprev t ht]
    exact refute_one_oriented β (hg'.ne (by decide)) (hg'.ne (by decide))
      (hg'.ne (by decide)) (hg'.ne (by decide))
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp0)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp1)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp2)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp3)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp4)
      he01_bf hlt'

/-! ### Subsection 4.4: Refutation of `fig32ThreeStars` ($k = 3$) -/

private lemma refute_three_at_h (β : ℕ) {u u' v v' e : Fin (β ^ 3) → Bool}
    {l h : Fin β} {x₄ y₄ x₅ y₅ : Fin (β ^ 2) → Bool}
    (hlex_uv : lexLt u v) (hlex_uv' : lexLt u v') (hlex_ue : lexLt u e)
    (hlex_u'v : lexLt u' v) (hlex_u'v' : lexLt u' v') (hlex_u'e : lexLt u' e)
    (heve : eta β 2 v e = some (l, s(x₄, y₄)))
    (hev'e : eta β 2 v' e = some (l, s(x₄, y₄)))
    (huh : blk2 β u h = x₅) (hu'h : blk2 β u' h = y₅) (hx₅y₅_lt : lexLt x₅ y₅)
    (hp_vv' : s(blk2 β v h, blk2 β v' h) = s(x₅, y₅))
    (hpsi_uv : psiVal β u v = psiVal β u' v')
    (hpsi_uv' : psiVal β u v' = psiVal β u e)
    (hpsi_u'v : psiVal β u' v = psiVal β u' e)
    (hpsi_ve : psiVal β v e = psiVal β v' e) : False := by
  have hvh_v'h : blk2 β v h = x₅ ∧ blk2 β v' h = y₅ := by
    rcases Sym2.eq_iff.mp hp_vv' with ⟨hvh, hv'h⟩ | ⟨hvh, hv'h⟩
    · exact ⟨hvh, hv'h⟩
    · exfalso
      have hd_uv : deltaCoord β h u v = .lt :=
        deltaCoord_eq_lt_of_lexLt hlex_uv (by
          rw [huh, hvh]
          exact hx₅y₅_lt)
      have hd_u'v' : deltaCoord β h u' v' = .gt :=
        deltaCoord_eq_gt_of_lexLt hlex_u'v' (by
          rw [hv'h, hu'h]
          exact hx₅y₅_lt)
      have heq : Ordering.lt = Ordering.gt :=
        hd_uv.symm.trans ((psiVal_eq_deltaCoord hpsi_uv h).trans hd_u'v')
      cases heq
  obtain ⟨hvh, hv'h⟩ := hvh_v'h
  by_cases hx5_eh : lexLt x₅ (blk2 β e h)
  · by_cases heh_y5 : lexLt (blk2 β e h) y₅
    · -- `x₅ ≺ e_h ≺ y₅`: compare `(v, e)` and `(v', e)` via their first diff at `l`
      obtain ⟨hvv'l, hvel_ne⟩ : blk2 β v l = blk2 β v' l ∧ blk2 β v l ≠ blk2 β e l := by
        have hp : s(blk2 β v l, blk2 β e l) = s(blk2 β v' l, blk2 β e l) :=
          (eta2_some_unpack heve).2.2.trans (eta2_some_unpack hev'e).2.2.symm
        rcases Sym2.eq_iff.mp hp with ⟨hvv', _⟩ | ⟨hve_eq, _⟩
        · exact ⟨hvv', (eta2_some_unpack heve).2.1⟩
        · exact absurd hve_eq (eta2_some_unpack heve).2.1
      rcases lexLt_trichotomy (blk2 β v l) (blk2 β e l) with hlt_l | heq_l | hgt_l
      · have hlex_ve : lexLt v e := lexLt_of_blk2_first (eta2_some_unpack heve).1 hlt_l
        have hlex_v'e : lexLt v' e :=
          lexLt_of_blk2_first (eta2_some_unpack hev'e).1 (hvv'l ▸ hlt_l)
        have hd_ve : deltaCoord β h v e = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ve (hvh ▸ hx5_eh)
        have hd_v'e : deltaCoord β h v' e = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_v'e (hv'h ▸ heh_y5)
        have heq : Ordering.lt = Ordering.gt :=
          hd_ve.symm.trans ((psiVal_eq_deltaCoord hpsi_ve h).trans hd_v'e)
        cases heq
      · exact hvel_ne heq_l
      · have hlex_ev : lexLt e v := lexLt_of_blk2_first
          (fun t ht ↦ ((eta2_some_unpack heve).1 t ht).symm) hgt_l
        have hlex_ev' : lexLt e v' := lexLt_of_blk2_first
          (fun t ht ↦ ((eta2_some_unpack hev'e).1 t ht).symm) (hvv'l ▸ hgt_l)
        have hd_ev : deltaCoord β h e v = .gt :=
          deltaCoord_eq_gt_of_lexLt hlex_ev (hvh ▸ hx5_eh)
        have hd_ev' : deltaCoord β h e v' = .lt :=
          deltaCoord_eq_lt_of_lexLt hlex_ev' (hv'h ▸ heh_y5)
        have heq : Ordering.gt = Ordering.lt :=
          hd_ev.symm.trans ((deltaCoord_symm β h e v).trans
            ((psiVal_eq_deltaCoord hpsi_ve h).trans ((deltaCoord_symm β h v' e).trans hd_ev')))
        cases heq
    · -- `¬ (e_h ≺ y₅)`: compare `(u', v)` and `(u', e)`
      have hd_u'v : deltaCoord β h u' v = .gt :=
        deltaCoord_eq_gt_of_lexLt hlex_u'v (by
          rw [hvh, hu'h]
          exact hx₅y₅_lt)
      have hd_u'e : deltaCoord β h u' e = .gt := (psiVal_eq_deltaCoord hpsi_u'v h).symm.trans hd_u'v
      exact heh_y5 (hu'h ▸ (deltaCoord_eq_gt_iff_of_lexLt hlex_u'e).mp hd_u'e)
  · -- `¬ (x₅ ≺ e_h)`: compare `(u, v')` and `(u, e)`
    have hd_uv' : deltaCoord β h u v' = .lt :=
      deltaCoord_eq_lt_of_lexLt hlex_uv' (by
        rw [huh, hv'h]
        exact hx₅y₅_lt)
    have hd_ue : deltaCoord β h u e = .lt := (psiVal_eq_deltaCoord hpsi_uv' h).symm.trans hd_uv'
    exact hx5_eh (huh ▸ (deltaCoord_eq_lt_iff_of_lexLt hlex_ue).mp hd_ue)

private lemma refute_three_oriented (β : ℕ) {a b c d e : Fin (β ^ 3) → Bool}
    (hbc_ne : b ≠ c) (had_ne : a ≠ d) (hbe_ne : b ≠ e) (hac_ne : a ≠ c)
    (hp0 : psiVal β a b = psiVal β c d)
    (hp1 : psiVal β b c = psiVal β c e)
    (hp2 : psiVal β a d = psiVal β a e)
    (hp3 : psiVal β b e = psiVal β d e)
    (hp4 : psiVal β a c = psiVal β b d)
    {i : Fin β} (heab : eta β 2 a b = some (i, s(blk2 β a i, blk2 β b i)))
    (hx₁y₁_lt : lexLt (blk2 β a i) (blk2 β b i)) : False := by
  set x₁ := blk2 β a i
  set y₁ := blk2 β b i
  have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ lexLt_irrefl x₁ (h ▸ hx₁y₁_lt)
  have hecd : eta β 2 c d = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 hp0).symm.trans heab
  obtain ⟨j, x₂, y₂, hebc, _, _, _⟩ := exists_eta2_some hbc_ne
  have hece : eta β 2 c e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 hp1).symm.trans hebc
  have hp3_symm : psiVal β d e = psiVal β b e := hp3.symm
  by_cases hei : blk2 β e i = y₁
  · rcases Sym2.eq_iff.mp (eta2_some_unpack hecd).2.2 with ⟨hci, hdi⟩ | ⟨hci, hdi⟩
    · -- Subcase 1.2: `c_i = x₁, d_i = y₁, e_i = y₁`
      have hji_le : j ≤ i := eta2_idx_le_of_blk2_ne hebc (hci ▸ hx₁y₁.symm)
      have hji_eq : j = i := by
        by_contra hne
        exact no_j_lt_i heab hecd hebc hece hbe_ne hp3_symm
          (Or.inr (Or.inl ⟨rfl, rfl⟩)) (lt_of_le_of_ne hji_le hne)
      subst hji_eq
      obtain ⟨k, x₃, y₃, head, _, _, _⟩ := exists_eta2_some had_ne
      have heae : eta β 2 a e = some (k, s(x₃, y₃)) := (psiVal_eq_eta2 hp2).symm.trans head
      have hkj_le : k ≤ j := eta2_idx_le_of_blk2_ne head (hdi ▸ hx₁y₁)
      have hkj_eq : k = j := by
        refine le_antisymm hkj_le ?_
        by_contra hlt
        push Not at hlt
        have hak : blk2 β a k = blk2 β b k := (eta2_some_unpack heab).1 k hlt
        have hck : blk2 β c k = blk2 β d k := (eta2_some_unpack hecd).1 k hlt
        have hbck_ne : blk2 β b k ≠ blk2 β c k :=
          fun h ↦ (eta2_some_unpack head).2.1 (hak.trans (h.trans hck))
        exact not_le_of_gt hlt (eta2_idx_le_of_blk2_ne hebc hbck_ne)
      subst hkj_eq
      obtain ⟨l, x₄, y₄, hebe, _, hbel_ne, _⟩ := exists_eta2_some hbe_ne
      have hede : eta β 2 d e = some (l, s(x₄, y₄)) := (psiVal_eq_eta2 hp3).symm.trans hebe
      obtain ⟨h, x₅', y₅', heac, _, hach_ne, _⟩ := exists_eta2_some hac_ne
      have hebd : eta β 2 b d = some (h, s(x₅', y₅')) := (psiVal_eq_eta2 hp4).symm.trans heac
      have hprev_all : ∀ t < k,
          blk2 β a t = blk2 β b t ∧ blk2 β b t = blk2 β c t ∧
          blk2 β c t = blk2 β d t ∧ blk2 β c t = blk2 β e t := fun t ht ↦
        ⟨(eta2_some_unpack heab).1 t ht, (eta2_some_unpack hebc).1 t ht,
         (eta2_some_unpack hecd).1 t ht, (eta2_some_unpack hece).1 t ht⟩
      have hlex_ab : lexLt a b := lexLt_of_blk2_first (fun t ht ↦ (hprev_all t ht).1) hx₁y₁_lt
      have hlex_ad : lexLt a d := lexLt_of_blk2_first (eta2_some_unpack head).1 (hdi ▸ hx₁y₁_lt)
      have hlex_ae : lexLt a e := lexLt_of_blk2_first (eta2_some_unpack heae).1 (hei ▸ hx₁y₁_lt)
      have hlex_cb : lexLt c b := lexLt_of_blk2_first
        (fun t ht ↦ (hprev_all t ht).2.1.symm)
        (hci ▸ hx₁y₁_lt)
      have hlex_cd : lexLt c d := lexLt_of_blk2_first
        (fun t ht ↦ (hprev_all t ht).2.2.1)
        (by
          rw [hci, hdi]
          exact hx₁y₁_lt)
      have hlex_ce : lexLt c e := lexLt_of_blk2_first
        (fun t ht ↦ (hprev_all t ht).2.2.2)
        (by
          rw [hci, hei]
          exact hx₁y₁_lt)
      have hsame_h : s(blk2 β b h, blk2 β d h) = s(blk2 β a h, blk2 β c h) :=
        (eta2_some_unpack hebd).2.2.trans (eta2_some_unpack heac).2.2.symm
      rcases lexLt_trichotomy (blk2 β a h) (blk2 β c h) with hlt_h | heq_h | hgt_h
      · exact refute_three_at_h β hlex_ab hlex_ad hlex_ae hlex_cb hlex_cd hlex_ce
          hebe hede rfl rfl hlt_h hsame_h hp0 hp2
          ((psiVal_symm β c b).trans hp1) hp3
      · exact hach_ne heq_h
      · exact refute_three_at_h β hlex_cd hlex_cb hlex_ce hlex_ad hlex_ab hlex_ae
          hede hebe rfl rfl hgt_h ((Sym2.eq_swap).trans (hsame_h.trans Sym2.eq_swap))
          hp0.symm ((psiVal_symm β c b).trans hp1) hp2 hp3.symm
    · -- Subcase 2.2: `c_i = y₁, d_i = x₁, e_i = y₁`
      obtain ⟨k, x₃, y₃, head, _, _, _⟩ := exists_eta2_some had_ne
      have heae : eta β 2 a e = some (k, s(x₃, y₃)) := (psiVal_eq_eta2 hp2).symm.trans head
      have hki : k < i := eta2_lt_of_ne_and_eq heae head (hei ▸ hx₁y₁) hdi.symm
      have hak : blk2 β a k = blk2 β b k := (eta2_some_unpack heab).1 k hki
      have hck : blk2 β c k = blk2 β d k := (eta2_some_unpack hecd).1 k hki
      have hbck_ne : blk2 β b k ≠ blk2 β c k :=
        fun h ↦ (eta2_some_unpack head).2.1 (hak.trans (h.trans hck))
      have hjk_le : j ≤ k := eta2_idx_le_of_blk2_ne hebc hbck_ne
      exact no_j_lt_i heab hecd hebc hece hbe_ne hp3_symm
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) (lt_of_le_of_lt hjk_le hki)
  · exact no_ei_ne_y1 heab hecd hebc hece rfl hx₁y₁ hbe_ne hp3_symm
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) hei

/-- **Subsection 4.4**: `fig32ThreeStars` (`k = 3` monochromatic copies of $K_{1,2}$) cannot appear
under $\psi_\beta$. -/
theorem refute_fig32ThreeStars (β : ℕ) (g : Fin 5 → (Fin (β ^ 3) → Bool))
    (hg : Function.Injective g)
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔
        fig32ThreeStars e₁ = fig32ThreeStars e₂) : False := by
  have hp0 : psiVal β (g 0) (g 1) = psiVal β (g 2) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp1 : psiVal β (g 1) (g 2) = psiVal β (g 2) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp2 : psiVal β (g 0) (g 3) = psiVal β (g 0) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp3 : psiVal β (g 1) (g 4) = psiVal β (g 3) (g 4) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp4 : psiVal β (g 0) (g 2) = psiVal β (g 1) (g 3) :=
    edge_psi_eq hiff (by decide) (by decide) (by decide)
  obtain ⟨i, x₁, y₁, he01, hprev, hne, hpair⟩ :=
    exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 1))
  have he01' : eta β 2 (g 0) (g 1) = some (i, s(blk2 β (g 0) i, blk2 β (g 1) i)) := hpair ▸ he01
  rcases lexLt_trichotomy (blk2 β (g 0) i) (blk2 β (g 1) i) with hlt | heq | hgt
  · exact refute_three_oriented β (hg.ne (by decide)) (hg.ne (by decide))
      (hg.ne (by decide)) (hg.ne (by decide)) hp0 hp1 hp2 hp3 hp4 he01' hlt
  · exact hne heq
  · let g' : Fin 5 → (Fin (β ^ 3) → Bool) := fun r ↦ bitFlip (g r)
    have hg' : Function.Injective g' := bitFlip_involutive.injective.comp hg
    have hlt' : lexLt (blk2 β (g' 0) i) (blk2 β (g' 1) i) := by
      simp only [g', bitFlip_blk2]
      exact (bitFlip_lexLt_iff _ _).mpr hgt
    have he01_bf : eta β 2 (g' 0) (g' 1) = some (i, s(blk2 β (g' 0) i, blk2 β (g' 1) i)) := by
      rw [eta2_eq_some_iff]
      refine ⟨fun t ht ↦ ?_, fun h ↦ lexLt_irrefl _ (h ▸ hlt'), rfl⟩
      simp only [g', bitFlip_blk2, hprev t ht]
    exact refute_three_oriented β (hg'.ne (by decide)) (hg'.ne (by decide))
      (hg'.ne (by decide)) (hg'.ne (by decide))
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp0)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp1)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp2)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp3)
      ((psiVal_bitFlip_eq_iff _ _ _ _).mpr hp4)
      he01_bf hlt'

/-! ### Subsection 4.5: Refutation of `fig32FourStars` ($k = 4$) -/

/-- **Subsection 4.5**: `fig32FourStars` (`k = 4` monochromatic copies of $K_{1,2}$) cannot appear
under $\psi_\beta$. -/
theorem refute_fig32FourStars (β : ℕ) (g : Fin 5 → (Fin (β ^ 3) → Bool))
    (hg : Function.Injective g)
    (hiff : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      inducedPsiLabeling β g hg e₁ = inducedPsiLabeling β g hg e₂ ↔
        fig32FourStars e₁ = fig32FourStars e₂) : False := by
  set a := g 0
  set b := g 1
  set c := g 2
  set d := g 3
  set e := g 4
  have hp0 : psiVal β a b = psiVal β c d := edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp1 : psiVal β b c = psiVal β c e := edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp2 : psiVal β a d = psiVal β d e := edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp3 : psiVal β b d = psiVal β b e := edge_psi_eq hiff (by decide) (by decide) (by decide)
  have hp4 : psiVal β a c = psiVal β a e := edge_psi_eq hiff (by decide) (by decide) (by decide)
  obtain ⟨i, x₁', y₁', heab0, _, hx₁y₁, hpair⟩ :=
    exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 1))
  set x₁ := blk2 β a i
  set y₁ := blk2 β b i
  have heab : eta β 2 a b = some (i, s(x₁, y₁)) := hpair ▸ heab0
  have hecd : eta β 2 c d = some (i, s(x₁, y₁)) := (psiVal_eq_eta2 hp0).symm.trans heab
  obtain ⟨j, x₂, y₂, hebc, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (1 : Fin 5) ≠ 2))
  have hece : eta β 2 c e = some (j, s(x₂, y₂)) := (psiVal_eq_eta2 hp1).symm.trans hebc
  have hbe_ne : b ≠ e := hg.ne (by decide : (1 : Fin 5) ≠ 4)
  by_cases hei : blk2 β e i = y₁
  · rcases Sym2.eq_iff.mp (eta2_some_unpack hecd).2.2 with ⟨hci, hdi⟩ | ⟨_, hdi⟩
    · -- Subcase 1.2: `c_i = x₁, d_i = y₁, e_i = y₁`
      have hji_le : j ≤ i := eta2_idx_le_of_blk2_ne hebc (hci ▸ hx₁y₁.symm)
      have hji_eq : j = i := by
        by_contra hne
        exact no_j_lt_i heab hecd hebc hece hbe_ne hp3
          (Or.inr (Or.inr ⟨rfl, rfl⟩)) (lt_of_le_of_ne hji_le hne)
      subst hji_eq
      obtain ⟨k, x₃, y₃, head, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 3))
      have hede : eta β 2 d e = some (k, s(x₃, y₃)) := (psiVal_eq_eta2 hp2).symm.trans head
      have hkj : k < j := eta2_lt_of_ne_and_eq head hede (hdi ▸ hx₁y₁) (hdi.trans hei.symm)
      have hak : blk2 β a k = blk2 β b k := (eta2_some_unpack heab).1 k hkj
      have hck : blk2 β c k = blk2 β d k := (eta2_some_unpack hecd).1 k hkj
      have hbck_ne : blk2 β b k ≠ blk2 β c k :=
        fun h ↦ (eta2_some_unpack head).2.1 (hak.trans (h.trans hck))
      exact not_le_of_gt hkj (eta2_idx_le_of_blk2_ne hebc hbck_ne)
    · -- Subcase 2.2: `c_i = y₁, d_i = x₁, e_i = y₁`
      obtain ⟨k, x₃, y₃, head, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 3))
      have hede : eta β 2 d e = some (k, s(x₃, y₃)) := (psiVal_eq_eta2 hp2).symm.trans head
      have hki : k < i := eta2_lt_of_ne_and_eq hede head (by
        rw [hdi, hei]
        exact hx₁y₁) hdi.symm
      have hak : blk2 β a k = blk2 β b k := (eta2_some_unpack heab).1 k hki
      have hck : blk2 β c k = blk2 β d k := (eta2_some_unpack hecd).1 k hki
      obtain ⟨haek, hadk_ne⟩ := star_leaves_eq_at_idx head hede
      have hack_ne : blk2 β a k ≠ blk2 β c k := fun h ↦ hadk_ne (h.trans hck)
      obtain ⟨h, x₅, y₅, heac, _, _, _⟩ := exists_eta2_some (hg.ne (by decide : (0 : Fin 5) ≠ 2))
      have heae : eta β 2 a e = some (h, s(x₅, y₅)) := (psiVal_eq_eta2 hp4).symm.trans heac
      have hhk : h < k := eta2_lt_of_ne_and_eq heac heae hack_ne haek
      have haeh_ne : blk2 β a h ≠ blk2 β e h := (eta2_some_unpack heae).2.1
      exact not_le_of_gt hhk (eta2_le_of_mid_diff head hede haeh_ne)
  · exact no_ei_ne_y1 heab hecd hebc hece rfl hx₁y₁ hbe_ne hp3
      (Or.inr (Or.inr ⟨rfl, rfl⟩)) hei

end RefutationHelpers

/-! ### Odd-color-class property of $\psi_\beta$ and Theorem 1.3 (`thm:K5`) -/

section MainBound

/-- Under $\psi_\beta$, every copy of $K_5$ in $K_{2^{\beta^3}}$ meets at least one color class in
an odd number of edges. -/
theorem hasOddColorClassFor_k5_psi (β : ℕ) :
    HasOddColorClassFor (⊤ : SimpleGraph (Fin 5)) (psi β) := by
  rw [hasOddColorClassFor_iff]
  intro φ hφ
  by_contra hnone
  push Not at hnone
  have heven : ∀ κ : PsiColor β,
      Even (Finset.univ.filter (fun e : (⊤ : SimpleGraph (Fin 5)).edgeSet ↦
        inducedPsiLabeling β φ hφ e = κ)).card := by
    intro κ
    have heq_card : (Finset.univ.filter (fun e : (⊤ : SimpleGraph (Fin 5)).edgeSet ↦
        inducedPsiLabeling β φ hφ e = κ)).card =
        colorClassEdgeCount (⊤ : SimpleGraph (Fin 5)) (psi β) φ κ := by
      rw [colorClassEdgeCount_def]
      congr 1
      refine Finset.filter_congr fun e _ ↦ ?_
      rcases e with ⟨q, hq⟩
      induction q using Sym2.inductionOn with
      | hf u v =>
        have hmap : φ.mapEdgeSet ⟨s(u, v), hq⟩ = ⟨s(φ u, φ v), hφ.ne hq⟩ := Subtype.ext rfl
        have hlhs : inducedPsiLabeling β φ hφ ⟨s(u, v), hq⟩ = psiVal β (φ u) (φ v) :=
          inducedPsiLabeling_mk β φ hφ hq
        have hrhs : (psi β : (⊤ : SimpleGraph _).edgeSet → PsiColor β)
            (φ.mapEdgeSet ⟨s(u, v), hq⟩) = psiVal β (φ u) (φ v) :=
          (congrArg (psi β : (⊤ : SimpleGraph _).edgeSet → PsiColor β) hmap).trans
            (psi_get β (φ u) (φ v) (hφ.ne hq))
        exact Iff.of_eq (congrArg (· = κ) (hlhs.trans hrhs.symm))
    rw [heq_card]
    exact hnone κ
  have h2 := colorType_22222_of_all_even_k5 β φ hφ heven
  obtain ⟨M, σ, hM_cases, hiff⟩ := all_possible_colorType_22222 β φ hφ h2
  rcases hM_cases with rfl | rfl | rfl | rfl | rfl
  · exact refute_fig32ZeroStars β (φ ∘ σ) (hφ.comp σ.injective) hiff
  · exact refute_fig32OneStar β (φ ∘ σ) (hφ.comp σ.injective) hiff
  · exact refute_fig32ThreeStars β (φ ∘ σ) (hφ.comp σ.injective) hiff
  · exact refute_fig32FourStars β (φ ∘ σ) (hφ.comp σ.injective) hiff
  · exact refute_fig32FiveStars β (φ ∘ σ) (hφ.comp σ.injective) hiff

/-- Explicit bound on $f(2^{\beta^3}, K_5)$ for every integer $\beta \ge 2$:
$f(2^{\beta^3}, K_5) \le 2^{7\beta^2 + 3\beta} (\beta + 1)^{\beta^2}$. -/
theorem oddColorRamseyNumber_two_pow_cube_k5_le {β : ℕ} (hβ : 2 ≤ β) :
    oddColorRamseyNumber (2 ^ (β ^ 3)) (⊤ : SimpleGraph (Fin 5)) ≤
      2 ^ (7 * β ^ 2 + 3 * β) * (β + 1) ^ (β ^ 2) := by
  have hH : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hcardV : Fintype.card (Fin (β ^ 3) → Bool) = 2 ^ (β ^ 3) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact (oddColorRamseyNumber_le_of_exists hH hcardV (hasOddColorClassFor_k5_psi β)).trans
    (card_psiColor_le hβ)

/-- Core quantitative bound on $\log f(n, K_5)$ for sufficiently large $n$, giving an explicit
constant `C > 0` and threshold `N₀` such that for all `n ≥ N₀`,
`0 ≤ Real.log (oddColorRamseyNumber n K₅)` and
`Real.log (oddColorRamseyNumber n K₅) ≤ C * (Real.log n) ^ (2 / 3) * Real.log (Real.log n)`. -/
private lemma exists_log_oddColorRamseyNumber_k5_bound :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      1 ≤ Real.log (Real.log (n : ℝ)) ∧
      0 ≤ Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ∧
      Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
        C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_rpow_pos : 0 < (Real.log 2) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlog2_pos _
  let K₁ : ℝ := |Real.log 3 - ((1 : ℝ) / 3) * Real.log (Real.log 2)| + 1
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁]
    positivity
  let C : ℝ := (40 * Real.log 2 + 4 * (K₁ + (1 : ℝ) / 3)) / (Real.log 2) ^ ((2 : ℝ) / 3)
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  let N₀ : ℕ := max 256 (Nat.ceil (Real.exp (Real.exp 1)) + 1)
  refine ⟨C, N₀, hC_pos, fun n hn ↦ ?_⟩
  have hn256 : 256 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ee : Real.exp (Real.exp 1) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp (Real.exp 1)) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlogn_ge_e : Real.exp 1 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hn_ee
    rwa [Real.log_exp] at h
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hlogn_ge_e
  have hllogn_ge1 : 1 ≤ Real.log (Real.log (n : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hlogn_ge_e
    rwa [Real.log_exp] at h
  have h256_real : ((2 : ℝ) ^ (8 : ℕ)) ≤ (n : ℝ) := by
    have h256 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← h256]
    exact_mod_cast hn256
  have h8_le : 8 ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h := Real.log_le_log (by positivity) h256_real
    rwa [Real.log_pow] at h
  let u : ℝ := Real.log (n : ℝ) / Real.log 2
  have hu_pos : 0 < u := div_pos hlogn_pos hlog2_pos
  let x : ℝ := u ^ ((1 : ℝ) / 3)
  have hx_ge2 : 2 ≤ x := by
    have h2_eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2_eq]
    exact Real.rpow_le_rpow (by positivity) h8_le (by positivity)
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge2
  let β : ℕ := Nat.ceil x
  have hx_le_β : x ≤ (β : ℝ) := Nat.le_ceil x
  have hβ_ge2 : 2 ≤ β := by
    have h2 : (2 : ℝ) ≤ (β : ℝ) := le_trans hx_ge2 hx_le_β
    exact_mod_cast h2
  have hβ_le_2x : (β : ℝ) ≤ 2 * x := by
    have hlt : (β : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    linarith
  have hβ1_le_3x : (β : ℝ) + 1 ≤ 3 * x := by linarith
  have hx_cube : x ^ (3 : ℕ) = u := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hn_le_cube : n ≤ 2 ^ (β ^ 3) := by
    have hu_le : u ≤ ((β ^ 3 : ℕ) : ℝ) := by
      push_cast
      rw [← hx_cube]
      exact pow_le_pow_left₀ hx_pos.le hx_le_β 3
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((2 ^ (β ^ 3) : ℕ) : ℝ) := by
      have hmul : Real.log (n : ℝ) ≤ ((β ^ 3 : ℕ) : ℝ) * Real.log 2 :=
        (div_le_iff₀ hlog2_pos).mp hu_le
      push_cast
      rwa [Real.log_pow]
    have hreal_le : (n : ℝ) ≤ ((2 ^ (β ^ 3) : ℕ) : ℝ) :=
      (Real.log_le_log_iff hn_pos (by positivity)).mp hlog_le
    exact_mod_cast hreal_le
  have hH5 : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hf_ge2 : 2 ≤ oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) :=
    two_le_oddColorRamseyNumber_k5.trans
      (oddColorRamseyNumber_mono (by omega : 5 ≤ n) _ hH5)
  have hf_le_pal : oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) ≤
      2 ^ (7 * β ^ 2 + 3 * β) * (β + 1) ^ (β ^ 2) :=
    (oddColorRamseyNumber_mono hn_le_cube _ hH5).trans
      (oddColorRamseyNumber_two_pow_cube_k5_le hβ_ge2)
  have hf_ge1_real : (1 : ℝ) ≤ (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) := by
    have h1 : 1 ≤ oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) := by omega
    exact_mod_cast h1
  have hlog_f_nonneg : 0 ≤ Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) :=
    Real.log_nonneg hf_ge1_real
  refine ⟨hllogn_ge1, hlog_f_nonneg, ?_⟩
  have hf_le_real : (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
      (2 : ℝ) ^ (7 * β ^ 2 + 3 * β) * ((β : ℝ) + 1) ^ (β ^ 2) := by
    exact_mod_cast hf_le_pal
  have hlog_f_step1 : Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
      ((7 * β ^ 2 + 3 * β : ℕ) : ℝ) * Real.log 2 + ((β ^ 2 : ℕ) : ℝ) * Real.log ((β : ℝ) + 1) := by
    have h := Real.log_le_log (by positivity) hf_le_real
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have h73_le : ((7 * β ^ 2 + 3 * β : ℕ) : ℝ) ≤ 40 * x ^ (2 : ℕ) := by
    have hβ_real_ge2 : (2 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ_ge2
    have hsq : (β : ℝ) ^ (2 : ℕ) ≤ 4 * x ^ (2 : ℕ) := by nlinarith
    push_cast
    nlinarith
  have hβ2_le : ((β ^ 2 : ℕ) : ℝ) ≤ 4 * x ^ (2 : ℕ) := by
    push_cast
    nlinarith
  have hlog_β1 : Real.log ((β : ℝ) + 1) ≤
      (K₁ + (1 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) := by
    have hle_3x : Real.log ((β : ℝ) + 1) ≤ Real.log (3 * x) :=
      Real.log_le_log (by positivity) hβ1_le_3x
    have hlog_3x : Real.log (3 * x) =
        (Real.log 3 - ((1 : ℝ) / 3) * Real.log (Real.log 2)) +
          ((1 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']
      dsimp only [x, u]
      rw [Real.log_rpow hu_pos, Real.log_div hlogn_pos.ne' hlog2_pos.ne']
      ring
    have habs : Real.log 3 - ((1 : ℝ) / 3) * Real.log (Real.log 2) ≤ K₁ :=
      (le_abs_self _).trans (by
        dsimp only [K₁]
        linarith)
    have hK₁_ll : K₁ ≤ K₁ * Real.log (Real.log (n : ℝ)) :=
      le_mul_of_one_le_right hK₁_pos.le hllogn_ge1
    linarith
  have hx2_eq : x ^ (2 : ℕ) =
      (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) / (Real.log 2) ^ ((2 : ℝ) / 3) := by
    dsimp only [x, u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
    exact Real.div_rpow hlogn_pos.le hlog2_pos.le ((2 : ℝ) / 3)
  have hlog_β1_nonneg : 0 ≤ Real.log ((β : ℝ) + 1) :=
    Real.log_nonneg (by
      have : (0 : ℝ) ≤ (β : ℝ) := Nat.cast_nonneg β
      linarith)
  have hlog2_ll : Real.log 2 ≤ Real.log 2 * Real.log (Real.log (n : ℝ)) :=
    le_mul_of_one_le_right hlog2_pos.le hllogn_ge1
  calc
    Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ)
      ≤ ((7 * β ^ 2 + 3 * β : ℕ) : ℝ) * Real.log 2 +
          ((β ^ 2 : ℕ) : ℝ) * Real.log ((β : ℝ) + 1) := hlog_f_step1
    _ ≤ (40 * x ^ (2 : ℕ)) * (Real.log 2 * Real.log (Real.log (n : ℝ))) +
          (4 * x ^ (2 : ℕ)) * ((K₁ + (1 : ℝ) / 3) * Real.log (Real.log (n : ℝ))) := by
        gcongr
    _ = (40 * Real.log 2 + 4 * (K₁ + (1 : ℝ) / 3)) * x ^ (2 : ℕ) *
          Real.log (Real.log (n : ℝ)) := by ring
    _ = C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) := by
        rw [hx2_eq]
        dsimp only [C]
        ring

/-- **Theorem 1.3 (`thm:K5`, logarithmic `IsBigO` form)**:
$\log f(n, K_5) = O\bigl((\log n)^{2/3} \log \log n\bigr)$ as $n \to \infty$. -/
theorem log_oddColorRamseyNumber_k5_isBigO :
    (fun n : ℕ ↦ Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ))
      =O[Filter.atTop]
    (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, N₀, hC_pos, hbound⟩ := exists_log_oddColorRamseyNumber_k5_bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨max N₀ 3, fun n hn ↦ ?_⟩⟩
  obtain ⟨hll1, hlog_nn, hle⟩ := hbound n (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have h1 : 1 ≤ n := by omega
    exact_mod_cast h1)
  have hrhs_nn : 0 ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg hlogn_nn _) (by linarith)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrhs_nn]
  rwa [← mul_assoc]

/-- **Theorem 1.3 (`thm:K5`, exponential form)**: there exists an absolute constant `C > 0` such
that $f(n, K_5) \le \exp\bigl(C (\log n)^{2/3} \log \log n\bigr)$ for all sufficiently large $n$. -/
theorem oddColorRamseyNumber_k5_le_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
        Real.exp (C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, N₀, hC_pos, hbound⟩ := exists_log_oddColorRamseyNumber_k5_bound
  refine ⟨C, hC_pos, Filter.eventually_atTop.mpr ⟨max N₀ 5, fun n hn ↦ ?_⟩⟩
  obtain ⟨_, _, hle⟩ := hbound n (le_trans (le_max_left _ _) hn)
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) hn
  have hH5 : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hf_pos : (0 : ℝ) < (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) := by
    have h2 := two_le_oddColorRamseyNumber_k5.trans (oddColorRamseyNumber_mono hn5 _ hH5)
    have : 0 < oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) := by omega
    exact_mod_cast this
  rw [← Real.exp_log hf_pos]
  exact Real.exp_le_exp.mpr hle

/-- **Subpolynomial corollary ($p = 5$ case of Conjecture 2 `conj:cliques`)**:
for every $\varepsilon > 0$, $f(n, K_5) \le n^\varepsilon$ for all sufficiently large $n$. -/
theorem oddColorRamseyNumber_k5_subpolynomial (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤ (n : ℝ) ^ ε := by
  obtain ⟨C, N₀, hC_pos, hbound⟩ := exists_log_oddColorRamseyNumber_k5_bound
  let M : ℕ := max (max N₀ 5) (Nat.ceil (Real.exp ((6 * C / ε + 1) ^ (6 : ℕ))) + 1)
  refine Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hll1, _, hle⟩ := hbound n hnN₀
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    by_contra hle1
    push Not at hle1
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by
      have : (1 : ℝ) < (5 : ℝ) := by norm_num
      exact lt_of_lt_of_le this (by exact_mod_cast hn5))
    have hll_le0 : Real.log (Real.log (n : ℝ)) ≤ 0 := Real.log_nonpos hln_pos.le hle1
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hn_exp : Real.exp ((6 * C / ε + 1) ^ (6 : ℕ)) ≤ (n : ℝ) := by
    have hceil : Nat.ceil (Real.exp ((6 * C / ε + 1) ^ (6 : ℕ))) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlogn_ge_pow6 : (6 * C / ε + 1) ^ (6 : ℕ) ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hn_exp
    rwa [Real.log_exp] at h
  let w : ℝ := (Real.log (n : ℝ)) ^ ((1 : ℝ) / 6)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hlogn_pos _
  have hw_ge : 6 * C / ε ≤ w := by
    have hbase_nn : 0 ≤ 6 * C / ε + 1 := by positivity
    have h1 : 6 * C / ε + 1 = ((6 * C / ε + 1) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
      norm_num
    have h2 : 6 * C / ε + 1 ≤ w := by
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hlogn_ge_pow6 (by positivity)
    linarith
  have hll_le_6w : Real.log (Real.log (n : ℝ)) ≤ 6 * w := by
    have hw6 : w ^ (6 : ℕ) = Real.log (n : ℝ) := by
      dsimp only [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogn_pos.le]
      norm_num
    have hlog_w6 : Real.log (Real.log (n : ℝ)) = 6 * Real.log w := by
      rw [← hw6, Real.log_pow]
      norm_num
    have hlogw_le : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw_pos
    linarith
  have hrpow_56 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * w =
      (Real.log (n : ℝ)) ^ ((5 : ℝ) / 6) := by
    dsimp only [w]
    rw [← Real.rpow_add hlogn_pos]
    norm_num
  have hrpow_1 : (Real.log (n : ℝ)) ^ ((5 : ℝ) / 6) * w = Real.log (n : ℝ) := by
    dsimp only [w]
    rw [← Real.rpow_add hlogn_pos]
    norm_num
  have h6C_le_εw : 6 * C ≤ ε * w := by linarith [(div_le_iff₀ hε).mp hw_ge]
  have hlog_le_ε : Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) ≤
      ε * Real.log (n : ℝ) := by
    calc
      Real.log (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ)
        ≤ C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * Real.log (Real.log (n : ℝ)) := hle
      _ ≤ C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * (6 * w) := by gcongr
      _ = 6 * C * ((Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * w) := by ring
      _ = 6 * C * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 6) := by rw [hrpow_56]
      _ ≤ (ε * w) * (Real.log (n : ℝ)) ^ ((5 : ℝ) / 6) := by gcongr
      _ = ε * ((Real.log (n : ℝ)) ^ ((5 : ℝ) / 6) * w) := by ring
      _ = ε * Real.log (n : ℝ) := by rw [hrpow_1]
  have hH5 : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have hf_pos : (0 : ℝ) < (oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ) := by
    have h2 := two_le_oddColorRamseyNumber_k5.trans (oddColorRamseyNumber_mono hn5 _ hH5)
    have : 0 < oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) := by omega
    exact_mod_cast this
  rw [← Real.exp_log hf_pos, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) ε]
  exact Real.exp_le_exp.mpr hlog_le_ε

/-- **$K_5$ graph-code density lower bound**: combining Alon's parity-fiber reduction with
Theorem 1.3 yields $d_{K_5}(n) \ge 2^{-\exp(C (\log n)^{2/3} \log \log n)}$ for some constant
`C > 0` and all sufficiently large $n$. -/
theorem graphCodeDensity_k5_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : ℝ) ^ (-Real.exp (C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (n : ℝ))))) ≤
        graphCodeDensity n (IsGraphCopy (⊤ : SimpleGraph (Fin 5))) := by
  obtain ⟨C, hC_pos, hev⟩ := oddColorRamseyNumber_k5_le_exp
  refine ⟨C, hC_pos, hev.mono fun n hle ↦ ?_⟩
  have hH5 : (⊤ : SimpleGraph (Fin 5)).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  have halon := inv_two_pow_oddColorRamseyNumber_le_graphCodeDensity n
    (⊤ : SimpleGraph (Fin 5)) hH5
  refine le_trans ?_ halon
  have hstep : (2 : ℝ) ^ (-Real.exp (C * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
      Real.log (Real.log (n : ℝ)))) ≤
      (2 : ℝ) ^ (-(oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle)
  have hrhs : (2 : ℝ) ^ (-(oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)) : ℝ)) =
      ((2 : ℝ) ^ oddColorRamseyNumber n (⊤ : SimpleGraph (Fin 5)))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rwa [hrhs] at hstep

end MainBound

end Papers.arxiv_2306_14682
