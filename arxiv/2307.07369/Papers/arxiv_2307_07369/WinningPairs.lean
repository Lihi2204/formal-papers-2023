module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Eisworth, "Galvin’s conjecture and
   weakly precipitous ideals", arXiv:2307.07369, https://arxiv.org/abs/2307.07369, DOI:
   https://doi.org/10.1090/proc/17299. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Forcing.WeaklyPrecipitousGame
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2307_07369.SaturatedPairs

import PaperLib.SetTheory.Cardinal.StationarySplitting

/-!
# Winning Pairs of Colors and the Winner Lemma

This module formalizes Subsection 4.2 (*Bringing in topology*: winners, winning families of fine
normal ideals, and winning color pairs) of Todd Eisworth, *Galvin's Conjecture and Weakly
Precipitous Ideals* (`arXiv:2307.07369`):
1. **Unordered-pair transport (`sym2OffDiag`)**: equivalence
   `{p : Sym2 α // ¬ p.IsDiag} ≃ {p : Sym2 β // ¬ p.IsDiag}` induced by `e : α ≃ β`.
2. **Winners, winning families, and winning color pairs**: `IsColorWinner`, `IsWinningIdealFamily`,
   `IsWinningColorPair`, and `SetIsWinningColorPair`, proving that in any everywhere weakly
   precipitous `(i, j)`-saturated family `𝕁` on a space embedding into `ℝ`, `J`-almost every point
   is an `(i, j)`-winner (`eventually_isColorWinner`, `eventually_isColorWinner_aleph_one`).
3. **Asymmetry of ideal-pair saturation and benchmarks**: Solovay splitting on
   `(ℵ₁ : Cardinal.{u}).ord.ToType` yields disjoint stationary sets `A, B` and `c` into `Fin 2`
   where `(NS.restrict A, NS.restrict B)` is `(0, 1)`-saturated while
   `(NS.restrict B, NS.restrict A)` is not
   (`exists_disjoint_isStationary_isIdealPairSaturated_not_comm_aleph_one`).

## Main declarations

- `Papers.arxiv_2307_07369.sym2OffDiag`, `Papers.arxiv_2307_07369.sym2OffDiag_symm`,
  `Papers.arxiv_2307_07369.sym2OffDiag_mk`
- `Papers.arxiv_2307_07369.IsColorWinner`, `Papers.arxiv_2307_07369.IsWinningIdealFamily`,
  `Papers.arxiv_2307_07369.IsWinningColorPair`,
  `Papers.arxiv_2307_07369.SetIsWinningColorPair`
- `Papers.arxiv_2307_07369.eventually_isColorWinner`,
  `Papers.arxiv_2307_07369.isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous`,
  `Papers.arxiv_2307_07369.isWinningColorPair_of_isEverywhereWeaklyPrecipitous`,
  `Papers.arxiv_2307_07369.eventually_isColorWinner_aleph_one`,
  `Papers.arxiv_2307_07369.isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous_aleph_one`,
  `Papers.arxiv_2307_07369.isWinningColorPair_of_isEverywhereWeaklyPrecipitous_aleph_one`,
  `Papers.arxiv_2307_07369.exists_isWinningColorPair_of_forall_equiv_aleph_one`
- `Papers.arxiv_2307_07369.not_isWinningColorPair_const_zero_one_aleph_one`,
  `Papers.arxiv_2307_07369.exists_disjoint_isStationary_isIdealPairSaturated_not_comm_aleph_one`

## Source correspondence

- `main.tex` Subsection 4.2:
  - `\label{winner}`: `eventually_isColorWinner`, `eventually_isColorWinner_aleph_one`,
    `isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous_aleph_one`,
    `isWinningColorPair_of_isEverywhereWeaklyPrecipitous_aleph_one`.
  - Winning definitions (Definition 4.13): `IsColorWinner`, `IsWinningIdealFamily`,
    `IsWinningColorPair`, `SetIsWinningColorPair`,
    `exists_isWinningColorPair_of_forall_equiv_aleph_one`.

## Formalization Notes

- None.
-/

@[expose] public section

open Cardinal Filter Order Set Topology TopologicalSpace

namespace Papers.arxiv_2307_07369

open Ideal

section Sym2OffDiag

variable {α β : Type*}

/-- Canonical equivalence between off-diagonal unordered pairs induced by `e : α ≃ β`. -/
def sym2OffDiag (e : α ≃ β) : {p : Sym2 α // ¬ p.IsDiag} ≃ {p : Sym2 β // ¬ p.IsDiag} where
  toFun p := ⟨p.1.map e, Sym2.ind (fun a b hp ↦ by
    change ¬ (s(e a, e b)).IsDiag
    exact mt Sym2.mk_isDiag_iff.mp (e.injective.ne (mt Sym2.mk_isDiag_iff.mpr hp))) p.1 p.2⟩
  invFun q := ⟨q.1.map e.symm, Sym2.ind (fun a b hq ↦ by
    change ¬ (s(e.symm a, e.symm b)).IsDiag
    exact mt Sym2.mk_isDiag_iff.mp (e.symm.injective.ne (mt Sym2.mk_isDiag_iff.mpr hq))) q.1 q.2⟩
  left_inv p := Subtype.ext <| by
    change (p.1.map e).map e.symm = p.1
    exact Sym2.ind (fun a b ↦ by change s(e.symm (e a), e.symm (e b)) = s(a, b); simp) p.1
  right_inv q := Subtype.ext <| by
    change (q.1.map e.symm).map e = q.1
    exact Sym2.ind (fun a b ↦ by change s(e (e.symm a), e (e.symm b)) = s(a, b); simp) q.1

/-- Underlying `Sym2` value of `sym2OffDiag`. -/
theorem sym2OffDiag_coe (e : α ≃ β) (p : {p : Sym2 α // ¬ p.IsDiag}) :
    (sym2OffDiag e p).1 = p.1.map e := rfl

@[simp]
theorem sym2OffDiag_symm (e : α ≃ β) : (sym2OffDiag e).symm = sym2OffDiag e.symm := rfl

@[simp]
theorem sym2OffDiag_mk (e : α ≃ β) {a b : α} (hp : ¬ (s(a, b)).IsDiag) :
    sym2OffDiag e ⟨s(a, b), hp⟩ =
      ⟨s(e a, e b), mt Sym2.mk_isDiag_iff.mp (e.injective.ne (mt Sym2.mk_isDiag_iff.mpr hp))⟩ := rfl

end Sym2OffDiag

section WinningDefs

variable {α κ : Type*} [Preorder α] [TopologicalSpace α]

/-- Given `c : {p : Sym2 α // ¬ p.IsDiag} → κ`, colors `i j : κ`, `𝕁 : Set (Order.Ideal (Set α))`,
and `J : Order.Ideal (Set α)`, a point `a : α` is an `(i, j)`-winner for `J` in `𝕁` if there exist
`I : ℕ → Order.Ideal (Set α)` and `T : ℕ → Set α` such that: (1) `I n ∈ 𝕁 ∧ J ≤ I n`,
(2) `T n ∈ (I n).dualFilter`, (3) `IsIdealPairSaturated c i j (I k) (I n)` for `n < k`,
(4) `c({a, b}) = i` (with `a ≠ b`) for `b ∈ T n`, and (5) every open `U ∋ a` eventually contains
`T n`. -/
def IsColorWinner (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) (J : Order.Ideal (Set α)) (a : α) : Prop :=
  ∃ (I : ℕ → Order.Ideal (Set α)) (T : ℕ → Set α),
    (∀ n, I n ∈ 𝕁 ∧ J ≤ I n) ∧ (∀ n, T n ∈ (I n).dualFilter) ∧
    (∀ n k, n < k → IsIdealPairSaturated c i j (I k) (I n)) ∧
    (∀ n, ∀ b ∈ T n, ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i) ∧
    (∀ U : Set α, IsOpen U → a ∈ U → ∀ᶠ n in Filter.atTop, T n ⊆ U)

/-- Unfolding equation for `IsColorWinner`. -/
theorem isColorWinner_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) (J : Order.Ideal (Set α)) (a : α) :
    IsColorWinner c i j 𝕁 J a =
      (∃ (I : ℕ → Order.Ideal (Set α)) (T : ℕ → Set α),
        (∀ n, I n ∈ 𝕁 ∧ J ≤ I n) ∧ (∀ n, T n ∈ (I n).dualFilter) ∧
        (∀ n k, n < k → IsIdealPairSaturated c i j (I k) (I n)) ∧
        (∀ n, ∀ b ∈ T n, ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i) ∧
        (∀ U : Set α, IsOpen U → a ∈ U → ∀ᶠ n in Filter.atTop, T n ⊆ U)) := rfl

/-- A family `𝕁 : Set (Order.Ideal (Set α))` is an `(i, j)`-winning family of fine normal ideals
for `c` if every `J ∈ 𝕁` is fine normal, `J`-almost every point is an `(i, j)`-winner for `J` in
`𝕁`, and every positive restriction `J.restrict A` (`A ∉ J`) admits an extension in `𝕁`. -/
def IsWinningIdealFamily (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) : Prop :=
  (∀ J ∈ 𝕁, J.IsFineNormal) ∧ (∀ J ∈ 𝕁, ∀ᶠ a in J.dualFilter, IsColorWinner c i j 𝕁 J a) ∧
    (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I)

/-- Unfolding equation for `IsWinningIdealFamily`. -/
theorem isWinningIdealFamily_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) :
    IsWinningIdealFamily c i j 𝕁 =
      ((∀ J ∈ 𝕁, J.IsFineNormal) ∧ (∀ J ∈ 𝕁, ∀ᶠ a in J.dualFilter, IsColorWinner c i j 𝕁 J a) ∧
        (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I)) := rfl

/-- A pair of colors `(i, j)` is a winning pair for `c : {p : Sym2 α // ¬ p.IsDiag} → κ` if there
exists a nonempty `(i, j)`-winning family of fine normal ideals on `α`. -/
def IsWinningColorPair (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ) : Prop :=
  ∃ 𝕁 : Set (Order.Ideal (Set α)), 𝕁.Nonempty ∧ IsWinningIdealFamily c i j 𝕁

/-- Unfolding equation for `IsWinningColorPair`. -/
theorem isWinningColorPair_def (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ) :
    IsWinningColorPair c i j =
      (∃ 𝕁 : Set (Order.Ideal (Set α)), 𝕁.Nonempty ∧ IsWinningIdealFamily c i j 𝕁) := rfl

section ImplicitWinning

variable {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {𝕁 : Set (Order.Ideal (Set α))}

@[simp, grind =]
theorem isColorWinner_iff {J : Order.Ideal (Set α)} {a : α} :
    IsColorWinner c i j 𝕁 J a ↔
      ∃ (I : ℕ → Order.Ideal (Set α)) (T : ℕ → Set α),
        (∀ n, I n ∈ 𝕁 ∧ J ≤ I n) ∧ (∀ n, T n ∈ (I n).dualFilter) ∧
        (∀ n k, n < k → IsIdealPairSaturated c i j (I k) (I n)) ∧
        (∀ n, ∀ b ∈ T n, ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i) ∧
        (∀ U : Set α, IsOpen U → a ∈ U → ∀ᶠ n in Filter.atTop, T n ⊆ U) := Iff.rfl

/-- Antitonicity of `IsColorWinner` in the base ideal `J`. -/
theorem IsColorWinner.anti_ideal {J₀ J₁ : Order.Ideal (Set α)} {a : α}
    (h : IsColorWinner c i j 𝕁 J₁ a) (hle : J₀ ≤ J₁) : IsColorWinner c i j 𝕁 J₀ a :=
  let ⟨I, T, hI, hT, hsat, hcol, hnhds⟩ := h
  ⟨I, T, fun n ↦ ⟨(hI n).1, hle.trans (hI n).2⟩, hT, hsat, hcol, hnhds⟩

@[simp, grind =]
theorem isWinningIdealFamily_iff :
    IsWinningIdealFamily c i j 𝕁 ↔
      (∀ J ∈ 𝕁, J.IsFineNormal) ∧ (∀ J ∈ 𝕁, ∀ᶠ a in J.dualFilter, IsColorWinner c i j 𝕁 J a) ∧
        (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I) := Iff.rfl

/-- Every ideal belonging to an `(i, j)`-winning family is fine normal. -/
theorem IsWinningIdealFamily.isFineNormal (h : IsWinningIdealFamily c i j 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) : J.IsFineNormal := h.1 J hJ

/-- For `J` in an `(i, j)`-winning family `𝕁`, `J`-almost every point is an `(i, j)`-winner. -/
theorem IsWinningIdealFamily.eventually_isColorWinner (h : IsWinningIdealFamily c i j 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) :
    ∀ᶠ a in J.dualFilter, IsColorWinner c i j 𝕁 J a := h.2.1 J hJ

/-- Restriction-extension closure of an `(i, j)`-winning family of ideals. -/
theorem IsWinningIdealFamily.exists_restrict_le (h : IsWinningIdealFamily c i j 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) {A : Set α} (hA : A ∉ J) :
    ∃ I ∈ 𝕁, J.restrict A ≤ I := h.2.2 J hJ A hA

@[simp, grind =]
theorem isWinningColorPair_iff :
    IsWinningColorPair c i j ↔
      ∃ 𝕁 : Set (Order.Ideal (Set α)), 𝕁.Nonempty ∧ IsWinningIdealFamily c i j 𝕁 := Iff.rfl

/-- Any nonempty `(i, j)`-winning family witnesses `IsWinningColorPair`. -/
theorem IsWinningIdealFamily.isWinningColorPair (hne : 𝕁.Nonempty)
    (h : IsWinningIdealFamily c i j 𝕁) : IsWinningColorPair c i j := ⟨𝕁, hne, h⟩

end ImplicitWinning

end WinningDefs

section WinnerStepHelpers

variable {α κ : Type*} [LinearOrder α]

private lemma exists_winner_step {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set α))} (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (f : α → ℝ) (n : ℕ) {Jn : Order.Ideal (Set α)} (hJn : Jn ∈ 𝕁)
    {A_prev : Set α} (hA_prev : A_prev ∈ Jn.dualFilter) :
    ∃ p : Set α × Set α × ℝ × ℝ,
      p.1 ⊆ A_prev ∧ p.2.1 ⊆ A_prev ∧ IsColorSaturatedOver c Jn i j p.1 p.2.1 ∧
      (∀ a ∈ p.1, IsColorLarge c Jn i p.2.1 a) ∧ p.2.2.1 < p.2.2.2 ∧
      p.2.2.2 - p.2.2.1 < 1 / ((n + 1 : ℕ) : ℝ) ∧ ∀ x ∈ p.1, f x ∈ Set.Ioo p.2.2.1 p.2.2.2 := by
  obtain ⟨A', hA'sub, B', hB'sub, hAB', hlarge'⟩ := hsat.exists_subset_of_mem_dualFilter hJn hA_prev
  obtain ⟨u, v, A_next, hA_next_sub, huv, hlen, hA_next_pos, hIoo⟩ :=
    exists_subset_notMem_Ioo_one_div_succ_lt_of_isCountablyComplete
      ((hsat.isFineNormal hJn).isCountablyComplete_of_aleph0_lt_cof hcof) f hAB'.left_notMem n
  exact ⟨(A_next, B', u, v), hA_next_sub.trans hA'sub, hB'sub,
    hAB'.mono hA_next_sub Subset.rfl hA_next_pos hAB'.right_notMem,
    fun a ha ↦ hlarge' a (hA_next_sub ha), huv, hlen, hIoo⟩

private noncomputable def winnerStepChoice (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (f : α → ℝ) (n : ℕ) (Jn : Order.Ideal (Set α))
    (A_prev : Set α) : Set α × Set α × ℝ × ℝ := by
  classical
  exact if h : Jn ∈ 𝕁 ∧ A_prev ∈ Jn.dualFilter then
    (exists_winner_step hsat hcof f n h.1 h.2).choose
  else (Set.univ, Set.univ, 0, 1)

private lemma winnerStepChoice_spec {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set α))} (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (f : α → ℝ) (n : ℕ) {Jn : Order.Ideal (Set α)} (hJn : Jn ∈ 𝕁)
    {A_prev : Set α} (hA_prev : A_prev ∈ Jn.dualFilter) :
    let p := winnerStepChoice c i j 𝕁 hsat hcof f n Jn A_prev
    p.1 ⊆ A_prev ∧ p.2.1 ⊆ A_prev ∧ IsColorSaturatedOver c Jn i j p.1 p.2.1 ∧
      (∀ a ∈ p.1, IsColorLarge c Jn i p.2.1 a) ∧ p.2.2.1 < p.2.2.2 ∧
      p.2.2.2 - p.2.2.1 < 1 / ((n + 1 : ℕ) : ℝ) ∧ ∀ x ∈ p.1, f x ∈ Set.Ioo p.2.2.1 p.2.2.2 := by
  classical
  have hcond : Jn ∈ 𝕁 ∧ A_prev ∈ Jn.dualFilter := ⟨hJn, hA_prev⟩
  dsimp only [winnerStepChoice]; rw [dite_eq_left hcond]
  exact (exists_winner_step hsat hcof f n hJn hA_prev).choose_spec

private noncomputable def winnerMove (c : {p : Sym2 α // ¬ p.IsDiag} → κ) (i j : κ)
    (𝕁 : Set (Order.Ideal (Set α))) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (f : α → ℝ) (A₀ : Set α) :
    ∀ n : ℕ, (Fin n → Order.Ideal (Set α)) → Set α
  | 0, _ => A₀
  | n + 1, hist =>
      (winnerStepChoice c i j 𝕁 hsat hcof f n (hist ⟨n, Nat.lt_succ_self n⟩)
        (winnerMove c i j 𝕁 hsat hcof f A₀ n
          (fun r : Fin n ↦ hist ⟨r.1, r.2.trans_le (Nat.le_succ n)⟩))).1

end WinnerStepHelpers

section WinnerLemma

variable {α κ : Type*} [LinearOrder α] [NoMaxOrder α] [TopologicalSpace α]

/-- Game-theoretic winner theorem: if `𝕁` is an everywhere weakly precipitous
`(i, j)`-saturated family of fine normal ideals on a linear order `α` without maximum element
satisfying `ℵ₀ < Order.cof α`, and `α` embeds topologically into `ℝ`, then for every `J ∈ 𝕁`,
`J`-almost every point `a : α` is an `(i, j)`-winner for `J` in `𝕁`. -/
theorem eventually_isColorWinner
    {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {𝕁 : Set (Order.Ideal (Set α))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (hemb : ∃ f : α → ℝ, Topology.IsEmbedding f)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) :
    ∀ᶠ a in J.dualFilter, IsColorWinner c i j 𝕁 J a := by
  obtain ⟨f, hf⟩ := hemb; rw [eventually_dualFilter]; by_contra hA₀_pos
  let A₀ : Set α := {a : α | IsColorWinner c i j 𝕁 J a}ᶜ
  let σ : WeaklyPrecipitousStrategy α := ⟨winnerMove c i j 𝕁 hsat hcof f A₀⟩
  have hσ_legal : σ.IsLegalFrom 𝕁 J := by
    rw [WeaklyPrecipitousStrategy.isLegalFrom_iff]; intro n hist hhist
    cases n with
    | zero => exact hA₀_pos
    | succ m =>
      rw [prevIdeal_succ]; have hk := (isLegalPartialPlay_iff.mp hhist) ⟨m, Nat.lt_succ_self m⟩
      exact (winnerStepChoice_spec hsat hcof f m hk.1
        (mem_dualFilter_iff.mpr (hk.2 (compl_mem_restrict _ _)))).2.2.1.left_notMem
  obtain ⟨Jseq, hresp, a, ha_inter⟩ := hprec.exists_nonempty_iInter_of_isLegalFrom hJ hσ_legal
  let A : ℕ → Set α := fun n ↦ σ.move n (fun r : Fin n ↦ Jseq r.1)
  have haA (n : ℕ) : a ∈ A n := Set.mem_iInter.mp ha_inter n
  let step (n : ℕ) := winnerStepChoice c i j 𝕁 hsat hcof f n (Jseq n) (A n)
  have hstep (n : ℕ) := winnerStepChoice_spec hsat hcof f n
    ((WeaklyPrecipitousStrategy.isLegalResponse_iff.mp hresp n).1) (hresp.move_mem_dualFilter n)
  have hA_succ (n : ℕ) : A (n + 1) = (step n).1 := rfl
  have hA_anti : Antitone A := antitone_nat_of_succ_le fun n ↦ hA_succ n ▸ (hstep n).1
  let T (n : ℕ) : Set α :=
    {b ∈ (step n).2.1 | ∃ h : a ≠ b, c ⟨s(a, b), mt Sym2.mk_isDiag_iff.mp h⟩ = i}
  choose I hI_mem hI_le using fun n : ℕ ↦ hprec.isSuitableParam.exists_restrict_le
    ((WeaklyPrecipitousStrategy.isLegalResponse_iff.mp hresp n).1)
    (isColorLarge_iff.mp ((hstep n).2.2.2.1 a (hA_succ n ▸ haA (n + 1))))
  refine haA 0 ⟨I, T,
    fun n ↦ ⟨hI_mem n, (hresp.start_le n).trans (((Jseq n).le_restrict (T n)).trans (hI_le n))⟩,
    fun n ↦ mem_dualFilter_iff.mpr (hI_le n (compl_mem_restrict _ _)), ?_, fun _ _ hb ↦ hb.2, ?_⟩
  · intro n k hnk
    have hJn_fn := hsat.isFineNormal (WeaklyPrecipitousStrategy.isLegalResponse_iff.mp hresp n).1
    have hTk_sub : T k ⊆ (step n).1 := fun _ hb ↦
      (hA_succ n ▸ hA_anti (Nat.succ_le_of_lt hnk)) ((hstep k).2.1 hb.1)
    have hmid : (Jseq n).restrict (step n).1 ≤ (Jseq k).restrict (T k) :=
      fun S hS ↦ hresp.monotone hnk.le ((Jseq n).lower (inter_subset_inter_left S hTk_sub) hS)
    exact ((hstep n).2.2.1.isIdealPairSaturated_restrict hJn_fn).mono
      (hsat.isFineNormal (hI_mem k)) (hsat.isFineNormal (hI_mem n))
      (hmid.trans (hI_le k)) ((restrict_anti (fun _ (hb : _ ∈ T n) ↦ hb.1)).trans (hI_le n))
  · intro U hUo haU; obtain ⟨V, hVo, hVeq⟩ := hf.isInducing.isOpen_iff.mp hUo
    have hfa : f a ∈ V := by rw [← hVeq] at haU; exact haU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo (f a) hfa
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine Filter.eventually_atTop.mpr ⟨M + 1, fun n hn b hb ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hb_step : b ∈ (step (m + 1)).2.1 := hb.1
    have ha_m := (hstep m).2.2.2.2.2.2 a (hA_succ m ▸ haA (m + 1))
    have hb_m := (hstep m).2.2.2.2.2.2 b (hA_succ m ▸ (hstep (m + 1)).2.1 hb_step)
    have hlen_m := (hstep m).2.2.2.2.2.1
    have hdiv_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right (Nat.le_of_succ_le_succ hn) 1)
    have hdist : dist (f b) (f a) < ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ha_m.1, ha_m.2, hb_m.1, hb_m.2],
        by linarith [ha_m.1, ha_m.2, hb_m.1, hb_m.2]⟩
    rw [← hVeq]; exact hball (Metric.mem_ball.mpr hdist)

/-- Every everywhere weakly precipitous `(i, j)`-saturated family `𝕁` on a linear order `α` without
maximum element satisfying `ℵ₀ < Order.cof α` and embedding topologically into `ℝ` is an
`(i, j)`-winning family of fine normal ideals. -/
theorem isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous
    {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {𝕁 : Set (Order.Ideal (Set α))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (hemb : ∃ f : α → ℝ, Topology.IsEmbedding f) :
    IsWinningIdealFamily c i j 𝕁 :=
  ⟨fun _ hJ ↦ hsat.isFineNormal hJ, fun _ hJ ↦ eventually_isColorWinner hprec hsat hcof hemb hJ,
    fun _ hJ _ hA ↦ hprec.isSuitableParam.exists_restrict_le hJ hA⟩

/-- Every everywhere weakly precipitous `(i, j)`-saturated family `𝕁` on a linear order `α` without
maximum element satisfying `ℵ₀ < Order.cof α` and embedding topologically into `ℝ` witnesses that
`(i, j)` is a winning pair of colors for `c`. -/
theorem isWinningColorPair_of_isEverywhereWeaklyPrecipitous
    {c : {p : Sym2 α // ¬ p.IsDiag} → κ} {i j : κ} {𝕁 : Set (Order.Ideal (Set α))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hcof : ℵ₀ < Order.cof α) (hemb : ∃ f : α → ℝ, Topology.IsEmbedding f) :
    IsWinningColorPair c i j :=
  (isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous hprec hsat hcof hemb).isWinningColorPair
    hprec.isSuitableParam.nonempty

end WinnerLemma

section WinnerAlephOne

private lemma aleph0_lt_cof_aleph_one_ord_toType.{u} :
    ℵ₀ < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
  rw [Ordinal.cof_toType, isRegular_aleph_one.cof_ord]; exact aleph0_lt_aleph_one

/-- Specialization of `eventually_isColorWinner` to `(ℵ₁ : Cardinal.{u}).ord.ToType` equipped with
a topology `T` homeomorphic to a subset of `ℝ`. -/
theorem eventually_isColorWinner_aleph_one.{u} {κ : Type*}
    (T : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType)
    {c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hemb : ∃ f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ, @Topology.IsEmbedding _ _ T _ f)
    {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType)} (hJ : J ∈ 𝕁) :
    ∀ᶠ a in J.dualFilter, @IsColorWinner _ _ _ T c i j 𝕁 J a := by
  let _ := T
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  exact eventually_isColorWinner hprec hsat aleph0_lt_cof_aleph_one_ord_toType hemb hJ

/-- Specialization of `isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous` to
`(ℵ₁ : Cardinal.{u}).ord.ToType` equipped with a topology `T` homeomorphic to a subset of `ℝ`. -/
theorem isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous_aleph_one.{u} {κ : Type*}
    (T : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType)
    {c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hemb : ∃ f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ, @Topology.IsEmbedding _ _ T _ f) :
    @IsWinningIdealFamily _ _ _ T c i j 𝕁 := by
  let _ := T
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  exact isWinningIdealFamily_of_isEverywhereWeaklyPrecipitous
    hprec hsat aleph0_lt_cof_aleph_one_ord_toType hemb

/-- Specialization of `isWinningColorPair_of_isEverywhereWeaklyPrecipitous` to
`(ℵ₁ : Cardinal.{u}).ord.ToType` equipped with a topology `T` homeomorphic to a subset of `ℝ`. -/
theorem isWinningColorPair_of_isEverywhereWeaklyPrecipitous_aleph_one.{u} {κ : Type*}
    (T : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType)
    {c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → κ} {i j : κ}
    {𝕁 : Set (Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType))}
    (hprec : IsEverywhereWeaklyPrecipitous 𝕁) (hsat : IsColorSaturatedFamily c i j 𝕁)
    (hemb : ∃ f : (ℵ₁ : Cardinal.{u}).ord.ToType → ℝ, @Topology.IsEmbedding _ _ T _ f) :
    @IsWinningColorPair _ _ _ T c i j := by
  let _ := T
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  exact isWinningColorPair_of_isEverywhereWeaklyPrecipitous
    hprec hsat aleph0_lt_cof_aleph_one_ord_toType hemb

end WinnerAlephOne

section SubspaceWinningPairs

/-- A pair of colors `(i, j)` is a winning pair for `c : {p : Sym2 X // ¬ p.IsDiag} → κ` on a
subspace `X : Set E` if under some bijection `e : (ℵ₁ : Cardinal.{u}).ord.ToType ≃ X` (pulling back
the subspace topology of `X` along `e`), `(i, j)` is a winning pair for
`c ∘ sym2OffDiag e`. -/
def SetIsWinningColorPair.{u} {E : Type u} [TopologicalSpace E] {κ : Type*} (X : Set E)
    (c : {p : Sym2 X // ¬ p.IsDiag} → κ) (i j : κ) : Prop :=
  ∃ e : (ℵ₁ : Cardinal.{u}).ord.ToType ≃ X,
    @IsWinningColorPair (ℵ₁ : Cardinal.{u}).ord.ToType κ _
      (TopologicalSpace.induced e inferInstance) (c ∘ sym2OffDiag e) i j

/-- Unfolding equation for `SetIsWinningColorPair`. -/
theorem setIsWinningColorPair_def.{u} {E : Type u} [TopologicalSpace E] {κ : Type*} (X : Set E)
    (c : {p : Sym2 X // ¬ p.IsDiag} → κ) (i j : κ) :
    SetIsWinningColorPair X c i j =
      (∃ e : (ℵ₁ : Cardinal.{u}).ord.ToType ≃ X,
        @IsWinningColorPair (ℵ₁ : Cardinal.{u}).ord.ToType κ _
          (TopologicalSpace.induced e inferInstance) (c ∘ sym2OffDiag e) i j) := rfl

@[simp, grind =]
theorem setIsWinningColorPair_iff.{u} {E : Type u} [TopologicalSpace E] {κ : Type*} {X : Set E}
    {c : {p : Sym2 X // ¬ p.IsDiag} → κ} {i j : κ} :
    SetIsWinningColorPair X c i j ↔
      ∃ e : (ℵ₁ : Cardinal.{u}).ord.ToType ≃ X,
        @IsWinningColorPair (ℵ₁ : Cardinal.{u}).ord.ToType κ _
          (TopologicalSpace.induced e inferInstance) (c ∘ sym2OffDiag e) i j := Iff.rfl

/-- Every subspace `X : Set E` admitting a winning color pair has cardinality `ℵ₁`. -/
theorem SetIsWinningColorPair.card_eq_aleph_one.{u} {E : Type u} [TopologicalSpace E] {κ : Type*}
    {X : Set E} {c : {p : Sym2 X // ¬ p.IsDiag} → κ} {i j : κ}
    (h : SetIsWinningColorPair X c i j) : #X = ℵ₁ :=
  let ⟨e, _⟩ := h; (Cardinal.mk_congr e.symm).trans (Cardinal.mk_ord_toType ℵ₁)

/-- Bridge from everywhere weakly precipitous saturated families on `(ℵ₁ : Cardinal.{0}).ord.ToType`
to `SetIsWinningColorPair` on `X ⊆ ℝ` of cardinality `ℵ₁`. -/
theorem exists_isWinningColorPair_of_forall_equiv_aleph_one {κ : Type*} {X : Set ℝ}
    (hX : #X = ℵ₁) (c : {p : Sym2 X // ¬ p.IsDiag} → κ)
    (hsat : ∀ e : (ℵ₁ : Cardinal.{0}).ord.ToType ≃ X,
      ∃ i j : κ, ∃ 𝕁 : Set (Order.Ideal (Set (ℵ₁ : Cardinal.{0}).ord.ToType)),
        Order.Ideal.IsEverywhereWeaklyPrecipitous 𝕁 ∧
          IsColorSaturatedFamily (c ∘ sym2OffDiag e) i j 𝕁) :
    ∃ i j : κ, SetIsWinningColorPair X c i j := by
  obtain ⟨e⟩ : Nonempty ((ℵ₁ : Cardinal.{0}).ord.ToType ≃ X) :=
    Cardinal.eq.mp ((Cardinal.mk_ord_toType ℵ₁).trans hX.symm)
  obtain ⟨i, j, 𝕁, hprec, hfam⟩ := hsat e
  let tΩ : TopologicalSpace (ℵ₁ : Cardinal.{0}).ord.ToType :=
    TopologicalSpace.induced e inferInstance
  have hemb_e : @Topology.IsEmbedding (ℵ₁ : Cardinal.{0}).ord.ToType X tΩ inferInstance e :=
    { toIsInducing := ⟨rfl⟩, injective := e.injective }
  exact ⟨i, j, e, isWinningColorPair_of_isEverywhereWeaklyPrecipitous_aleph_one.{0}
    tΩ hprec hfam ⟨Subtype.val ∘ e, Topology.IsEmbedding.subtypeVal.comp hemb_e⟩⟩

end SubspaceWinningPairs

section Benchmarks

/-- Concrete negative witness on `(ℵ₁ : Cardinal.{u}).ord.ToType`: `(1, 1)` is not a winning pair
of colors for the constant `0 : Fin 2` coloring under any topology `T` on
`(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem not_isWinningColorPair_const_zero_one_aleph_one.{u}
    (T : TopologicalSpace (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ¬ @IsWinningColorPair _ _ _ T
      (fun _ : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} ↦ (0 : Fin 2)) 1 1 := by
  let _ := T
  rintro ⟨𝕁, ⟨J, hJ⟩, hwin⟩
  have : J.dualFilter.NeBot := dualFilter_neBot_iff.mpr (hwin.isFineNormal hJ).ne_top
  obtain ⟨a, I, T, hI, hT, _, hcol, _⟩ := Filter.nonempty_of_mem (hwin.eventually_isColorWinner hJ)
  have : (I 0).dualFilter.NeBot := dualFilter_neBot_iff.mpr (hwin.isFineNormal (hI 0).1).ne_top
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem (hT 0)
  exact Fin.zero_ne_one (hcol 0 b hb).choose_spec

/-- Genuine-carrier counterexample on `(ℵ₁ : Cardinal.{u}).ord.ToType` demonstrating that
`IsIdealPairSaturated` is not symmetric in `(J₀, J₁)` when `i ≠ j`: via Solovay's
stationary splitting, there exist disjoint stationary subsets `A, B` of
`(ℵ₁ : Cardinal.{u}).ord.ToType` and a 2-coloring `c` into `Fin 2` such that `(A, B)` is
`(0, 1)`-saturated over `Order.nonstationaryIdeal` (hence `(NS.restrict A, NS.restrict B)` is
`(0, 1)`-saturated), whereas `(NS.restrict B, NS.restrict A)` is not `(0, 1)`-saturated. -/
theorem exists_disjoint_isStationary_isIdealPairSaturated_not_comm_aleph_one.{u} :
    let Ω₁ := (ℵ₁ : Cardinal.{u}).ord.ToType
    let NS := Order.nonstationaryIdeal Ω₁ Order.cof_aleph_one_ord_toType_ne_aleph0
    ∃ (A B : Set Ω₁) (c : {p : Sym2 Ω₁ // ¬ p.IsDiag} → Fin 2),
      Disjoint A B ∧ IsStationary A ∧ IsStationary B ∧ IsColorSaturatedOver c NS 0 1 A B ∧
      IsIdealPairSaturated c 0 1 (NS.restrict A) (NS.restrict B) ∧
      ¬ IsIdealPairSaturated c 0 1 (NS.restrict B) (NS.restrict A) := by
  classical
  intro Ω₁ NS; let hcof_ne := Order.cof_aleph_one_ord_toType_ne_aleph0
  have : NoMaxOrder Ω₁ := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  have hNS : NS.IsFineNormal := Order.isFineNormal_nonstationaryIdeal_aleph_one.{u}
  have : Nonempty Ω₁ := by
    by_contra! h; exact hNS.univ_notMem (eq_empty_of_isEmpty (univ : Set Ω₁) ▸ NS.bot_mem)
  obtain ⟨S, hS_disj, hS_stat, _⟩ := Cardinal.exists_pairwise_disjoint_isStationary_aleph_one.{u}
  let e₀ : Ω₁ := Classical.arbitrary Ω₁; obtain ⟨e₁, he₀₁⟩ := exists_gt e₀
  let A : Set Ω₁ := S e₀; let B : Set Ω₁ := S e₁
  have hAB_disj : Disjoint A B := hS_disj he₀₁.ne
  have hA_pos : A ∉ NS := (notMem_nonstationaryIdeal_iff_isStationary hcof_ne).mpr (hS_stat e₀)
  have hB_pos : B ∉ NS := (notMem_nonstationaryIdeal_iff_isStationary hcof_ne).mpr (hS_stat e₁)
  let c : {p : Sym2 Ω₁ // ¬ p.IsDiag} → Fin 2 := fun p ↦
    if ∃ u v : Ω₁, p.1 = s(u, v) ∧ u < v ∧ u ∈ A ∧ v ∈ B then 0 else 1
  have hc_zero {x y : Ω₁} (hxy : x < y) (hxA : x ∈ A) (hyB : y ∈ B) :
      c ⟨s(x, y), mt Sym2.mk_isDiag_iff.mp hxy.ne⟩ = 0 := by
    dsimp only [c]; exact ite_eq_left ⟨_, _, rfl, hxy, hxA, hyB⟩
  have hc_one_of_lt {x y : Ω₁} (hyx : y < x) (hyB : y ∈ B) :
      c ⟨s(y, x), mt Sym2.mk_isDiag_iff.mp hyx.ne⟩ = 1 := by
    dsimp only [c]; refine ite_eq_right fun ⟨u, v, heq, huv, huA, _⟩ ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.disjoint_left.mp hAB_disj huA hyB
    · exact lt_asymm hyx huv
  have hsat_AB : IsColorSaturatedOver c NS 0 1 A B := by
    refine ⟨hA_pos, hB_pos, fun C D hCA hDB hC hD ↦ ⟨hC, hD, ?_, ?_⟩⟩
    · have hC_all (a : Ω₁) (haC : a ∈ C) : IsColorLarge c NS 0 D a := fun hmem ↦ hD <| NS.lower
        (fun b hbD ↦ (le_or_gt b a).elim Or.inl
          fun hab ↦ Or.inr ⟨hbD, hab.ne, hc_zero hab (hCA haC) (hDB hbD)⟩)
        (NS.sup_mem (hNS.Iic_mem a) hmem)
      have heq : {a ∈ C | IsColorLarge c NS 0 D a} = C :=
        Subset.antisymm (fun _ hx ↦ hx.1) (fun a ha ↦ ⟨ha, hC_all a ha⟩)
      rw [heq]; exact hC
    · have hD_all (b : Ω₁) (hbD : b ∈ D) : IsColorLarge c NS 1 C b := fun hmem ↦ hC <| NS.lower
        (fun a haC ↦ (le_or_gt a b).elim Or.inl
          fun hba ↦ Or.inr ⟨haC, hba.ne, hc_one_of_lt hba (hDB hbD)⟩)
        (NS.sup_mem (hNS.Iic_mem b) hmem)
      have heq : {b ∈ D | IsColorLarge c NS 1 C b} = D :=
        Subset.antisymm (fun _ hx ↦ hx.1) (fun b hb ↦ ⟨hb, hD_all b hb⟩)
      rw [heq]; exact hD
  refine ⟨A, B, c, hAB_disj, hS_stat e₀, hS_stat e₁, hsat_AB,
    hsat_AB.isIdealPairSaturated_restrict hNS, fun hrev ↦ ?_⟩
  have : (NS.restrict B).dualFilter.NeBot :=
    dualFilter_neBot_iff.mpr (hNS.restrict hB_pos).ne_top
  obtain ⟨b, hbB, hb_large⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (self_mem_dualFilter_restrict NS B)
    (hrev.eventually_left_of_mem_dualFilter (self_mem_dualFilter_restrict NS A)))
  change IsColorLarge c (NS.restrict A) 0 A b at hb_large
  rw [isColorLarge_restrict_iff, inter_self, isColorLarge_iff] at hb_large
  obtain ⟨a, ⟨_, hba_ne, hc0⟩, hba_lt⟩ := hNS.exists_gt_mem_of_notMem hb_large b
  exact Fin.zero_ne_one (hc0.symm.trans (hc_one_of_lt hba_lt hbB))

end Benchmarks

end Papers.arxiv_2307_07369
