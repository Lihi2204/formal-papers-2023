module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MacKenzie Carr, Eun-Kyung Cho, Nicholas
   Crawford, Vesna Iršič, Leilani Pai, Rebecca Robinson, "On the interval coloring impropriety
   of graphs", arXiv:2312.14881, https://arxiv.org/abs/2312.14881. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.ImproprietyBounds
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

import Papers.arxiv_2312_14881.Defs

/-!
# Interval Colorability of Complete Multipartite Graphs (`arXiv:2312.14881`, Section 3)

Formalizes Section 3 (`May_30_Interval_Coloring.tex:203-433`) of `arXiv:2312.14881v1`:
- Casselgren--Petrosyan's `⌈r / 2⌉` upper bound on `K_{n_1, ..., n_r}` and the `r ≤ 4` corollary,
- Casselgren--Petrosyan's open conjecture `μ_int(G) ≤ 2` for complete multipartite graphs,
- Sequential edge colorings (`sequentialBlockColor`) and the interval colorability of `K_{s, t}`,
- Interval colorability of `K_{s, t, s, t}`,
- The recursive dyadic block-matrix construction proving that for every `ℓ ≥ 1` and `s, t ≥ 1`,
  the `2 ^ ℓ`-part complete multipartite graph `K_{s, t, s, t, ..., s, t}` is interval colorable.

## Source correspondence

Corresponds to Section 3 (`May_30_Interval_Coloring.tex:203-433`) of `arXiv:2312.14881v1`:
- `\label{thm:multipartite-r/2}` (`May_30_Interval_Coloring.tex:208-211`):
  `intervalColoringImpropriety_completeMultipartite_le_ceil_half`,
  `intervalColoringImpropriety_completeMultipartite_le_two_of_le_four`.
- `\label{conj:multipartite-2}` (`May_30_Interval_Coloring.tex:213-216`):
  `MultipartiteImproperIntervalConjecture` (`PaperLib`),
  `intervalColoringImpropriety_le_two_of_multipartiteConjecture`.
- Sequential coloring & `K_{s,t}` (`May_30_Interval_Coloring.tex:225-245`):
  `sequentialBlockColor`, `isIntervalColorable_completeMultipartite_two`.
- `\label{lem:Kstst}` (`May_30_Interval_Coloring.tex:250-285`):
  `isIntervalColorable_completeMultipartite_four_alternating`,
  `intervalColoringImpropriety_completeMultipartite_four_alternating`.
- `\label{thm:multipartite-special}` (`May_30_Interval_Coloring.tex:287-428`):
  `isIntervalColorable_alternatingCompleteMultipartite_two_pow`,
  `intervalColoringImpropriety_alternatingCompleteMultipartite_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14881

open SimpleGraph

/-! ### Recalled bounds, open conjecture, and alternating multipartite carrier -/

section BoundsAndCarrier

/-- **Casselgren--Petrosyan Complete Multipartite Bound**: for any `r : ℕ` and part sizes
`n : Fin r → ℕ`, `(completeMultipartiteGraphFin n).intervalColoringImpropriety ≤ (r + 1) / 2`. -/
theorem intervalColoringImpropriety_completeMultipartite_le_ceil_half {r : ℕ} (n : Fin r → ℕ) :
    (completeMultipartiteGraphFin n).intervalColoringImpropriety ≤ (r + 1) / 2 :=
  intervalColoringImpropriety_completeMultipartiteGraphFin_le n

/-- Complete multipartite graphs with at most `4` parts satisfy `μ_int ≤ 2`. -/
theorem intervalColoringImpropriety_completeMultipartite_le_two_of_le_four {r : ℕ} (hr : r ≤ 4)
    (n : Fin r → ℕ) :
    (completeMultipartiteGraphFin n).intervalColoringImpropriety ≤ 2 :=
  (intervalColoringImpropriety_completeMultipartiteGraphFin_le n).trans (by omega)

/-- Conditional consequence of `SimpleGraph.MultipartiteImproperIntervalConjecture` on
`completeMultipartiteGraphFin n`. -/
theorem intervalColoringImpropriety_le_two_of_multipartiteConjecture
    (hconj : MultipartiteImproperIntervalConjecture.{0, 0}) {r : ℕ} (n : Fin r → ℕ) :
    (completeMultipartiteGraphFin n).intervalColoringImpropriety ≤ 2 :=
  hconj (fun i : Fin r ↦ Fin (n i))

/-- Alternating part-size profile `(s, t, s, t, ...)` of length `m`, assigning size `s` to even
indices and size `t` to odd indices. -/
def alternatingPartSizes (m s t : ℕ) : Fin m → ℕ :=
  fun p ↦ if p.val % 2 = 0 then s else t

lemma alternatingPartSizes_def (m s t : ℕ) :
    alternatingPartSizes m s t = fun p ↦ if p.val % 2 = 0 then s else t := by
  unfold alternatingPartSizes
  rfl

@[simp]
lemma alternatingPartSizes_apply (m s t : ℕ) (p : Fin m) :
    alternatingPartSizes m s t p = if p.val % 2 = 0 then s else t := by
  unfold alternatingPartSizes
  rfl

/-- Sequential edge color `α + i + j + 1` (for `0`-based vertex indices `i, j`, matching the
`1`-based formula `α + (i + 1) + (j + 1) - 1` in Table 1). -/
def sequentialBlockColor (α i j : ℕ) : ℕ :=
  α + i + j + 1

@[simp]
lemma sequentialBlockColor_apply (α i j : ℕ) :
    sequentialBlockColor α i j = α + i + j + 1 := by
  unfold sequentialBlockColor
  rfl

end BoundsAndCarrier

/-! ### Recursive dyadic block-matrix construction for `m = 2 ^ ℓ` -/

section DyadicConstruction

/-- Recursive `2 ^ d × 2 ^ d` dyadic block index mirroring the recursive `M₁, M₂` submatrix
copying step on `2 ^ d` `(A_p, B_p)` part-pairs. -/
private def dyadicBlockIdx : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, p, q =>
      if p < 2 ^ d then
        if q < 2 ^ d then dyadicBlockIdx d p q
        else 2 ^ d + dyadicBlockIdx d p (q - 2 ^ d)
      else
        if q < 2 ^ d then 2 ^ d + dyadicBlockIdx d (p - 2 ^ d) q
        else dyadicBlockIdx d (p - 2 ^ d) (q - 2 ^ d)

private lemma dyadicBlockIdx_lt :
    ∀ (d : ℕ) {p q : ℕ}, p < 2 ^ d → q < 2 ^ d → dyadicBlockIdx d p q < 2 ^ d
  | 0, _, _, _, _ => by simp [dyadicBlockIdx]
  | d + 1, p, q, hp, hq => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      dsimp only [dyadicBlockIdx]
      split_ifs with hp1 hq1 hq2
      · exact (dyadicBlockIdx_lt d hp1 hq1).trans (by omega)
      · have := dyadicBlockIdx_lt d hp1 (by omega : q - 2 ^ d < 2 ^ d)
        omega
      · have := dyadicBlockIdx_lt d (by omega : p - 2 ^ d < 2 ^ d) hq2
        omega
      · exact (dyadicBlockIdx_lt d (by omega) (by omega)).trans (by omega)

private lemma dyadicBlockIdx_symm :
    ∀ (d : ℕ) {p q : ℕ}, p < 2 ^ d → q < 2 ^ d → dyadicBlockIdx d q p = dyadicBlockIdx d p q
  | 0, _, _, _, _ => rfl
  | d + 1, p, q, hp, hq => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      dsimp only [dyadicBlockIdx]
      by_cases hp1 : p < 2 ^ d <;> by_cases hq1 : q < 2 ^ d
      · simp only [hp1, hq1, ↓reduceIte]
        exact dyadicBlockIdx_symm d hp1 hq1
      · simp only [hp1, hq1, ↓reduceIte]
        exact congrArg (2 ^ d + ·) (dyadicBlockIdx_symm d hp1 (by omega))
      · simp only [hp1, hq1, ↓reduceIte]
        exact congrArg (2 ^ d + ·) (dyadicBlockIdx_symm d (by omega) hq1)
      · simp only [hp1, hq1, ↓reduceIte]
        exact dyadicBlockIdx_symm d (by omega) (by omega)

private lemma dyadicBlockIdx_eq_zero_iff :
    ∀ (d : ℕ) {p q : ℕ}, p < 2 ^ d → q < 2 ^ d → (dyadicBlockIdx d p q = 0 ↔ p = q)
  | 0, p, q, hp, hq => by
      simp only [dyadicBlockIdx, true_iff]
      omega
  | d + 1, p, q, hp, hq => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      have hpos : 0 < 2 ^ d := Nat.pos_of_ne_zero (by positivity)
      dsimp only [dyadicBlockIdx]
      by_cases hp1 : p < 2 ^ d <;> by_cases hq1 : q < 2 ^ d
      · simp only [hp1, hq1, ↓reduceIte]
        exact dyadicBlockIdx_eq_zero_iff d hp1 hq1
      · simp only [hp1, hq1, ↓reduceIte]
        omega
      · simp only [hp1, hq1, ↓reduceIte]
        omega
      · simp only [hp1, hq1, ↓reduceIte]
        rw [dyadicBlockIdx_eq_zero_iff d (by omega) (by omega)]
        omega

private lemma dyadicBlockIdx_invol :
    ∀ (d : ℕ) {p r : ℕ}, p < 2 ^ d → r < 2 ^ d →
      dyadicBlockIdx d p (dyadicBlockIdx d p r) = r
  | 0, p, r, hp, hr => by
      simp only [dyadicBlockIdx]
      omega
  | d + 1, p, r, hp, hr => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      by_cases hp1 : p < 2 ^ d <;> by_cases hr1 : r < 2 ^ d
      · have hlt := dyadicBlockIdx_lt d hp1 hr1
        have hstep1 : dyadicBlockIdx (d + 1) p r = dyadicBlockIdx d p r := by
          simp [dyadicBlockIdx, hp1, hr1]
        rw [hstep1]
        simp only [dyadicBlockIdx, hp1, hlt, ↓reduceIte]
        exact dyadicBlockIdx_invol d hp1 hr1
      · have hr_sub : r - 2 ^ d < 2 ^ d := by omega
        have hlt := dyadicBlockIdx_lt d hp1 hr_sub
        have hstep1 : dyadicBlockIdx (d + 1) p r = 2 ^ d + dyadicBlockIdx d p (r - 2 ^ d) := by
          simp [dyadicBlockIdx, hp1, hr1]
        rw [hstep1]
        have hge : ¬ (2 ^ d + dyadicBlockIdx d p (r - 2 ^ d) < 2 ^ d) := by omega
        simp only [dyadicBlockIdx, hp1, hge, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [dyadicBlockIdx_invol d hp1 hr_sub]
        omega
      · have hp_sub : p - 2 ^ d < 2 ^ d := by omega
        have hlt := dyadicBlockIdx_lt d hp_sub hr1
        have hstep1 : dyadicBlockIdx (d + 1) p r = 2 ^ d + dyadicBlockIdx d (p - 2 ^ d) r := by
          simp [dyadicBlockIdx, hp1, hr1]
        rw [hstep1]
        have hge : ¬ (2 ^ d + dyadicBlockIdx d (p - 2 ^ d) r < 2 ^ d) := by omega
        simp only [dyadicBlockIdx, hp1, hge, ↓reduceIte, Nat.add_sub_cancel_left]
        exact dyadicBlockIdx_invol d hp_sub hr1
      · have hp_sub : p - 2 ^ d < 2 ^ d := by omega
        have hr_sub : r - 2 ^ d < 2 ^ d := by omega
        have hlt := dyadicBlockIdx_lt d hp_sub hr_sub
        have hstep1 :
            dyadicBlockIdx (d + 1) p r = dyadicBlockIdx d (p - 2 ^ d) (r - 2 ^ d) := by
          simp [dyadicBlockIdx, hp1, hr1]
        rw [hstep1]
        simp only [dyadicBlockIdx, hp1, hlt, ↓reduceIte]
        rw [dyadicBlockIdx_invol d hp_sub hr_sub]
        omega

/-- Edge color on `completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)` assembled
from the matrices `X_{s,r}`, `X_{t,r}`, `Y_{s,r}`, and `Y_{t,r}` at block index
`r = dyadicBlockIdx d (x.1 / 2) (y.1 / 2)`. -/
private def dyadicMultipartiteColorFun (d s t : ℕ)
    (x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)) : ℕ :=
  let r := dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2)
  let shift :=
    if x.1.val % 2 = 0 ∧ y.1.val % 2 = 0 then (r - 1) * s + r * t
    else if x.1.val % 2 = 1 ∧ y.1.val % 2 = 1 then r * s + (r - 1) * t
    else r * s + r * t
  sequentialBlockColor shift x.2.val y.2.val

private lemma half_lt_two_pow {d : ℕ} (p : Fin (2 ^ (d + 1))) : p.val / 2 < 2 ^ d := by
  have hp := p.isLt
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  omega

private lemma dyadicMultipartiteColorFun_ee {d s t : ℕ}
    {x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)}
    (hx : x.1.val % 2 = 0) (hy : y.1.val % 2 = 0) :
    dyadicMultipartiteColorFun d s t x y =
      (dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) - 1) * s +
        dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * t + x.2.val + y.2.val + 1 := by
  unfold dyadicMultipartiteColorFun sequentialBlockColor
  simp [hx, hy]

private lemma dyadicMultipartiteColorFun_oo {d s t : ℕ}
    {x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)}
    (hx : x.1.val % 2 = 1) (hy : y.1.val % 2 = 1) :
    dyadicMultipartiteColorFun d s t x y =
      dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * s +
        (dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) - 1) * t + x.2.val + y.2.val + 1 := by
  unfold dyadicMultipartiteColorFun sequentialBlockColor
  simp [hx, hy]

private lemma dyadicMultipartiteColorFun_eo {d s t : ℕ}
    {x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)}
    (hx : x.1.val % 2 = 0) (hy : y.1.val % 2 = 1) :
    dyadicMultipartiteColorFun d s t x y =
      dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * s +
        dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * t + x.2.val + y.2.val + 1 := by
  unfold dyadicMultipartiteColorFun sequentialBlockColor
  simp [hx, hy]

private lemma dyadicMultipartiteColorFun_oe {d s t : ℕ}
    {x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)}
    (hx : x.1.val % 2 = 1) (hy : y.1.val % 2 = 0) :
    dyadicMultipartiteColorFun d s t x y =
      dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * s +
        dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2) * t + x.2.val + y.2.val + 1 := by
  unfold dyadicMultipartiteColorFun sequentialBlockColor
  simp [hx, hy]

private lemma dyadicMultipartiteColorFun_symm (d s t : ℕ)
    (x y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)) :
    dyadicMultipartiteColorFun d s t y x = dyadicMultipartiteColorFun d s t x y := by
  have hsym := dyadicBlockIdx_symm d (half_lt_two_pow x.1) (half_lt_two_pow y.1)
  have hx : x.1.val % 2 = 0 ∨ x.1.val % 2 = 1 := by omega
  have hy : y.1.val % 2 = 0 ∨ y.1.val % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rw [dyadicMultipartiteColorFun_ee hy hx, dyadicMultipartiteColorFun_ee hx hy, hsym]
    omega
  · rw [dyadicMultipartiteColorFun_oe hy hx, dyadicMultipartiteColorFun_eo hx hy, hsym]
    omega
  · rw [dyadicMultipartiteColorFun_eo hy hx, dyadicMultipartiteColorFun_oe hx hy, hsym]
    omega
  · rw [dyadicMultipartiteColorFun_oo hy hx, dyadicMultipartiteColorFun_oo hx hy, hsym]
    omega

/-- Edge labeling of `completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)` via
`dyadicMultipartiteColorFun`. -/
def dyadicMultipartiteColoring (d s t : ℕ) :
    (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ dyadicMultipartiteColorFun d s t x y)
    (fun x y _ ↦ dyadicMultipartiteColorFun_symm d s t x y)

private lemma snd_val_lt_of_even {m s t : ℕ}
    (x : Σ p : Fin m, Fin (alternatingPartSizes m s t p)) (hx : x.1.val % 2 = 0) :
    x.2.val < s :=
  x.2.isLt.trans_eq (by simp [alternatingPartSizes_apply, hx])

private lemma snd_val_lt_of_odd {m s t : ℕ}
    (x : Σ p : Fin m, Fin (alternatingPartSizes m s t p)) (hx : x.1.val % 2 = 1) :
    x.2.val < t :=
  x.2.isLt.trans_eq (by simp [alternatingPartSizes_apply, hx])

private lemma mk_part_vertex {d s t : ℕ} (q : ℕ) (hq : q < 2 ^ d) (par : ℕ) (hpar : par < 2)
    (idx : ℕ) (hidx : idx < if par = 0 then s else t) :
    ∃ y : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p),
      y.1.val / 2 = q ∧ y.1.val % 2 = par ∧ y.2.val = idx := by
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  let p : Fin (2 ^ (d + 1)) := ⟨2 * q + par, by omega⟩
  have hp_div : p.val / 2 = q := by dsimp [p]; omega
  have hp_mod : p.val % 2 = par := by dsimp [p]; omega
  have hidx' : idx < alternatingPartSizes (2 ^ (d + 1)) s t p := by
    rw [alternatingPartSizes_apply, hp_mod]
    exact hidx
  exact ⟨⟨p, ⟨idx, hidx'⟩⟩, hp_div, hp_mod, rfl⟩

private lemma card_alternatingMultipartite_verts (d s t : ℕ) :
    Fintype.card (Σ p : Fin (2 ^ (d + 1)),
      Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)) = 2 ^ d * (s + t) := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin, alternatingPartSizes_apply]
  have hsum : ∀ n : ℕ, (∑ p : Fin (2 * n), if p.val % 2 = 0 then s else t) = n * (s + t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let e : Fin (2 * n) ⊕ Fin 2 ≃ Fin (2 * (n + 1)) :=
        (finSumFinEquiv (m := 2 * n) (n := 2)).trans (finCongr (by ring))
      rw [← e.sum_comp]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hleft : (∑ z : Fin (2 * n), if (e (.inl z)).val % 2 = 0 then s else t) =
          ∑ z : Fin (2 * n), if z.val % 2 = 0 then s else t :=
        Finset.sum_congr rfl fun z _ ↦ by
          change (if z.val % 2 = 0 then s else t) = _
          rfl
      have h0 : (e (.inr 0)).val % 2 = 0 := by
        change (2 * n + 0) % 2 = 0; omega
      have h1 : (e (.inr 1)).val % 2 ≠ 0 := by
        change (2 * n + 1) % 2 ≠ 0; omega
      rw [hleft, ih, ite_eq_left h0, ite_eq_right h1]
      ring
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  let ec : Fin (2 * 2 ^ d) ≃ Fin (2 ^ (d + 1)) := finCongr hpow.symm
  rw [← ec.sum_comp]
  simpa [ec] using hsum (2 ^ d)

private lemma degree_alternatingMultipartite (d s t : ℕ)
    (x : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p)) :
    (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).degree x =
      2 ^ d * (s + t) - alternatingPartSizes (2 ^ (d + 1)) s t x.1 := by
  classical
  let p := alternatingPartSizes (2 ^ (d + 1)) s t
  let G := completeMultipartiteGraphFin p
  let fiber : Finset (Σ q : Fin (2 ^ (d + 1)), Fin (p q)) :=
    Finset.univ.image fun i : Fin (p x.1) ↦ (⟨x.1, i⟩ : Σ q, Fin (p q))
  have hnb : G.neighborFinset x = Finset.univ \ fiber := by
    ext ⟨q, j⟩
    rw [mem_neighborFinset, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, fiber, Finset.mem_image]
    change x.1 ≠ q ↔ ¬ ∃ i : Fin (p x.1), (⟨x.1, i⟩ : Σ r, Fin (p r)) = ⟨q, j⟩
    refine ⟨fun hne ⟨i, heq⟩ ↦ hne (congrArg Sigma.fst heq), fun hnot heq ↦ ?_⟩
    subst heq
    exact hnot ⟨j, rfl⟩
  have hcard_fib : fiber.card = p x.1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ eq_of_heq (Sigma.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  change G.degree x = 2 ^ d * (s + t) - p x.1
  rw [← G.card_neighborFinset_eq_degree, hnb,
    Finset.card_sdiff_of_subset (Finset.subset_univ fiber), Finset.card_univ,
    card_alternatingMultipartite_verts, hcard_fib]

private lemma incidentColorSet_dyadic_even {d s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (x : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p))
    (hx_even : x.1.val % 2 = 0) :
    (dyadicMultipartiteColoring d s t).incidentColorSet x =
      Set.Icc (x.2.val + 1) ((2 ^ d - 1) * s + 2 ^ d * t + x.2.val) ∧
    (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).degree x =
      (2 ^ d - 1) * s + 2 ^ d * t := by
  have hp_lt : x.1.val / 2 < 2 ^ d := half_lt_two_pow x.1
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hx_idx : x.2.val < s := snd_val_lt_of_even x hx_even
  have hset : (dyadicMultipartiteColoring d s t).incidentColorSet x =
      Set.Icc (x.2.val + 1) ((2 ^ d - 1) * s + 2 ^ d * t + x.2.val) := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨y, hadj, rfl⟩
      have hne : x.1 ≠ y.1 := hadj
      change _ ≤ dyadicMultipartiteColorFun d s t x y ∧ dyadicMultipartiteColorFun d s t x y ≤ _
      let r := dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2)
      have hr_lt : r < 2 ^ d := dyadicBlockIdx_lt d hp_lt (half_lt_two_pow y.1)
      have hr_le : r ≤ 2 ^ d - 1 := by omega
      by_cases hy_even : y.1.val % 2 = 0
      · have hr_pos : 1 ≤ r := by
          by_contra hr0
          have heq := (dyadicBlockIdx_eq_zero_iff d hp_lt (half_lt_two_pow y.1)).mp (by omega)
          exact hne (Fin.ext (by omega))
        have hy_idx : y.2.val < s := snd_val_lt_of_even y hy_even
        rw [dyadicMultipartiteColorFun_ee hx_even hy_even]
        change x.2.val + 1 ≤ (r - 1) * s + r * t + x.2.val + y.2.val + 1 ∧
          (r - 1) * s + r * t + x.2.val + y.2.val + 1 ≤ (2 ^ d - 1) * s + 2 ^ d * t + x.2.val
        refine ⟨by omega, ?_⟩
        have hmul_s : (r - 1) * s + s ≤ (2 ^ d - 1) * s := by
          calc
            (r - 1) * s + s = ((r - 1) + 1) * s := (Nat.succ_mul (r - 1) s).symm
            _ ≤ (2 ^ d - 1) * s := Nat.mul_le_mul_right s (by omega)
        have hmul_t : r * t ≤ 2 ^ d * t := Nat.mul_le_mul_right t (by omega)
        omega
      · have hy_odd : y.1.val % 2 = 1 := by omega
        have hy_idx : y.2.val < t := snd_val_lt_of_odd y hy_odd
        rw [dyadicMultipartiteColorFun_eo hx_even hy_odd]
        change x.2.val + 1 ≤ r * s + r * t + x.2.val + y.2.val + 1 ∧
          r * s + r * t + x.2.val + y.2.val + 1 ≤ (2 ^ d - 1) * s + 2 ^ d * t + x.2.val
        refine ⟨by omega, ?_⟩
        have hmul_s : r * s ≤ (2 ^ d - 1) * s := Nat.mul_le_mul_right s hr_le
        have hmul_t : r * t + t ≤ 2 ^ d * t := by
          calc
            r * t + t = (r + 1) * t := (Nat.succ_mul r t).symm
            _ ≤ 2 ^ d * t := Nat.mul_le_mul_right t (by omega)
        omega
    · rintro ⟨hc1, hc2⟩
      let u := c - (x.2.val + 1)
      have hu_eq : x.2.val + 1 + u = c := by omega
      have hu_lt : u < (2 ^ d - 1) * s + 2 ^ d * t := by omega
      by_cases hu_t : u < t
      · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
          mk_part_vertex (d := d) (s := s) (t := t) (x.1.val / 2) hp_lt 1 (by decide) u
            (by simp [hu_t])
        have hadj :
            (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
          change x.1 ≠ y.1
          intro h
          rw [h] at hx_even
          omega
        refine ⟨y, hadj, ?_⟩
        change dyadicMultipartiteColorFun d s t x y = c
        rw [dyadicMultipartiteColorFun_eo hx_even hy_mod, hy_div,
          (dyadicBlockIdx_eq_zero_iff d hp_lt hp_lt).mpr rfl, hy_idx]
        omega
      · let w := u - t
        have hw_u : t + w = u := by omega
        have hst_pos : 0 < s + t := by omega
        let k := w / (s + t)
        let rem := w % (s + t)
        have hk_lt : k + 1 < 2 ^ d := by
          have hw_lt : w < (2 ^ d - 1) * (s + t) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow_pos
            have hexp : (m + 1 - 1) * s + (m + 1) * t = t + (m + 1 - 1) * (s + t) := by
              rw [Nat.add_sub_cancel]; ring
            rw [hm] at hu_lt ⊢
            omega
          have hdiv : w / (s + t) < 2 ^ d - 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have hrem_lt : rem < s + t := Nat.mod_lt w hst_pos
        have hw_eq : (s + t) * k + rem = w := by
          simpa [k, rem, mul_comm] using Nat.div_add_mod w (s + t)
        let r := k + 1
        let q := dyadicBlockIdx d (x.1.val / 2) r
        have hq_lt : q < 2 ^ d := dyadicBlockIdx_lt d hp_lt hk_lt
        have hr_eq : dyadicBlockIdx d (x.1.val / 2) q = r :=
          dyadicBlockIdx_invol d hp_lt hk_lt
        by_cases hrem_s : rem < s
        · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
            mk_part_vertex (d := d) (s := s) (t := t) q hq_lt 0 (by decide) rem (by simp [hrem_s])
          have hadj :
              (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
            change x.1 ≠ y.1
            intro h
            have hdiv_eq : x.1.val / 2 = q := by rw [← hy_div, h]
            have hr0 : r = 0 := by
              rw [← hr_eq, ← hdiv_eq]
              exact (dyadicBlockIdx_eq_zero_iff d hp_lt hp_lt).mpr rfl
            exact Nat.succ_ne_zero k hr0
          refine ⟨y, hadj, ?_⟩
          change dyadicMultipartiteColorFun d s t x y = c
          rw [dyadicMultipartiteColorFun_ee hx_even hy_mod, hy_div, hr_eq, hy_idx]
          have hlin : (r - 1) * s + r * t = t + (s + t) * k := by dsimp [r]; ring
          omega
        · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
            mk_part_vertex (d := d) (s := s) (t := t) q hq_lt 1 (by decide) (rem - s)
              (by simp; omega)
          have hadj :
              (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
            change x.1 ≠ y.1
            intro h
            rw [h] at hx_even
            omega
          refine ⟨y, hadj, ?_⟩
          change dyadicMultipartiteColorFun d s t x y = c
          rw [dyadicMultipartiteColorFun_eo hx_even hy_mod, hy_div, hr_eq, hy_idx]
          have hlin : r * s + r * t = t + (s + t) * k + s := by dsimp [r]; ring
          have hrem_ge : s ≤ rem := by omega
          omega
  refine ⟨hset, ?_⟩
  rw [degree_alternatingMultipartite, alternatingPartSizes_apply, ite_eq_left hx_even]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow_pos
  rw [hm, Nat.add_sub_cancel]
  have : (m + 1) * (s + t) = s + (m * s + (m + 1) * t) := by ring
  omega

private lemma incidentColorSet_dyadic_odd {d s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (x : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p))
    (hx_odd : x.1.val % 2 = 1) :
    (dyadicMultipartiteColoring d s t).incidentColorSet x =
      Set.Icc (x.2.val + 1) (2 ^ d * s + (2 ^ d - 1) * t + x.2.val) ∧
    (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).degree x =
      2 ^ d * s + (2 ^ d - 1) * t := by
  have hp_lt : x.1.val / 2 < 2 ^ d := half_lt_two_pow x.1
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hx_not_even : x.1.val % 2 ≠ 0 := by omega
  have hx_idx : x.2.val < t := snd_val_lt_of_odd x hx_odd
  have hset : (dyadicMultipartiteColoring d s t).incidentColorSet x =
      Set.Icc (x.2.val + 1) (2 ^ d * s + (2 ^ d - 1) * t + x.2.val) := by
    ext c
    simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
    constructor
    · rintro ⟨y, hadj, rfl⟩
      have hne : x.1 ≠ y.1 := hadj
      change _ ≤ dyadicMultipartiteColorFun d s t x y ∧ dyadicMultipartiteColorFun d s t x y ≤ _
      let r := dyadicBlockIdx d (x.1.val / 2) (y.1.val / 2)
      have hr_lt : r < 2 ^ d := dyadicBlockIdx_lt d hp_lt (half_lt_two_pow y.1)
      have hr_le : r ≤ 2 ^ d - 1 := by omega
      by_cases hy_even : y.1.val % 2 = 0
      · have hy_idx : y.2.val < s := snd_val_lt_of_even y hy_even
        rw [dyadicMultipartiteColorFun_oe hx_odd hy_even]
        change x.2.val + 1 ≤ r * s + r * t + x.2.val + y.2.val + 1 ∧
          r * s + r * t + x.2.val + y.2.val + 1 ≤ 2 ^ d * s + (2 ^ d - 1) * t + x.2.val
        refine ⟨by omega, ?_⟩
        have hmul_s : r * s + s ≤ 2 ^ d * s := by
          calc
            r * s + s = (r + 1) * s := (Nat.succ_mul r s).symm
            _ ≤ 2 ^ d * s := Nat.mul_le_mul_right s (by omega)
        have hmul_t : r * t ≤ (2 ^ d - 1) * t := Nat.mul_le_mul_right t hr_le
        omega
      · have hy_odd : y.1.val % 2 = 1 := by omega
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have heq := (dyadicBlockIdx_eq_zero_iff d hp_lt (half_lt_two_pow y.1)).mp (by omega)
          exact hne (Fin.ext (by omega))
        have hy_idx : y.2.val < t := snd_val_lt_of_odd y hy_odd
        rw [dyadicMultipartiteColorFun_oo hx_odd hy_odd]
        change x.2.val + 1 ≤ r * s + (r - 1) * t + x.2.val + y.2.val + 1 ∧
          r * s + (r - 1) * t + x.2.val + y.2.val + 1 ≤ 2 ^ d * s + (2 ^ d - 1) * t + x.2.val
        refine ⟨by omega, ?_⟩
        have hmul_s : r * s ≤ 2 ^ d * s := Nat.mul_le_mul_right s (by omega)
        have hmul_t : (r - 1) * t + t ≤ (2 ^ d - 1) * t := by
          calc
            (r - 1) * t + t = ((r - 1) + 1) * t := (Nat.succ_mul (r - 1) t).symm
            _ ≤ (2 ^ d - 1) * t := Nat.mul_le_mul_right t (by omega)
        omega
    · rintro ⟨hc1, hc2⟩
      let u := c - (x.2.val + 1)
      have hu_eq : x.2.val + 1 + u = c := by omega
      have hu_lt : u < 2 ^ d * s + (2 ^ d - 1) * t := by omega
      by_cases hu_s : u < s
      · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
          mk_part_vertex (d := d) (s := s) (t := t) (x.1.val / 2) hp_lt 0 (by decide) u
            (by simp [hu_s])
        have hadj :
            (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
          change x.1 ≠ y.1
          intro h
          rw [h] at hx_odd
          omega
        refine ⟨y, hadj, ?_⟩
        change dyadicMultipartiteColorFun d s t x y = c
        rw [dyadicMultipartiteColorFun_oe hx_odd hy_mod, hy_div,
          (dyadicBlockIdx_eq_zero_iff d hp_lt hp_lt).mpr rfl, hy_idx]
        omega
      · let w := u - s
        have hw_u : s + w = u := by omega
        have hst_pos : 0 < s + t := by omega
        let k := w / (s + t)
        let rem := w % (s + t)
        have hk_lt : k + 1 < 2 ^ d := by
          have hw_lt : w < (2 ^ d - 1) * (s + t) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow_pos
            have hexp : (m + 1) * s + (m + 1 - 1) * t = s + (m + 1 - 1) * (s + t) := by
              rw [Nat.add_sub_cancel]; ring
            rw [hm] at hu_lt ⊢
            omega
          have hdiv : w / (s + t) < 2 ^ d - 1 := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have hrem_lt : rem < s + t := Nat.mod_lt w hst_pos
        have hw_eq : (s + t) * k + rem = w := by
          simpa [k, rem, mul_comm] using Nat.div_add_mod w (s + t)
        let r := k + 1
        let q := dyadicBlockIdx d (x.1.val / 2) r
        have hq_lt : q < 2 ^ d := dyadicBlockIdx_lt d hp_lt hk_lt
        have hr_eq : dyadicBlockIdx d (x.1.val / 2) q = r :=
          dyadicBlockIdx_invol d hp_lt hk_lt
        by_cases hrem_t : rem < t
        · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
            mk_part_vertex (d := d) (s := s) (t := t) q hq_lt 1 (by decide) rem (by simp [hrem_t])
          have hadj :
              (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
            change x.1 ≠ y.1
            intro h
            have hdiv_eq : x.1.val / 2 = q := by rw [← hy_div, h]
            have hr0 : r = 0 := by
              rw [← hr_eq, ← hdiv_eq]
              exact (dyadicBlockIdx_eq_zero_iff d hp_lt hp_lt).mpr rfl
            exact Nat.succ_ne_zero k hr0
          refine ⟨y, hadj, ?_⟩
          change dyadicMultipartiteColorFun d s t x y = c
          rw [dyadicMultipartiteColorFun_oo hx_odd hy_mod, hy_div, hr_eq, hy_idx]
          have hlin : r * s + (r - 1) * t = s + (s + t) * k := by dsimp [r]; ring
          omega
        · obtain ⟨y, hy_div, hy_mod, hy_idx⟩ :=
            mk_part_vertex (d := d) (s := s) (t := t) q hq_lt 0 (by decide) (rem - t)
              (by simp; omega)
          have hadj :
              (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)).Adj x y := by
            change x.1 ≠ y.1
            intro h
            rw [h] at hx_odd
            omega
          refine ⟨y, hadj, ?_⟩
          change dyadicMultipartiteColorFun d s t x y = c
          rw [dyadicMultipartiteColorFun_oe hx_odd hy_mod, hy_div, hr_eq, hy_idx]
          have hlin : r * s + r * t = s + (s + t) * k + t := by dsimp [r]; ring
          have hrem_ge : t ≤ rem := by omega
          omega
  refine ⟨hset, ?_⟩
  rw [degree_alternatingMultipartite, alternatingPartSizes_apply, ite_eq_right hx_not_even]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow_pos
  rw [hm, Nat.add_sub_cancel]
  have : (m + 1) * (s + t) = t + ((m + 1) * s + m * t) := by ring
  omega

/-- For every `d : ℕ` and `s, t ≥ 1`, `dyadicMultipartiteColoring d s t` is a normalized
interval `(2 ^ d * (s + t) - 1)`-coloring of the `2 ^ (d + 1)`-part complete multipartite graph
`completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)`. -/
theorem isNormalizedIntervalEdgeColoring_dyadicMultipartite (d : ℕ) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin
      (alternatingPartSizes (2 ^ (d + 1)) s t)).IsNormalizedIntervalEdgeColoring
      (2 ^ d * (s + t) - 1) (dyadicMultipartiteColoring d s t) := by
  classical
  let G := completeMultipartiteGraphFin (alternatingPartSizes (2 ^ (d + 1)) s t)
  let C := dyadicMultipartiteColoring d s t
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have htwo_le : 2 ≤ 2 ^ d * (s + t) := by nlinarith
  have hspec : ∀ x,
      (∃ a : ℕ, C.incidentColorSet x = Set.Icc a (a + G.degree x - 1) ∧ 1 ≤ G.degree x) := by
    intro x
    by_cases hx : x.1.val % 2 = 0
    · obtain ⟨hset, hdeg⟩ := incidentColorSet_dyadic_even (d := d) hs ht x hx
      refine ⟨x.2.val + 1, ?_, by rw [hdeg]; nlinarith⟩
      rw [hset, hdeg]
      congr 1
      omega
    · have hx_odd : x.1.val % 2 = 1 := by omega
      obtain ⟨hset, hdeg⟩ := incidentColorSet_dyadic_odd (d := d) hs ht x hx_odd
      refine ⟨x.2.val + 1, ?_, by rw [hdeg]; nlinarith⟩
      rw [hset, hdeg]
      congr 1
      omega
  have hprop : G.IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro x y₁ y₂ h₁ h₂ heq
    by_contra hne
    obtain ⟨a, hset, hdeg_pos⟩ := hspec x
    let f : G.neighborFinset x → Finset.Icc a (a + G.degree x - 1) := fun y ↦
      ⟨C.get x y.1 ((G.mem_neighborFinset x y.1).mp y.2), by
        rw [Finset.mem_Icc, ← Set.mem_Icc, ← hset]
        exact C.mem_incidentColorSet_of_adj ((G.mem_neighborFinset x y.1).mp y.2)⟩
    have hcard_eq : Fintype.card (G.neighborFinset x) =
        Fintype.card (Finset.Icc a (a + G.degree x - 1)) := by
      rw [Fintype.card_coe, Fintype.card_coe, G.card_neighborFinset_eq_degree, Nat.card_Icc]
      omega
    have hsurj : Function.Surjective f := by
      rintro ⟨c, hc⟩
      have hmem : c ∈ C.incidentColorSet x := by
        rw [hset, Set.mem_Icc]
        exact Finset.mem_Icc.mp hc
      obtain ⟨y, hy, hcy⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
      exact ⟨⟨y, (G.mem_neighborFinset x y).mpr hy⟩, Subtype.ext hcy⟩
    have hinj : Function.Injective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.1
    have hfy : f ⟨y₁, (G.mem_neighborFinset x y₁).mpr h₁⟩ =
        f ⟨y₂, (G.mem_neighborFinset x y₂).mpr h₂⟩ := by
      apply Subtype.ext
      dsimp only [f]
      rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
      exact heq
    exact hne (congrArg Subtype.val (hinj hfy))
  refine ⟨hprop, ?_, fun x ↦ ?_⟩
  · ext c
    simp only [Set.mem_Ico]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpow_pos
    have hexp_even : (2 ^ d - 1) * s + 2 ^ d * t + s = 2 ^ d * (s + t) := by
      rw [hm, Nat.add_sub_cancel]; ring
    have hexp_odd : 2 ^ d * s + (2 ^ d - 1) * t + t = 2 ^ d * (s + t) := by
      rw [hm, Nat.add_sub_cancel]; ring
    constructor
    · rintro ⟨⟨ed, hed⟩, rfl⟩
      induction ed using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := hed
      change 1 ≤ C.get x y hadj ∧ C.get x y hadj < 1 + (2 ^ d * (s + t) - 1)
      have hmem := C.mem_incidentColorSet_of_adj hadj
      by_cases hx : x.1.val % 2 = 0
      · obtain ⟨hset, _⟩ := incidentColorSet_dyadic_even (d := d) hs ht x hx
        rw [hset, Set.mem_Icc] at hmem
        have hx_lt : x.2.val < s := snd_val_lt_of_even x hx
        omega
      · have hx_odd : x.1.val % 2 = 1 := by omega
        obtain ⟨hset, _⟩ := incidentColorSet_dyadic_odd (d := d) hs ht x hx_odd
        rw [hset, Set.mem_Icc] at hmem
        have hx_lt : x.2.val < t := snd_val_lt_of_odd x hx_odd
        omega
    · rintro ⟨hc1, hct⟩
      have hpow2 : 2 ≤ 2 ^ (d + 1) := by
        have h : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      by_cases hlow : c ≤ (2 ^ d - 1) * s + 2 ^ d * t
      · let x₀ : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p) :=
          ⟨⟨0, by omega⟩, ⟨0, by simp [alternatingPartSizes_apply]; omega⟩⟩
        obtain ⟨hset, _⟩ := incidentColorSet_dyadic_even (d := d) hs ht x₀ (by simp [x₀])
        have hmem : c ∈ C.incidentColorSet x₀ := by
          rw [hset, Set.mem_Icc]
          dsimp [x₀]
          omega
        obtain ⟨y, hy, hcy⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
        exact ⟨⟨s(x₀, y), hy⟩, (EdgeLabeling.get_eq C x₀ y hy).symm.trans hcy⟩
      · have hdeg_pos : 1 ≤ (2 ^ d - 1) * s + 2 ^ d * t := by
          have : 1 ≤ 2 ^ d * t := Nat.mul_pos hpow_pos ht
          omega
        let j := c - ((2 ^ d - 1) * s + 2 ^ d * t)
        let x₁ : Σ p : Fin (2 ^ (d + 1)), Fin (alternatingPartSizes (2 ^ (d + 1)) s t p) :=
          ⟨⟨0, by omega⟩, ⟨j, by simp [alternatingPartSizes_apply, j]; omega⟩⟩
        obtain ⟨hset, _⟩ := incidentColorSet_dyadic_even (d := d) hs ht x₁ (by simp [x₁])
        have hmem : c ∈ C.incidentColorSet x₁ := by
          rw [hset, Set.mem_Icc]
          dsimp [x₁, j]
          omega
        obtain ⟨y, hy, hcy⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
        exact ⟨⟨s(x₁, y), hy⟩, (EdgeLabeling.get_eq C x₁ y hy).symm.trans hcy⟩
  · obtain ⟨a, hset, _⟩ := hspec x
    rw [hset]
    exact Set.ordConnected_Icc

/-- **Main Multipartite Theorem (`m = 2 ^ ℓ`)**: for every `ℓ ≥ 1` and `s, t ≥ 1`, the complete
multipartite graph `K_{s, t, s, t, ..., s, t}` with `2 ^ ℓ` parts is interval colorable. -/
theorem isIntervalColorable_alternatingCompleteMultipartite_two_pow {ℓ s t : ℕ}
    (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin (alternatingPartSizes (2 ^ ℓ) s t)).IsIntervalColorable := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have htwo_le : 2 ≤ 2 ^ d * (s + t) := by nlinarith
  exact ⟨2 ^ d * (s + t) - 1, by omega, dyadicMultipartiteColoring d s t,
    (isNormalizedIntervalEdgeColoring_dyadicMultipartite d hs ht).isIntervalEdgeColoring⟩

/-- For every `ℓ ≥ 1` and `s, t ≥ 1`, the `2 ^ ℓ`-part complete multipartite graph
`K_{s, t, s, t, ..., s, t}` has interval coloring impropriety `1`. -/
theorem intervalColoringImpropriety_alternatingCompleteMultipartite_two_pow {ℓ s t : ℕ}
    (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin
      (alternatingPartSizes (2 ^ ℓ) s t)).intervalColoringImpropriety = 1 :=
  (isIntervalColorable_alternatingCompleteMultipartite_two_pow hℓ hs
    ht).intervalColoringImpropriety_eq_one

/-- Complete bipartite specialization (`m = 2`): for `s, t ≥ 1`, `K_{s, t}` is interval colorable
with interval coloring impropriety `1`. -/
theorem isIntervalColorable_completeMultipartite_two {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin ![s, t]).IsIntervalColorable ∧
      (completeMultipartiteGraphFin ![s, t]).intervalColoringImpropriety = 1 := by
  have heq : (![s, t] : Fin 2 → ℕ) = alternatingPartSizes (2 ^ 1) s t := by
    ext p
    fin_cases p <;> rfl
  rw [heq]
  exact ⟨isIntervalColorable_alternatingCompleteMultipartite_two_pow le_rfl hs ht,
    intervalColoringImpropriety_alternatingCompleteMultipartite_two_pow le_rfl hs ht⟩

/-- **Interval Colorability of `K_{s, t, s, t}`**: for every `s, t ≥ 1`, the four-part complete
multipartite graph `completeMultipartiteGraphFin ![s, t, s, t]` is interval colorable. -/
theorem isIntervalColorable_completeMultipartite_four_alternating {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin ![s, t, s, t]).IsIntervalColorable := by
  have heq : (![s, t, s, t] : Fin 4 → ℕ) = alternatingPartSizes (2 ^ 2) s t := by
    ext p
    fin_cases p <;> rfl
  rw [heq]
  exact isIntervalColorable_alternatingCompleteMultipartite_two_pow (by decide) hs ht

/-- For every `s, t ≥ 1`, `completeMultipartiteGraphFin ![s, t, s, t]` has interval coloring
impropriety `1`. -/
theorem intervalColoringImpropriety_completeMultipartite_four_alternating {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeMultipartiteGraphFin ![s, t, s, t]).intervalColoringImpropriety = 1 :=
  (isIntervalColorable_completeMultipartite_four_alternating hs
    ht).intervalColoringImpropriety_eq_one

end DyadicConstruction

end Papers.arxiv_2312_14881
