module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10721.CycleRestrict
public import Papers.arxiv_2309_10721.SukhatmeRenyi

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Asymptotics of Fixed-Point Statistics: Extrema and Joint Convergence

Discrete fixed-point extrema $m_n, M_n$ and spacing extrema $\delta_n, \Delta_n$ on
`Equiv.Perm (Fin n)`, their limiting functionals $(m, M, \delta, \Delta)$ on
`IntegerPointMeasure (CycleLevel 1)` and `LocallyFiniteMeasure CycleSpace`, metric Slutsky
approximations, and joint convergence in distribution of
$(m_n / n, M_n / n, \delta_n / n, \Delta_n / n)$ to $(m, M, \delta, \Delta)$ in Proposition
`\ref{prop:fixed_points_stats}` of Galganov--Ilienko (2024).

## Main declarations

- `minFixedPointStat`, `maxFixedPointStat`, `fixedPointSpacingNat`, `minFixedPointSpacing`,
  `maxFixedPointSpacing`: discrete fixed-point extrema $m_n, M_n$ and spacing extrema
  $\delta_n, \Delta_n$ on `Equiv.Perm (Fin n)` with `TauCeti.tupleSpacings` bridge lemmas.
- `cycleLevelOneCoord`, `listSpacingsStats`, `fixedPointStatsLimit`, `minFixedPointLimit`,
  `maxFixedPointLimit`, `minFixedPointSpacingLimit`, `maxFixedPointSpacingLimit`: limiting
  functionals $(m, M, \delta, \Delta)$ on `IntegerPointMeasure (CycleLevel 1)` and
  `LocallyFiniteMeasure CycleSpace`, with continuity on integer point measures via
  `IntegerPointMeasure.continuous_comp_atomsList`.
- `dist_fixedPointStats_le_inv`, `tendstoInDistribution_fixedPointStats`,
  `tendstoInDistribution_fixedPointStats_nat`: metric Slutsky bound and joint convergence of
  $(m_n / n, M_n / n, \delta_n / n, \Delta_n / n)$ to $(m, M, \delta, \Delta)$.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Proposition `\ref{prop:fixed_points_stats}` (joint convergence):
  `tendstoInDistribution_fixedPointStats`, `tendstoInDistribution_fixedPointStats_nat`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Nat NNReal Topology
open TauCeti.Probability (uniformMeasure)

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section Helpers

private lemma inf'_comp_monotone {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α) {g : α → β} (hg : Monotone g) :
    g (s.inf' hs f) = s.inf' hs (g ∘ f) := by
  refine le_antisymm (Finset.le_inf' hs _ fun i hi ↦ hg (Finset.inf'_le f hi)) ?_
  obtain ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs f
  exact heq ▸ Finset.inf'_le (g ∘ f) hi₀

private lemma sup'_comp_monotone {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α) {g : α → β} (hg : Monotone g) :
    g (s.sup' hs f) = s.sup' hs (g ∘ f) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦ hg (Finset.le_sup' f hi))
  obtain ⟨_, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
  exact heq ▸ Finset.le_sup' (g ∘ f) hi₀

private lemma abs_inf'_sub_inf'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) {ε : ℝ}
    (hfg : ∀ i, |f i - g i| ≤ ε) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty g| ≤ ε := by
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have h1 := hi₂ ▸ Finset.inf'_le g (Finset.mem_univ i₁)
  have h2 := hi₁ ▸ Finset.inf'_le f (Finset.mem_univ i₂)
  rw [abs_sub_le_iff, hi₁, hi₂]
  exact ⟨by linarith [(abs_sub_le_iff.mp (hfg i₂)).1],
    by linarith [(abs_sub_le_iff.mp (hfg i₁)).2]⟩

private lemma abs_sup'_sub_sup'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) {ε : ℝ}
    (hfg : ∀ i, |f i - g i| ≤ ε) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤ ε := by
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  have h1 := hi₂ ▸ Finset.le_sup' g (Finset.mem_univ i₁)
  have h2 := hi₁ ▸ Finset.le_sup' f (Finset.mem_univ i₂)
  rw [abs_sub_le_iff, hi₁, hi₂]
  exact ⟨by linarith [(abs_sub_le_iff.mp (hfg i₁)).1],
    by linarith [(abs_sub_le_iff.mp (hfg i₂)).2]⟩

private lemma inf'_tupleSpacings_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : ℝ) (x : Fin n₁ → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (TauCeti.tupleSpacings a b (fun j : Fin n₂ ↦ x (j.cast h.symm))) =
      Finset.univ.inf' Finset.univ_nonempty (TauCeti.tupleSpacings a b x) := by subst h; rfl

private lemma sup'_tupleSpacings_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (a b : ℝ) (x : Fin n₁ → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings a b (fun j : Fin n₂ ↦ x (j.cast h.symm))) =
      Finset.univ.sup' Finset.univ_nonempty (TauCeti.tupleSpacings a b x) := by subst h; rfl

end Helpers

section DiscreteFixedPointStats

/-- Minimum fixed point of `σ : Equiv.Perm (Fin n)` in `1, ..., n` (`n + 1` if there is none). -/
def minFixedPointStat (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if h : σ.fixedPointFinset.Nonempty then (σ.fixedPointFinset.min' h).val + 1 else n + 1

/-- Definitional unfolding of `minFixedPointStat`. -/
theorem minFixedPointStat_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    minFixedPointStat n σ =
      if h : σ.fixedPointFinset.Nonempty then (σ.fixedPointFinset.min' h).val + 1 else n + 1 :=
  rfl

/-- When `σ` has fixed points, `minFixedPointStat n σ = (σ.fixedPointFinset.min' h).val + 1`. -/
theorem minFixedPointStat_of_nonempty {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointFinset.Nonempty) :
    minFixedPointStat n σ = (σ.fixedPointFinset.min' h).val + 1 := dite_eq_left h

/-- When `σ` has no fixed points, `minFixedPointStat n σ = n + 1`. -/
theorem minFixedPointStat_of_fixedPointCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointCount = 0) : minFixedPointStat n σ = n + 1 :=
  dite_eq_right <| by
    rwa [Finset.nonempty_iff_ne_empty, not_not, ← Finset.card_eq_zero,
      ← Equiv.Perm.fixedPointCount_def]

/-- When `0 < σ.fixedPointCount`, `minFixedPointStat n σ` equals the first `orderEmbOfFin`
entry plus `1`. -/
theorem minFixedPointStat_eq_orderEmbOfFin_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 0 < σ.fixedPointCount) :
    minFixedPointStat n σ =
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm ⟨0, h⟩).val +
        1 := by
  have hne : σ.fixedPointFinset.Nonempty :=
    Finset.card_pos.mp ((Equiv.Perm.fixedPointCount_def σ).symm ▸ h)
  rw [minFixedPointStat_of_nonempty hne,
    Finset.orderEmbOfFin_zero (Equiv.Perm.fixedPointCount_def σ).symm h]

/-- `minFixedPointStat n σ` is always between `1` and `n + 1`. -/
theorem one_le_minFixedPointStat (n : ℕ) (σ : Equiv.Perm (Fin n)) : 1 ≤ minFixedPointStat n σ := by
  rw [minFixedPointStat_def]; split_ifs <;> omega

/-- Upper bound `minFixedPointStat n σ ≤ n + 1`. -/
theorem minFixedPointStat_le_succ (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    minFixedPointStat n σ ≤ n + 1 := by
  rw [minFixedPointStat_def]; split_ifs with h
  · exact Nat.succ_le_succ (σ.fixedPointFinset.min' h).isLt.le
  · exact le_rfl

/-- Maximum fixed point of `σ : Equiv.Perm (Fin n)` in `1, ..., n` (`0` if there is none). -/
def maxFixedPointStat (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  if h : σ.fixedPointFinset.Nonempty then (σ.fixedPointFinset.max' h).val + 1 else 0

/-- Definitional unfolding of `maxFixedPointStat`. -/
theorem maxFixedPointStat_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    maxFixedPointStat n σ =
      if h : σ.fixedPointFinset.Nonempty then (σ.fixedPointFinset.max' h).val + 1 else 0 := rfl

/-- When `σ` has fixed points, `maxFixedPointStat n σ = (σ.fixedPointFinset.max' h).val + 1`. -/
theorem maxFixedPointStat_of_nonempty {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointFinset.Nonempty) :
    maxFixedPointStat n σ = (σ.fixedPointFinset.max' h).val + 1 := dite_eq_left h

/-- When `σ` has no fixed points, `maxFixedPointStat n σ = 0`. -/
theorem maxFixedPointStat_of_fixedPointCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointCount = 0) : maxFixedPointStat n σ = 0 :=
  dite_eq_right <| by
    rwa [Finset.nonempty_iff_ne_empty, not_not, ← Finset.card_eq_zero,
      ← Equiv.Perm.fixedPointCount_def]

/-- When `0 < σ.fixedPointCount`, `maxFixedPointStat n σ` equals the last `orderEmbOfFin`
entry plus `1`. -/
theorem maxFixedPointStat_eq_orderEmbOfFin_last {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 0 < σ.fixedPointCount) :
    maxFixedPointStat n σ =
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm
        ⟨σ.fixedPointCount - 1, Nat.sub_lt h zero_lt_one⟩).val + 1 := by
  have hne : σ.fixedPointFinset.Nonempty :=
    Finset.card_pos.mp ((Equiv.Perm.fixedPointCount_def σ).symm ▸ h)
  rw [maxFixedPointStat_of_nonempty hne,
    Finset.orderEmbOfFin_last (Equiv.Perm.fixedPointCount_def σ).symm h]

/-- Upper bound `maxFixedPointStat n σ ≤ n`. -/
theorem maxFixedPointStat_le (n : ℕ) (σ : Equiv.Perm (Fin n)) : maxFixedPointStat n σ ≤ n := by
  rw [maxFixedPointStat_def]; split_ifs with h
  · exact (σ.fixedPointFinset.max' h).isLt
  · exact Nat.zero_le n

/-- Discrete spacing `i` between the fixed points of `σ : Equiv.Perm (Fin n)` with endpoints
`0` and `n + 1` adjoined (`n + 1` when `σ.fixedPointCount = 0`). -/
def fixedPointSpacingNat (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i : Fin (σ.fixedPointCount + 1)) : ℕ :=
  (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
    (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
    (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.succ -
    (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
      (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.castSucc

/-- Definitional unfolding of `fixedPointSpacingNat`. -/
theorem fixedPointSpacingNat_def (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i : Fin (σ.fixedPointCount + 1)) :
    fixedPointSpacingNat n σ i =
      (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
        (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
        (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.succ -
        (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
          (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
          (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.castSucc := rfl

/-- When `σ` has no fixed points, the sole fixed-point spacing equals `n + 1`. -/
theorem fixedPointSpacingNat_of_fixedPointCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointCount = 0) (i : Fin (σ.fixedPointCount + 1)) :
    fixedPointSpacingNat n σ i = n + 1 := by
  rw [fixedPointSpacingNat_def]
  have hi0 : i.castSucc = (0 : Fin (σ.fixedPointCount + 2)) :=
    Fin.ext (by have := i.isLt; simp; omega)
  have hi1 : i = Fin.last σ.fixedPointCount := Fin.ext (by have := i.isLt; omega)
  rw [hi0, Fin.cons_zero, hi1, Fin.cons_succ, Fin.snoc_last, Nat.sub_zero]

/-- When `0 < σ.fixedPointCount`, the first spacing equals `minFixedPointStat n σ`. -/
theorem fixedPointSpacingNat_zero_of_pos {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 0 < σ.fixedPointCount) : fixedPointSpacingNat n σ 0 = minFixedPointStat n σ := by
  rw [fixedPointSpacingNat_def, minFixedPointStat_eq_orderEmbOfFin_zero h]
  have hs : (0 : Fin (σ.fixedPointCount + 1)).succ =
      (⟨0, h⟩ : Fin σ.fixedPointCount).castSucc.succ := Fin.ext rfl
  have hc : (0 : Fin (σ.fixedPointCount + 1)).castSucc = (0 : Fin (σ.fixedPointCount + 2)) :=
    Fin.ext rfl
  rw [hs, hc, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Nat.sub_zero]

/-- When `0 < σ.fixedPointCount`, the final spacing equals `n + 1 - maxFixedPointStat n σ`. -/
theorem fixedPointSpacingNat_last_of_pos {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : 0 < σ.fixedPointCount) :
    fixedPointSpacingNat n σ (Fin.last σ.fixedPointCount) = n + 1 - maxFixedPointStat n σ := by
  rw [fixedPointSpacingNat_def, maxFixedPointStat_eq_orderEmbOfFin_last h]
  have hcs : (Fin.last σ.fixedPointCount).castSucc =
      (⟨σ.fixedPointCount - 1, Nat.sub_lt h zero_lt_one⟩ : Fin σ.fixedPointCount).castSucc.succ :=
    Fin.ext (by simp; omega)
  rw [Fin.cons_succ, Fin.snoc_last, hcs, Fin.cons_succ, Fin.snoc_castSucc]

/-- For `σ.fixedPointCount = m + 1` and `j : Fin m`, the interior spacing at `j.castSucc.succ`
equals `p j.succ - p j.castSucc`. -/
theorem fixedPointSpacingNat_interior {n m : ℕ} {σ : Equiv.Perm (Fin n)}
    (hm : σ.fixedPointCount = m + 1) (j : Fin m) :
    fixedPointSpacingNat n σ (j.castSucc.succ.cast (by rw [hm])) =
      ((σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm
        (j.succ.cast hm.symm)).val + 1) -
      ((σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm
        (j.castSucc.cast hm.symm)).val + 1) := by
  rw [fixedPointSpacingNat_def]
  have hs : (j.castSucc.succ.cast (by rw [hm])).succ = (j.succ.cast hm.symm).castSucc.succ :=
    Fin.ext (by simp)
  have hc : (j.castSucc.succ.cast (by rw [hm])).castSucc =
      (j.castSucc.cast hm.symm).castSucc.succ := Fin.ext (by simp)
  rw [hs, hc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]

private lemma strictMono_cons_snoc_fixedPointPos (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    StrictMono (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
      (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) := by
  let p : Fin σ.fixedPointCount → ℕ := fun j ↦
    (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1
  have hp_mono : StrictMono p := fun a b hab ↦ Nat.succ_lt_succ
    ((σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm).strictMono hab)
  have hsnoc : StrictMono (Fin.snoc p (n + 1)) := by
    rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨hp_mono, fun j _ ↦ Nat.succ_lt_succ
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).isLt,
      fun j hj ↦ False.elim (not_le_of_gt (Fin.castSucc_lt_last j) hj)⟩
  rw [Fin.strictMono_cons]
  exact ⟨fun i ↦ by induction i using Fin.lastCases <;> simp, hsnoc⟩

/-- Real-cast bridge expressing `fixedPointSpacingNat` via `TauCeti.tupleSpacings 0 (n + 1)`. -/
theorem fixedPointSpacingNat_cast_eq_tupleSpacings (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i : Fin (σ.fixedPointCount + 1)) :
    (fixedPointSpacingNat n σ i : ℝ) =
      TauCeti.tupleSpacings 0 ((n + 1 : ℕ) : ℝ) (fun j : Fin σ.fixedPointCount ↦
        (((σ.fixedPointFinset.orderEmbOfFin
          (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 : ℕ) : ℝ)) i := by
  have hc_le : (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
      (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
      (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.castSucc ≤
      (Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
        (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
        (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) i.succ :=
    (strictMono_cons_snoc_fixedPointPos n σ (Fin.castSucc_lt_succ (i := i))).le
  have hcast (k : Fin (σ.fixedPointCount + 2)) :
      ((Fin.cons 0 (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
        (σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1)
        (n + 1)) : Fin (σ.fixedPointCount + 2) → ℕ) k : ℝ) =
        (Fin.cons (0 : ℝ) (Fin.snoc (fun j : Fin σ.fixedPointCount ↦
          (((σ.fixedPointFinset.orderEmbOfFin
            (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 : ℕ) : ℝ))
          ((n + 1 : ℕ) : ℝ)) : Fin (σ.fixedPointCount + 2) → ℝ) k := by
    induction k using Fin.cases with
    | zero => simp
    | succ k' => induction k' using Fin.lastCases <;> simp
  rw [fixedPointSpacingNat_def, Nat.cast_sub hc_le, hcast i.succ, hcast i.castSucc,
    TauCeti.tupleSpacings_apply]

/-- Normalized spacing bridge expressing `(fixedPointSpacingNat n σ i : ℝ) / n` via
`TauCeti.tupleSpacings 0 ((n + 1 : ℝ) / n)` on the normalized fixed-point positions. -/
theorem fixedPointSpacingNat_div_eq_tupleSpacings {n : ℕ} (_hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (i : Fin (σ.fixedPointCount + 1)) :
    (fixedPointSpacingNat n σ i : ℝ) / (n : ℝ) =
      TauCeti.tupleSpacings 0 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) (fun j : Fin σ.fixedPointCount ↦
        (((σ.fixedPointFinset.orderEmbOfFin
          (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 : ℕ) : ℝ) / (n : ℝ)) i := by
  let p : Fin σ.fixedPointCount → ℝ := fun j ↦
    (((σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 :
      ℕ) : ℝ)
  have hdiv (k : Fin (σ.fixedPointCount + 2)) :
      (Fin.cons (0 : ℝ) (Fin.snoc p ((n + 1 : ℕ) : ℝ)) :
          Fin (σ.fixedPointCount + 2) → ℝ) k / (n : ℝ) =
        (Fin.cons (0 : ℝ) (Fin.snoc (fun j ↦ p j / (n : ℝ)) (((n + 1 : ℕ) : ℝ) / (n : ℝ))) :
          Fin (σ.fixedPointCount + 2) → ℝ) k := by
    induction k using Fin.cases with
    | zero => simp
    | succ k' => induction k' using Fin.lastCases <;> simp
  rw [fixedPointSpacingNat_cast_eq_tupleSpacings, TauCeti.tupleSpacings_apply,
    TauCeti.tupleSpacings_apply, sub_div, hdiv i.succ, hdiv i.castSucc]

/-- Minimum fixed-point spacing $\delta_n(\sigma)$ (including extreme gaps). -/
def minFixedPointSpacing (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fixedPointSpacingNat n σ)

/-- Definitional unfolding of `minFixedPointSpacing`. -/
theorem minFixedPointSpacing_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    minFixedPointSpacing n σ = Finset.univ.inf' Finset.univ_nonempty (fixedPointSpacingNat n σ) :=
  rfl

/-- When `σ` has no fixed points, `minFixedPointSpacing n σ = n + 1`. -/
theorem minFixedPointSpacing_of_fixedPointCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointCount = 0) : minFixedPointSpacing n σ = n + 1 := by
  rw [minFixedPointSpacing_def]
  simp [funext fun i ↦ fixedPointSpacingNat_of_fixedPointCount_eq_zero h i]

/-- Normalized minimum discrete spacing expressed via `TauCeti.tupleSpacings`. -/
theorem minFixedPointSpacing_div_eq_inf' {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (minFixedPointSpacing n σ : ℝ) / (n : ℝ) =
      Finset.univ.inf' Finset.univ_nonempty
        (TauCeti.tupleSpacings 0 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) (fun j : Fin σ.fixedPointCount ↦
          (((σ.fixedPointFinset.orderEmbOfFin
            (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  have hmono : Monotone (fun m : ℕ ↦ (m : ℝ) / (n : ℝ)) := fun _ _ hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg n)
  rw [minFixedPointSpacing_def]
  exact (inf'_comp_monotone Finset.univ Finset.univ_nonempty (fixedPointSpacingNat n σ) hmono).trans
    (congrArg _ (funext fun i ↦ fixedPointSpacingNat_div_eq_tupleSpacings hn σ i))

/-- Maximum fixed-point spacing $\Delta_n(\sigma)$ (including extreme gaps). -/
def maxFixedPointSpacing (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fixedPointSpacingNat n σ)

/-- Definitional unfolding of `maxFixedPointSpacing`. -/
theorem maxFixedPointSpacing_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    maxFixedPointSpacing n σ = Finset.univ.sup' Finset.univ_nonempty (fixedPointSpacingNat n σ) :=
  rfl

/-- When `σ` has no fixed points, `maxFixedPointSpacing n σ = n + 1`. -/
theorem maxFixedPointSpacing_of_fixedPointCount_eq_zero {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ.fixedPointCount = 0) : maxFixedPointSpacing n σ = n + 1 := by
  rw [maxFixedPointSpacing_def]
  simp [funext fun i ↦ fixedPointSpacingNat_of_fixedPointCount_eq_zero h i]

/-- Normalized maximum discrete spacing expressed via `TauCeti.tupleSpacings`. -/
theorem maxFixedPointSpacing_div_eq_sup' {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (maxFixedPointSpacing n σ : ℝ) / (n : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (TauCeti.tupleSpacings 0 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) (fun j : Fin σ.fixedPointCount ↦
          (((σ.fixedPointFinset.orderEmbOfFin
            (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  have hmono : Monotone (fun m : ℕ ↦ (m : ℝ) / (n : ℝ)) := fun _ _ hab ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg n)
  rw [maxFixedPointSpacing_def]
  exact (sup'_comp_monotone Finset.univ Finset.univ_nonempty (fixedPointSpacingNat n σ) hmono).trans
    (congrArg _ (funext fun i ↦ fixedPointSpacingNat_div_eq_tupleSpacings hn σ i))

end DiscreteFixedPointStats

section LimitingFunctionals

/-- Coordinate projection `u ↦ u.1 0` on `CycleLevel 1`. -/
def cycleLevelOneCoord (u : CycleLevel 1) : ℝ := u.1 0

/-- Definitional unfolding of `cycleLevelOneCoord`. -/
theorem cycleLevelOneCoord_def (u : CycleLevel 1) : cycleLevelOneCoord u = u.1 0 := rfl

/-- `cycleLevelOneCoord` is continuous on `CycleLevel 1`. -/
@[fun_prop] theorem continuous_cycleLevelOneCoord : Continuous cycleLevelOneCoord :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- `cycleLevelOneCoord` is Borel measurable on `CycleLevel 1`. -/
@[fun_prop] theorem measurable_cycleLevelOneCoord : Measurable cycleLevelOneCoord :=
  continuous_cycleLevelOneCoord.measurable

/-- Every element `u : CycleLevel 1` has `cycleLevelOneCoord u ∈ Set.Icc 0 1`. -/
theorem cycleLevelOneCoord_mem_Icc (u : CycleLevel 1) :
    cycleLevelOneCoord u ∈ Set.Icc (0 : ℝ) 1 := ((mem_cycleLevelSet_iff one_pos u.1).mp u.2).1 0

/-- `cycleLevelOneCoord : CycleLevel 1 → ℝ` is injective. -/
theorem cycleLevelOneCoord_injective : Function.Injective cycleLevelOneCoord := fun _ _ huv ↦
  Subtype.ext (PiLp.ext fun j ↦ by rw [Subsingleton.elim j 0]; exact huv)

/-- Tuple `(m, M, δ, Δ)` extracted from a sorted list `l : List ℝ` of atom coordinates in `[0, 1]`,
returning `(1, 0, 1, 1)` when `l = []`. -/
def listSpacingsStats (l : List ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let m : ℝ := if h : 0 < l.length then l[0]'h else 1
  let M : ℝ := if h : 0 < l.length then l[l.length - 1]'(Nat.sub_lt h zero_lt_one) else 0
  let sp : Fin (l.length + 1) → ℝ := TauCeti.tupleSpacings 0 1 (fun j : Fin l.length ↦ l[j.1])
  (m, M, Finset.univ.inf' Finset.univ_nonempty sp, Finset.univ.sup' Finset.univ_nonempty sp)

/-- Definitional unfolding of `listSpacingsStats`. -/
theorem listSpacingsStats_def (l : List ℝ) :
    listSpacingsStats l =
      (if h : 0 < l.length then l[0]'h else 1,
        if h : 0 < l.length then l[l.length - 1]'(Nat.sub_lt h zero_lt_one) else 0,
        Finset.univ.inf' Finset.univ_nonempty
          (TauCeti.tupleSpacings 0 1 (fun j : Fin l.length ↦ l[j.1])),
        Finset.univ.sup' Finset.univ_nonempty
          (TauCeti.tupleSpacings 0 1 (fun j : Fin l.length ↦ l[j.1]))) := rfl

/-- Empty list yields `(1, 0, 1, 1)`. -/
@[simp] theorem listSpacingsStats_nil : listSpacingsStats [] = (1, 0, 1, 1) := by
  rw [listSpacingsStats_def]; simp [TauCeti.tupleSpacings_empty]

private lemma dist_listSpacingsStats_le {l₁ l₂ : List ℝ} (hlen : l₁.length = l₂.length) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hclose : ∀ (j : ℕ) (hj₁ : j < l₁.length) (hj₂ : j < l₂.length), |l₁[j]'hj₁ - l₂[j]'hj₂| ≤ ε) :
    dist (listSpacingsStats l₁) (listSpacingsStats l₂) ≤ 2 * ε := by
  rcases Nat.eq_zero_or_pos l₂.length with h0 | hpos
  · have h1 : l₁ = [] := List.eq_nil_iff_length_eq_zero.mpr (hlen.trans h0)
    have h2 : l₂ = [] := List.eq_nil_iff_length_eq_zero.mpr h0
    subst h1; subst h2; rw [dist_self]; positivity
  · have hpos₁ : 0 < l₁.length := hlen ▸ hpos
    rw [listSpacingsStats_def, listSpacingsStats_def]
    simp only [dite_eq_left hpos₁, dite_eq_left hpos, Prod.dist_eq, Real.dist_eq]
    have hm : |l₁[0]'hpos₁ - l₂[0]'hpos| ≤ 2 * ε := (hclose 0 hpos₁ hpos).trans (by linarith)
    have hM : |l₁[l₁.length - 1]'(Nat.sub_lt hpos₁ zero_lt_one) -
        l₂[l₂.length - 1]'(Nat.sub_lt hpos zero_lt_one)| ≤ 2 * ε := by
      have hidx : l₁.length - 1 = l₂.length - 1 := by omega
      simpa only [hidx] using (hclose (l₁.length - 1) (Nat.sub_lt hpos₁ zero_lt_one)
        (by omega)).trans (by linarith)
    let x₁ : Fin l₁.length → ℝ := fun j ↦ l₁[j.1]
    let x₂ : Fin l₁.length → ℝ := fun j ↦ l₂[j.1]'(hlen ▸ j.isLt)
    have hx₂ : (fun j : Fin l₂.length ↦ l₂[j.1]) = fun j : Fin l₂.length ↦ x₂ (j.cast hlen.symm) :=
      rfl
    have hsp_close (i : Fin (l₁.length + 1)) :
        |TauCeti.tupleSpacings 0 1 x₁ i - TauCeti.tupleSpacings 0 1 x₂ i| ≤ 2 * ε := by
      let c₁ : Fin (l₁.length + 2) → ℝ := Fin.cons (0 : ℝ) (Fin.snoc x₁ 1)
      let c₂ : Fin (l₁.length + 2) → ℝ := Fin.cons (0 : ℝ) (Fin.snoc x₂ 1)
      have hcoord (t : Fin (l₁.length + 2)) : |c₁ t - c₂ t| ≤ ε := by
        induction t using Fin.cases with
        | zero => simp [c₁, c₂, hε]
        | succ t' => induction t' using Fin.lastCases with
          | last => simp [c₁, c₂, hε]
          | cast j => simpa [c₁, c₂, x₁, x₂] using hclose j.1 j.isLt (hlen ▸ j.isLt)
      rw [TauCeti.tupleSpacings_apply, TauCeti.tupleSpacings_apply]
      change |(c₁ i.succ - c₁ i.castSucc) - (c₂ i.succ - c₂ i.castSucc)| ≤ 2 * ε
      calc |(c₁ i.succ - c₁ i.castSucc) - (c₂ i.succ - c₂ i.castSucc)|
          = |(c₁ i.succ - c₂ i.succ) - (c₁ i.castSucc - c₂ i.castSucc)| := by ring_nf
        _ ≤ |c₁ i.succ - c₂ i.succ| + |c₁ i.castSucc - c₂ i.castSucc| := abs_sub _ _
        _ ≤ ε + ε := add_le_add (hcoord i.succ) (hcoord i.castSucc)
        _ = 2 * ε := by ring
    rw [hx₂, inf'_tupleSpacings_cast hlen 0 1 x₂, sup'_tupleSpacings_cast hlen 0 1 x₂]
    exact max_le hm (max_le hM (max_le
      (abs_inf'_sub_inf'_le _ _ hsp_close) (abs_sup'_sub_sup'_le _ _ hsp_close)))

/-- Continuity of `ν ↦ listSpacingsStats (ν.atomsList cycleLevelOneCoord)` on
`IntegerPointMeasure (CycleLevel 1)` via sorted-atom continuity. -/
@[fun_prop] theorem continuous_listSpacingsStats_atomsList :
    Continuous (fun ν : IntegerPointMeasure (CycleLevel 1) ↦
      listSpacingsStats (ν.atomsList cycleLevelOneCoord)) := by
  refine IntegerPointMeasure.continuous_comp_atomsList continuous_cycleLevelOneCoord
    fun _ _ _ hV ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨r / 4, by positivity, fun _ _ hlen hclose ↦
    hball ((dist_listSpacingsStats_le hlen (by positivity) hclose).trans_lt (by linarith))⟩

/-- Limiting joint fixed-point statistics `(m, M, δ, Δ)` on `LocallyFiniteMeasure CycleSpace`. -/
def fixedPointStatsLimit (μ : LocallyFiniteMeasure CycleSpace) : ℝ × ℝ × ℝ × ℝ :=
  listSpacingsStats
    ((toIntegerPointMeasure (restrictCycleLevel 1 one_pos μ)).atomsList cycleLevelOneCoord)

/-- Definitional unfolding of `fixedPointStatsLimit`. -/
theorem fixedPointStatsLimit_def (μ : LocallyFiniteMeasure CycleSpace) :
    fixedPointStatsLimit μ = listSpacingsStats
      ((toIntegerPointMeasure (restrictCycleLevel 1 one_pos μ)).atomsList cycleLevelOneCoord) :=
  rfl

/-- Limiting minimum fixed point $m(\mu)$. -/
def minFixedPointLimit (μ : LocallyFiniteMeasure CycleSpace) : ℝ := (fixedPointStatsLimit μ).1
/-- Definitional unfolding of `minFixedPointLimit`. -/
theorem minFixedPointLimit_def (μ : LocallyFiniteMeasure CycleSpace) :
    minFixedPointLimit μ = (fixedPointStatsLimit μ).1 := rfl
/-- Limiting maximum fixed point $M(\mu)$. -/
def maxFixedPointLimit (μ : LocallyFiniteMeasure CycleSpace) : ℝ := (fixedPointStatsLimit μ).2.1
/-- Definitional unfolding of `maxFixedPointLimit`. -/
theorem maxFixedPointLimit_def (μ : LocallyFiniteMeasure CycleSpace) :
    maxFixedPointLimit μ = (fixedPointStatsLimit μ).2.1 := rfl
/-- Limiting minimum fixed-point spacing $\delta(\mu)$. -/
def minFixedPointSpacingLimit (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  (fixedPointStatsLimit μ).2.2.1
/-- Definitional unfolding of `minFixedPointSpacingLimit`. -/
theorem minFixedPointSpacingLimit_def (μ : LocallyFiniteMeasure CycleSpace) :
    minFixedPointSpacingLimit μ = (fixedPointStatsLimit μ).2.2.1 := rfl
/-- Limiting maximum fixed-point spacing $\Delta(\mu)$. -/
def maxFixedPointSpacingLimit (μ : LocallyFiniteMeasure CycleSpace) : ℝ :=
  (fixedPointStatsLimit μ).2.2.2
/-- Definitional unfolding of `maxFixedPointSpacingLimit`. -/
theorem maxFixedPointSpacingLimit_def (μ : LocallyFiniteMeasure CycleSpace) :
    maxFixedPointSpacingLimit μ = (fixedPointStatsLimit μ).2.2.2 := rfl

/-- Measurability of `fixedPointStatsLimit`. -/
@[fun_prop] theorem measurable_fixedPointStatsLimit : Measurable fixedPointStatsLimit :=
  continuous_listSpacingsStats_atomsList.measurable.comp
    (measurable_toIntegerPointMeasure.comp (measurable_restrictCycleLevel 1 one_pos))
/-- Measurability of `minFixedPointLimit`. -/
@[fun_prop] theorem measurable_minFixedPointLimit : Measurable minFixedPointLimit :=
  measurable_fst.comp measurable_fixedPointStatsLimit
/-- Measurability of `maxFixedPointLimit`. -/
@[fun_prop] theorem measurable_maxFixedPointLimit : Measurable maxFixedPointLimit :=
  measurable_fst.comp (measurable_snd.comp measurable_fixedPointStatsLimit)
/-- Measurability of `minFixedPointSpacingLimit`. -/
@[fun_prop] theorem measurable_minFixedPointSpacingLimit : Measurable minFixedPointSpacingLimit :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fixedPointStatsLimit))
/-- Measurability of `maxFixedPointSpacingLimit`. -/
@[fun_prop] theorem measurable_maxFixedPointSpacingLimit : Measurable maxFixedPointSpacingLimit :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fixedPointStatsLimit))

/-- `minFixedPointLimit μ` always takes values in `[0, 1]`. -/
theorem minFixedPointLimit_mem_Icc (μ : LocallyFiniteMeasure CycleSpace) :
    minFixedPointLimit μ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minFixedPointLimit_def, fixedPointStatsLimit_def, listSpacingsStats_def]
  dsimp only; split_ifs with h
  · obtain ⟨u, _, hu⟩ := ((toIntegerPointMeasure _).mem_atomsList_iff cycleLevelOneCoord _).mp
      (List.getElem_mem h)
    exact hu ▸ cycleLevelOneCoord_mem_Icc u
  · exact ⟨zero_le_one, le_rfl⟩

/-- `maxFixedPointLimit μ` always takes values in `[0, 1]`. -/
theorem maxFixedPointLimit_mem_Icc (μ : LocallyFiniteMeasure CycleSpace) :
    maxFixedPointLimit μ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [maxFixedPointLimit_def, fixedPointStatsLimit_def, listSpacingsStats_def]
  dsimp only; split_ifs with h
  · obtain ⟨u, _, hu⟩ := ((toIntegerPointMeasure _).mem_atomsList_iff cycleLevelOneCoord _).mp
      (List.getElem_mem (Nat.sub_lt h zero_lt_one))
    exact hu ▸ cycleLevelOneCoord_mem_Icc u
  · exact ⟨le_rfl, zero_le_one⟩

end LimitingFunctionals

section MetricSlutskyAndJointConvergence

private lemma mem_canonCycleTuples_one_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (tup : Fin 1 → Fin n) :
    tup ∈ canonCycleTuples σ one_pos ↔ tup 0 ∈ σ.fixedPointFinset := by
  rw [mem_canonCycleTuples_iff σ one_pos, isCanonCycleTuple_def,
    isCycleTuple_def, Equiv.Perm.mem_fixedPointFinset_iff]
  constructor
  · rintro ⟨⟨_, hstep⟩, _⟩
    simpa [Subsingleton.elim (finSuccMod one_pos 0) 0] using hstep 0
  · intro hfix
    refine ⟨⟨fun a b _ ↦ Subsingleton.elim a b, fun a ↦ ?_⟩, fun a ↦ ?_⟩
    · rw [Subsingleton.elim a 0, Subsingleton.elim (finSuccMod one_pos 0) 0]; exact hfix
    · simp only [Subsingleton.elim a 0]; exact le_rfl

/-- Sorted atom coordinates of `cycleLevelIntPointMeasure n 1 one_pos σ` match the normalized
fixed points `((emb j).val + 1) / n` in increasing order. -/
theorem atomsList_cycleLevelIntPointMeasure_one {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    (cycleLevelIntPointMeasure n 1 one_pos σ).atomsList cycleLevelOneCoord =
      List.ofFn (fun j : Fin σ.fixedPointCount ↦
        (((σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm j).val + 1 :
          ℕ) : ℝ) / (n : ℝ)) := by
  let emb := σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm
  let f : Fin σ.fixedPointCount → ℝ := fun j ↦ (((emb j).val + 1 : ℕ) : ℝ) / (n : ℝ)
  have hf_mono : Monotone f := fun a b hab ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (emb.monotone hab))
      (Nat.cast_nonneg n)
  have hpair₂ : (List.ofFn f).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    by simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
       exact hf_mono (Fin.mk_le_mk.mpr hij.le)
  refine List.Perm.eq_of_pairwise' (IntegerPointMeasure.pairwise_atomsList _ _) hpair₂ ?_
  rw [← Multiset.coe_eq_coe, atomsList_cycleLevelIntPointMeasure hn one_pos σ cycleLevelOneCoord,
    Multiset.sort_eq, List.ofFn_eq_map, ← Multiset.map_coe]
  have hmap_ms : ((List.finRange σ.fixedPointCount : List (Fin σ.fixedPointCount)) :
      Multiset (Fin σ.fixedPointCount)).map emb = σ.fixedPointFinset.val := by
    rw [Multiset.map_coe, Finset.listMap_orderEmbOfFin_finRange, Finset.sort_eq]
  let gEmb : (canonCycleTuples σ one_pos) ↪ Fin n := ⟨fun tup ↦ tup.1 0, fun a b hab ↦
    Subtype.ext (funext fun k ↦ by rw [Subsingleton.elim k 0]; exact hab)⟩
  have hbij : (canonCycleTuples σ one_pos).attach.map gEmb = σ.fixedPointFinset := by
    ext x
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      mem_canonCycleTuples_one_iff]
    refine ⟨?_, fun hx ↦ ⟨fun _ ↦ x, hx, rfl⟩⟩; rintro ⟨_, h, hx⟩; exact hx ▸ h
  have hLHS_ms : ((canonCycleTuples σ one_pos).attach.val.map fun tup ↦
        cycleLevelOneCoord (normCyclePoint n hn one_pos tup.1
          ((mem_canonCycleTuples_iff σ one_pos tup.1).mp tup.2).2)) =
      σ.fixedPointFinset.val.map (fun x : Fin n ↦ (((x.val + 1 : ℕ) : ℝ) / (n : ℝ))) := by
    rw [← hbij, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun tup _ ↦ rfl
  rw [hLHS_ms, show ((List.finRange σ.fixedPointCount : List (Fin σ.fixedPointCount)) :
        Multiset (Fin σ.fixedPointCount)).map f =
      ((List.finRange σ.fixedPointCount : List (Fin σ.fixedPointCount)) :
        Multiset (Fin σ.fixedPointCount)).map
        ((fun x : Fin n ↦ (((x.val + 1 : ℕ) : ℝ) / (n : ℝ))) ∘ emb) from rfl,
    ← Multiset.map_map, hmap_ms]

/-- Metric bound for fixed-point statistics: for every `0 < n` and `σ : Equiv.Perm (Fin n)`, the
discrete normalized tuple `(m_n / n, M_n / n, δ_n / n, Δ_n / n)` differs from
`listSpacingsStats ((cycleLevelIntPointMeasure n 1 one_pos σ).atomsList cycleLevelOneCoord)` by at
most `1 / n` in `ℝ × ℝ × ℝ × ℝ`. -/
theorem dist_fixedPointStats_le_inv {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    dist ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
        (minFixedPointSpacing n σ : ℝ) / (n : ℝ), (maxFixedPointSpacing n σ : ℝ) / (n : ℝ))
      (listSpacingsStats
        ((cycleLevelIntPointMeasure n 1 one_pos σ).atomsList cycleLevelOneCoord)) ≤
      1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let emb := σ.fixedPointFinset.orderEmbOfFin (Equiv.Perm.fixedPointCount_def σ).symm
  let q : Fin σ.fixedPointCount → ℝ := fun j ↦ (((emb j).val + 1 : ℕ) : ℝ) / (n : ℝ)
  let l := (cycleLevelIntPointMeasure n 1 one_pos σ).atomsList cycleLevelOneCoord
  have hl_eq : l = List.ofFn q := atomsList_cycleLevelIntPointMeasure_one hn σ
  have hlen : l.length = σ.fixedPointCount := by rw [hl_eq, List.length_ofFn]
  have hget (j : Fin l.length) : l[j.1] = q (j.cast hlen) := by
    simp only [hl_eq, List.getElem_ofFn]; rfl
  have hfun : (fun j : Fin l.length ↦ l[j.1]) = fun j : Fin l.length ↦ q (j.cast hlen) :=
    funext hget
  have hsp_diff (i : Fin (σ.fixedPointCount + 1)) :
      |TauCeti.tupleSpacings 0 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) q i -
          TauCeti.tupleSpacings 0 1 q i| ≤ 1 / (n : ℝ) := by
    let c₁ : Fin (σ.fixedPointCount + 2) → ℝ :=
      Fin.cons (0 : ℝ) (Fin.snoc q (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
    let c₂ : Fin (σ.fixedPointCount + 2) → ℝ := Fin.cons (0 : ℝ) (Fin.snoc q 1)
    have hcons (k : Fin (σ.fixedPointCount + 2)) :
        c₁ k - c₂ k = if k = Fin.last (σ.fixedPointCount + 1) then 1 / (n : ℝ) else 0 := by
      induction k using Fin.cases with
      | zero => simp [c₁, c₂]
      | succ k' => induction k' using Fin.lastCases with
        | last =>
          dsimp only [c₁, c₂]
          rw [Fin.cons_succ, Fin.cons_succ, Fin.snoc_last, Fin.snoc_last,
            ite_eq_left (Fin.succ_last σ.fixedPointCount)]
          push_cast; field_simp [hn_pos.ne']; ring
        | cast j =>
          dsimp only [c₁, c₂]
          have hne : j.castSucc.succ ≠ Fin.last (σ.fixedPointCount + 1) := by
            rw [← Fin.succ_last]; exact Fin.succ_inj.ne.mpr (Fin.castSucc_lt_last j).ne
          rw [Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, sub_self,
            ite_eq_right hne]
    rw [TauCeti.tupleSpacings_apply, TauCeti.tupleSpacings_apply]
    change |(c₁ i.succ - c₁ i.castSucc) - (c₂ i.succ - c₂ i.castSucc)| ≤ 1 / (n : ℝ)
    rw [show (c₁ i.succ - c₁ i.castSucc) - (c₂ i.succ - c₂ i.castSucc) =
        (c₁ i.succ - c₂ i.succ) - (c₁ i.castSucc - c₂ i.castSucc) by ring,
      hcons i.succ, hcons i.castSucc, ite_eq_right (Fin.castSucc_lt_last i).ne, sub_zero]
    split_ifs <;> simp [hn_pos.le]
  have hδ : |(minFixedPointSpacing n σ : ℝ) / (n : ℝ) -
      (listSpacingsStats l).2.2.1| ≤ 1 / (n : ℝ) := by
    rw [listSpacingsStats_def, hfun, inf'_tupleSpacings_cast hlen.symm 0 1 q,
      minFixedPointSpacing_div_eq_inf' hn σ]
    exact abs_inf'_sub_inf'_le _ _ hsp_diff
  have hΔ : |(maxFixedPointSpacing n σ : ℝ) / (n : ℝ) -
      (listSpacingsStats l).2.2.2| ≤ 1 / (n : ℝ) := by
    rw [listSpacingsStats_def, hfun, sup'_tupleSpacings_cast hlen.symm 0 1 q,
      maxFixedPointSpacing_div_eq_sup' hn σ]
    exact abs_sup'_sub_sup'_le _ _ hsp_diff
  have hmM : |(minFixedPointStat n σ : ℝ) / (n : ℝ) - (listSpacingsStats l).1| ≤ 1 / (n : ℝ) ∧
      |(maxFixedPointStat n σ : ℝ) / (n : ℝ) - (listSpacingsStats l).2.1| ≤ 1 / (n : ℝ) := by
    rcases Nat.eq_zero_or_pos σ.fixedPointCount with h0 | hpos
    · have hl_nil : l = [] := List.eq_nil_iff_length_eq_zero.mpr (hlen.trans h0)
      rw [hl_nil, listSpacingsStats_nil, minFixedPointStat_of_fixedPointCount_eq_zero h0,
        maxFixedPointStat_of_fixedPointCount_eq_zero h0]
      exact ⟨by rw [show ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) by
        push_cast; field_simp [hn_pos.ne']; ring, abs_of_nonneg (by positivity)],
        by simp [hn_pos.le]⟩
    · have hl_pos : 0 < l.length := hlen ▸ hpos
      rw [listSpacingsStats_def, dite_eq_left hl_pos, dite_eq_left hl_pos,
        minFixedPointStat_eq_orderEmbOfFin_zero hpos,
        maxFixedPointStat_eq_orderEmbOfFin_last hpos]
      have h0_eq : l[0]'hl_pos = q ⟨0, hpos⟩ := by simpa [Fin.cast] using hget ⟨0, hl_pos⟩
      have hl_eq' : l[l.length - 1]'(Nat.sub_lt hl_pos zero_lt_one) =
          q ⟨σ.fixedPointCount - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
        simpa [hlen] using hget ⟨l.length - 1, Nat.sub_lt hl_pos zero_lt_one⟩
      rw [h0_eq, hl_eq']
      simp only [q, emb, sub_self, abs_zero]
      exact ⟨by positivity, by positivity⟩
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.dist_eq]
  exact max_le hmM.1 (max_le hmM.2 (max_le hδ hΔ))

/-- Under `CycleWeightStable θ`,
`(m_n / n, M_n / n, δ_n / n, Δ_n / n) → (m, M, δ, Δ)` in distribution along
`Filter.comap Subtype.val atTop`. -/
theorem tendstoInDistribution_fixedPointStats {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ) :
    TendstoInDistribution
      (fun (n : {k : ℕ // 0 < cycleWeightNorm θ k}) (σ : Equiv.Perm (Fin n.1)) ↦
        ((minFixedPointStat n.1 σ : ℝ) / (n.1 : ℝ), (maxFixedPointStat n.1 σ : ℝ) / (n.1 : ℝ),
          (minFixedPointSpacing n.1 σ : ℝ) / (n.1 : ℝ),
          (maxFixedPointSpacing n.1 σ : ℝ) / (n.1 : ℝ)))
      (Filter.comap Subtype.val atTop) fixedPointStatsLimit
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) := by
  have hlim := (tendstoInDistribution_cycleLevelPointMeasure_integer hθ one_pos).continuous_comp
    continuous_listSpacingsStats_atomsList
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hlim
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' (Filter.eventually_comap.mpr ?_)
  filter_upwards [eventually_ge_atTop (Nat.ceil (1 / ε) + 1)] with m hm ⟨n, hn⟩ hmn
  dsimp only at hmn; subst hmn
  have hn_pos : 0 < n := by omega
  have hlt : 1 / (n : ℝ) < ε := by
    have hn_gt : 1 / ε < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast (by omega : Nat.ceil (1 / ε) < n))
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]; rwa [div_lt_iff₀ hε, mul_comm] at hn_gt
  dsimp only [Function.comp_apply]
  have hemp : {σ : Equiv.Perm (Fin n) | ε ≤
      dist ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
        (minFixedPointSpacing n σ : ℝ) / (n : ℝ), (maxFixedPointSpacing n σ : ℝ) / (n : ℝ))
        (listSpacingsStats
          ((cycleLevelIntPointMeasure n 1 one_pos σ).atomsList cycleLevelOneCoord))} = ∅ := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact (dist_fixedPointStats_le_inv hn_pos σ).trans_lt hlt
  change 0 = (cycleWeightedProbMeasure θ n hn : Measure (Equiv.Perm (Fin n))).real _
  rw [hemp, measureReal_empty]

/-- Direct $\mathbb{N}$-indexed joint convergence of `(m_n / n, M_n / n, δ_n / n, Δ_n / n)` when
every normalization `cycleWeightNorm θ n` is strictly positive. -/
theorem tendstoInDistribution_fixedPointStats_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
          (minFixedPointSpacing n σ : ℝ) / (n : ℝ),
          (maxFixedPointSpacing n σ : ℝ) / (n : ℝ)))
      atTop fixedPointStatsLimit
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_fixedPointStats hθ).comp_tendsto ((tendsto_comap_iff (f := fun n : ℕ ↦
    (⟨n, hpos n⟩ : {k : ℕ // 0 < cycleWeightNorm θ k}))).mpr tendsto_id)

/-- Uniform random permutation specialization of joint fixed-point limit convergence. -/
theorem tendstoInDistribution_fixedPointStats_uniform :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
          (minFixedPointSpacing n σ : ℝ) / (n : ℝ),
          (maxFixedPointSpacing n σ : ℝ) / (n : ℝ)))
      atTop fixedPointStatsLimit (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable _ := Measurable.of_discrete.aemeasurable
  aemeasurable_limit := measurable_fixedPointStatsLimit.aemeasurable
  tendsto := by
    have h := (tendstoInDistribution_fixedPointStats_nat cycleWeightStable_const_one
      (fun n ↦ by simp)).tendsto
    simpa only [toMeasure_cycleWeightedProbMeasure, cycleWeightedMeasure_const_one]
      using h

/-- Ewens random permutation specialization (`0 < c`) of joint fixed-point limit convergence. -/
theorem tendstoInDistribution_fixedPointStats_ewens {c : ℝ≥0} (hc : 0 < c) :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
          (minFixedPointSpacing n σ : ℝ) / (n : ℝ),
          (maxFixedPointSpacing n σ : ℝ) / (n : ℝ)))
      atTop fixedPointStatsLimit
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_fixedPointStats_nat (cycleWeightStable_ewens hc).2
    (cycleWeightStable_ewens hc).1

/-- Fixed-point tilted (`θ 1 = 2, θ (k ≥ 2) = 1`) specialization of joint fixed-point limit
convergence. -/
theorem tendstoInDistribution_fixedPointStats_tilted_fixedPoints :
    TendstoInDistribution
      (fun (n : ℕ) (σ : Equiv.Perm (Fin n)) ↦
        ((minFixedPointStat n σ : ℝ) / (n : ℝ), (maxFixedPointStat n σ : ℝ) / (n : ℝ),
          (minFixedPointSpacing n σ : ℝ) / (n : ℝ),
          (maxFixedPointSpacing n σ : ℝ) / (n : ℝ)))
      atTop fixedPointStatsLimit
      (fun n ↦ (cycleWeightedProbMeasure (fun k ↦ if k = 1 then 2 else 1) n
        (cycleWeightStable_tilted_fixedPoints.1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun k ↦ if k = 1 then 2 else 1) :
        Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_fixedPointStats_nat cycleWeightStable_tilted_fixedPoints.2
    cycleWeightStable_tilted_fixedPoints.1

end MetricSlutskyAndJointConvergence


end Papers.arxiv_2309_10721
