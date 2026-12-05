module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import Papers.arxiv_2302_00760.Isoperimetry
public import Papers.arxiv_2302_00760.WalkMeasures

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function

/-!
# Majorization, Concave Envelope, and Single-Step Lazy Walk Preservation

Formalizes Section 3 (`thm:conc`, `prop:q*`, `thm:moreCenterWithT2`, and the $\gamma$-lazy
extension remark) of Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`).

## Main declarations

* `Papers.arxiv_2302_00760.thm_conc`: Hardy–Littlewood–Pólya / Karamata concave majorization
  inequality.
* `Papers.arxiv_2302_00760.topMass_discrete_concave`,
  `Papers.arxiv_2302_00760.topMass_majorized_sum_le`,
  `Papers.arxiv_2302_00760.topMass_quasiBall_eq_of_isGreedilyArranged`.
* `Papers.arxiv_2302_00760.prop_qstar`: multiplicity level-set inequality
  $\sum_{i=1}^{d+1} q^*(k_i) \le \sum_{i=1}^{d+1} q^*(m_i)$.
* `Papers.arxiv_2302_00760.sum_toReal_stepDist_lazyStep`,
  `Papers.arxiv_2302_00760.sum_toReal_stepDist_gammaLazyStep`.
* `Papers.arxiv_2302_00760.thm_moreCenterWithT2`: one-step preservation of greedy arrangement
  and majorization under the lazy random walk.
* `Papers.arxiv_2302_00760.thm_moreCenterWithT2_gamma`: extension to $\gamma$-lazy walks
  for $\gamma \ge \frac{1}{d+1}$ (Section 3 Remark).

## Source correspondence

* `permuted-RW-20.tex`:
  * `\label{thm:conc}` (lines 491–495): `thm_conc`.
  * `\label{prop:q*}` (lines 478–483, 499–503): `prop_qstar`.
  * `\label{thm:moreCenterWithT2}` (lines 186–190, 533–553): `thm_moreCenterWithT2`.
  * Section 3 Remark (lines 568–580): `thm_moreCenterWithT2_gamma`.

## Formalization Notes

None for the theorem statements. (In `permuted-RW-20.tex` line 571, the convex combination
between $q$ and $q'_\delta$ omits the normalization $(1 - \delta)^{-1} = \frac{d+1}{d}$; the
correct weights are $a = \frac{\gamma - \delta}{1 - \delta}$ and $1 - a = \frac{1 - \gamma}{1 -
\delta}$.)
-/

public section

open scoped ENNReal BigOperators
open Finset SimpleGraph

namespace Papers.arxiv_2302_00760

section MajorizationAndConcaveEnvelope

/-- **Hardy–Littlewood–Pólya / Karamata majorization inequality** (`thm:conc`, L491–495): if
`f` is concave on a set `I : Set ℝ` and `ν ≺ μ` (`TauCeti.MajorizedBy ν μ`) with values in `I`,
then `∑ i, f (μ i) ≤ ∑ i, f (ν i)`. -/
theorem thm_conc {t : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) {μ ν : Fin t → ℝ}
    (hμ_mem : ∀ i, μ i ∈ I) (hdom : TauCeti.MajorizedBy ν μ) :
    ∑ i, f (μ i) ≤ ∑ i, f (ν i) :=
  hdom.sum_comp_ge_of_concaveOn hf hμ_mem

private lemma exists_subset_topMass_eq {V : Type*} [Infinite V] (p : PMF V) (n : ℕ)
    {B : Finset V} (hnB : n ≤ B.card) (hBsum : ∑ v ∈ B, (p v).toReal = topMass p B.card) :
    ∃ A : Finset V, A ⊆ B ∧ A.card = n ∧ ∑ v ∈ A, (p v).toReal = topMass p n := by
  classical
  obtain ⟨A₀, hA₀_card, hA₀_sum⟩ := exists_finset_card_eq_sum_eq_topMass p n
  suffices h : ∀ k : ℕ, ∀ A : Finset V, A.card = n → (A \ B).card = k →
      ∑ v ∈ A, (p v).toReal = topMass p n →
      ∃ A' : Finset V, A' ⊆ B ∧ A'.card = n ∧ ∑ v ∈ A', (p v).toReal = topMass p n from
    h (A₀ \ B).card A₀ hA₀_card rfl hA₀_sum
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A hAc hk hAsum
    by_cases hAB : A ⊆ B
    · exact ⟨A, hAB, hAc, hAsum⟩
    · obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hAB
      have hBA_ne : (B \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hem
        have hBA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hem
        have hcard_le : B.card ≤ A.card := Finset.card_le_card hBA
        have hss : A ∩ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun h ↦ hxB (Finset.mem_inter.mp (h ▸ hxA)).2⟩
        have hlt := Finset.card_lt_card hss
        rw [Finset.inter_eq_right.mpr hBA] at hlt
        omega
      obtain ⟨y, hy⟩ := hBA_ne
      obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.mp hy
      let B' : Finset V := insert x (B.erase y)
      have hx_nmem_B : x ∉ B.erase y := fun h ↦ hxB (Finset.mem_of_mem_erase h)
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨y, hyB⟩
      have hB'_card : B'.card = B.card := by
        rw [Finset.card_insert_of_notMem hx_nmem_B, Finset.card_erase_of_mem hyB]
        omega
      have hB'_le : ∑ v ∈ B', (p v).toReal ≤ ∑ v ∈ B, (p v).toReal := by
        rw [hBsum, ← hB'_card]
        exact sum_toReal_le_topMass p B'
      have hpx_le_py : (p x).toReal ≤ (p y).toReal := by
        have hsum_B' : ∑ v ∈ B', (p v).toReal = (p x).toReal + ∑ v ∈ B.erase y, (p v).toReal :=
          Finset.sum_insert hx_nmem_B
        have hsum_B : ∑ v ∈ B, (p v).toReal = (p y).toReal + ∑ v ∈ B.erase y, (p v).toReal :=
          (Finset.add_sum_erase B (fun v ↦ (p v).toReal) hyB).symm
        linarith
      let A' : Finset V := insert y (A.erase x)
      have hy_nmem_A : y ∉ A.erase x := fun h ↦ hyA (Finset.mem_of_mem_erase h)
      have hApos : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
      have hA'_card : A'.card = n := by
        rw [Finset.card_insert_of_notMem hy_nmem_A, Finset.card_erase_of_mem hxA, hAc]
        omega
      have hA'_sum : ∑ v ∈ A', (p v).toReal = topMass p n := by
        have hsum_A' : ∑ v ∈ A', (p v).toReal = (p y).toReal + ∑ v ∈ A.erase x, (p v).toReal :=
          Finset.sum_insert hy_nmem_A
        have hsum_A : ∑ v ∈ A, (p v).toReal = (p x).toReal + ∑ v ∈ A.erase x, (p v).toReal :=
          (Finset.add_sum_erase A (fun v ↦ (p v).toReal) hxA).symm
        have hle := hA'_card ▸ sum_toReal_le_topMass p A'
        have hge : topMass p n ≤ ∑ v ∈ A', (p v).toReal := by linarith
        exact le_antisymm hle hge
      have hsub : A' \ B ⊆ (A \ B).erase x := by
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_insert] at hz
        rw [Finset.mem_erase, Finset.mem_sdiff]
        rcases hz.1 with rfl | hz'
        · exact absurd hyB hz.2
        · exact ⟨(Finset.mem_erase.mp hz').1, (Finset.mem_erase.mp hz').2, hz.2⟩
      have hlt_k : (A' \ B).card < k := by
        rw [← hk]
        exact (Finset.card_le_card hsub).trans_lt
          (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩))
      exact ih (A' \ B).card hlt_k A' hA'_card rfl hA'_sum

/-- Discrete concavity of `topMass p` on `ℕ`:
`topMass p n + topMass p (n + 2) ≤ 2 * topMass p (n + 1)`. -/
theorem topMass_discrete_concave {V : Type*} [Infinite V] (p : PMF V) (n : ℕ) :
    topMass p n + topMass p (n + 2) ≤ 2 * topMass p (n + 1) := by
  classical
  obtain ⟨B, hBc, hBsum⟩ := exists_finset_card_eq_sum_eq_topMass p (n + 2)
  obtain ⟨A, hAB, hAc, hAsum⟩ :=
    exists_subset_topMass_eq p n (by omega : n ≤ B.card) (hBc ▸ hBsum)
  have hdiff_card : (B \ A).card = 2 := by
    rw [Finset.card_sdiff_of_subset hAB, hBc, hAc]; omega
  obtain ⟨x, y, hxy, hBA_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have hx_mem_BA : x ∈ B \ A := by rw [hBA_eq]; exact Finset.mem_insert_self x _
  have hy_mem_BA : y ∈ B \ A := by rw [hBA_eq]; simp
  have hxB : x ∈ B := (Finset.mem_sdiff.mp hx_mem_BA).1
  have hyB : y ∈ B := (Finset.mem_sdiff.mp hy_mem_BA).1
  have hx_nmem_A : x ∉ A := (Finset.mem_sdiff.mp hx_mem_BA).2
  have hy_nmem_A : y ∉ A := (Finset.mem_sdiff.mp hy_mem_BA).2
  have hB_eq : B = insert x (insert y A) := by
    ext v
    simp only [Finset.mem_insert]
    constructor
    · intro hvB
      by_cases hvA : v ∈ A
      · exact Or.inr (Or.inr hvA)
      · have hv_diff : v ∈ ({x, y} : Finset V) := by
          rw [← hBA_eq]; exact Finset.mem_sdiff.mpr ⟨hvB, hvA⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_diff
        tauto
    · rintro (rfl | rfl | hvA)
      · exact hxB
      · exact hyB
      · exact hAB hvA
  have hx_nmem_ins : x ∉ insert y A := by simp [hxy, hx_nmem_A]
  have hB_sum_eq : topMass p (n + 2) = (p x).toReal + (p y).toReal + topMass p n := by
    rw [← hBsum, hB_eq, Finset.sum_insert hx_nmem_ins, Finset.sum_insert hy_nmem_A, hAsum]
    ring
  have hcx : (insert x A).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hx_nmem_A, hAc]
  have hcy : (insert y A).card = n + 1 := by
    rw [Finset.card_insert_of_notMem hy_nmem_A, hAc]
  have hle_x : (p x).toReal + topMass p n ≤ topMass p (n + 1) := by
    have hsum_x : (p x).toReal + topMass p n = ∑ v ∈ insert x A, (p v).toReal := by
      rw [Finset.sum_insert hx_nmem_A, hAsum]
    rw [hsum_x, ← hcx]
    exact sum_toReal_le_topMass p (insert x A)
  have hle_y : (p y).toReal + topMass p n ≤ topMass p (n + 1) := by
    have hsum_y : (p y).toReal + topMass p n = ∑ v ∈ insert y A, (p v).toReal := by
      rw [Finset.sum_insert hy_nmem_A, hAsum]
    rw [hsum_y, ← hcy]
    exact sum_toReal_le_topMass p (insert y A)
  linarith

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : a ≤ a + k), ih (by omega)]
    ring

/-- **Concave majorization transfer for `topMass`** (`prop:q*` / `prop:q*2` core): if
`(m i) ≺ (k i)` in `Fin t → ℝ`, then `∑ i, topMass p (k i) ≤ ∑ i, topMass p (m i)`. -/
theorem topMass_majorized_sum_le {V : Type*} [Infinite V] (p : PMF V) {t : ℕ}
    {m k : Fin t → ℕ}
    (hdom : TauCeti.MajorizedBy (fun i : Fin t ↦ (m i : ℝ)) (fun i : Fin t ↦ (k i : ℝ))) :
    ∑ i : Fin t, topMass p (k i) ≤ ∑ i : Fin t, topMass p (m i) := by
  let N : ℕ := Finset.univ.sup (fun i : Fin t ↦ max (m i) (k i))
  let d : ℕ → ℝ := fun j ↦ topMass p (j + 1) - topMass p j
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun j ↦ by
    dsimp only [d]; linarith [topMass_discrete_concave p j]
  let L : ℕ → ℝ → ℝ := fun j x ↦ topMass p j + d j * (x - j)
  let hN0 : (Finset.Iic N).Nonempty := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le N)⟩
  let g : ℝ → ℝ := fun x ↦ (Finset.Iic N).inf' hN0 (fun j ↦ L j x)
  have hg_conc : ConcaveOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    refine Finset.le_inf' hN0 _ fun j hj ↦ ?_
    have hx : g x ≤ L j x := Finset.inf'_le _ hj
    have hy : g y ≤ L j y := Finset.inf'_le _ hj
    have hL : a * L j x + b * L j y = L j (a * x + b * y) := by
      dsimp only [L]
      calc a * (topMass p j + d j * (x - j)) + b * (topMass p j + d j * (y - j))
          = (a + b) * topMass p j + d j * (a * x + b * y - (a + b) * j) := by ring
        _ = topMass p j + d j * (a * x + b * y - j) := by rw [hab, one_mul, one_mul]
    nlinarith
  have hg_nat : ∀ r ≤ N, g (r : ℝ) = topMass p r := fun r hrN ↦ by
    refine le_antisymm ?_ (Finset.le_inf' hN0 _ fun j hj ↦ ?_)
    · simpa [L] using Finset.inf'_le (fun j ↦ L j (r : ℝ)) (Finset.mem_Iic.mpr hrN)
    · rcases le_total j r with hjr | hrj
      · have hdiff : topMass p r - topMass p j = ∑ u ∈ Finset.Ico j r, d u :=
          (sum_Ico_sub_eq (topMass p) hjr).symm
        have hlen : d j * ((r : ℝ) - j) = ∑ _u ∈ Finset.Ico j r, d j := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjr, mul_comm]
        have hsum_le : ∑ u ∈ Finset.Ico j r, d u ≤ ∑ _u ∈ Finset.Ico j r, d j :=
          Finset.sum_le_sum fun u hu ↦ hd_anti (Finset.mem_Ico.mp hu).1
        dsimp only [L]; linarith
      · have hdiff : topMass p j - topMass p r = ∑ u ∈ Finset.Ico r j, d u :=
          (sum_Ico_sub_eq (topMass p) hrj).symm
        have hlen : d j * ((j : ℝ) - r) = ∑ _u ∈ Finset.Ico r j, d j := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hrj, mul_comm]
        have hsum_ge : ∑ _u ∈ Finset.Ico r j, d j ≤ ∑ u ∈ Finset.Ico r j, d u :=
          Finset.sum_le_sum fun u hu ↦ hd_anti ((Finset.mem_Ico.mp hu).2.le)
        dsimp only [L]; linarith
  have hconc := thm_conc hg_conc (fun _ ↦ Set.mem_univ _) hdom
  have hsum_k : ∑ i : Fin t, g (k i : ℝ) = ∑ i : Fin t, topMass p (k i) :=
    Finset.sum_congr rfl fun i _ ↦ hg_nat (k i)
      ((le_max_right (m i) (k i)).trans (Finset.le_sup (f := fun j ↦ max (m j) (k j))
        (Finset.mem_univ i)))
  have hsum_m : ∑ i : Fin t, g (m i : ℝ) = ∑ i : Fin t, topMass p (m i) :=
    Finset.sum_congr rfl fun i _ ↦ hg_nat (m i)
      ((le_max_left (m i) (k i)).trans (Finset.le_sup (f := fun j ↦ max (m j) (k j))
        (Finset.mem_univ i)))
  linarith

/-- **Proposition 3.1** (`prop:q*`, L478–483): for every finite subset `J`, quasi-ball `B` with
`|B| = |J|`, and distribution `q : PMF V`,
`∑ i ∈ Icc 1 (d + 1), q^*(|K_i(J)|) ≤ ∑ i ∈ Icc 1 (d + 1), q^*(|K_i(B)|)`. -/
theorem prop_qstar {V : Type*} (T : SimpleGraph V) [DecidableEq V] [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {J B : Finset V} (hB : IsQuasiBall vseq B) (hcard : B.card = J.card) (q : PMF V) :
    ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i J).card ≤
      ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i B).card := by
  have : Infinite V := Infinite.of_injective vseq vseq.injective
  have hmaj := kSet_majorizedBy_quasiBall T hTree hd hReg hv hB hcard
  have hfin := topMass_majorized_sum_le q hmaj
  have hIcc : ∀ X : Finset V,
      ∑ i : Fin (d + 1), topMass q (kSet T (i.1 + 1) X).card =
        ∑ j ∈ Finset.Icc 1 (d + 1), topMass q (kSet T j X).card := fun X ↦
    Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.lt_succ_iff.mp i.2)⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1⟩)
      (fun _ _ ↦ rfl)
  rw [← hIcc J, ← hIcc B]
  exact hfin

end MajorizationAndConcaveEnvelope

section SingleStepLazyWalk

/-- For a greedily arranged distribution `p` and any quasi-ball `B`, the mass `p(B)` equals
the extremal mass `p^*(|B|)`. -/
theorem topMass_quasiBall_eq_of_isGreedilyArranged {V : Type*} {vseq : ℕ ≃ V} {p : PMF V}
    (hp : IsGreedilyArranged vseq p) {B : Finset V} (hB : IsQuasiBall vseq B) :
    ∑ v ∈ B, (p v).toReal = topMass p B.card := by
  classical
  refine le_antisymm (sum_toReal_le_topMass p B) ?_
  rw [topMass_def]
  refine csSup_le ⟨∑ v ∈ B, (p v).toReal, B, rfl, rfl⟩ ?_
  rintro _ ⟨J, hJc, rfl⟩
  have hdiff_card : (J \ B).card = (B \ J).card := by
    have h1 : (J \ B).card + (J ∩ B).card = J.card := Finset.card_sdiff_add_card_inter J B
    have h2 : (B \ J).card + (B ∩ J).card = B.card := Finset.card_sdiff_add_card_inter B J
    rw [Finset.inter_comm] at h2
    omega
  by_cases hJB_em : (J \ B).card = 0
  · have hJB_eq : J \ B = ∅ := Finset.card_eq_zero.mp hJB_em
    have hsub : J ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp hJB_eq
    have hEq : J = B := Finset.eq_of_subset_of_card_le hsub (le_of_eq hJc.symm)
    rw [hEq]
  · have hBJ_ne : (B \ J).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀, hv₀_min⟩ := (B \ J).exists_min_image (fun v ↦ (p v).toReal) hBJ_ne
    have hv₀B : v₀ ∈ B := (Finset.mem_sdiff.mp hv₀).1
    obtain ⟨s, hs⟩ := isQuasiBall_iff.mp hB
    have hs_card : B.card = s := by rw [hs, card_quasiBall]
    have hlt_s : vseq.symm v₀ < s := by
      rw [hs, mem_quasiBall_iff] at hv₀B; exact hv₀B
    have hJ_diff_le : ∀ u ∈ J \ B, (p u).toReal ≤ (p v₀).toReal := fun u hu ↦ by
      have huB : u ∉ B := (Finset.mem_sdiff.mp hu).2
      rw [hs, mem_quasiBall_iff, not_lt] at huB
      have hanti := hp.antitone (hlt_s.le.trans huB)
      dsimp only at hanti
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hanti
      exact ENNReal.toReal_mono (p.apply_ne_top _) hanti
    have hsum_diff : ∑ u ∈ J \ B, (p u).toReal ≤ ∑ v ∈ B \ J, (p v).toReal := by
      calc ∑ u ∈ J \ B, (p u).toReal
          ≤ ∑ _u ∈ J \ B, (p v₀).toReal := Finset.sum_le_sum hJ_diff_le
        _ = ((B \ J).card : ℝ) * (p v₀).toReal := by
            rw [Finset.sum_const, nsmul_eq_mul, hdiff_card]
        _ = ∑ _v ∈ B \ J, (p v₀).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B \ J, (p v).toReal := Finset.sum_le_sum hv₀_min
    have hJ_split : ∑ u ∈ J, (p u).toReal =
        ∑ u ∈ J \ B, (p u).toReal + ∑ u ∈ J ∩ B, (p u).toReal := by
      rw [← Finset.sum_union (disjoint_sdiff_inter J B), Finset.sdiff_union_inter]
    have hB_split : ∑ v ∈ B, (p v).toReal =
        ∑ v ∈ B \ J, (p v).toReal + ∑ v ∈ B ∩ J, (p v).toReal := by
      rw [← Finset.sum_union (disjoint_sdiff_inter B J), Finset.sdiff_union_inter]
    rw [hJ_split, hB_split, Finset.inter_comm B J]
    linarith

/-- One-step lazy random walk mass identity on any finite set `J` in a `d`-regular graph:
`∑ v ∈ J, p'(v) = (d + 1)⁻¹ ∑ i ∈ Icc 1 (d + 1), p(K_i(J))`. -/
theorem sum_toReal_stepDist_lazyStep {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (r : PMF V) (J : Finset V) :
    ∑ v ∈ J, (stepDist (lazyStep T) r v).toReal =
      ((d + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i J, (r u).toReal := by
  have hstep_v : ∀ v ∈ J, (stepDist (lazyStep T) r v).toReal =
      (d + 1 : ℝ)⁻¹ * ∑ u ∈ closedNhdSet T J, if u ∈ closedNhd T v then (r u).toReal else 0 := by
    intro v hvJ
    rw [stepDist_apply, ENNReal.tsum_toReal_eq (fun u ↦
      ENNReal.mul_ne_top (r.apply_ne_top u) ((lazyStep T u).apply_ne_top v))]
    have hts : ∑' u : V, (r u * lazyStep T u v).toReal =
        ∑ u ∈ closedNhdSet T J, if u ∈ closedNhd T v then (r u).toReal * (d + 1 : ℝ)⁻¹ else 0 := by
      refine (tsum_eq_sum (s := closedNhdSet T J) (f := fun u : V ↦
          (r u * lazyStep T u v).toReal) fun u huN ↦ ?_).trans (Finset.sum_congr rfl fun u _ ↦ ?_)
      · have huv : u ∉ closedNhd T v := fun huv ↦
          huN ((mem_closedNhdSet_iff T).mpr ⟨v, hvJ, huv⟩)
        have hvu : v ∉ closedNhd T u := fun h ↦ huv ((mem_closedNhd_symm T).mp h)
        rw [ENNReal.toReal_mul, lazyStep_apply]
        simp [hvu]
      · rw [ENNReal.toReal_mul, lazyStep_apply, card_closedNhd_of_regular T hReg u]
        by_cases hvu : u ∈ closedNhd T v
        · have huv : v ∈ closedNhd T u := (mem_closedNhd_symm T).mp hvu
          simp only [hvu, huv, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          push_cast; rfl
        · have huv : v ∉ closedNhd T u := fun h ↦ hvu ((mem_closedNhd_symm T).mp h)
          simp only [hvu, huv, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    have hcongr2 : ∀ u ∈ closedNhdSet T J,
        (if u ∈ closedNhd T v then (r u).toReal * (d + 1 : ℝ)⁻¹ else 0) =
          (d + 1 : ℝ)⁻¹ * (if u ∈ closedNhd T v then (r u).toReal else 0) :=
      fun u _ ↦ by split_ifs <;> ring
    rw [hts, Finset.sum_congr rfl hcongr2, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep_v, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg ((d + 1 : ℝ)⁻¹ * ·) ?_
  have hinner : ∀ u ∈ closedNhdSet T J,
      (∑ v ∈ J, if u ∈ closedNhd T v then (r u).toReal else 0) =
        ∑ i ∈ Finset.Icc 1 (d + 1), if u ∈ kSet T i J then (r u).toReal else 0 := by
    intro u _
    have hcard_le : (closedNhd T u ∩ J).card ≤ d + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_closedNhd_of_regular T hReg u)
    have hleft : (∑ v ∈ J, if u ∈ closedNhd T v then (r u).toReal else 0) =
        ((closedNhd T u ∩ J).card : ℝ) * (r u).toReal := by
      have hcongr : ∀ v ∈ J, (if u ∈ closedNhd T v then (r u).toReal else 0) =
          (if v ∈ closedNhd T u ∩ J then (r u).toReal else 0) := fun v hv ↦ by
        simp only [Finset.mem_inter, mem_closedNhd_symm T, hv, and_true]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      have hfilt : J.filter (fun v ↦ v ∈ closedNhd T u ∩ J) = closedNhd T u ∩ J := by
        ext v; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hright : (∑ i ∈ Finset.Icc 1 (d + 1), if u ∈ kSet T i J then (r u).toReal else 0) =
        ((closedNhd T u ∩ J).card : ℝ) * (r u).toReal := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 (d + 1)).filter (fun i ↦ u ∈ kSet T i J) =
          Finset.Icc 1 (closedNhd T u ∩ J).card := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hi1, _⟩, hui⟩
          exact ⟨hi1, (mem_kSet_iff T hi1).mp hui⟩
        · rintro ⟨hi1, hile⟩
          exact ⟨⟨hi1, hile.trans hcard_le⟩, (mem_kSet_iff T hi1).mpr hile⟩
      rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show (closedNhd T u ∩ J).card + 1 - 1 = (closedNhd T u ∩ J).card by omega]
    exact hleft.trans hright.symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hsub : kSet T i J ⊆ closedNhdSet T J := by
    rw [← kSet_one T J]
    exact kSet_antitone T (Finset.mem_Icc.mp hi).1 J
  rw [← Finset.sum_filter]
  have hfilt : (closedNhdSet T J).filter (fun u ↦ u ∈ kSet T i J) = kSet T i J := by
    ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun hu ↦ ⟨hsub hu, hu⟩⟩
  rw [hfilt]

private lemma abel_sum_quasiBall {V : Type*} [DecidableEq V] (vseq : ℕ ≃ V) (p : PMF V) :
    ∀ (N : ℕ) (S : Finset V), S ⊆ quasiBall vseq (N + 1) →
      ∑ u ∈ S, (p u).toReal =
        (p (vseq N)).toReal * (S.card : ℝ) +
          ∑ r ∈ Finset.range N, ((p (vseq r)).toReal - (p (vseq (r + 1))).toReal) *
            ((S ∩ quasiBall vseq (r + 1)).card : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro S hS
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    have hsub : S ⊆ {vseq 0} := fun u hu ↦ by
      have hlt := mem_quasiBall_iff.mp (hS hu)
      have h0 : vseq.symm u = 0 := by omega
      rw [Finset.mem_singleton, ← Equiv.apply_symm_apply vseq u, h0]
    by_cases hv0 : vseq 0 ∈ S
    · have hEq : S = {vseq 0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hv0)
      rw [hEq, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one]
    · have hEq : S = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦
        hv0 ((Finset.mem_singleton.mp (hsub hu)) ▸ hu)
      rw [hEq, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
  | succ N ih =>
    intro S hS
    let S' := S ∩ quasiBall vseq (N + 1)
    have hS'_sub : S' ⊆ quasiBall vseq (N + 1) := Finset.inter_subset_right
    have hih := ih S' hS'_sub
    have hS'_inter : ∀ r ∈ Finset.range N, S' ∩ quasiBall vseq (r + 1) =
        S ∩ quasiBall vseq (r + 1) := fun r hr ↦ by
      have hsub : quasiBall vseq (r + 1) ⊆ quasiBall vseq (N + 1) :=
        quasiBall_mono vseq (by have := Finset.mem_range.mp hr; omega)
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
    have hsum_inter :
        ∑ r ∈ Finset.range N, ((p (vseq r)).toReal - (p (vseq (r + 1))).toReal) *
            ((S' ∩ quasiBall vseq (r + 1)).card : ℝ) =
          ∑ r ∈ Finset.range N, ((p (vseq r)).toReal - (p (vseq (r + 1))).toReal) *
            ((S ∩ quasiBall vseq (r + 1)).card : ℝ) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hS'_inter r hr]
    rw [hsum_inter] at hih
    rw [Finset.sum_range_succ, ← add_assoc]
    have hcard_S' : (S ∩ quasiBall vseq (N + 1)).card = S'.card := rfl
    rw [hcard_S']
    by_cases hv : vseq (N + 1) ∈ S
    · have hS_eq : S = insert (vseq (N + 1)) S' := by
        ext u
        simp only [Finset.mem_insert, S', Finset.mem_inter, mem_quasiBall_iff]
        constructor
        · intro hu
          have hlt := mem_quasiBall_iff.mp (hS hu)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inr ⟨hu, h⟩
          · exact Or.inl (by rw [← h, Equiv.apply_symm_apply])
        · rintro (rfl | ⟨hu, _⟩)
          · exact hv
          · exact hu
      have hvn : vseq (N + 1) ∉ S' := by
        simp [S', mem_quasiBall_iff]
      have hsum_S : ∑ u ∈ S, (p u).toReal = (p (vseq (N + 1))).toReal + ∑ u ∈ S', (p u).toReal := by
        conv_lhs => rw [hS_eq, Finset.sum_insert hvn]
      have hcard_S : (S.card : ℝ) = (S'.card : ℝ) + 1 := by
        conv_lhs => rw [hS_eq, Finset.card_insert_of_notMem hvn, Nat.cast_add, Nat.cast_one]
      rw [hsum_S, hcard_S, hih]
      ring
    · have hS_eq : S = S' := by
        refine Finset.Subset.antisymm (fun u hu ↦ Finset.mem_inter.mpr ⟨hu, ?_⟩)
          Finset.inter_subset_left
        rw [mem_quasiBall_iff]
        have hlt := mem_quasiBall_iff.mp (hS hu)
        by_contra hge
        have heq : vseq.symm u = N + 1 := by omega
        exact hv ((Equiv.symm_apply_eq vseq).mp heq ▸ hu)
      have hsum_S : ∑ u ∈ S, (p u).toReal = ∑ u ∈ S', (p u).toReal := by rw [hS_eq]
      have hcard_S : (S.card : ℝ) = (S'.card : ℝ) := by rw [hS_eq]
      rw [hsum_S, hcard_S, hih]
      ring

/-- **Theorem 1.4** (`thm:moreCenterWithT2`, L186–190, proof L533–553): if `p` is greedily
arranged and majorizes `q`, then after one step of the lazy random walk, `p'` is greedily
arranged and majorizes `q'`. -/
theorem thm_moreCenterWithT2 {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {v₀ : V} {vseq : ℕ ≃ V} (hv : IsChildrenPreservingOrder T hTree v₀ vseq)
    {p q : PMF V} (hp : IsGreedilyArranged vseq p) (hmaj : Majorizes p q) :
    IsGreedilyArranged vseq (stepDist (lazyStep T) p) ∧
      Majorizes (stepDist (lazyStep T) p) (stepDist (lazyStep T) q) := by
  classical
  let p' := stepDist (lazyStep T) p
  let q' := stepDist (lazyStep T) q
  have hgreedy : IsGreedilyArranged vseq p' := by
    rw [isGreedilyArranged_def]
    intro s
    have hp_val : ∀ x : V, (p' x).toReal =
        (d + 1 : ℝ)⁻¹ * ∑ u ∈ closedNhd T x, (p u).toReal := fun x ↦ by
      have hsingle := sum_toReal_stepDist_lazyStep T hReg p {x}
      rw [Finset.sum_singleton] at hsingle
      rw [hsingle]
      refine congrArg ((d + 1 : ℝ)⁻¹ * ·) ?_
      have hk1 : kSet T 1 ({x} : Finset V) = closedNhd T x := by
        rw [kSet_one, closedNhdSet_def, Finset.singleton_biUnion]
      have hk_gt : ∀ i ∈ Finset.Icc 1 (d + 1), i ≠ 1 → kSet T i ({x} : Finset V) = ∅ :=
        fun i hi hi1 ↦ Finset.eq_empty_of_forall_notMem fun u hu ↦ by
          have hi1_le := (Finset.mem_Icc.mp hi).1
          rw [mem_kSet_iff T hi1_le] at hu
          have hle : (closedNhd T u ∩ ({x} : Finset V)).card ≤ 1 :=
            (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton x)
          omega
      have h1_mem : 1 ∈ Finset.Icc 1 (d + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hrest : ∑ i ∈ (Finset.Icc 1 (d + 1)).erase 1,
          ∑ u ∈ kSet T i ({x} : Finset V), (p u).toReal = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hk_gt i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1, Finset.sum_empty]
      rw [← Finset.add_sum_erase _ _ h1_mem, hk1, hrest, add_zero]
    rw [← ENNReal.toReal_le_toReal (p'.apply_ne_top _) (p'.apply_ne_top _),
      hp_val (vseq (s + 1)), hp_val (vseq s)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let U : Finset V := closedNhd T (vseq s) ∪ closedNhd T (vseq (s + 1))
    let N : ℕ := U.sup vseq.symm + 1
    have hsub_N : ∀ S : Finset V, S ⊆ U → S ⊆ quasiBall vseq (N + 1) := fun S hSU u hu ↦ by
      rw [mem_quasiBall_iff]
      exact (Finset.le_sup (hSU hu)).trans_lt (by omega)
    have hS1 := abel_sum_quasiBall vseq p N (closedNhd T (vseq (s + 1)))
      (hsub_N _ Finset.subset_union_right)
    have hS2 := abel_sum_quasiBall vseq p N (closedNhd T (vseq s))
      (hsub_N _ Finset.subset_union_left)
    rw [hS1, hS2, card_closedNhd_of_regular T hReg (vseq (s + 1)),
      card_closedNhd_of_regular T hReg (vseq s)]
    refine add_le_add_right (Finset.sum_le_sum fun r _ ↦ ?_) _
    have hdiff_nn : 0 ≤ (p (vseq r)).toReal - (p (vseq (r + 1))).toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top _)
        ((isGreedilyArranged_def vseq p).mp hp r))
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hdiff_nn
    let a : ℕ := (closedNhd T (vseq (s + 1)) ∩ quasiBall vseq (r + 1)).card
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · simp only [a] at ha0; rw [ha0]; exact Nat.zero_le _
    · have hv1_mem : vseq (s + 1) ∈ kSet T a (quasiBall vseq (r + 1)) :=
        (mem_kSet_iff T hapos).mpr le_rfl
      have hqb := isQuasiBall_kSet T hTree hd hReg hv (isQuasiBall_quasiBall vseq (r + 1)) a
      obtain ⟨m, hm⟩ := isQuasiBall_iff.mp hqb
      have hv0_mem : vseq s ∈ kSet T a (quasiBall vseq (r + 1)) := by
        rw [hm, mem_quasiBall_iff, Equiv.symm_apply_apply]
        rw [hm, mem_quasiBall_iff, Equiv.symm_apply_apply] at hv1_mem
        omega
      exact (mem_kSet_iff T hapos).mp hv0_mem
  refine ⟨hgreedy, ?_⟩
  rw [majorizes_def]
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp
  · rw [topMass_def q' s]
    refine csSup_le
      ⟨∑ v ∈ quasiBall vseq s, (q' v).toReal, quasiBall vseq s, card_quasiBall vseq s, rfl⟩ ?_
    rintro _ ⟨J, hJcard, rfl⟩
    let B := quasiBall vseq s
    have hB : IsQuasiBall vseq B := isQuasiBall_quasiBall vseq s
    have hcard : B.card = J.card := by rw [card_quasiBall, hJcard]
    have h1 : ∑ v ∈ J, (q' v).toReal =
        ((d + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i J, (q u).toReal :=
      sum_toReal_stepDist_lazyStep T hReg q J
    have h2 : ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i J, (q u).toReal ≤
        ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i J).card :=
      Finset.sum_le_sum fun i _ ↦ sum_toReal_le_topMass q (kSet T i J)
    have h3 := prop_qstar T hTree hd hReg hv hB hcard q
    have h4 : ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i B).card ≤
        ∑ i ∈ Finset.Icc 1 (d + 1), topMass p (kSet T i B).card :=
      Finset.sum_le_sum fun i _ ↦ (majorizes_def p q).mp hmaj _
    have h5 : ∑ i ∈ Finset.Icc 1 (d + 1), topMass p (kSet T i B).card =
        ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i B, (p u).toReal :=
      Finset.sum_congr rfl fun i _ ↦ (topMass_quasiBall_eq_of_isGreedilyArranged hp
        (isQuasiBall_kSet T hTree hd hReg hv hB i)).symm
    have h6 := (sum_toReal_stepDist_lazyStep T hReg p B).symm
    have h7 : ∑ v ∈ B, (p' v).toReal = topMass p' s := by
      rw [← card_quasiBall vseq s]
      exact topMass_quasiBall_eq_of_isGreedilyArranged hgreedy hB
    have hinv_nn : (0 : ℝ) ≤ (d + 1 : ℝ)⁻¹ := by positivity
    calc ∑ v ∈ J, (q' v).toReal
        = (d + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i J, (q u).toReal := h1
      _ ≤ (d + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i J).card :=
          mul_le_mul_of_nonneg_left h2 hinv_nn
      _ ≤ (d + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (d + 1), topMass q (kSet T i B).card :=
          mul_le_mul_of_nonneg_left h3 hinv_nn
      _ ≤ (d + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (d + 1), topMass p (kSet T i B).card :=
          mul_le_mul_of_nonneg_left h4 hinv_nn
      _ = (d + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (d + 1), ∑ u ∈ kSet T i B, (p u).toReal := by rw [h5]
      _ = ∑ v ∈ B, (p' v).toReal := h6
      _ = topMass p' s := h7

private lemma stepDist_gammaLazyStep_toReal {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d) {γ : ℝ}
    (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) (r : PMF V) (v : V) :
    let a : ℝ := ((d + 1 : ℝ) * γ - 1) / (d : ℝ)
    (stepDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
        (le_trans (by positivity) hγ_lo) hγ1) r v).toReal =
      a * (r v).toReal + (1 - a) * (stepDist (lazyStep T) r v).toReal := by
  intro a
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a := by
    dsimp only [a]; rw [le_div_iff₀ hd_pos, zero_mul, sub_nonneg]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp (by simpa [one_div] using hγ_lo)
      |>.trans_eq (mul_comm _ _)
  have h1a0 : 0 ≤ 1 - a := by
    dsimp only [a]
    rw [sub_nonneg, div_le_one hd_pos]
    nlinarith
  have hk_eq : ∀ u : V, (gammaLazyStep T hdeg γ hγ0 hγ1 u v).toReal =
      a * (if v = u then 1 else 0) + (1 - a) * (lazyStep T u v).toReal := fun u ↦ by
    rw [gammaLazyStep_apply, lazyStep_apply, card_closedNhd_of_regular T hReg u]
    by_cases huv : v = u
    · subst huv
      simp only [↓reduceIte, self_mem_closedNhd, ENNReal.toReal_ofReal hγ0, ENNReal.toReal_inv]
      dsimp only [a]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
      simp only [ENNReal.toReal_natCast]; push_cast
      field_simp [hd0, hd1]; ring
    · have hvu : u ≠ v := Ne.symm huv
      by_cases hadj : T.Adj u v
      · have hv_open : v ∈ openNhd T u := (mem_openNhd_iff T).mpr hadj
        have hv_closed : v ∈ closedNhd T u := (mem_closedNhd_iff T).mpr (Or.inr hadj)
        simp only [huv, ↓reduceIte, hv_open, hv_closed, mul_zero, zero_add, hReg u,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1), ENNReal.toReal_inv]
        dsimp only [a]
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
        simp only [ENNReal.toReal_natCast]; push_cast
        field_simp [hd0, hd1]; ring
      · have hv_nopen : v ∉ openNhd T u := by rwa [mem_openNhd_iff]
        have hv_nclosed : v ∉ closedNhd T u := by
          rw [mem_closedNhd_iff]; push Not; exact ⟨huv, hadj⟩
        simp [huv, hv_nopen, hv_nclosed]
  rw [stepDist_apply, ENNReal.tsum_toReal_eq (fun u ↦ ENNReal.mul_ne_top (r.apply_ne_top u)
      ((gammaLazyStep T hdeg γ hγ0 hγ1 u).apply_ne_top v)),
    stepDist_apply, ENNReal.tsum_toReal_eq (fun u ↦ ENNReal.mul_ne_top (r.apply_ne_top u)
      ((lazyStep T u).apply_ne_top v))]
  simp_rw [ENNReal.toReal_mul, hk_eq, mul_add]
  have hsumm_r : Summable fun u : V ↦ (r u).toReal :=
    ENNReal.summable_toReal (by rw [r.tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm_1 : Summable fun u : V ↦ (r u).toReal * (a * (if v = u then 1 else 0)) := by
    refine summable_of_ne_finset_zero (s := {v}) fun u hu ↦ ?_
    simp [Ne.symm (Finset.mem_singleton.not.mp hu)]
  have hsumm_2 : Summable fun u : V ↦ (r u).toReal * ((1 - a) * (lazyStep T u v).toReal) := by
    refine hsumm_r.of_nonneg_of_le (fun _ ↦ by positivity) fun u ↦ ?_
    have hle1 : (1 - a) * (lazyStep T u v).toReal ≤ 1 := by
      have hle_le : (lazyStep T u v).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one.symm ▸
          (lazyStep T u).coe_le_one v)
      nlinarith
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hle1
  rw [Summable.tsum_add hsumm_1 hsumm_2]
  have hts1 : ∑' u : V, (r u).toReal * (a * (if v = u then 1 else 0)) = a * (r v).toReal := by
    rw [tsum_eq_single v fun u hu ↦ by simp [Ne.symm hu]]
    simp [mul_comm]
  have hts2 : ∑' u : V, (r u).toReal * ((1 - a) * (lazyStep T u v).toReal) =
      (1 - a) * ∑' u : V, (r u).toReal * (lazyStep T u v).toReal := by
    have hcongr : ∀ u : V, (r u).toReal * ((1 - a) * (lazyStep T u v).toReal) =
        (1 - a) * ((r u).toReal * (lazyStep T u v).toReal) := fun u ↦ by ring
    simp_rw [hcongr, tsum_mul_left]
  rw [hts1, hts2]

/-- **Section 3 Remark** (`permuted-RW-20.tex`, L568–580): one-step preservation of greedy
arrangement and majorization holds for every $\gamma$-lazy random walk with laziness parameter
$\gamma \ge \frac{1}{d+1}$. -/
theorem thm_moreCenterWithT2_gamma {V : Type*} (T : SimpleGraph V) [DecidableEq V]
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ_lo : 1 / ((d : ℝ) + 1) ≤ γ) (hγ1 : γ ≤ 1) {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) {p q : PMF V}
    (hp : IsGreedilyArranged vseq p) (hmaj : Majorizes p q) :
    IsGreedilyArranged vseq
        (stepDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) p) ∧
      Majorizes
        (stepDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) p)
        (stepDist (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ
          (le_trans (by positivity) hγ_lo) hγ1) q) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ_lo
  let p_δ := stepDist (lazyStep T) p
  let q_δ := stepDist (lazyStep T) q
  obtain ⟨hpδ_g, hmaj_δ⟩ := thm_moreCenterWithT2 T hTree hd hReg hv hp hmaj
  let p' := stepDist (gammaLazyStep T hdeg γ hγ0 hγ1) p
  let q' := stepDist (gammaLazyStep T hdeg γ hγ0 hγ1) q
  let a : ℝ := ((d + 1 : ℝ) * γ - 1) / (d : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 ≤ a := by
    dsimp only [a]; rw [le_div_iff₀ hd_pos, zero_mul, sub_nonneg]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp
      (by simpa [one_div] using hγ_lo)).trans_eq (mul_comm _ _)
  have h1a0 : 0 ≤ 1 - a := by dsimp only [a]; rw [sub_nonneg, div_le_one hd_pos]; nlinarith
  have hp_eq : ∀ v : V, (p' v).toReal = a * (p v).toReal + (1 - a) * (p_δ v).toReal := fun v ↦
    stepDist_gammaLazyStep_toReal T hd hReg hγ_lo hγ1 p v
  have hq_eq : ∀ v : V, (q' v).toReal = a * (q v).toReal + (1 - a) * (q_δ v).toReal := fun v ↦
    stepDist_gammaLazyStep_toReal T hd hReg hγ_lo hγ1 q v
  have hgreedy : IsGreedilyArranged vseq p' := by
    rw [isGreedilyArranged_def]
    intro s
    rw [← ENNReal.toReal_le_toReal (p'.apply_ne_top _) (p'.apply_ne_top _),
      hp_eq (vseq (s + 1)), hp_eq (vseq s)]
    have h1 := ENNReal.toReal_mono (p.apply_ne_top _) ((isGreedilyArranged_def vseq p).mp hp s)
    have h2 := ENNReal.toReal_mono (p_δ.apply_ne_top _)
      ((isGreedilyArranged_def vseq p_δ).mp hpδ_g s)
    nlinarith
  refine ⟨hgreedy, ?_⟩
  rw [majorizes_def]
  intro s
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simp
  · rw [topMass_def q' s]
    refine csSup_le
      ⟨∑ v ∈ quasiBall vseq s, (q' v).toReal, quasiBall vseq s, card_quasiBall vseq s, rfl⟩ ?_
    rintro _ ⟨J, hJcard, rfl⟩
    let B := quasiBall vseq s
    have hsum_q : ∑ v ∈ J, (q' v).toReal =
        a * ∑ v ∈ J, (q v).toReal + (1 - a) * ∑ v ∈ J, (q_δ v).toReal := by
      simp_rw [hq_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_p : ∑ v ∈ B, (p' v).toReal =
        a * ∑ v ∈ B, (p v).toReal + (1 - a) * ∑ v ∈ B, (p_δ v).toReal := by
      simp_rw [hp_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hqJ : ∑ v ∈ J, (q v).toReal ≤ topMass p s :=
      (hJcard ▸ sum_toReal_le_topMass q J).trans ((majorizes_def p q).mp hmaj s)
    have hqδJ : ∑ v ∈ J, (q_δ v).toReal ≤ topMass p_δ s :=
      (hJcard ▸ sum_toReal_le_topMass q_δ J).trans ((majorizes_def _ _).mp hmaj_δ s)
    have hpB : ∑ v ∈ B, (p v).toReal = topMass p s := by
      rw [← card_quasiBall vseq s]
      exact topMass_quasiBall_eq_of_isGreedilyArranged hp (isQuasiBall_quasiBall vseq s)
    have hpδB : ∑ v ∈ B, (p_δ v).toReal = topMass p_δ s := by
      rw [← card_quasiBall vseq s]
      exact topMass_quasiBall_eq_of_isGreedilyArranged hpδ_g (isQuasiBall_quasiBall vseq s)
    have hp'B : ∑ v ∈ B, (p' v).toReal = topMass p' s := by
      rw [← card_quasiBall vseq s]
      exact topMass_quasiBall_eq_of_isGreedilyArranged hgreedy (isQuasiBall_quasiBall vseq s)
    calc ∑ v ∈ J, (q' v).toReal
        = a * ∑ v ∈ J, (q v).toReal + (1 - a) * ∑ v ∈ J, (q_δ v).toReal := hsum_q
      _ ≤ a * topMass p s + (1 - a) * topMass p_δ s :=
          add_le_add (mul_le_mul_of_nonneg_left hqJ ha0) (mul_le_mul_of_nonneg_left hqδJ h1a0)
      _ = ∑ v ∈ B, (p' v).toReal := by rw [hsum_p, hpB, hpδB]
      _ = topMass p' s := hp'B

end SingleStepLazyWalk

end Papers.arxiv_2302_00760
