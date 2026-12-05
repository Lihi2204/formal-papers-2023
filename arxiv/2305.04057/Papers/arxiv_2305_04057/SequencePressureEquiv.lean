module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04057.SequencePressure

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Equality of Feldman–Katok Pseudo-Orbit Pressure and Classical Topological Pressure

Formalization of Theorem 2.8 and Remark 2.9 of Section 2.2 of Fangzhou Cai,
*Feldman-Katok pseudo-orbits and topological pressure* (`arXiv:2305.04057`): combinatorial
approximation covers for $FK$-$\alpha$-pseudo-orbits, equality
$PFKPO(X, T, f) = P(X, T, f)$ (Theorem 2.8), the $\inf_{\delta > 0}$ variant, and periodic
Feldman–Katok pseudo-orbit inclusions (Remark 2.9).

## Main declarations

- `Papers.arxiv_2305_04057.pfkpo_le_topologicalPressure`,
  `Papers.arxiv_2305_04057.pfkpo_eq_topologicalPressure`: upper bound and equality
  $PFKPO(X, T, f) = P(X, T, f)$ (Theorem 2.8).
- `Papers.arxiv_2305_04057.pfkpo_inf_delta_eq_topologicalPressure`,
  `Papers.arxiv_2305_04057.periodicAlphaPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.periodicFKPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.periodicAlphaPseudoOrbitSet_subset_periodicFKPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.periodicFKPseudoOrbitSet_subset_fkPseudoOrbitSet`:
  infimum-over-$\delta$
  formula and periodic Feldman–Katok pseudo-orbit inclusions (Remark 2.9).

## Source correspondence

Corresponds to Section 2.2 (lines 328–452) of `main.tex`
(`arXiv:2305.04057`):
- Theorem 2.8: `pfkpo_le_topologicalPressure`, `pfkpo_eq_topologicalPressure`.
- Remark 2.9(1): `pfkpo_inf_delta_eq_topologicalPressure`.
- Remark 2.9(2): `periodicAlphaPseudoOrbitSet`, `periodicFKPseudoOrbitSet`,
  `periodicAlphaPseudoOrbitSet_subset_periodicFKPseudoOrbitSet`,
  `periodicFKPseudoOrbitSet_subset_fkPseudoOrbitSet`.

## Formalization Notes

None.
-/

public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section PressureEquality

variable {X : Type*} [MetricSpace X] [CompactSpace X]

private lemma choose_le_choose_of_le_half {L d r : ℕ} (hdr : d ≤ r) (hrL : 2 * r ≤ L) :
    Nat.choose L d ≤ Nat.choose L r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdr
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.choose L (d + k) * (d + k + 1) ≤ Nat.choose L (d + k + 1) * (d + k + 1) :=
      (Nat.mul_le_mul_left _ (by omega : d + k + 1 ≤ L - (d + k))).trans_eq
        (Nat.choose_succ_right_eq L (d + k)).symm
    exact (ih (by omega) (by omega)).trans (Nat.le_of_mul_le_mul_right h1 (by omega))

private noncomputable def seqOf (T : X → X) {L l : ℕ} (hl : 0 < l) (rep : Fin l → X)
    (x : X) {k : ℕ} (i j : Fin k → Fin L) (w : Fin L → Fin l) : ℕ → X :=
  fun r ↦
    if hr : r < L then
      if ht : ∃ t : Fin k, i t = ⟨r, hr⟩ then T^[(j (Classical.choose ht)).1] x
      else rep (w ⟨r, hr⟩)
    else rep ⟨0, hl⟩

omit [MetricSpace X] [CompactSpace X] in
private lemma seqOf_apply_eq_iterate {T : X → X} {L l : ℕ} {hl : 0 < l} {rep : Fin l → X}
    {x : X} {k : ℕ} {i j : Fin k → Fin L} (hi : StrictMono i) {w : Fin L → Fin l}
    (t : Fin k) : seqOf T hl rep x i j w (i t).1 = T^[(j t).1] x := by
  dsimp only [seqOf]; split_ifs with hr ht
  · rw [hi.injective (Classical.choose_spec ht)]
  · exact absurd ⟨t, Fin.ext rfl⟩ ht
  · exact absurd (i t).2 hr

omit [MetricSpace X] [CompactSpace X] in
private lemma seqOf_apply_eq_rep {T : X → X} {L l : ℕ} {hl : 0 < l} {rep : Fin l → X}
    {x : X} {k : ℕ} {i j : Fin k → Fin L} {w : Fin L → Fin l} {r : ℕ} (hr : r < L)
    (hnot : ¬ ∃ t : Fin k, i t = ⟨r, hr⟩) :
    seqOf T hl rep x i j w r = rep (w ⟨r, hr⟩) := by
  dsimp only [seqOf]; split_ifs; rfl

private def idxOf {L k : ℕ} (S : Finset (Fin L)) (hS : S.card = k) : Fin k → Fin L :=
  fun t ↦ (S.orderIsoOfFin hS t).1

private lemma strictMono_idxOf {L k : ℕ} (S : Finset (Fin L)) (hS : S.card = k) :
    StrictMono (idxOf S hS) := fun _ _ hab ↦ (S.orderIsoOfFin hS).strictMono hab

private lemma strictMono_fin_eq_of_range_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {f g : Fin k → α} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  funext t; obtain ⟨m, hm⟩ : ∃ m, t.1 = m := ⟨t.1, rfl⟩
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    subst hm; obtain ⟨s, hs⟩ := show f t ∈ Set.range g from hrange ▸ ⟨t, rfl⟩
    rcases lt_trichotomy s t with hst | rfl | hts
    · have h1 := ih s.1 hst s rfl; have h2 := hf hst
      rw [h1, hs] at h2; exact absurd h2 (lt_irrefl _)
    · exact hs.symm
    · obtain ⟨u, hu⟩ := show g t ∈ Set.range f from hrange.symm ▸ ⟨t, rfl⟩
      have hut : u < t := hf.lt_iff_lt.mp (by rw [hu, ← hs]; exact hg hts)
      have h1 := ih u.1 hut u rfl; have h2 := hg hut
      rw [← h1, hu] at h2; exact absurd h2 (lt_irrefl _)

private lemma idxOf_image_eq {L k : ℕ} {i : Fin k → Fin L} (hi : StrictMono i) :
    idxOf (Finset.univ.image i)
      (by rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]) =
      i := by
  refine strictMono_fin_eq_of_range_eq (strictMono_idxOf _ _) hi ?_
  ext r; simp only [idxOf, Set.mem_range]; constructor
  · rintro ⟨t, rfl⟩
    rcases Finset.mem_image.mp ((Finset.univ.image i).orderIsoOfFin _ t).2 with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    let hS : (Finset.univ.image i).card = k := by
      rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
    let el : ↥(Finset.univ.image i) := ⟨i s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩
    exact ⟨((Finset.univ.image i).orderIsoOfFin hS).symm el,
      congrArg Subtype.val (((Finset.univ.image i).orderIsoOfFin hS).apply_symm_apply el)⟩

private def bgWordEquiv {L l : ℕ} (hl : 0 < l) (S : Finset (Fin L)) :
    {w : Fin L → Fin l // ∀ r ∈ S, w r = ⟨0, hl⟩} ≃ ({r : Fin L // r ∉ S} → Fin l) where
  toFun w r := w.1 r.1
  invFun u := ⟨fun r ↦ if hr : r ∈ S then ⟨0, hl⟩ else u ⟨r, hr⟩,
    fun r hr ↦ by dsimp only; split_ifs; rfl⟩
  left_inv w := by ext r; by_cases hr : r ∈ S <;> simp [hr, w.2]
  right_inv u := by ext ⟨r, hr⟩; simp [hr]

private lemma card_bgWord {L l : ℕ} (hl : 0 < l) (S : Finset (Fin L)) :
    Fintype.card {w : Fin L → Fin l // ∀ r ∈ S, w r = ⟨0, hl⟩} = l ^ (L - S.card) := by
  rw [Fintype.card_congr (bgWordEquiv hl S), Fintype.card_fun, Fintype.card_fin]; congr 1
  have hcard : Fintype.card {r : Fin L // r ∉ S} = (Finset.univ \ S).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun r ↦ by simp)
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ, Fintype.card_fin] at hsub; omega

omit [MetricSpace X] [CompactSpace X] in
private lemma seqBirkhoffSum_seqOf_sub_le {T : X → X} (f : X → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u : X, |f u| ≤ M) {L l : ℕ} {hl : 0 < l} {rep : Fin l → X} (x : X)
    {k : ℕ} {i j : Fin k → Fin L} (hi : StrictMono i) (hj : StrictMono j) {w : Fin L → Fin l}
    {m n : ℕ} (hL : L = n + m) {δ : ℝ} (_hδ0 : 0 < δ) (_hδ6 : δ < 1 / 6)
    (hm3n : 3 * n < m) (hnm_δ : (n : ℝ) < δ * (m : ℝ))
    (hk_lo : (1 - 3 * δ) * (L : ℝ) < (k : ℝ)) :
    seqBirkhoffSum f m (seqOf T hl rep x i j w) - ∑ r ∈ Finset.range m, f (T^[r] x) ≤
      12 * δ * (m : ℝ) * M := by
  classical
  let y := seqOf T hl rep x i j w
  let Im : Finset (Fin k) := Finset.univ.filter fun t : Fin k ↦ (i t).1 < m
  have him_compl : (Finset.univ \ Im).card ≤ n := by
    let g : Fin k → ℕ := fun t ↦ (i t).1 - m
    refine (Finset.card_le_card_of_injOn g (fun t ht ↦ ?_) (fun a ha b hb hab ↦ ?_)).trans_eq
      (Finset.card_range n)
    · have ht' : m ≤ (i t).1 := by simpa [Im] using ht
      have htL : (i t).1 < n + m := hL ▸ (i t).2
      simp only [Finset.mem_coe, Finset.mem_range, g]; omega
    · have ha' : m ≤ (i a).1 := by simpa [Im] using ha
      have hb' : m ≤ (i b).1 := by simpa [Im] using hb
      dsimp only [g] at hab; exact hi.injective (Fin.ext (by omega))
  have hk_le_Im : k ≤ Im.card + n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Im)
    rw [Finset.card_univ, Fintype.card_fin] at h1; omega
  let Pi : Finset ℕ := Im.image fun t : Fin k ↦ (i t).1
  have hPi_sub : Pi ⊆ Finset.range m := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
  have hPi_card : Pi.card = Im.card :=
    Finset.card_image_of_injective _ fun a b hab ↦ hi.injective (Fin.ext hab)
  let Pj : Finset ℕ := Im.image fun t : Fin k ↦ (j t).1
  have hPj_card : Pj.card = Im.card :=
    Finset.card_image_of_injective _ fun a b hab ↦ hj.injective (Fin.ext hab)
  let Pj' : Finset ℕ := Pj ∩ Finset.range m
  have hPj_sdiff : (Pj \ Finset.range m).card ≤ n := by
    let g : ℕ → ℕ := fun r ↦ r - m
    refine (Finset.card_le_card_of_injOn g (fun r hr ↦ ?_) (fun a ha b hb hab ↦ ?_)).trans_eq
      (Finset.card_range n)
    · simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, not_lt] at hr
      rcases Finset.mem_image.mp hr.1 with ⟨t, _, rfl⟩
      have htL : (j t).1 < n + m := hL ▸ (j t).2
      simp only [Finset.mem_coe, Finset.mem_range, g]; omega
    · simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_range, not_lt] at ha hb
      dsimp only [g] at hab; omega
  have hPj'_card : Im.card ≤ Pj'.card + n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Pj' ⊆ Pj)
    rw [show Pj \ Pj' = Pj \ Finset.range m from Finset.sdiff_inter_self_left Pj _] at h1
    dsimp only [Pj'] at h1 ⊢
    omega
  have hsum_y : seqBirkhoffSum f m y =
      (∑ r ∈ Finset.range m \ Pi, f (y r)) + ∑ t ∈ Im, f (T^[(j t).1] x) := by
    rw [seqBirkhoffSum_def, ← Finset.sum_sdiff hPi_sub]; congr 1
    dsimp only [Pi]; rw [Finset.sum_image fun a _ b _ hab ↦ hi.injective (Fin.ext hab)]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [y]; rw [seqOf_apply_eq_iterate hi t]
  have hsum_j : ∑ t ∈ Im, f (T^[(j t).1] x) =
      (∑ r ∈ Pj \ Pj', f (T^[r] x)) + ∑ r ∈ Pj', f (T^[r] x) := by
    have h1 : (∑ r ∈ Pj \ Pj', f (T^[r] x)) + ∑ r ∈ Pj', f (T^[r] x) =
        ∑ r ∈ Pj, f (T^[r] x) := Finset.sum_sdiff (Finset.inter_subset_left : Pj' ⊆ Pj)
    dsimp only [Pj] at h1 ⊢
    rw [Finset.sum_image fun a _ b _ hab ↦ hj.injective (Fin.ext hab)] at h1
    exact h1.symm
  have hsum_x : ∑ r ∈ Finset.range m, f (T^[r] x) =
      (∑ r ∈ Finset.range m \ Pj', f (T^[r] x)) + ∑ r ∈ Pj', f (T^[r] x) :=
    (Finset.sum_sdiff (Finset.inter_subset_right : Pj' ⊆ Finset.range m)).symm
  have herr1 : ∑ r ∈ Finset.range m \ Pi, f (y r) ≤ ((m - Im.card : ℕ) : ℝ) * M := by
    refine ((Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
      (Finset.sum_le_sum fun r _ ↦ hM (y r))).trans_eq ?_
    rw [Finset.sum_const, _root_.nsmul_eq_mul]; congr 1
    have h := Finset.card_sdiff_add_card_eq_card hPi_sub
    rw [Finset.card_range, hPi_card] at h
    exact_mod_cast (Nat.eq_sub_of_add_eq h)
  have herr2 : ∑ r ∈ Pj \ Pj', f (T^[r] x) ≤ ((Pj.card - Pj'.card : ℕ) : ℝ) * M := by
    refine ((Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
      (Finset.sum_le_sum fun _ _ ↦ hM _)).trans_eq ?_
    rw [Finset.sum_const, _root_.nsmul_eq_mul]; congr 1
    exact_mod_cast (Nat.eq_sub_of_add_eq
      (Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : Pj' ⊆ Pj)))
  have herr3 : -(∑ r ∈ Finset.range m \ Pj', f (T^[r] x)) ≤ ((m - Pj'.card : ℕ) : ℝ) * M := by
    refine ((neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ hM _))).trans_eq ?_
    rw [Finset.sum_const, _root_.nsmul_eq_mul]; congr 1
    have hdiff := Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_right : Pj' ⊆ Finset.range m)
    rw [Finset.card_range] at hdiff
    exact_mod_cast (Nat.eq_sub_of_add_eq hdiff)
  have hcount : ((m - Im.card : ℕ) : ℝ) + ((Pj.card - Pj'.card : ℕ) : ℝ) +
      ((m - Pj'.card : ℕ) : ℝ) ≤ 12 * δ * (m : ℝ) := by
    have hIm_le_m : Im.card ≤ m :=
      hPi_card ▸ (Finset.card_le_card hPi_sub).trans_eq (Finset.card_range m)
    have hPj'_le_Pj : Pj'.card ≤ Pj.card := Finset.card_le_card Finset.inter_subset_left
    have hPj'_le_m : Pj'.card ≤ m :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range m)
    rw [Nat.cast_sub hIm_le_m, Nat.cast_sub hPj'_le_Pj, Nat.cast_sub hPj'_le_m]
    have hk_real : (k : ℝ) ≤ (Im.card : ℝ) + (n : ℝ) := by exact_mod_cast hk_le_Im
    have hPj'_real : (Im.card : ℝ) ≤ (Pj'.card : ℝ) + (n : ℝ) := by exact_mod_cast hPj'_card
    have hPj_eq : (Pj.card : ℝ) = (Im.card : ℝ) := by exact_mod_cast hPj_card
    have hL_real : (L : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast hL
    rw [hL_real] at hk_lo
    have h3δn : 3 * δ * (n : ℝ) ≤ δ * (m : ℝ) := by
      have hm3n' : 3 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3n.le
      nlinarith
    linarith
  have hle_mul : seqBirkhoffSum f m y - ∑ r ∈ Finset.range m, f (T^[r] x) ≤
      (((m - Im.card : ℕ) : ℝ) + ((Pj.card - Pj'.card : ℕ) : ℝ) +
        ((m - Pj'.card : ℕ) : ℝ)) * M := by linarith
  exact hle_mul.trans ((mul_le_mul_of_nonneg_right hcount hM0).trans_eq (by ring))

private noncomputable def renderApprox (T : X → X) (L : ℕ) {l : ℕ} (hl : 0 < l) (rep : Fin l → X)
    (x : X) (k : ℕ)
    (p : Σ (Si : Finset (Fin L)), Finset (Fin L) × {w : Fin L → Fin l // ∀ r ∈ Si, w r = ⟨0, hl⟩}) :
    ℕ → X :=
  if hSi : p.1.card = k then
    if hSj : p.2.1.card = k then seqOf T hl rep x (idxOf p.1 hSi) (idxOf p.2.1 hSj) p.2.2.1
    else fun _ ↦ rep ⟨0, hl⟩
  else fun _ ↦ rep ⟨0, hl⟩

private noncomputable def approxFinset (T : X → X) (L : ℕ) {l : ℕ} (hl : 0 < l)
    (rep : Fin l → X)
    (δ : ℝ) (x : X) : Finset (ℕ → X) :=
  let := Classical.decEq (ℕ → X)
  ((Finset.range (L + 1)).filter fun k : ℕ ↦ (1 - 3 * δ) * (L : ℝ) < (k : ℝ)).biUnion fun k : ℕ ↦
    (((Finset.univ : Finset (Fin L)).powersetCard k).sigma fun _ ↦
      ((Finset.univ : Finset (Fin L)).powersetCard k) ×ˢ Finset.univ).image
      (renderApprox T L hl rep x k)

private noncomputable def approxCoverFinset (T : X → X) (n m : ℕ) {l : ℕ} (hl : 0 < l)
    (rep : Fin l → X) (δ : ℝ) (F : Finset X) : Finset (Fin m → ℕ → X) :=
  let := Classical.decEq (Fin m → ℕ → X)
  F.biUnion fun x ↦ (approxFinset T (n + m) hl rep δ x).image
    fun (y : ℕ → X) (r : Fin m) ↦ Dynamics.oneSidedShift^[r.1] y

omit [MetricSpace X] [CompactSpace X] in
private lemma card_approxFinset_le (T : X → X) (L : ℕ) {l : ℕ} (hl : 0 < l) (rep : Fin l → X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ6 : δ < 1 / 6) (x : X) :
    (approxFinset T L hl rep δ x).card ≤
      (L + 1) * (Nat.choose L (Nat.floor (3 * δ * (L : ℝ)))) ^ 2 *
        l ^ (Nat.floor (3 * δ * (L : ℝ))) := by
  classical
  dsimp only [approxFinset]
  let rmax : ℕ := Nat.floor (3 * δ * (L : ℝ))
  have h2rmax : 2 * rmax ≤ L := by
    have hfl : (rmax : ℝ) ≤ 3 * δ * (L : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2 * (rmax : ℝ) ≤ (L : ℝ) by nlinarith)
  let KSet : Finset ℕ := (Finset.range (L + 1)).filter fun k : ℕ ↦ (1 - 3 * δ) * (L : ℝ) < (k : ℝ)
  have hcard_k : ∀ k ∈ KSet,
      ((((Finset.univ : Finset (Fin L)).powersetCard k).sigma fun _ ↦
        ((Finset.univ : Finset (Fin L)).powersetCard k) ×ˢ Finset.univ).image
        (renderApprox T L hl rep x k)).card ≤ (Nat.choose L rmax) ^ 2 * l ^ rmax := by
    intro k hk
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    have hk_lo : (1 - 3 * δ) * (L : ℝ) < (k : ℝ) := (Finset.mem_filter.mp hk).2
    have hLk_le : L - k ≤ rmax := Nat.le_floor (by
      have hsub : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := Nat.cast_sub hkL; linarith)
    refine Finset.card_image_le.trans ?_; rw [Finset.card_sigma]
    have hterm : ∀ Si ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
        (((Finset.univ : Finset (Fin L)).powersetCard k) ×ˢ
          (Finset.univ : Finset {w : Fin L → Fin l // ∀ r ∈ Si, w r = ⟨0, hl⟩})).card =
          Nat.choose L k * l ^ (L - k) := fun Si hSi ↦ by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ, card_bgWord hl Si, (Finset.mem_powersetCard.mp hSi).2]
    calc ∑ Si ∈ (Finset.univ : Finset (Fin L)).powersetCard k,
            (((Finset.univ : Finset (Fin L)).powersetCard k) ×ˢ Finset.univ).card
        = Nat.choose L k * (Nat.choose L k * l ^ (L - k)) := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (Nat.choose L (L - k)) ^ 2 * l ^ (L - k) := by rw [Nat.choose_symm hkL]; ring
      _ ≤ (Nat.choose L rmax) ^ 2 * l ^ rmax := by
          gcongr; exact choose_le_choose_of_le_half hLk_le h2rmax
  have hK : KSet.card ≤ L + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (L + 1))
  calc (KSet.biUnion _).card ≤ ∑ k ∈ KSet, _ := Finset.card_biUnion_le
    _ ≤ KSet.card * ((Nat.choose L rmax) ^ 2 * l ^ rmax) :=
        (Finset.sum_le_sum hcard_k).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ (L + 1) * (Nat.choose L rmax) ^ 2 * l ^ rmax := by
        simpa [mul_assoc] using Nat.mul_le_mul_right ((Nat.choose L rmax) ^ 2 * l ^ rmax) hK

private lemma exists_approxFinset_cover {T : X → X} (hT : Continuous T) {l : ℕ} (hl : 0 < l)
    {cell : X → Fin l} {rep : Fin l → X} {ε : ℝ} (hε : 0 < ε)
    (hcell : ∀ u : X, dist u (rep (cell u)) < ε / 8) {D : ℝ} (hD : ∀ u v : X, dist u v ≤ D)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_ε : δ < ε / 2) (hδ6 : δ < 1 / 6) {Nδ m n : ℕ} (hn1 : 1 ≤ n)
    (hN_lt_δn : (Nδ : ℝ) < δ * (n : ℝ)) (htail : 2 * D < ε * (2 : ℝ) ^ (n - 1)) (hm3n : 3 * n < m) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (F : Finset X), Dynamics.IsClosedBowenSpanning T Set.univ (n + m) (δ / 4) F →
        IsSeqBowenCover (fkPseudoOrbitSet T α δ Nδ) m ε
          (approxCoverFinset T n m hl rep δ F) := by
  classical
  let L : ℕ := n + m
  have hL_pos : 1 ≤ L := by omega
  obtain ⟨δseq, α, hδseq0, hδseq_mono, hδseq_last, hα0, _, hα_gap, hδseq_uc⟩ :=
    Dynamics.exists_pos_delta_chain_of_continuous hT (2 * L) (by positivity : 0 < δ / 4)
  refine ⟨α, hα0, fun F hF z hz ↦ ?_⟩
  obtain ⟨s, hs0, hs_mono, hs_step, hs_chain⟩ := hz
  let Bset : Set ℕ := {r : ℕ | s r ≤ L}
  have hB_ne : Bset.Nonempty := ⟨0, by
    have h0 : (s 0 : ℝ) ≤ (Nδ : ℝ) := by exact_mod_cast hs0
    have hL_r : (L : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast (rfl : L = n + m)
    exact_mod_cast (show (s 0 : ℝ) ≤ (L : ℝ) by nlinarith)⟩
  have hB_bdd : BddAbove Bset := ⟨L, fun r hr ↦ (hs_mono.id_le r).trans hr⟩
  let b : ℕ := sSup Bset
  have hsb_le : s b ≤ L := Nat.sSup_mem hB_ne hB_bdd
  have hsb1_gt : L < s (b + 1) := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hB_bdd (show b + 1 ∈ Bset from hle)) (Nat.lt_succ_self b)
  have hsb_lo : L < s b + Nδ := by have := hs_step b; omega
  have hlen_gt : (1 - 2 * δ) * (L : ℝ) < ((s b - s 0 : ℕ) : ℝ) := by
    have hs0_r : (s 0 : ℝ) ≤ (Nδ : ℝ) := by exact_mod_cast hs0
    have hsb_r : (L : ℝ) < (s b : ℝ) + (Nδ : ℝ) := by exact_mod_cast hsb_lo
    have hL_r : (L : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast (rfl : L = n + m)
    have hs0_le : s 0 ≤ s b := by exact_mod_cast (show (s 0 : ℝ) ≤ (s b : ℝ) by nlinarith)
    rw [Nat.cast_sub hs0_le]; nlinarith
  have hb_pos : 0 < b := by
    by_contra hb0; simp only [not_lt, Nat.le_zero] at hb0
    rw [hb0, Nat.sub_self, Nat.cast_zero] at hlen_gt
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos; nlinarith
  obtain ⟨k, i₀, j₀, _, hi₀, hj₀, hdist_chain⟩ := hs_chain 0 b hb_pos
  have hk_le_L : k ≤ L := by
    have := Fintype.card_le_of_injective i₀ hi₀.injective; simp at this; omega
  have hk_lo : (1 - 3 * δ) * (L : ℝ) < (k : ℝ) := by
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hsq : 0 ≤ 2 * δ ^ 2 * (L : ℝ) := by positivity
    have h2 : (1 - δ) * ((1 - 2 * δ) * (L : ℝ)) < (1 - δ) * ((s b - s 0 : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left hlen_gt (by linarith)
    nlinarith
  have hk_pos : 0 < k := by
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    exact Nat.cast_pos.mp (show (0 : ℝ) < (k : ℝ) by nlinarith)
  let i : Fin k → Fin L := fun t ↦ ⟨s 0 + (i₀ t).1, by have := (i₀ t).2; omega⟩
  have hi : StrictMono i := fun a b hab ↦ Fin.lt_def.mpr (by dsimp [i]; have := hi₀ hab; omega)
  let j : Fin k → Fin L := fun t ↦ ⟨(j₀ t).1 - (j₀ ⟨0, hk_pos⟩).1, by have := (j₀ t).2; omega⟩
  have hj : StrictMono j := fun a b hab ↦ by
    have h0a : (j₀ ⟨0, hk_pos⟩).1 ≤ (j₀ a).1 := hj₀.monotone (Fin.le_def.mpr (Nat.zero_le _))
    have hab' : (j₀ a).1 < (j₀ b).1 := hj₀ hab
    exact Fin.lt_def.mpr (by dsimp [j]; omega)
  have hind : ∀ (t : ℕ) (ht : t < k),
      dist (T^[(j ⟨t, ht⟩).1] (z (i ⟨0, hk_pos⟩).1)) (z (i ⟨t, ht⟩).1) <
        δseq ⟨2 * t, by omega⟩ := by
    intro t; induction t with
    | zero =>
      intro ht; have hj0 : (j ⟨0, ht⟩).1 = 0 := by dsimp [j]; omega
      rw [hj0, Function.iterate_zero_apply, dist_self]; exact hδseq0
    | succ t ih =>
      intro ht; have ht0 : t < k := Nat.lt_of_succ_lt ht
      let Δ : ℕ := (j ⟨t + 1, ht⟩).1 - (j ⟨t, ht0⟩).1
      have hΔ_lt : Δ < 2 * L := by have := (j ⟨t + 1, ht⟩).2; dsimp [Δ]; omega
      have hstep1 := hδseq_uc ⟨2 * t, by omega⟩ (ih ht0) Δ hΔ_lt
      have hiter_eq : T^[Δ] (T^[(j ⟨t, ht0⟩).1] (z (i ⟨0, hk_pos⟩).1)) =
          T^[(j ⟨t + 1, ht⟩).1] (z (i ⟨0, hk_pos⟩).1) := by
        rw [← Function.iterate_add_apply]; congr 1
        have hle_j : (j ⟨t, ht0⟩).1 ≤ (j ⟨t + 1, ht⟩).1 :=
          (hj (Fin.lt_def.mpr (Nat.lt_succ_self t))).le
        dsimp [Δ]; omega
      have hΔ0 : Δ = (j₀ ⟨t + 1, ht⟩).1 - (j₀ ⟨t, ht0⟩).1 := by
        have h0t : (j₀ ⟨0, hk_pos⟩).1 ≤ (j₀ ⟨t, ht0⟩).1 :=
          hj₀.monotone (Fin.le_def.mpr (Nat.zero_le _))
        have h0t1 : (j₀ ⟨0, hk_pos⟩).1 ≤ (j₀ ⟨t + 1, ht⟩).1 :=
          hj₀.monotone (Fin.le_def.mpr (Nat.zero_le _))
        dsimp [Δ, j]; omega
      have hstep2 : dist (T^[Δ] (z (i ⟨t, ht0⟩).1)) (z (i ⟨t + 1, ht⟩).1) ≤ α := by
        rw [hΔ0]; exact hdist_chain t ht
      have hgap := hα_gap ⟨2 * t + 1, by omega⟩
      have htri := dist_triangle (T^[(j ⟨t + 1, ht⟩).1] (z (i ⟨0, hk_pos⟩).1))
        (T^[Δ] (z (i ⟨t, ht0⟩).1)) (z (i ⟨t + 1, ht⟩).1)
      rw [hiter_eq, show ((⟨2 * t, by omega⟩ : Fin (2 * L)).succ) =
        (⟨2 * t + 1, by omega⟩ : Fin (2 * L)).castSucc from Fin.ext (by simp)] at hstep1
      rw [show ((⟨2 * t + 1, by omega⟩ : Fin (2 * L)).succ) = ⟨2 * (t + 1), by omega⟩ from
        Fin.ext (by simp; omega)] at hgap
      linarith
  obtain ⟨x, hxF, hx_bowen⟩ := hF (z (i ⟨0, hk_pos⟩).1) (Set.mem_univ _)
  let Si : Finset (Fin L) := Finset.univ.image i
  let Sj : Finset (Fin L) := Finset.univ.image j
  have hSi_card : Si.card = k := by
    rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
  have hSj_card : Sj.card = k := by
    rw [Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
  let wSub : {w : Fin L → Fin l // ∀ r ∈ Si, w r = ⟨0, hl⟩} :=
    ⟨fun r ↦ if r ∈ Si then ⟨0, hl⟩ else cell (z r.1), fun r hr ↦ by dsimp only; split_ifs; rfl⟩
  let y : ℕ → X := seqOf T hl rep x i j wSub.1
  have hy_mem : y ∈ approxFinset T L hl rep δ x := by
    dsimp only [approxFinset]
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_L), hk_lo⟩,
      Finset.mem_image.mpr ⟨⟨Si, Sj, wSub⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSi_card⟩,
          Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSj_card⟩,
            Finset.mem_univ _⟩⟩, ?_⟩⟩
    dsimp only [renderApprox]; split_ifs; rw [idxOf_image_eq hi, idxOf_image_eq hj]
  refine ⟨fun r : Fin m ↦ Dynamics.oneSidedShift^[r.1] y, ?_, fun r ↦ ?_⟩
  · unfold approxCoverFinset
    let := Classical.decEq (Fin m → ℕ → X)
    exact Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_image.mpr ⟨y, hy_mem, rfl⟩⟩
  refine seqMetric_iterate_shift_lt_of_prefix (x := z) (y := y) hn1 hε (fun q hq ↦ ?_)
    (fun q ↦ hD _ _) htail r.1 r.2
  have hqL : q < L := by omega
  by_cases hex : ∃ t : Fin k, i t = ⟨q, hqL⟩
  · obtain ⟨t, htq⟩ := hex
    have hq_eq : q = (i t).1 := congrArg Fin.val htq.symm
    rw [hq_eq]; dsimp only [y]; rw [seqOf_apply_eq_iterate hi t]
    have hbw_le : dist (T^[(j t).1] (z (i ⟨0, hk_pos⟩).1)) (T^[(j t).1] x) ≤ δ / 4 := by
      obtain ⟨m', hm'⟩ : ∃ m', L = m' + 1 := ⟨L - 1, by omega⟩
      have hx' : Dynamics.bowenDist T (m' + 1) (z (i ⟨0, hk_pos⟩).1) x ≤ δ / 4 := hm' ▸ hx_bowen
      rw [Dynamics.bowenDist_succ, Finset.sup'_le_iff] at hx'
      exact hx' ⟨(j t).1, hm' ▸ (j t).2⟩ (Finset.mem_univ _)
    have hind_t : dist (T^[(j t).1] (z (i ⟨0, hk_pos⟩).1)) (z (i t).1) < δ / 4 := by
      have h2 : δseq ⟨2 * t.1, by omega⟩ ≤ δseq ⟨2 * L, Nat.lt_succ_self _⟩ :=
        hδseq_mono.monotone (Fin.le_def.mpr (by dsimp; have := t.2; omega))
      rw [hδseq_last] at h2; exact (hind t.1 t.2).trans_le h2
    linarith [dist_triangle_left (z (i t).1) (T^[(j t).1] x) (T^[(j t).1] (z (i ⟨0, hk_pos⟩).1))]
  · dsimp only [y]; rw [seqOf_apply_eq_rep hqL hex]
    have hnot_Si : (⟨q, hqL⟩ : Fin L) ∉ Si := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨t, _, htq⟩; exact hex ⟨t, htq⟩
    have hw_eq : wSub.1 ⟨q, hqL⟩ = cell (z q) := by dsimp only [wSub]; split_ifs; rfl
    rw [hw_eq]; linarith [hcell (z q)]

private lemma fkpoCovSum_le_of_approxFinset {T : X → X} (f : C(X, ℝ)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u : X, |f u| ≤ M)
    {ω : ℝ → ℝ} (hω_bd : ∀ ⦃u v : X⦄ {r : ℝ}, dist u v ≤ r → |f u - f v| ≤ ω r)
    {l : ℕ} (hl : 0 < l) (rep : Fin l → X) {ε δ : ℝ} (_hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ6 : δ < 1 / 6) {Nδ m n : ℕ} (hm3n : 3 * n < m) (hnm_δ : (n : ℝ) < δ * (m : ℝ)) {α : ℝ}
    (hcov : ∀ (F : Finset X), Dynamics.IsClosedBowenSpanning T Set.univ (n + m) (δ / 4) F →
      IsSeqBowenCover (fkPseudoOrbitSet T α δ Nδ) m ε
        (approxCoverFinset T n m hl rep δ F)) :
    fkpoCovSum T f α δ Nδ m ε ≤
      ENNReal.ofReal (((n + m + 1 : ℕ) : ℝ) *
        ((Nat.choose (n + m) (Nat.floor (3 * δ * ((n + m : ℕ) : ℝ))) : ℝ) ^ 2) *
        (l : ℝ) ^ (Nat.floor (3 * δ * ((n + m : ℕ) : ℝ))) *
        Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M)) *
      Dynamics.metricBowenSpanSum T f Set.univ 1 (δ / 4) (n + m) := by
  classical
  let L : ℕ := n + m
  let rmax : ℕ := Nat.floor (3 * δ * (L : ℝ))
  have hpos_factor : 0 < ((L + 1 : ℕ) : ℝ) *
      ((Nat.choose L rmax : ℝ) ^ 2) * (l : ℝ) ^ rmax *
      Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M) := by
    have h1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos L)
    have h2 : (0 : ℝ) < (Nat.choose L rmax : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by
      have hfl : (rmax : ℝ) ≤ 3 * δ * (L : ℝ) := Nat.floor_le (by positivity)
      have hL_r : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      exact_mod_cast (show (rmax : ℝ) ≤ (L : ℝ) by nlinarith)))
    have h3 : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    positivity
  let Cconst : ℝ≥0∞ := ENNReal.ofReal (((L + 1 : ℕ) : ℝ) *
    ((Nat.choose L rmax : ℝ) ^ 2) * (l : ℝ) ^ rmax *
    Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M))
  have hC_ne_zero : Cconst ≠ 0 := (ENNReal.ofReal_pos.mpr hpos_factor).ne'
  have hC_ne_top : Cconst ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hC_ne_zero hC_ne_top, Dynamics.metricBowenSpanSum_def]
  refine le_iInf₂ fun F hF ↦ ?_
  rw [ENNReal.inv_mul_le_iff hC_ne_zero hC_ne_top]
  let W (v : Fin m → (ℕ → X)) : ℝ≥0∞ :=
    ⨆ (z : ℕ → X) (_ : ∀ r : Fin m, seqMetric (Dynamics.oneSidedShift^[r.1] z) (v r) < ε),
      ENNReal.ofReal (Real.exp (seqBirkhoffSum f m z))
  have hW_y : ∀ x : X, ∀ y ∈ approxFinset T L hl rep δ x,
      W (fun r : Fin m ↦ Dynamics.oneSidedShift^[r.1] y) ≤
        ENNReal.ofReal (Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M)) *
          ENNReal.ofReal (Real.exp (1 * ∑ r ∈ Finset.range L, f (T^[r] x))) := by
    intro x y hy; dsimp only [approxFinset] at hy
    rcases Finset.mem_biUnion.mp hy with ⟨k, hk_mem, hyp⟩
    rcases Finset.mem_image.mp hyp with ⟨p, hp_mem, rfl⟩
    have hk_lo : (1 - 3 * δ) * (L : ℝ) < (k : ℝ) := (Finset.mem_filter.mp hk_mem).2
    have hSi_card : p.1.card = k :=
      (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp_mem).1).2
    have hSj_card : p.2.1.card = k :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp_mem).2).1).2
    refine iSup₂_le fun z hz ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hzy_dist : ∀ r < m, dist (z r) (renderApprox T L hl rep x k p r) ≤ ε := fun r hr ↦ by
      have hm_lt := hz ⟨r, hr⟩
      have hd := dist_apply_le_two_pow_mul_seqMetric
        (Dynamics.oneSidedShift^[r] z)
        (Dynamics.oneSidedShift^[r] (renderApprox T L hl rep x k p)) 0
      rw [Dynamics.oneSidedShift_iterate_apply, Dynamics.oneSidedShift_iterate_apply,
        zero_add, pow_zero, one_mul] at hd; linarith
    have hdiff_zy : seqBirkhoffSum f m z - seqBirkhoffSum f m (renderApprox T L hl rep x k p) ≤
        (m : ℝ) * ω ε := by
      rw [seqBirkhoffSum_def, seqBirkhoffSum_def, ← Finset.sum_sub_distrib]
      exact ((Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
        (Finset.sum_le_sum fun r hr ↦ hω_bd (hzy_dist r (Finset.mem_range.mp hr)))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul])
    have hrender_eq : renderApprox T L hl rep x k p =
        seqOf T hl rep x (idxOf p.1 hSi_card) (idxOf p.2.1 hSj_card) p.2.2.1 := by
      dsimp only [renderApprox]; split_ifs; rfl
    have hdiff_yx :
        seqBirkhoffSum f m (renderApprox T L hl rep x k p) - ∑ r ∈ Finset.range m, f (T^[r] x) ≤
          12 * δ * (m : ℝ) * M := by
      rw [hrender_eq]
      exact seqBirkhoffSum_seqOf_sub_le f hM0 hM x (strictMono_idxOf p.1 hSi_card)
        (strictMono_idxOf p.2.1 hSj_card) (rfl : L = n + m) hδ0 hδ6 hm3n hnm_δ hk_lo
    have htail_x :
        (∑ r ∈ Finset.range m, f (T^[r] x)) - ∑ r ∈ Finset.range L, f (T^[r] x) ≤ (n : ℝ) * M := by
      have hmL : m ≤ L := by dsimp [L]; omega
      have hsplit := (Finset.sum_range_add_sum_Ico (fun r ↦ f (T^[r] x)) hmL).symm
      have hico : -(∑ r ∈ Finset.Ico m L, f (T^[r] x)) ≤ (n : ℝ) * M := by
        refine ((neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ hM _))).trans_eq ?_
        rw [Finset.sum_const, _root_.nsmul_eq_mul, Nat.card_Ico]
        exact congrArg (· * M) (by exact_mod_cast (show L - m = n by dsimp [L]; omega))
      linarith
    linarith
  calc fkpoCovSum T f α δ Nδ m ε
      ≤ ∑ v ∈ F.biUnion (fun x ↦ (approxFinset T L hl rep δ x).image
          fun (y : ℕ → X) (r : Fin m) ↦ Dynamics.oneSidedShift^[r.1] y), W v := by
        convert fkpoCovSum_le_of_isSeqBowenCover (hcov F hF); ext; simp [approxCoverFinset, L]
    _ ≤ ∑ x ∈ F, ∑ v ∈ (approxFinset T L hl rep δ x).image
          (fun (y : ℕ → X) (r : Fin m) ↦ Dynamics.oneSidedShift^[r.1] y), W v :=
        sum_biUnion_le_sum_sum F _ W
    _ ≤ ∑ x ∈ F, ∑ y ∈ approxFinset T L hl rep δ x,
          W (fun r : Fin m ↦ Dynamics.oneSidedShift^[r.1] y) :=
        Finset.sum_le_sum fun x _ ↦ sum_image_le_sum _ _ W
    _ ≤ ∑ x ∈ F, ∑ _y ∈ approxFinset T L hl rep δ x,
          ENNReal.ofReal (Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M)) *
            ENNReal.ofReal (Real.exp (1 * ∑ r ∈ Finset.range L, f (T^[r] x))) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦ hW_y x y hy
    _ ≤ ∑ x ∈ F, Cconst * ENNReal.ofReal (Real.exp (1 * ∑ r ∈ Finset.range L, f (T^[r] x))) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.sum_const, _root_.nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ bot_le; dsimp only [Cconst]
        have hcard_r : ((approxFinset T L hl rep δ x).card : ℝ) ≤
            ((L + 1 : ℕ) : ℝ) * ((Nat.choose L rmax : ℝ) ^ 2) * (l : ℝ) ^ rmax := by
          exact_mod_cast card_approxFinset_le T L hl rep hδ0 hδ6 x
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right hcard_r (Real.exp_nonneg _)).trans_eq (by ring))
    _ = Cconst * ∑ x ∈ F, ENNReal.ofReal (Real.exp (1 * ∑ r ∈ Finset.range L, f (T^[r] x))) := by
        rw [Finset.mul_sum]

private lemma log_fkpoCovSum_div_le {cov uL r₀ M ωε δ η : ℝ} {l m n : ℕ}
    (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hδ0 : 0 < δ) (hδ6 : δ < 1 / 6)
    (hnm_δ : (n : ℝ) < δ * (m : ℝ))
    (hcov_pos : 0 < cov) (huL_pos : 0 < uL) (huL_le : uL ≤ Real.exp (r₀ * ((n + m : ℕ) : ℝ)))
    (hcov_le : cov ≤ ((n + m + 1 : ℕ) : ℝ) *
      ((Nat.choose (n + m) (Nat.floor (3 * δ * ((n + m : ℕ) : ℝ))) : ℝ) ^ 2) *
      (l : ℝ) ^ (Nat.floor (3 * δ * ((n + m : ℕ) : ℝ))) *
      Real.exp ((m : ℝ) * (ωε + 12 * δ * M) + (n : ℝ) * M) * uL)
    (hBm : Real.log ((n + 2 : ℕ) : ℝ) + (n : ℝ) * M + (n : ℝ) * |r₀| ≤ (η / 4) * (m : ℝ))
    (hs_mul : 2 * Real.sqrt (m : ℝ) ≤ (η / 2) * (m : ℝ)) :
    let c : ℝ := 3 * δ * (1 + δ)
    Real.log cov / (m : ℝ) ≤
      r₀ + (ωε + (2 * (1 + δ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) +
        c * Real.log (l : ℝ) + 12 * δ * M)) + (3 / 4) * η := by
  intro c
  let L : ℕ := n + m
  let rmax : ℕ := Nat.floor (3 * δ * (L : ℝ))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hL_r : (L : ℝ) = (n : ℝ) + (m : ℝ) := by exact_mod_cast (rfl : L = n + m)
  have hL_le_1d_m : (L : ℝ) ≤ (1 + δ) * (m : ℝ) := by nlinarith
  have hrmax_le_L : rmax ≤ L := by
    have hfl : (rmax : ℝ) ≤ 3 * δ * (L : ℝ) := Nat.floor_le (by positivity)
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    exact_mod_cast (show (rmax : ℝ) ≤ (L : ℝ) by nlinarith)
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c < 1 := by dsimp [c]; nlinarith
  have hrmax_le_cm : (rmax : ℝ) ≤ c * (m : ℝ) := by
    have hfl : (rmax : ℝ) ≤ 3 * δ * (L : ℝ) := Nat.floor_le (by positivity); dsimp [c]; nlinarith
  have hrmax_le_cL : (rmax : ℝ) ≤ c * (L : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  let Fconst : ℝ := ((L + 1 : ℕ) : ℝ) *
    ((Nat.choose L rmax : ℝ) ^ 2) * (l : ℝ) ^ rmax *
    Real.exp ((m : ℝ) * (ωε + 12 * δ * M) + (n : ℝ) * M)
  have hch_pos : (0 : ℝ) < (Nat.choose L rmax : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrmax_le_L)
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFconst_pos : 0 < Fconst := by dsimp [Fconst]; positivity
  have hlog_le : Real.log cov ≤ Real.log Fconst + r₀ * (L : ℝ) :=
    (Real.log_le_log hcov_pos hcov_le).trans ((Real.log_mul hFconst_pos.ne' huL_pos.ne').trans_le
      (add_le_add le_rfl ((Real.log_le_log huL_pos huL_le).trans_eq (Real.log_exp _))))
  have hlog_choose : Real.log (Nat.choose L rmax : ℝ) ≤
      (L : ℝ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) := by
    have hb : 0 < (1 + Real.sqrt c) / (Real.sqrt c) ^ c :=
      div_pos (by positivity) (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hc0) c)
    calc Real.log (Nat.choose L rmax : ℝ)
        ≤ Real.log (((1 + Real.sqrt c) / (Real.sqrt c) ^ c) ^ (L : ℝ)) :=
          Real.log_le_log hch_pos (choose_le_geom_pow hc0 hc1 hrmax_le_cL)
      _ = (L : ℝ) * Real.log ((1 + Real.sqrt c) / (Real.sqrt c) ^ c) := Real.log_rpow hb _
      _ = (L : ℝ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) := by
          congr 1; rw [Real.log_div (by positivity)
            (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hc0) c).ne',
            Real.log_rpow (Real.sqrt_pos.mpr hc0), Real.log_sqrt hc0.le]; ring
  have hlog_L1 : Real.log ((L + 1 : ℕ) : ℝ) ≤
      Real.log ((n + 2 : ℕ) : ℝ) + 2 * Real.sqrt (m : ℝ) := by
    have hprod : ((L + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast (show L + 1 ≤ (n + 2) * m by dsimp [L]; nlinarith)
    have hlog_m : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hsq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [← Nat.cast_ofNat, ← Real.log_pow, Real.sq_sqrt hm_pos_r.le]
      have hle : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos_r)).trans (by linarith)
      linarith
    exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos L)) hprod).trans
      ((Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) hm_pos_r.ne').trans_le (by linarith))
  have hlog_lpow : Real.log ((l : ℝ) ^ rmax) ≤ c * (m : ℝ) * Real.log (l : ℝ) := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right hrmax_le_cm (Real.log_nonneg (by exact_mod_cast hl))
  have hlog_Fconst : Real.log Fconst ≤
      Real.log ((n + 2 : ℕ) : ℝ) + 2 * Real.sqrt (m : ℝ) +
        2 * ((L : ℝ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c)) +
        c * (m : ℝ) * Real.log (l : ℝ) +
        ((m : ℝ) * (ωε + 12 * δ * M) + (n : ℝ) * M) := by
    dsimp only [Fconst]
    have hA : 0 < ((L + 1 : ℕ) : ℝ) * ((Nat.choose L rmax : ℝ) ^ 2) * (l : ℝ) ^ rmax :=
      pos_of_mul_pos_left hFconst_pos (Real.exp_nonneg _)
    have hB : 0 < ((L + 1 : ℕ) : ℝ) * ((Nat.choose L rmax : ℝ) ^ 2) :=
      pos_of_mul_pos_left hA (pow_nonneg hl_pos.le rmax)
    rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul hB.ne' (pow_ne_zero rmax hl_pos.ne'),
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L))
        (pow_ne_zero 2 hch_pos.ne'), Real.log_pow, Nat.cast_ofNat]
    linarith
  have hent_nonneg : 0 ≤ Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c := by
    have h1 : (1 : ℝ) ≤ (Nat.choose L rmax : ℝ) := by exact_mod_cast Nat.choose_pos hrmax_le_L
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega : 1 ≤ L)
    exact nonneg_of_mul_nonneg_right ((Real.log_nonneg h1).trans hlog_choose) hL_pos_r
  have hr₀L : r₀ * (L : ℝ) ≤ r₀ * (m : ℝ) + (n : ℝ) * |r₀| := by
    rw [hL_r]; nlinarith [le_abs_self r₀]
  have hchoose_m : 2 * ((L : ℝ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c)) ≤
      2 * (1 + δ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) * (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le_1d_m hent_nonneg)
      (by norm_num)).trans_eq (by ring)
  have hF_step : Real.log Fconst ≤
      (ωε + (2 * (1 + δ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) +
        c * Real.log (l : ℝ) + 12 * δ * M)) * (m : ℝ) +
        (Real.log ((n + 2 : ℕ) : ℝ) + (n : ℝ) * M) + 2 * Real.sqrt (m : ℝ) :=
    (hlog_Fconst.trans (add_le_add (add_le_add (add_le_add le_rfl hchoose_m) le_rfl)
      le_rfl)).trans_eq (by ring)
  rw [div_le_iff₀ hm_pos_r]
  exact (hlog_le.trans (add_le_add hF_step hr₀L)).trans (by linarith)

private lemma upper_eps_bound_of_claim [Nonempty X] {T : X → X} (hT : Continuous T) (f : C(X, ℝ))
    (Nδ : ℝ → ℕ) (hN : ∀ δ > 0, 1 ≤ Nδ δ) {ε : ℝ} (hε : 0 < ε)
    {ω : ℝ → ℝ} (hω_bd : ∀ ⦃x y : X⦄ {r : ℝ}, dist x y ≤ r → |f x - f y| ≤ ω r) :
    limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
      expGrowthSup fun m ↦ fkpoSepSum T f α δ (Nδ δ) m (2 * ε)) (𝓝[>] (0 : ℝ)) ≤
      Dynamics.topologicalPressure T f Set.univ + (ω ε : EReal) := by
  classical
  obtain ⟨l, hl_pos, cell, rep, hcell⟩ :=
    exists_finite_ball_partition (X := X) (by positivity : 0 < ε / 8)
  obtain ⟨D, _, hD⟩ := exists_dist_le_of_compactSpace (X := X)
  obtain ⟨M, hM0, hM⟩ := Dynamics.exists_abs_le_of_continuous f
  let gEnt : ℝ → ℝ := fun δ ↦
    let c : ℝ := 3 * δ * (1 + δ)
    2 * (1 + δ) * (Real.log (1 + Real.sqrt c) - (c / 2) * Real.log c) +
      c * Real.log (l : ℝ) + 12 * δ * M
  have hgEnt_tendsto : Tendsto gEnt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont_c : Continuous fun δ : ℝ ↦ 3 * δ * (1 + δ) :=
      (continuous_const.mul continuous_id).mul (continuous_const.add continuous_id)
    have ht_nhds : ∀ {h : ℝ → ℝ}, Continuous h →
        Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) := fun hc ↦
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc_tendsto : Tendsto (fun δ : ℝ ↦ 3 * δ * (1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using ht_nhds hcont_c)
        (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
          mul_pos (mul_pos (by norm_num) hδ) (by linarith))
    have hfac : Tendsto (fun δ : ℝ ↦ 2 * (1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝 2) :=
      (ht_nhds (by fun_prop : Continuous fun δ : ℝ ↦ 2 * (1 + δ))).trans_eq (by ring)
    have h2 : Tendsto (fun δ : ℝ ↦ (3 * δ * (1 + δ)) * Real.log (l : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (ht_nhds (by fun_prop : Continuous fun δ : ℝ ↦ (3 * δ * (1 + δ)) * Real.log (l : ℝ))).trans_eq
        (by ring)
    have h3 : Tendsto (fun δ : ℝ ↦ 12 * δ * M) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (ht_nhds (by fun_prop : Continuous fun δ : ℝ ↦ 12 * δ * M)).trans_eq (by ring)
    simpa [gEnt] using ((hfac.mul (tendsto_choose_entropy_bound.comp hc_tendsto)).add h2).add h3
  have hdelta_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup fun m ↦ fkpoSepSum T f α δ (Nδ δ) m (2 * ε)) ≤
        expGrowthSup (Dynamics.metricBowenSpanSum T f Set.univ 1 (δ / 4)) +
          ((ω ε + gEnt δ : ℝ) : EReal) := by
    refine ((eventually_nhdsWithin_of_forall fun δ (hδ0 : 0 < δ) ↦ hδ0).and
      (Ioo_mem_nhdsGT (lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 6)))).mono
      fun δ ⟨hδ0, hδ_ioo⟩ ↦ ?_
    have hδ_ε : δ < ε / 2 := lt_of_lt_of_le hδ_ioo.2 (min_le_left _ _)
    have hδ6 : δ < 1 / 6 := lt_of_lt_of_le hδ_ioo.2 (min_le_right _ _)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((Nδ δ : ℝ) / δ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 * D / ε + 1)
    let n : ℕ := max 1 (max n₁ n₂)
    have hn1 : 1 ≤ n := le_max_left 1 _
    have hN_lt_δn : (Nδ δ : ℝ) < δ * (n : ℝ) := by
      have hdiv : (Nδ δ : ℝ) / δ < (n : ℝ) :=
        hn₁.trans_le (by exact_mod_cast (le_max_left n₁ n₂).trans (le_max_right 1 _))
      have := (div_lt_iff₀ hδ0).mp hdiv; linarith [mul_comm (n : ℝ) δ]
    have htail : 2 * D < ε * (2 : ℝ) ^ (n - 1) :=
      (exists_tail_pow_bound hε n₂ hn₂).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right
          (max_le (le_max_left 1 _) ((le_max_right n₁ n₂).trans (le_max_right 1 _))) 1)) hε.le)
    refine ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
    let u := Dynamics.metricBowenSpanSum T f Set.univ 1 (δ / 4)
    have hu_lt_top : expGrowthSup u < ⊤ :=
      (expGrowthSup_monotone fun k ↦ Dynamics.metricBowenSpanSum_le_metricBowenSepSum T f Set.univ
        1 (by positivity : 0 < δ / 4) k).trans_lt
        (Dynamics.expGrowthSup_metricBowenSepSum_lt_top T f Set.univ 1 (by positivity : 0 < δ / 4))
    have hu_ge_negM : ((-M : ℝ) : EReal) ≤ expGrowthSup u := by
      rw [← Dynamics.expGrowthSup_ofReal_exp (-M)]
      refine expGrowthSup_monotone fun k ↦ le_iInf₂ fun F hF ↦ ?_
      obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y, hyF, _⟩ := hF x₀ (Set.mem_univ x₀)
      have hsum : (-M) * (k : ℝ) ≤ 1 * ∑ i ∈ Finset.range k, f (T^[i] y) := by
        rw [one_mul]
        have habs : |∑ i ∈ Finset.range k, f (T^[i] y)| ≤ (k : ℝ) * M :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hM _).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]))
        linarith [neg_le_of_abs_le habs]
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum)).trans
        (Finset.single_le_sum (f := fun z ↦
          ENNReal.ofReal (Real.exp (1 * ∑ i ∈ Finset.range k, f (T^[i] z))))
          (fun _ _ ↦ bot_le) hyF)
    have hu_ne_bot : expGrowthSup u ≠ ⊥ := fun hbot ↦ by
      rw [hbot] at hu_ge_negM; exact not_le_of_gt (EReal.bot_lt_coe (-M)) hu_ge_negM
    let r₀ : ℝ := (expGrowthSup u).toReal + η / 4
    have hr₀_gt : expGrowthSup u < (r₀ : EReal) := by
      rw [← EReal.coe_toReal hu_lt_top.ne hu_ne_bot, EReal.coe_lt_coe_iff]; dsimp [r₀]; linarith
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_le_exp hr₀_gt)
    let B : ℝ := Real.log ((n + 2 : ℕ) : ℝ) + (n : ℝ) * M + (n : ℝ) * |r₀|
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((n : ℝ) / δ)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (B / (η / 4))
    obtain ⟨m₃, hm₃⟩ := exists_nat_gt (16 / (η ^ 2))
    let m : ℕ := max (max 1 (3 * n + 1)) (max (max m₁ m₂) (max m₃ K₀))
    have hm1 : 1 ≤ m := (le_max_left 1 _).trans (le_max_left _ _)
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm3n : 3 * n < m := by
      have : 3 * n + 1 ≤ m := (le_max_right 1 _).trans (le_max_left _ _); omega
    have hnm_δ : (n : ℝ) < δ * (m : ℝ) := by
      have hdiv : (n : ℝ) / δ < (m : ℝ) :=
        hm₁.trans_le (by
          exact_mod_cast (le_max_left m₁ m₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have := (div_lt_iff₀ hδ0).mp hdiv; linarith [mul_comm (m : ℝ) δ]
    have hBm : B ≤ (η / 4) * (m : ℝ) := by
      have hdiv : B / (η / 4) < (m : ℝ) :=
        hm₂.trans_le (by
          exact_mod_cast (le_max_right m₁ m₂).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have := (div_lt_iff₀ (by positivity : 0 < η / 4)).mp hdiv
      linarith [mul_comm (m : ℝ) (η / 4)]
    have hs_mul : 2 * Real.sqrt (m : ℝ) ≤ (η / 2) * (m : ℝ) := by
      have h1 : 16 / (η ^ 2) < (m : ℝ) :=
        hm₃.trans_le (by
          exact_mod_cast (le_max_left m₃ K₀).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have h2 : (4 / η) ^ 2 ≤ (m : ℝ) := by
        rw [show (4 / η) ^ 2 = 16 / (η ^ 2) by ring]; exact h1.le
      have h3 : 4 / η ≤ Real.sqrt (m : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h2)
      have h4 : (4 / η) * η ≤ Real.sqrt (m : ℝ) * η := mul_le_mul_of_nonneg_right h3 hη.le
      rw [div_mul_cancel₀ _ hη.ne'] at h4
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos_r.le
      nlinarith
    obtain ⟨α, hα0, hcov⟩ :=
      exists_approxFinset_cover hT hl_pos hε hcell hD hδ0 hδ_ε hδ6 hn1 hN_lt_δn htail hm3n
    refine (iInf₂_le α hα0).trans ((expGrowthSup_monotone fun k ↦
      fkpoSepSum_two_mul_le_fkpoCovSum T f α δ (Nδ δ) k hε).trans
      ((expGrowthSup_fkpoCovSum_le_log_div T f hα0 hδ0 (hN δ hδ0) hε hm1).trans ?_))
    rw [add_assoc, ← EReal.coe_add, ← EReal.coe_toReal hu_lt_top.ne hu_ne_bot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    let L : ℕ := n + m
    have hL_ge_K₀ : K₀ ≤ L :=
      (le_max_right m₃ K₀).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (Nat.le_add_left m n)))
    have huL_pos : 0 < u L := Dynamics.metricBowenSpanSum_pos T f Set.univ_nonempty 1 (δ / 4) L
    have huL_lt_top : u L < ⊤ :=
      Dynamics.metricBowenSpanSum_lt_top T f Set.univ 1 (by positivity : 0 < δ / 4) L
    have huL_le : (u L).toReal ≤ Real.exp (r₀ * (L : ℝ)) := by
      have h1 := hK₀ L hL_ge_K₀; rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at h1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_nonneg _))
    have hcov_pos : 0 < (fkpoCovSum T f α δ (Nδ δ) m ε).toReal :=
      ENNReal.toReal_pos (fkpoCovSum_pos T f hα0 hδ0 (hN δ hδ0) m ε).ne'
        (fkpoCovSum_lt_top T f α δ (Nδ δ) m hε).ne
    have hcov_le : (fkpoCovSum T f α δ (Nδ δ) m ε).toReal ≤ ((L + 1 : ℕ) : ℝ) *
        ((Nat.choose L (Nat.floor (3 * δ * (L : ℝ))) : ℝ) ^ 2) *
        (l : ℝ) ^ (Nat.floor (3 * δ * (L : ℝ))) *
        Real.exp ((m : ℝ) * (ω ε + 12 * δ * M) + (n : ℝ) * M) * (u L).toReal := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top huL_lt_top.ne)
        (fkpoCovSum_le_of_approxFinset f hM0 hM hω_bd hl_pos rep hε hδ0 hδ6 hm3n hnm_δ hcov)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    refine (log_fkpoCovSum_div_le hl_pos hm1 hδ0 hδ6 hnm_δ hcov_pos
      (ENNReal.toReal_pos huL_pos.ne' huL_lt_top.ne) huL_le hcov_le hBm hs_mul).trans_eq ?_
    dsimp [r₀, gEnt]; ring
  have hlim_rhs :
      limsup (fun δ ↦ ((ω ε + gEnt δ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = (ω ε : EReal) := by
    have ht_real : Tendsto (fun δ : ℝ ↦ ω ε + gEnt δ) (𝓝[>] (0 : ℝ)) (𝓝 (ω ε)) := by
      simpa using tendsto_const_nhds.add hgEnt_tendsto
    exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _ |>.comp ht_real).limsup_eq
  calc limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun m ↦ fkpoSepSum T f α δ (Nδ δ) m (2 * ε)) (𝓝[>] (0 : ℝ))
      ≤ limsup (fun δ ↦ expGrowthSup (Dynamics.metricBowenSpanSum T f Set.univ 1 (δ / 4)) +
          ((ω ε + gEnt δ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := limsup_le_limsup hdelta_bound
    _ ≤ limsup (fun δ ↦ expGrowthSup (Dynamics.metricBowenSpanSum T f Set.univ 1 (δ / 4)))
          (𝓝[>] (0 : ℝ)) +
        limsup (fun δ ↦ ((ω ε + gEnt δ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) :=
        EReal.limsup_add_le
          (Or.inr (by rw [hlim_rhs]; exact EReal.coe_ne_top _))
          (Or.inr (by rw [hlim_rhs]; exact EReal.coe_ne_bot _))
    _ = Dynamics.topologicalPressure T f Set.univ + (ω ε : EReal) := by
        rw [hlim_rhs]; congr 1
        have hdiv4 : Tendsto (fun δ : ℝ ↦ δ / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
          have hc : Continuous fun δ : ℝ ↦ δ / 4 := continuous_id.div_const 4
          exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ div_pos hδ (by norm_num))
        exact ((Dynamics.tendsto_expGrowthSup_metricBowenSpanSum_eq_topologicalPressure T f).comp
          hdiv4).limsup_eq

/-- Upper bound in Theorem 2.8: `pfkpo T f Nδ ≤ Dynamics.topologicalPressure T f Set.univ`. -/
theorem pfkpo_le_topologicalPressure [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : C(X, ℝ)) (Nδ : ℝ → ℕ) (hN : ∀ δ > 0, 1 ≤ Nδ δ) :
    pfkpo T f Nδ ≤ Dynamics.topologicalPressure T f Set.univ := by
  rw [pfkpo_eq_sep T f Nδ]
  refine iSup₂_le fun ε hε ↦ ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨ω, r, hr, hr_le, hω_le, hω_bd⟩ := exists_uniform_osc_radius f hε hη
  have hbound := upper_eps_bound_of_claim hT f Nδ hN (half_pos hr) hω_bd
  rw [show 2 * (r / 2) = r by ring] at hbound
  calc limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun m ↦ fkpoSepSum T f α δ (Nδ δ) m ε) (𝓝[>] (0 : ℝ))
      ≤ limsup (fun δ ↦ ⨅ (α : ℝ) (_ : 0 < α),
          expGrowthSup fun m ↦ fkpoSepSum T f α δ (Nδ δ) m r) (𝓝[>] (0 : ℝ)) :=
        limsup_le_limsup (Eventually.of_forall fun δ ↦ le_iInf₂ fun α hα ↦ (iInf₂_le α hα).trans
          (expGrowthSup_monotone fun m ↦ fkpoSepSum_antitone_eps T f α δ (Nδ δ) m hr_le))
    _ ≤ Dynamics.topologicalPressure T f Set.univ + (ω (r / 2) : EReal) := hbound
    _ ≤ Dynamics.topologicalPressure T f Set.univ + (η : EReal) :=
        add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hω_le)

/-- Theorem 2.8: For any continuous map $T : X \to X$ on a nonempty compact metric space $X$,
any continuous potential $f \in C(X, \mathbb{R})$, and any block-bound family
$N_\delta \ge 1$ ($\delta > 0$), the Feldman–Katok pseudo-orbit pressure equals classical
topological pressure: $PFKPO(X, T, f) = P(X, T, f)$. -/
theorem pfkpo_eq_topologicalPressure [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : C(X, ℝ)) (Nδ : ℝ → ℕ) (hN : ∀ δ > 0, 1 ≤ Nδ δ) :
    pfkpo T f Nδ = Dynamics.topologicalPressure T f Set.univ :=
  le_antisymm (pfkpo_le_topologicalPressure hT f Nδ hN) (topologicalPressure_le_pfkpo T f Nδ hN)

end PressureEquality

section RemarkInfDeltaAndPeriodic

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Remark 2.9(1): Replacing $\limsup_{\delta \to 0^+}$ by $\inf_{\delta > 0}$ in the definition
of $PFKPO(X, T, f)$ yields the same topological pressure $P(X, T, f)$. -/
theorem pfkpo_inf_delta_eq_topologicalPressure [Nonempty X] {T : X → X} (hT : Continuous T)
    (f : C(X, ℝ)) (Nδ : ℝ → ℕ) (hN : ∀ δ > 0, 1 ≤ Nδ δ) :
    Dynamics.topologicalPressure T f Set.univ =
      ⨆ (ε : ℝ) (_ : 0 < ε), ⨅ (δ : ℝ) (_ : 0 < δ), pfkpoEpsDelta T f Nδ ε δ := by
  refine le_antisymm ?_ ?_
  · rw [Dynamics.topologicalPressure_eq_iSup_metricBowenSepSum T f]
    refine iSup₂_le fun ε hε ↦ ereal_le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨ω, r, hr, hr_le, hω_le, hω_bd⟩ := exists_uniform_osc_radius f hε hη
    have hstep : ∀ δ > (0 : ℝ),
        expGrowthSup (Dynamics.metricBowenSepSum T f Set.univ 1 ε) ≤
          (η : EReal) + pfkpoEpsDelta T f Nδ (r / 2) δ := fun δ hδ ↦ by
      rw [pfkpoEpsDelta_def]
      refine ereal_le_const_add_iInf₂ ⟨1, zero_lt_one⟩ η fun α hα ↦
        (expGrowthSup_monotone fun n ↦
          (Dynamics.metricBowenSepSum_antitone_eps T f Set.univ 1 n hr_le).trans
            (metricBowenSepSum_le_fkpoSepSum T f hα hδ (hN δ hδ) hr n)).trans
          (expGrowthSup_fkpoSepSum_le_const_add_spanSum T f α δ (Nδ δ) le_rfl hω_le
            (fun _ _ hxy ↦ hω_bd hxy))
    exact (ereal_le_const_add_iInf₂ ⟨1, zero_lt_one⟩ η hstep).trans (by
      rw [add_comm]
      exact add_le_add_left
        (le_iSup₂ (f := fun (s : ℝ) (_ : 0 < s) ↦ ⨅ (δ : ℝ) (_ : 0 < δ),
          pfkpoEpsDelta T f Nδ s δ) (r / 2) (half_pos hr)) _)
  · rw [← pfkpo_eq_topologicalPressure hT f Nδ hN, pfkpo_def]
    refine iSup₂_le fun ε hε ↦ ?_
    have hinf_le : (⨅ (δ : ℝ) (_ : 0 < δ), pfkpoEpsDelta T f Nδ ε δ) ≤ pfkpoEps T f Nδ ε := by
      rw [pfkpoEps_def, Filter.limsup_eq]
      refine le_sInf fun a ha ↦ ?_
      obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ :=
        ((eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ hδ).and ha).exists
      exact (iInf₂_le δ₀ hδ₀_pos).trans hδ₀_le
    exact hinf_le.trans (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ pfkpoEps T f Nδ r) ε hε)

omit [MetricSpace X] [CompactSpace X] in
/-- The set of periodic $\alpha$-pseudo-orbits in $X^{\mathbb{N}}$. -/
@[expose] def periodicAlphaPseudoOrbitSet {Y : Type*} [PseudoMetricSpace Y] (T : Y → Y)
    (α : ℝ) : Set (ℕ → Y) :=
  {x ∈ alphaPseudoOrbitSet T α | ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x}

omit [MetricSpace X] [CompactSpace X] in
/-- Definitional unfolding of `periodicAlphaPseudoOrbitSet`. -/
lemma periodicAlphaPseudoOrbitSet_def {Y : Type*} [PseudoMetricSpace Y] (T : Y → Y) (α : ℝ) :
    periodicAlphaPseudoOrbitSet T α =
      {x ∈ alphaPseudoOrbitSet T α | ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x} := rfl

omit [MetricSpace X] [CompactSpace X] in
/-- Membership characterization for `periodicAlphaPseudoOrbitSet`. -/
@[simp, grind =]
lemma mem_periodicAlphaPseudoOrbitSet_iff {Y : Type*} [PseudoMetricSpace Y] {T : Y → Y}
    {α : ℝ} {x : ℕ → Y} :
    x ∈ periodicAlphaPseudoOrbitSet T α ↔
      x ∈ alphaPseudoOrbitSet T α ∧ ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x := Iff.rfl

omit [MetricSpace X] [CompactSpace X] in
/-- The set of periodic Feldman–Katok pseudo-orbits $PFKPO_{\alpha,\delta}(X, T, N_\delta)$. -/
@[expose] def periodicFKPseudoOrbitSet {Y : Type*} [PseudoMetricSpace Y] (T : Y → Y)
    (α δ : ℝ) (Nδ : ℕ) : Set (ℕ → Y) :=
  {x ∈ fkPseudoOrbitSet T α δ Nδ | ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x}

omit [MetricSpace X] [CompactSpace X] in
/-- Definitional unfolding of `periodicFKPseudoOrbitSet`. -/
lemma periodicFKPseudoOrbitSet_def {Y : Type*} [PseudoMetricSpace Y] (T : Y → Y) (α δ : ℝ)
    (Nδ : ℕ) :
    periodicFKPseudoOrbitSet T α δ Nδ =
      {x ∈ fkPseudoOrbitSet T α δ Nδ | ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x} := rfl

omit [MetricSpace X] [CompactSpace X] in
/-- Membership characterization for `periodicFKPseudoOrbitSet`. -/
@[simp, grind =]
lemma mem_periodicFKPseudoOrbitSet_iff {Y : Type*} [PseudoMetricSpace Y] {T : Y → Y}
    {α δ : ℝ} {Nδ : ℕ} {x : ℕ → Y} :
    x ∈ periodicFKPseudoOrbitSet T α δ Nδ ↔
      x ∈ fkPseudoOrbitSet T α δ Nδ ∧ ∃ p : ℕ, 1 ≤ p ∧ Dynamics.oneSidedShift^[p] x = x := Iff.rfl

omit [MetricSpace X] [CompactSpace X] in
/-- Remark 2.9(2): Every periodic $\alpha$-pseudo-orbit belongs to the set of periodic
Feldman–Katok pseudo-orbits whenever `0 < δ` and `1 ≤ Nδ`. -/
theorem periodicAlphaPseudoOrbitSet_subset_periodicFKPseudoOrbitSet {Y : Type*}
    [PseudoMetricSpace Y] (T : Y → Y) (α : ℝ) {δ : ℝ} (hδ : 0 < δ) {Nδ : ℕ} (hN : 1 ≤ Nδ) :
    periodicAlphaPseudoOrbitSet T α ⊆ periodicFKPseudoOrbitSet T α δ Nδ :=
  fun _ ⟨hx, hp⟩ ↦ ⟨alphaPseudoOrbitSet_subset_fkPseudoOrbitSet T α hδ hN hx, hp⟩

omit [MetricSpace X] [CompactSpace X] in
/-- Remark 2.9(2): Every periodic Feldman–Katok pseudo-orbit belongs to $FKPO_{\alpha,\delta}$. -/
theorem periodicFKPseudoOrbitSet_subset_fkPseudoOrbitSet {Y : Type*} [PseudoMetricSpace Y]
    (T : Y → Y) (α δ : ℝ) (Nδ : ℕ) :
    periodicFKPseudoOrbitSet T α δ Nδ ⊆ fkPseudoOrbitSet T α δ Nδ :=
  fun _ hx ↦ hx.1

end RemarkInfDeltaAndPeriodic

end Papers.arxiv_2305_04057
