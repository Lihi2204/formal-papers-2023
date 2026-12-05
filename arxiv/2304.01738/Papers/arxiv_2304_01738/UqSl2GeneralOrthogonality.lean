module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01738.UqSl2CoprodAlgebra

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Papers.arxiv_2304_01738.UqSl2HighestWeightNorm
import Papers.arxiv_2304_01738.UqSl2RaisingRecurrence

/-!
# General $U_q(\mathfrak{sl}_2)$ Quantum $3j$-Symbol Orthogonality Relations

This module proves the row and column orthogonality relations (`\label{ortho2}`, Eq. (12)) of the
Kirillov--Reshetikhin $U_q(\mathfrak{sl}_2)$ quantum Clebsch--Gordan (q-CG) symbols
`uqSl2QCG` for **arbitrary** constituent spins $(j_1, j_2) \in (\frac{1}{2}\mathbb{Z}_{\ge 0})^2$
(`twoJ1 twoJ2 : ℕ`) at complex deformation parameter $q = s^2$ under
`PosQParam s (twoJ1 + twoJ2 + 1)`, covering both real $q = e^\hbar$ ($s > 0, s \neq 1$) and
$k$-th roots of unity $s = e^{i\pi/k}$ ($k > 2j_1 + 2j_2 + 1$, `main.tex:157`).

## Main declarations

- `Papers.arxiv_2304_01738.sl2ChannelGrid`, `Papers.arxiv_2304_01738.mem_sl2ChannelGrid_iff`:
  coupled doubled-spin grid $\{|n_1 - n_2|, |n_1 - n_2| + 2, \dots, n_1 + n_2\}$.
- `Papers.arxiv_2304_01738.sl2CoupledIdxGrid`,
  `Papers.arxiv_2304_01738.mem_sl2CoupledIdxGrid_iff`: finite coupled $(2j, 2m)$ index grid.
- `Papers.arxiv_2304_01738.uqSl2QCG_row_orthogonality`: general row orthogonality
  (`\label{ortho2}`, Eq. (12)) for arbitrary `(twoJ1 twoJ2 twoJ twoJ' : ℕ)` and `(twoM twoM' : ℤ)`.
- `Papers.arxiv_2304_01738.uqSl2QCG_col_orthogonality`: general column orthogonality
  (`\label{ortho2}`, Eq. (12)) for arbitrary `(twoJ1 twoJ2 : ℕ)` and
  `(twoM1 twoM2 twoM1' twoM2' : ℤ)`.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 191--220):
  - Eq. (`\label{ortho2}`, line 195, Eq. (12)): `uqSl2QCG_row_orthogonality`,
    `uqSl2QCG_col_orthogonality`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Coupled index grids and general orthogonality relations (`\label{ortho2}`, Eq. (12)) -/

/-- Finite coupled doubled-spin grid $\{|n_1 - n_2|, |n_1 - n2| + 2, \dots, n_1 + n_2\}$
for $n_1 = 2j_1$, $n_2 = 2j_2$. -/
def sl2ChannelGrid (n1 n2 : ℕ) : Finset ℕ :=
  (Finset.range (min n1 n2 + 1)).image fun r : ℕ ↦ n1 + n2 - 2 * r

/-- Characterization of membership in `sl2ChannelGrid n1 n2`. -/
theorem mem_sl2ChannelGrid_iff (n1 n2 twoJ : ℕ) :
    twoJ ∈ sl2ChannelGrid n1 n2 ↔
      Int.natAbs ((n1 : ℤ) - n2) ≤ twoJ ∧ twoJ ≤ n1 + n2 ∧
        (2 : ℤ) ∣ ((n1 : ℤ) + n2 - twoJ) := by
  simp only [sl2ChannelGrid, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have htri1 : Int.natAbs ((n1 : ℤ) - n2) ≤ n1 + n2 - 2 * r := by
      cases abs_cases ((n1 : ℤ) - n2) <;> omega
    refine ⟨htri1, by omega, ⟨(r : ℤ), ?_⟩⟩
    have hle : 2 * r ≤ n1 + n2 := by omega
    omega
  · rintro ⟨htri1, htri2, ⟨r, hr⟩⟩
    have htri1a : (n2 : ℤ) - n1 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
    have htri1b : (n1 : ℤ) - n2 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
    refine ⟨r.toNat, by omega, by omega⟩

/-- Finite coupled $(2j, 2m)$ index grid for $n_1 \otimes n_2$. -/
def sl2CoupledIdxGrid (n1 n2 : ℕ) : Finset (ℕ × ℤ) :=
  (sl2ChannelGrid n1 n2).biUnion fun twoJ ↦
    (sl2WeightGrid twoJ).image fun twoM ↦ (twoJ, twoM)

/-- Characterization of membership in `sl2CoupledIdxGrid n1 n2`. -/
theorem mem_sl2CoupledIdxGrid_iff (n1 n2 : ℕ) (idx : ℕ × ℤ) :
    idx ∈ sl2CoupledIdxGrid n1 n2 ↔
      idx.1 ∈ sl2ChannelGrid n1 n2 ∧ idx.2 ∈ sl2WeightGrid idx.1 := by
  simp only [sl2CoupledIdxGrid, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, m, hm, rfl⟩
    exact ⟨hj, hm⟩
  · rintro ⟨hj, hm⟩
    exact ⟨idx.1, hj, idx.2, hm, rfl⟩

private lemma card_sl2WeightGrid (n : ℕ) : (sl2WeightGrid n).card = n + 1 := by
  rw [sl2WeightGrid_def, Finset.card_image_of_injective _ fun k1 k2 h ↦ by omega,
    Finset.card_range]

private lemma sum_range_channel_dim (N m : ℕ) (hm : 2 * m ≤ N) :
    ∑ r ∈ Finset.range (m + 1), (N - 2 * r + 1) = (m + 1) * (N + 1 - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have h1 : m ≤ N + 1 := by omega
    have h2 : m + 1 ≤ N + 1 := by omega
    have h3 : 2 * (m + 1) ≤ N := hm
    zify [h1, h2, h3]
    ring

private lemma card_sl2CoupledIdxGrid (n1 n2 : ℕ) :
    (sl2CoupledIdxGrid n1 n2).card = (n1 + 1) * (n2 + 1) := by
  dsimp only [sl2CoupledIdxGrid]
  rw [Finset.card_biUnion]
  · have hcard : ∀ twoJ ∈ sl2ChannelGrid n1 n2,
        ((sl2WeightGrid twoJ).image fun twoM : ℤ ↦ (twoJ, twoM)).card = twoJ + 1 := by
      intro twoJ _
      rw [Finset.card_image_of_injective _ fun m1 m2 h ↦ (Prod.ext_iff.mp h).2,
        card_sl2WeightGrid]
    rw [Finset.sum_congr rfl hcard]
    dsimp only [sl2ChannelGrid]
    rw [Finset.sum_image]
    · rw [sum_range_channel_dim (n1 + n2) (min n1 n2) (by omega)]
      rcases le_total n1 n2 with hle | hge
      · rw [min_eq_left hle, show n1 + n2 + 1 - n1 = n2 + 1 by omega]
      · rw [min_eq_right hge, show n1 + n2 + 1 - n2 = n1 + 1 by omega, mul_comm]
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
      dsimp only at heq
      omega
  · intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨m1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨m2, _, heq⟩ := Finset.mem_image.mp hx2
    exact hne (Prod.ext_iff.mp heq).1.symm


private lemma sl2CoprodRaising_const_mul (s : ℂ) (n1 n2 : ℕ) (c : ℂ) (u : ℤ × ℤ → ℂ)
    (p : ℤ × ℤ) :
    sl2CoprodRaising s n1 n2 (fun x ↦ c * u x) p = c * sl2CoprodRaising s n1 n2 u p := by
  rw [sl2CoprodRaising_def, sl2CoprodRaising_def]
  ring

private lemma validSl2_mem_grids {n1 n2 twoJ : ℕ} {twoM1 twoM2 twoM : ℤ}
    (hv : IsValidSl2QCGArgs n1 n2 twoJ twoM1 twoM2 twoM) :
    (twoM1, twoM2) ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2 ∧
      twoJ ∈ sl2ChannelGrid n1 n2 ∧ twoM ∈ sl2WeightGrid twoJ := by
  obtain ⟨hsum, htri1, htri2, hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm_lo, hm_hi,
    hpar1, hpar2, hpar⟩ := hv
  refine ⟨Finset.mem_product.mpr
      ⟨(mem_sl2WeightGrid_iff n1 twoM1).mpr ⟨hm1_lo, hm1_hi, hpar1⟩,
        (mem_sl2WeightGrid_iff n2 twoM2).mpr ⟨hm2_lo, hm2_hi, hpar2⟩⟩,
    (mem_sl2ChannelGrid_iff n1 n2 twoJ).mpr ⟨htri1, htri2, ?_⟩,
    (mem_sl2WeightGrid_iff twoJ twoM).mpr ⟨hm_lo, hm_hi, hpar⟩⟩
  rw [show (n1 : ℤ) + n2 - twoJ =
    ((n1 : ℤ) - twoM1) + ((n2 : ℤ) - twoM2) - ((twoJ : ℤ) - twoM) by omega]
  exact dvd_sub (dvd_add hpar1 hpar2) hpar

private lemma uqSl2QCG_row_diag_norm {s : ℂ} (n1 n2 twoJ : ℕ)
    (hs : PosQParam s (n1 + n2 + 1)) (hj : twoJ ∈ sl2ChannelGrid n1 n2)
    (twoM : ℤ) (hm : twoM ∈ sl2WeightGrid twoJ) :
    let q : ℂ := s ^ 2
    ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
      uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
        uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM = 1 := by
  intro q
  obtain ⟨htri1, htri2, hparJ⟩ := (mem_sl2ChannelGrid_iff n1 n2 twoJ).mp hj
  have hs_twoJ : PosQParam s twoJ := hs.mono (by omega)
  have hmain : ∀ (l : ℕ) (twoM : ℤ),
      twoM ∈ sl2WeightGrid twoJ → (((twoJ : ℤ) - twoM) / 2).toNat = l →
      ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
        uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
          uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM = 1 := by
    intro l
    induction l with
    | zero =>
      intro twoM hm hl0
      obtain ⟨hm_lo, hm_hi, hpar⟩ := (mem_sl2WeightGrid_iff twoJ twoM).mp hm
      have htop : twoM = (twoJ : ℤ) := by clear hs hs_twoJ; omega
      subst htop
      set r := (((n1 : ℤ) + n2 - twoJ) / 2).toNat
      have htri1a : (n2 : ℤ) - n1 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
      have htri1b : (n1 : ℤ) - n2 ≤ twoJ := by cases abs_cases ((n1 : ℤ) - n2) <;> omega
      have hr_min : r ≤ min n1 n2 := by dsimp [r]; clear hs hs_twoJ; omega
      have h2j_eq : twoJ = n1 + n2 - 2 * r := by dsimp [r]; clear hs hs_twoJ; omega
      let emb : ℕ → ℤ × ℤ := fun k1 ↦ ((n1 : ℤ) - 2 * k1, (n2 : ℤ) - 2 * ((r - k1 : ℕ) : ℤ))
      have hsub : (Finset.Icc 0 r).image emb ⊆ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2 := by
        intro p hp
        obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_Icc] at hk1
        dsimp only [emb]
        exact Finset.mem_product.mpr
          ⟨(mem_sl2WeightGrid_iff n1 _).mpr ⟨by clear hs; omega, by clear hs; omega,
              ⟨k1, by clear hs; omega⟩⟩,
            (mem_sl2WeightGrid_iff n2 _).mpr ⟨by clear hs; omega, by clear hs; omega,
              ⟨r - k1, by clear hs; omega⟩⟩⟩
      have hzero : ∀ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
          p ∉ (Finset.Icc 0 r).image emb →
          uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ : ℤ) *
            uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ : ℤ) = 0 := by
        intro p hp hnot
        have hv : ¬ IsValidSl2QCGArgs n1 n2 twoJ p.1 p.2 (twoJ : ℤ) := by
          intro hv
          obtain ⟨hsum, _, _, hm1_lo, hm1_hi, hm2_lo, hm2_hi, _, _, hpar1, hpar2, _⟩ := hv
          set k1 := (((n1 : ℤ) - p.1) / 2).toNat
          have hk1_le : k1 ≤ r := by dsimp [k1, r]; clear hs hs_twoJ; omega
          have hp_eq : emb k1 = p := by
            ext <;> dsimp [emb, k1] <;> clear hs hs_twoJ <;> omega
          exact hnot (Finset.mem_image.mpr ⟨k1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk1_le⟩, hp_eq⟩)
        rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, mul_zero]
      rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
      · simp_rw [← sq]
        have hnorm := uqSl2QCG_highest_weight_norm n1 n2 r hs hr_min
        dsimp only at hnorm
        rw [← h2j_eq] at hnorm
        exact hnorm
      · intro k1 _ k2 _ heq
        have heq1 := (Prod.ext_iff.mp heq).1
        dsimp only [emb] at heq1
        clear hs hs_twoJ; omega
    | succ l ih =>
      intro twoM hm hl
      obtain ⟨hm_lo, hm_hi, hpar⟩ := (mem_sl2WeightGrid_iff twoJ twoM).mp hm
      have hm_hi2 : twoM + 2 ≤ (twoJ : ℤ) := by clear hs hs_twoJ; omega
      have hpar_next : (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM + 2)) := by
        rw [show (twoJ : ℤ) - (twoM + 2) = (twoJ : ℤ) - twoM - 2 by ring]
        exact dvd_sub hpar (dvd_refl 2)
      have hm_next : twoM + 2 ∈ sl2WeightGrid twoJ :=
        (mem_sl2WeightGrid_iff twoJ (twoM + 2)).mpr ⟨by clear hs hs_twoJ; omega, hm_hi2, hpar_next⟩
      have hl_next : (((twoJ : ℤ) - (twoM + 2)) / 2).toNat = l := by clear hs hs_twoJ; omega
      set c := sl2LowerCoeff s twoJ twoM
      have hc_ne : c ≠ 0 := sl2LowerCoeff_ne_zero twoJ hs_twoJ twoM hm_lo hm_hi2 hpar
      have hcc_ne : c * c ≠ 0 := mul_ne_zero hc_ne hc_ne
      apply mul_left_cancel₀ hcc_ne
      calc c * c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM
          = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              (c * uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) *
                (c * uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
        _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              sl2CoprodLowering s n1 n2
                (fun u ↦ uqSl2QCG q s n1 n2 twoJ u.1 u.2 (twoM + 2)) p *
                (c * uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
            have hlow := uqSl2QCG_coprodLowering n1 n2 twoJ hs p.1 p.2 (twoM + 2)
              htri1 htri2 hpar_next (by clear hs hs_twoJ; omega) hm_hi2 hm1 hm2
            dsimp only at hlow
            rw [show s ^ 2 = q from rfl, show twoM + 2 - 2 = twoM by ring] at hlow
            rw [hlow]
        _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) *
                sl2CoprodRaising s n1 n2
                  (fun u ↦ c * uqSl2QCG q s n1 n2 twoJ u.1 u.2 twoM) p :=
            sl2CoprodLowering_adj_raising s n1 n2 _ _
        _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              c * c *
                (uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) *
                  uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
            have hraise := uqSl2QCG_raising_step n1 n2 twoJ hs htri1 htri2 hparJ
              p.1 p.2 twoM hm1 hm2 hpar hm_lo hm_hi2
            dsimp only at hraise
            rw [show s ^ 2 = q from rfl, sl2RaiseCoeff_add_two] at hraise
            rw [sl2CoprodRaising_const_mul, hraise]
            change _ = _
            ring
        _ = c * c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) *
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) := by
            rw [Finset.mul_sum]
        _ = c * c * 1 := by rw [ih (twoM + 2) hm_next hl_next]
  exact hmain (((twoJ : ℤ) - twoM) / 2).toNat twoM hm rfl

private lemma uqSl2QCG_row_offdiag_zero_lt {s : ℂ} (n1 n2 twoJ twoJ' : ℕ)
    (hs : PosQParam s (n1 + n2 + 1)) (hlt : twoJ' < twoJ)
    (hj : twoJ ∈ sl2ChannelGrid n1 n2) (hj' : twoJ' ∈ sl2ChannelGrid n1 n2)
    (twoM : ℤ) (hm' : twoM ∈ sl2WeightGrid twoJ') :
    let q : ℂ := s ^ 2
    ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
      uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
        uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM = 0 := by
  intro q
  obtain ⟨htri1, htri2, hparJ⟩ := (mem_sl2ChannelGrid_iff n1 n2 twoJ).mp hj
  obtain ⟨htri1', htri2', hparJ'⟩ := (mem_sl2ChannelGrid_iff n1 n2 twoJ').mp hj'
  have hs_twoJ : PosQParam s twoJ := hs.mono (by omega)
  have hparJJ' : (2 : ℤ) ∣ ((twoJ : ℤ) - twoJ') := by
    rw [show (twoJ : ℤ) - twoJ' = ((n1 : ℤ) + n2 - twoJ') - ((n1 : ℤ) + n2 - twoJ) by ring]
    exact dvd_sub hparJ' hparJ
  have hj_step : (twoJ' : ℤ) + 2 ≤ twoJ := by
    obtain ⟨c, hc⟩ := hparJJ'
    clear hs hs_twoJ; omega
  have hmain : ∀ (l' : ℕ) (twoM : ℤ),
      twoM ∈ sl2WeightGrid twoJ' → (((twoJ' : ℤ) - twoM) / 2).toNat = l' →
      ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
        uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
          uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM = 0 := by
    intro l'
    induction l' with
    | zero =>
      intro twoM hm' hl0
      obtain ⟨hm'_lo, hm'_hi, hpar'⟩ := (mem_sl2WeightGrid_iff twoJ' twoM).mp hm'
      have htop : twoM = (twoJ' : ℤ) := by clear hs hs_twoJ; omega
      subst htop
      have hpar_j_next : (2 : ℤ) ∣ ((twoJ : ℤ) - ((twoJ' : ℤ) + 2)) := by
        rw [show (twoJ : ℤ) - ((twoJ' : ℤ) + 2) = ((twoJ : ℤ) - twoJ') - 2 by ring]
        exact dvd_sub hparJJ' (dvd_refl 2)
      set c := sl2LowerCoeff s twoJ (twoJ' : ℤ)
      have hc_ne : c ≠ 0 := sl2LowerCoeff_ne_zero twoJ hs_twoJ (twoJ' : ℤ)
        (by clear hs hs_twoJ; omega) hj_step hparJJ'
      have hprod :
          c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ' : ℤ) *
                uqSl2QCG q s n1 n2 twoJ' p.1 p.2 (twoJ' : ℤ) = 0 := by
        calc c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ' : ℤ) *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 (twoJ' : ℤ)
            = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                (c * uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoJ' : ℤ)) *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 (twoJ' : ℤ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              ring
          _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                sl2CoprodLowering s n1 n2
                  (fun u ↦ uqSl2QCG q s n1 n2 twoJ u.1 u.2 ((twoJ' : ℤ) + 2)) p *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 (twoJ' : ℤ) := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
              have hlow := uqSl2QCG_coprodLowering n1 n2 twoJ hs p.1 p.2 ((twoJ' : ℤ) + 2)
                htri1 htri2 hpar_j_next (by clear hs hs_twoJ; omega) hj_step hm1 hm2
              dsimp only at hlow
              rw [show s ^ 2 = q from rfl,
                show (twoJ' : ℤ) + 2 - 2 = (twoJ' : ℤ) by ring] at hlow
              rw [hlow]
          _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 ((twoJ' : ℤ) + 2) *
                  sl2CoprodRaising s n1 n2
                    (fun u ↦ uqSl2QCG q s n1 n2 twoJ' u.1 u.2 (twoJ' : ℤ)) p :=
              sl2CoprodLowering_adj_raising s n1 n2 _ _
          _ = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
              have hhw := uqSl2QCG_highest_weight_annihilated n1 n2 twoJ' hs
                htri1' htri2' hparJ' p.1 p.2 hm1 hm2
              dsimp only at hhw
              rw [show s ^ 2 = q from rfl] at hhw
              rw [hhw, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hc_ne
    | succ l' ih =>
      intro twoM hm' hl
      obtain ⟨hm'_lo, hm'_hi, hpar'⟩ := (mem_sl2WeightGrid_iff twoJ' twoM).mp hm'
      have hm'_hi2 : twoM + 2 ≤ (twoJ' : ℤ) := by clear hs hs_twoJ; omega
      have hpar'_next : (2 : ℤ) ∣ ((twoJ' : ℤ) - (twoM + 2)) := by
        rw [show (twoJ' : ℤ) - (twoM + 2) = (twoJ' : ℤ) - twoM - 2 by ring]
        exact dvd_sub hpar' (dvd_refl 2)
      have hm'_next : twoM + 2 ∈ sl2WeightGrid twoJ' :=
        (mem_sl2WeightGrid_iff twoJ' (twoM + 2)).mpr
          ⟨by clear hs hs_twoJ; omega, hm'_hi2, hpar'_next⟩
      have hl'_next : (((twoJ' : ℤ) - (twoM + 2)) / 2).toNat = l' := by clear hs hs_twoJ; omega
      have hm_lo : -(twoJ : ℤ) ≤ twoM := by clear hs hs_twoJ; omega
      have hm_hi2 : twoM + 2 ≤ (twoJ : ℤ) := by clear hs hs_twoJ; omega
      have hpar_j : (2 : ℤ) ∣ ((twoJ : ℤ) - twoM) := by
        rw [show (twoJ : ℤ) - twoM = ((twoJ : ℤ) - twoJ') + ((twoJ' : ℤ) - twoM) by ring]
        exact dvd_add hparJJ' hpar'
      have hpar_j_next : (2 : ℤ) ∣ ((twoJ : ℤ) - (twoM + 2)) := by
        rw [show (twoJ : ℤ) - (twoM + 2) = (twoJ : ℤ) - twoM - 2 by ring]
        exact dvd_sub hpar_j (dvd_refl 2)
      set c := sl2LowerCoeff s twoJ twoM
      have hc_ne : c ≠ 0 := sl2LowerCoeff_ne_zero twoJ hs_twoJ twoM hm_lo hm_hi2 hpar_j
      have hprod :
          c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
              uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
                uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM = 0 := by
        calc c * ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM
            = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                (c * uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM) *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              ring
          _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                sl2CoprodLowering s n1 n2
                  (fun u ↦ uqSl2QCG q s n1 n2 twoJ u.1 u.2 (twoM + 2)) p *
                  uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM := by
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
              have hlow := uqSl2QCG_coprodLowering n1 n2 twoJ hs p.1 p.2 (twoM + 2)
                htri1 htri2 hpar_j_next (by clear hs hs_twoJ; omega) hm_hi2 hm1 hm2
              dsimp only at hlow
              rw [show s ^ 2 = q from rfl, show twoM + 2 - 2 = twoM by ring] at hlow
              rw [hlow]
          _ = ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) *
                  sl2CoprodRaising s n1 n2
                    (fun u ↦ uqSl2QCG q s n1 n2 twoJ' u.1 u.2 twoM) p :=
              sl2CoprodLowering_adj_raising s n1 n2 _ _
          _ = sl2RaiseCoeff s twoJ' (twoM + 2) *
                ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
                  uqSl2QCG q s n1 n2 twoJ p.1 p.2 (twoM + 2) *
                    uqSl2QCG q s n1 n2 twoJ' p.1 p.2 (twoM + 2) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
              have hraise := uqSl2QCG_raising_step n1 n2 twoJ' hs htri1' htri2' hparJ'
                p.1 p.2 twoM hm1 hm2 hpar' hm'_lo hm'_hi2
              dsimp only at hraise
              rw [show s ^ 2 = q from rfl] at hraise
              rw [hraise]
              ring
          _ = 0 := by rw [ih (twoM + 2) hm'_next hl'_next, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hc_ne
  exact hmain (((twoJ' : ℤ) - twoM) / 2).toNat twoM hm' rfl

private lemma uqSl2QCG_row_orthogonality_prod {s : ℂ}
    (n1 n2 twoJ twoJ' : ℕ) (hs : PosQParam s (n1 + n2 + 1)) (twoM twoM' : ℤ) :
    let q : ℂ := s ^ 2
    ∑ p ∈ sl2WeightGrid n1 ×ˢ sl2WeightGrid n2,
      uqSl2QCG q s n1 n2 twoJ p.1 p.2 twoM *
        uqSl2QCG q s n1 n2 twoJ' p.1 p.2 twoM' =
    if twoJ = twoJ' ∧ twoM = twoM' ∧
        twoJ ∈ sl2ChannelGrid n1 n2 ∧ twoM ∈ sl2WeightGrid twoJ then 1 else 0 := by
  intro q
  by_cases hadm : twoJ ∈ sl2ChannelGrid n1 n2 ∧ twoM ∈ sl2WeightGrid twoJ
  · by_cases hadm' : twoJ' ∈ sl2ChannelGrid n1 n2 ∧ twoM' ∈ sl2WeightGrid twoJ'
    · by_cases hm_eq : twoM = twoM'
      · subst hm_eq
        rcases lt_trichotomy twoJ' twoJ with hlt | heq | hgt
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hlt.ne']
          exact uqSl2QCG_row_offdiag_zero_lt n1 n2 twoJ twoJ' hs hlt
            hadm.1 hadm'.1 twoM hadm'.2
        · subst heq
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl, hadm.1, hadm.2⟩ h]
          exact uqSl2QCG_row_diag_norm n1 n2 twoJ' hs hadm.1 twoM hadm.2
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hgt.ne]
          simp_rw [mul_comm (uqSl2QCG q s n1 n2 twoJ _ _ twoM)]
          exact uqSl2QCG_row_offdiag_zero_lt n1 n2 twoJ' twoJ hs hgt
            hadm'.1 hadm.1 twoM hadm.2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hm_eq]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hv1 : IsValidSl2QCGArgs n1 n2 twoJ p.1 p.2 twoM
        · have hv2 : ¬ IsValidSl2QCGArgs n1 n2 twoJ' p.1 p.2 twoM' := fun h2 ↦
            hm_eq (hv1.1.trans h2.1.symm)
          rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2, mul_zero]
        · rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1, zero_mul]
    · have hfalse : ¬ (twoJ = twoJ' ∧ twoM = twoM' ∧
          twoJ ∈ sl2ChannelGrid n1 n2 ∧ twoM ∈ sl2WeightGrid twoJ) := by
        rintro ⟨rfl, rfl, h1, h2⟩
        exact hadm' ⟨h1, h2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hv2 : ¬ IsValidSl2QCGArgs n1 n2 twoJ' p.1 p.2 twoM' := fun hv ↦
        hadm' (validSl2_mem_grids hv).2
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv2, mul_zero]
  · have hfalse : ¬ (twoJ = twoJ' ∧ twoM = twoM' ∧
        twoJ ∈ sl2ChannelGrid n1 n2 ∧ twoM ∈ sl2WeightGrid twoJ) :=
      fun h ↦ hadm ⟨h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hv1 : ¬ IsValidSl2QCGArgs n1 n2 twoJ p.1 p.2 twoM := fun hv ↦
      hadm (validSl2_mem_grids hv).2
    rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv1, zero_mul]

/-- **General row orthogonality of $U_q(\mathfrak{sl}_2)$ q-CG symbols (`\label{ortho2}`,
Eq. (12))** for arbitrary doubled constituent spins `(twoJ1 twoJ2 : ℕ)` at complex $q = s^2$
under `PosQParam s (twoJ1 + twoJ2 + 1)` (covering both real $q = e^\hbar$ and $k$-th roots of unity
$s = e^{i\pi/k}$ with $k > 2j_1 + 2j_2 + 1$, `main.tex:157`):
$$\sum_{m_1, m_2} \begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m \end{bmatrix}
  \begin{bmatrix} j_1 & j_2 & j' \\ m_1 & m_2 & m' \end{bmatrix} =
  \delta_{j, j'}\delta_{m, m'}\delta(j_1 j_2 j).$$ -/
theorem uqSl2QCG_row_orthogonality {s : ℂ}
    (twoJ1 twoJ2 twoJ twoJ' : ℕ) (hs : PosQParam s (twoJ1 + twoJ2 + 1)) (twoM twoM' : ℤ) :
    let q : ℂ := s ^ 2
    ∑ twoM1 ∈ sl2WeightGrid twoJ1, ∑ twoM2 ∈ sl2WeightGrid twoJ2,
      uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM *
        uqSl2QCG q s twoJ1 twoJ2 twoJ' twoM1 twoM2 twoM' =
    if twoJ = twoJ' ∧ twoM = twoM' ∧
        Int.natAbs ((twoJ1 : ℤ) - twoJ2) ≤ twoJ ∧ twoJ ≤ twoJ1 + twoJ2 ∧
        (2 : ℤ) ∣ ((twoJ1 : ℤ) + twoJ2 - twoJ) ∧
        -(twoJ : ℤ) ≤ twoM ∧ twoM ≤ twoJ ∧ (2 : ℤ) ∣ ((twoJ : ℤ) - twoM) then
      1 else 0 := by
  intro q
  rw [← Finset.sum_product']
  have hprod := uqSl2QCG_row_orthogonality_prod twoJ1 twoJ2 twoJ twoJ' hs twoM twoM'
  dsimp only at hprod
  rw [hprod]
  simp only [mem_sl2ChannelGrid_iff, mem_sl2WeightGrid_iff, and_assoc]

/-- **General column orthogonality of $U_q(\mathfrak{sl}_2)$ q-CG symbols (`\label{ortho2}`,
Eq. (12))** for arbitrary doubled constituent spins `(twoJ1 twoJ2 : ℕ)` at complex $q = s^2$
under `PosQParam s (twoJ1 + twoJ2 + 1)` (covering both real $q = e^\hbar$ and $k$-th roots of unity
$s = e^{i\pi/k}$ with $k > 2j_1 + 2j_2 + 1$, `main.tex:157`):
$$\sum_{j, m} \begin{bmatrix} j_1 & j_2 & j \\ m_1 & m_2 & m \end{bmatrix}
  \begin{bmatrix} j_1 & j_2 & j \\ m_1' & m_2' & m \end{bmatrix} =
  \delta_{m_1, m_1'} \delta_{m_2, m_2'},$$
derived from row orthogonality by square-matrix inverse commutativity
(`Matrix.mul_eq_one_comm_of_card_eq`). -/
theorem uqSl2QCG_col_orthogonality {s : ℂ}
    (twoJ1 twoJ2 : ℕ) (hs : PosQParam s (twoJ1 + twoJ2 + 1)) (twoM1 twoM2 twoM1' twoM2' : ℤ) :
    let q : ℂ := s ^ 2
    ∑ twoJ ∈ sl2ChannelGrid twoJ1 twoJ2, ∑ twoM ∈ sl2WeightGrid twoJ,
      uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM *
        uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1' twoM2' twoM =
    if twoM1 = twoM1' ∧ twoM2 = twoM2' ∧
        -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧ (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
        -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧ (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2) then
      1 else 0 := by
  intro q
  let RowIdx := { idx : ℕ × ℤ // idx ∈ sl2CoupledIdxGrid twoJ1 twoJ2 }
  let ColIdx := { p : ℤ × ℤ // p ∈ sl2WeightGrid twoJ1 ×ˢ sl2WeightGrid twoJ2 }
  let U : Matrix RowIdx ColIdx ℂ := fun idx p ↦
    uqSl2QCG q s twoJ1 twoJ2 idx.1.1 p.1.1 p.1.2 idx.1.2
  have hrow_mat : U * U.transpose = 1 := by
    ext idx idx'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        (∑ p : ColIdx, U idx p * (U.transpose) p idx') =
          ∑ p ∈ sl2WeightGrid twoJ1 ×ˢ sl2WeightGrid twoJ2,
            uqSl2QCG q s twoJ1 twoJ2 idx.1.1 p.1 p.2 idx.1.2 *
              uqSl2QCG q s twoJ1 twoJ2 idx'.1.1 p.1 p.2 idx'.1.2 := by
      rw [← Finset.sum_coe_sort (sl2WeightGrid twoJ1 ×ˢ sl2WeightGrid twoJ2)]
      rfl
    rw [hsum, uqSl2QCG_row_orthogonality_prod twoJ1 twoJ2 idx.1.1 idx'.1.1 hs idx.1.2 idx'.1.2]
    obtain ⟨hj, hm⟩ := (mem_sl2CoupledIdxGrid_iff twoJ1 twoJ2 idx.1).mp idx.2
    by_cases heq : idx = idx'
    · subst heq
      simp [hj, hm]
    · have hne_val : ¬ (idx.1.1 = idx'.1.1 ∧ idx.1.2 = idx'.1.2) := fun h ↦
        heq (Subtype.ext (Prod.ext h.1 h.2))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hne_val,
        ite_eq_right_iff.mpr fun h ↦ absurd h heq]
  have hcard : Fintype.card RowIdx = Fintype.card ColIdx := by
    rw [Fintype.card_coe, Fintype.card_coe, card_sl2CoupledIdxGrid,
      Finset.card_product, card_sl2WeightGrid, card_sl2WeightGrid]
  have hcol_mat : U.transpose * U = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq RowIdx ColIdx ℂ hcard).mp hrow_mat
  have hbiUnion_eq :
      (∑ twoJ ∈ sl2ChannelGrid twoJ1 twoJ2, ∑ twoM ∈ sl2WeightGrid twoJ,
        uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1 twoM2 twoM *
          uqSl2QCG q s twoJ1 twoJ2 twoJ twoM1' twoM2' twoM) =
      ∑ idx ∈ sl2CoupledIdxGrid twoJ1 twoJ2,
        uqSl2QCG q s twoJ1 twoJ2 idx.1 twoM1 twoM2 idx.2 *
          uqSl2QCG q s twoJ1 twoJ2 idx.1 twoM1' twoM2' idx.2 := by
    symm
    dsimp only [sl2CoupledIdxGrid]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun twoJ _ ↦ Finset.sum_image ?_
      intro m1 _ m2 _ heq
      exact (Prod.ext_iff.mp heq).2
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨m1, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨m2, _, heq⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.ext_iff.mp heq).1.symm
  rw [hbiUnion_eq]
  by_cases hp : (twoM1, twoM2) ∈ sl2WeightGrid twoJ1 ×ˢ sl2WeightGrid twoJ2
  · by_cases hp' : (twoM1', twoM2') ∈ sl2WeightGrid twoJ1 ×ˢ sl2WeightGrid twoJ2
    · have hentry := congrArg (fun M : Matrix ColIdx ColIdx ℂ ↦
          M ⟨(twoM1, twoM2), hp⟩ ⟨(twoM1', twoM2'), hp'⟩) hcol_mat
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      have hsum :
          (∑ idx : RowIdx, (U.transpose) ⟨(twoM1, twoM2), hp⟩ idx * U idx ⟨(twoM1', twoM2'), hp'⟩) =
            ∑ idx ∈ sl2CoupledIdxGrid twoJ1 twoJ2,
              uqSl2QCG q s twoJ1 twoJ2 idx.1 twoM1 twoM2 idx.2 *
                uqSl2QCG q s twoJ1 twoJ2 idx.1 twoM1' twoM2' idx.2 := by
        rw [← Finset.sum_coe_sort (sl2CoupledIdxGrid twoJ1 twoJ2)]
        rfl
      rw [hsum] at hentry
      rw [hentry]
      obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hp
      obtain ⟨hlo1, hhi1, hpar1⟩ := (mem_sl2WeightGrid_iff twoJ1 twoM1).mp hm1
      obtain ⟨hlo2, hhi2, hpar2⟩ := (mem_sl2WeightGrid_iff twoJ2 twoM2).mp hm2
      by_cases heq : (twoM1, twoM2) = (twoM1', twoM2')
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        simp [hlo1, hhi1, hpar1, hlo2, hhi2, hpar2]
      · have hne : ¬ (twoM1 = twoM1' ∧ twoM2 = twoM2') := fun h ↦ heq (Prod.ext h.1 h.2)
        have hfalse : ¬ ((⟨(twoM1, twoM2), hp⟩ : ColIdx) = ⟨(twoM1', twoM2'), hp'⟩) := fun h ↦
          heq (congrArg Subtype.val h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hne]
    · have hfalse : ¬ (twoM1 = twoM1' ∧ twoM2 = twoM2' ∧
          -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧ (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
          -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧ (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2)) := by
        rintro ⟨rfl, rfl, hlo1, hhi1, hpar1, hlo2, hhi2, hpar2⟩
        exact hp' (Finset.mem_product.mpr
          ⟨(mem_sl2WeightGrid_iff twoJ1 twoM1).mpr ⟨hlo1, hhi1, hpar1⟩,
            (mem_sl2WeightGrid_iff twoJ2 twoM2).mpr ⟨hlo2, hhi2, hpar2⟩⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hv : ¬ IsValidSl2QCGArgs twoJ1 twoJ2 idx.1 twoM1' twoM2' idx.2 := fun hv ↦
        hp' (validSl2_mem_grids hv).1
      rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, mul_zero]
  · have hfalse : ¬ (twoM1 = twoM1' ∧ twoM2 = twoM2' ∧
        -(twoJ1 : ℤ) ≤ twoM1 ∧ twoM1 ≤ twoJ1 ∧ (2 : ℤ) ∣ ((twoJ1 : ℤ) - twoM1) ∧
        -(twoJ2 : ℤ) ≤ twoM2 ∧ twoM2 ≤ twoJ2 ∧ (2 : ℤ) ∣ ((twoJ2 : ℤ) - twoM2)) := by
      rintro ⟨_, _, hlo1, hhi1, hpar1, hlo2, hhi2, hpar2⟩
      exact hp (Finset.mem_product.mpr
        ⟨(mem_sl2WeightGrid_iff twoJ1 twoM1).mpr ⟨hlo1, hhi1, hpar1⟩,
          (mem_sl2WeightGrid_iff twoJ2 twoM2).mpr ⟨hlo2, hhi2, hpar2⟩⟩)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfalse]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hv : ¬ IsValidSl2QCGArgs twoJ1 twoJ2 idx.1 twoM1 twoM2 idx.2 := fun hv ↦
      hp (validSl2_mem_grids hv).1
    rw [uqSl2QCG_eq_zero_of_not_valid _ _ _ _ _ _ _ _ hv, zero_mul]

end Papers.arxiv_2304_01738
