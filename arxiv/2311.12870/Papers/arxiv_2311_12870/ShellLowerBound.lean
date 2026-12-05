module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.ShellOffDiagBounds
public import Papers.arxiv_2311_12870.CutoffLimits

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Super-Exponential Shell Lower Bound and All-Sector Decay for $V$

This module formalizes the main Section 7 super-exponential shell lower bound
(`exists_shell_lower_bound`, Eq. `\label{hat_J_norm_lower_bound}`) and extends it by
finite-bad-shell subtraction to all $N \ge 1$ (`exists_shellPiece_decay_of_inDomainV`) for states
in $V$ from Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction operator without
any cutoffs* (`arXiv:2311.12870v1`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 7, Eqs. `\label{hat_J_norm_lower_bound}`, `\label{hat_J_norm_lower_bound_v2}`:
  `pWeightNat_ge_one_add_sum_sq`, `summable_exp_neg_div_pWeightNat`,
  `exists_shell_lower_bound`, `exists_shellPiece_decay_of_inDomainV`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12870

private theorem projTComplSector_idem (n : ℕ) (g : SectorHilbert n) :
    projTComplSector n (projTComplSector n g) = projTComplSector n g := by
  apply Lp.ext
  filter_upwards [coeFn_projTComplSector n (projTComplSector n g),
    coeFn_projTComplSector n g] with y h1 h2
  rw [h1, indicatorTCompl_apply]
  by_cases hy : y ∈ (setF n)ᶜ ×ˢ (Set.univ : Set Vec3) <;> simp [hy, h2, indicatorTCompl_apply]

private theorem projTComplSector_shellPiece (n : ℕ) (i : Fin n → ℕ) (g : SectorHilbert n) :
    projTComplSector n (shellPiece n i g) = shellPiece n i (projTComplSector n g) := by
  apply Lp.ext
  filter_upwards [coeFn_projTComplSector n (shellPiece n i g), coeFn_shellPiece n i g,
    coeFn_shellPiece n i (projTComplSector n g), coeFn_projTComplSector n g] with y h1 h2 h3 h4
  rw [h1, h3, indicatorTCompl_apply]
  by_cases hyF : y ∈ (setF n)ᶜ ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hyF, h2]
    by_cases hys : y ∈ shellBox n i ×ˢ (Set.univ : Set Vec3) <;>
      simp [hys, h4, indicatorTCompl_apply, hyF]
  · rw [Set.indicator_of_notMem hyF]
    by_cases hys : y ∈ shellBox n i ×ˢ (Set.univ : Set Vec3) <;>
      simp [hys, h4, indicatorTCompl_apply, hyF]

private theorem indicatorT_aPlusSector_eq_diag_add_offDiag (N : ℕ) (h : ConfigSpace N → ℂ) :
    indicatorT (N + 1) (aPlusSector N h) =
      (∑ r : Fin (N + 1), (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N r h)) +
        ∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l,
          (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N l h) := by
  ext x
  simp only [Pi.add_apply, Finset.sum_apply]
  have hindF : indicatorT (N + 1) (aPlusSector N h) x =
      ∑ r : Fin (N + 1),
        (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector N h) x := by
    rw [indicatorT_apply]
    by_cases hxF : x.1 ∈ setF (N + 1)
    · have hmem : x ∈ setF (N + 1) ×ˢ (Set.univ : Set Vec3) := ⟨hxF, trivial⟩
      rw [← iUnion_setFAt N, mem_iUnion] at hxF
      obtain ⟨r₀, hr₀⟩ := hxF
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single r₀]
      · exact (Set.indicator_of_mem (⟨hr₀, trivial⟩ : x ∈ setFAt N r₀ ×ˢ _) _).symm
      · intro r _ hne
        exact Set.indicator_of_notMem
          (fun (hm : x ∈ setFAt N r ×ˢ Set.univ) ↦
            Set.disjoint_left.mp (disjoint_setFAt_of_ne hne) hm.1 hr₀) _
      · intro hn; exact False.elim (hn (Finset.mem_univ r₀))
    · rw [Set.indicator_of_notMem (fun (hm : x ∈ setF (N + 1) ×ˢ Set.univ) ↦ hxF hm.1)]
      exact (Finset.sum_eq_zero fun r _ ↦
        Set.indicator_of_notMem (fun (hm : x ∈ setFAt N r ×ˢ Set.univ) ↦
          hxF (iUnion_setFAt N ▸ Set.mem_iUnion.mpr ⟨r, hm.1⟩)) _).symm
  rw [hindF]
  have hexp : ∀ r : Fin (N + 1),
      (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector N h) x =
        ∑ l : Fin (N + 1), (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N l h) x :=
    fun r ↦ by
      by_cases hxr : x ∈ setFAt N r ×ˢ (Set.univ : Set Vec3) <;> simp [hxr, aPlusSector_apply]
  simp_rw [hexp]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (Finset.add_sum_erase Finset.univ
    (fun r ↦ (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N l h) x)
    (Finset.mem_univ l)).symm

/-- Lower bound $1 + \sum_{j=1}^N i_j^2 \le p'_{N+1}(\mathbf{i})$. -/
theorem pWeightNat_ge_one_add_sum_sq (N : ℕ) (i : Fin N → ℕ) :
    1 + ∑ j : Fin N, (i j : ℝ) ^ 2 ≤ pWeightNat N i := by
  have hprod_ge : ∀ s : Finset (Fin N),
      1 + ∑ j ∈ s, (i j : ℝ) ^ 2 ≤ ∏ j ∈ s, ((i j : ℝ) ^ 2 + 1) ^ 2 := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have ha2 : 1 + (i a : ℝ) ^ 2 ≤ ((i a : ℝ) ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg (i a : ℝ)]
      have hs_nn : 0 ≤ ∑ j ∈ s, (i j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (i a : ℝ)]
  rw [pWeightNat_apply]
  exact (hprod_ge Finset.univ).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))

/-- Summability of $\exp(-c \, p'_{N+1}(\mathbf{i}))$ over $\mathbf{i} \in \mathbb{N}^N$ for any
$c > 0$. -/
theorem summable_exp_neg_div_pWeightNat (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun i : Fin N → ℕ ↦ Real.exp (-c * pWeightNat N i)) := by
  have h1d : Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    nlinarith
  have hprod_bound : ∀ u : Finset (Fin N → ℕ),
      (∑ i ∈ u, ∏ j : Fin N, Real.exp (-c * (i j : ℝ) ^ 2)) ≤
        (∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2)) ^ N := by
    intro u
    let M := u.sup (fun i ↦ Finset.univ.sup i) + 1
    let box := Fintype.piFinset (fun _ : Fin N ↦ Finset.range M)
    have hsub : u ⊆ box := fun i hi ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ j)).trans (Finset.le_sup hi)))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans ?_
    have hfact := Finset.sum_prod_piFinset (Finset.range M)
      (fun (_ : Fin N) (k : ℕ) ↦ Real.exp (-c * (k : ℝ) ^ 2))
    dsimp only [box]; rw [hfact, Finset.prod_const, Finset.card_fin]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (h1d.sum_le_tsum _ (fun _ _ ↦ (Real.exp_pos _).le)) N
  have hprod_sum : Summable (fun i : Fin N → ℕ ↦ ∏ j : Fin N, Real.exp (-c * (i j : ℝ) ^ 2)) :=
    summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hprod_bound
  refine (hprod_sum.mul_left (Real.exp (-c))).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun i ↦ ?_
  rw [← Real.exp_sum, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hp := pWeightNat_ge_one_add_sum_sq N i
  rw [← Finset.mul_sum]; nlinarith

private theorem pow_le_const_mul_exp {N : ℕ} (hN : 1 ≤ N) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ N ≤ ((N : ℝ) / c) ^ N * Real.exp (c * x) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : c * x / (N : ℝ) ≤ Real.exp (c * x / (N : ℝ)) := by
    linarith [Real.add_one_le_exp (c * x / (N : ℝ))]
  have h2 : (c * x / (N : ℝ)) ^ N ≤ Real.exp (c * x) := by
    refine (pow_le_pow_left₀ (by positivity) h1 N).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hN_pos.ne']
  rw [div_pow, mul_pow] at h2
  have h3 : (c / (N : ℝ)) ^ N * x ^ N ≤ Real.exp (c * x) := by
    rw [div_pow, div_mul_eq_mul_div]; exact h2
  have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ((N : ℝ) / c) ^ N)
  refine le_trans (le_of_eq ?_) hmul
  rw [← mul_assoc, ← mul_pow, show ((N : ℝ) / c) * (c / (N : ℝ)) = 1 by
    field_simp [hc.ne', hN_pos.ne'], one_pow, one_mul]

private theorem coeFn_finsetSum_lp_loc {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → SectorHilbert n) :
    ((∑ a ∈ s, v a : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ a ∈ s, v a x := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace n))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (v a) (∑ b ∈ s, v b), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

private theorem shellPiece_lower_bound_of_threshold {N : ℕ} (hN : 1 ≤ N)
    (g : SectorHilbert N)
    (hlp : MemLp (indicatorT (N + 1) (aPlusSector N (projTComplSector N g))) 2 volume)
    (hthresh : ∀ i : Fin N → ℕ, shellPiece N i (projTComplSector N g) ≠ 0 →
      4 * (Real.sqrt 2 * 6 ^ 6 * 27) ≤ pWeightNat N i)
    (i₀ : Fin N → ℕ) :
    2 * Real.pi * (1 / 4 : ℝ) * Real.exp (pWeightNat N i₀) *
        ‖shellPiece N i₀ (projTComplSector N g)‖ ^ 2 ≤
      (eLpNorm (indicatorT (N + 1) (aPlusSector N (projTComplSector N g)))
        2 volume).toReal ^ 2 := by
  classical
  let g' := projTComplSector N g
  let V := indicatorT (N + 1) (aPlusSector N g')
  let sbox : ℕ → Finset (Fin N → ℕ) := fun M ↦ Fintype.piFinset (fun _ : Fin N ↦ Finset.range M)
  let piece : (Fin N → ℕ) → ConfigSpace (N + 1) → ℂ :=
    fun i ↦ indicatorT (N + 1) (aPlusSector N (shellPiece N i g'))
  let diagP : (Fin N → ℕ) → ConfigSpace (N + 1) → ℂ := fun i ↦
    ∑ r : Fin (N + 1), (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm N r (shellPiece N i g'))
  let offP : (Fin N → ℕ) → ConfigSpace (N + 1) → ℂ := fun i ↦
    ∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l,
      (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm N l (shellPiece N i g'))
  have hpiece_eq : ∀ i, piece i = diagP i + offP i :=
    fun i ↦ indicatorT_aPlusSector_eq_diag_add_offDiag N (shellPiece N i g')
  let Rbox : ℕ → ℝ := fun M ↦ Real.exp (pWeightNat N (fun _ ↦ M))
  let Ebox : ℕ → Set (ConfigSpace (N + 1)) := fun M ↦
    ballBox (N + 1) (Rbox M) ×ˢ (Set.univ : Set Vec3)
  have hEbox_meas : ∀ M, MeasurableSet (Ebox M) :=
    fun M ↦ (measurableSet_ballBox (N + 1) _).prod MeasurableSet.univ
  let L_of : ℕ → ℕ := fun M ↦ ⌈Rbox M⌉₊ + 1
  have hM_lt_L : ∀ M, M ≤ L_of M := fun M ↦ by
    have hM_le_R : (M : ℝ) ≤ Rbox M := by
      have h1 : (M : ℝ) ≤ (M : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((M : ℝ) - 1)]
      have h2 : (M : ℝ) ^ 2 + 1 ≤ pWeightNat N (fun _ ↦ M) := by
        have := pWeightNat_ge_one_add_sum_sq N (fun _ ↦ M)
        have hle : (M : ℝ) ^ 2 ≤ ∑ _j : Fin N, (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hN)
        linarith
      exact (h1.trans h2).trans (by linarith [Real.add_one_le_exp (pWeightNat N (fun _ ↦ M))])
    have : M ≤ ⌈Rbox M⌉₊ := by exact_mod_cast hM_le_R.trans (Nat.le_ceil _)
    dsimp only [L_of]; omega
  have hall_i : ∀ᵐ y : ConfigSpace N ∂volume, ∀ i : Fin N → ℕ,
      shellPiece N i g' y = (shellBox N i ×ˢ (Set.univ : Set Vec3)).indicator g' y :=
    eventually_countable_forall.mpr fun i ↦ coeFn_shellPiece N i g'
  have hall_l : ∀ᵐ x : ConfigSpace (N + 1) ∂volume, ∀ l : Fin (N + 1), ∀ i : Fin N → ℕ,
      shellPiece N i g' (removeCoord l x.1, x.2 + x.1 l) =
        (shellBox N i ×ˢ (Set.univ : Set Vec3)).indicator g' (removeCoord l x.1, x.2 + x.1 l) :=
    eventually_all.mpr fun l ↦ (quasiMeasurePreserving_removeCoord_add l).ae hall_i
  have h_trunc : ∀ M : ℕ, (Ebox M).indicator (∑ i ∈ sbox (L_of M), piece i) =ᵐ[volume]
      (Ebox M).indicator V := fun M ↦ by
    filter_upwards [hall_l] with x hx
    by_cases hxE : x ∈ Ebox M
    · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, Finset.sum_apply]
      dsimp only [piece, V]; rw [indicatorT_apply]
      by_cases hxF : x ∈ setF (N + 1) ×ˢ (Set.univ : Set Vec3)
      · rw [Set.indicator_of_mem hxF, aPlusSector_apply, Finset.sum_congr rfl fun i _ ↦ by
          rw [indicatorT_apply, Set.indicator_of_mem hxF, aPlusSector_apply], Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        let il : Fin N → ℕ := fun j ↦ ⌊‖removeCoord l x.1 j‖⌋₊
        have hil : il ∈ sbox (L_of M) := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by
          have hlt : ‖removeCoord l x.1 j‖ < Rbox M := by
            rw [removeCoord_apply]; exact (mem_ballBox_iff (N + 1) _ _).mp hxE.1 _
          have hcast : (il j : ℝ) < (L_of M : ℝ) := by
            have hfl : (il j : ℝ) ≤ ‖removeCoord l x.1 j‖ := Nat.floor_le (norm_nonneg _)
            have hceil : Rbox M ≤ (⌈Rbox M⌉₊ : ℝ) := Nat.le_ceil (Rbox M)
            have hL : (L_of M : ℝ) = (⌈Rbox M⌉₊ : ℝ) + 1 := by dsimp [L_of]; push_cast; ring
            linarith
          exact_mod_cast hcast)
        rw [Finset.sum_eq_single il]
        · have hb : (removeCoord l x.1, x.2 + x.1 l) ∈ shellBox N il ×ˢ (Set.univ : Set Vec3) :=
            ⟨mem_shellBox_floor N _, trivial⟩
          rw [aPlusTerm_apply, hx l il, Set.indicator_of_mem hb, ← aPlusTerm_apply]
        · intro i _ hne
          have hnb : (removeCoord l x.1, x.2 + x.1 l) ∉ shellBox N i ×ˢ (Set.univ : Set Vec3) :=
            fun hm ↦ hne (eq_floor_of_mem_shellBox hm.1)
          rw [aPlusTerm_apply, hx l i, Set.indicator_of_notMem hnb, mul_zero]
        · intro hn; exact False.elim (hn hil)
      · rw [Set.indicator_of_notMem hxF]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [indicatorT_apply, Set.indicator_of_notMem hxF]
    · simp [Set.indicator_of_notMem hxE]
  have hdiag_mem : ∀ M i (hi : i ∈ sbox M), ∀ᵐ x : ConfigSpace (N + 1) ∂volume,
      diagP i x ≠ 0 → x ∈ Ebox M := fun M i hi ↦ by
    filter_upwards [hall_l] with x hx hne
    have hrem : ∃ r : Fin (N + 1),
        (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusTerm N r (shellPiece N i g')) x ≠ 0 := by
      by_contra h0; push Not at h0
      exact hne (by dsimp [diagP]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun r _ ↦ h0 r)
    obtain ⟨r, hr⟩ := hrem
    have hxF : x ∈ setFAt N r ×ˢ (Set.univ : Set Vec3) := by
      by_contra hnot; exact hr (Set.indicator_of_notMem hnot _)
    have hxF_at : x.1 ∈ setFAt N r := hxF.1
    have hxE_at : x.1 ∈ shellEAt N r := ((mem_setFAt_iff N r x.1).mp hxF_at).2
    have hx_box : removeCoord r x.1 ∈ shellBox N i := by
      by_contra hnot
      have hnb : (removeCoord r x.1, x.2 + x.1 r) ∉ shellBox N i ×ˢ (Set.univ : Set Vec3) :=
        fun hm ↦ hnot hm.1
      apply hr; rw [Set.indicator_of_mem hxF, aPlusTerm_apply, hx r i,
        Set.indicator_of_notMem hnb, mul_zero]
    have hp_le : pWeight N (removeCoord r x.1) ≤ pWeightNat N (fun _ ↦ M) := by
      refine (pWeight_le_pWeightNat_succ_of_mem_shellBox hx_box).trans ?_
      rw [pWeightNat_apply, pWeightNat_apply]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      gcongr with j _
      have hij : (i j + 1 : ℕ) ≤ M := Finset.mem_range.mp (Fintype.mem_piFinset.mp hi j)
      exact_mod_cast hij
    refine ⟨(mem_ballBox_iff (N + 1) _ _).mpr fun m ↦ ?_, trivial⟩
    by_cases hm : m = r
    · rw [hm]
      exact ((mem_shellEAt_iff N r x.1).mp hxE_at).2.trans_le (Real.exp_le_exp.mpr hp_le)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
      have hlt : ‖x.1 (r.succAbove j)‖ < ‖x.1 r‖ := norm_lt_of_mem_shellEAt hxE_at hm
      exact hlt.trans
        (((mem_shellEAt_iff N r x.1).mp hxE_at).2.trans_le (Real.exp_le_exp.mpr hp_le))
  have hQ_bound : ∀ M (j : Fin N → ℕ) (n' : Fin N), j ∈ sbox (L_of M) →
      2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
          (((j n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((j n' : ℝ) + 1)) /
            Real.sqrt (pWeightNat N j)) ≤
        2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
          Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) := fun M j n' hj ↦ by
    have hdiv1 : ((j n' : ℝ) ^ 2 + 1) / Real.sqrt (pWeightNat N j) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (pWeightNat_pos N j))).mpr (one_add_sq_le_sqrt_pWeightNat j n')
    have hRbox_ge1 : 1 ≤ Rbox M :=
      Real.one_le_exp (pWeightNat_pos N (fun _ ↦ M)).le
    have hj_le : (j n' : ℝ) + 1 ≤ 4 * Rbox M := by
      have hj_nat : j n' ≤ ⌈Rbox M⌉₊ :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hj n'))
      have hj_cast : (j n' : ℝ) ≤ (⌈Rbox M⌉₊ : ℝ) := by exact_mod_cast hj_nat
      have hceil : (⌈Rbox M⌉₊ : ℝ) < Rbox M + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
      linarith
    have hlog4_le : Real.log 4 ≤ pWeightNat N (fun _ ↦ M) := by
      have hl4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h; linarith
      have hN2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hN
      exact hl4.trans (he2.trans ((Real.exp_le_exp.mpr hN2).trans (exp_le_pWeightNat N _)))
    have hlog_le : Real.log ((j n' : ℝ) + 1) ≤ 2 * pWeightNat N (fun _ ↦ M) := by
      have h1 : Real.log ((j n' : ℝ) + 1) ≤ Real.log (4 * Rbox M) :=
        Real.log_le_log (by positivity) hj_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hfac : (((j n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((j n' : ℝ) + 1)) /
        Real.sqrt (pWeightNat N j)) ≤ Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) := by
      rw [mul_div_right_comm]
      exact (mul_le_mul hdiv1 (Real.sqrt_le_sqrt hlog_le)
        (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul_of_nonneg_left hfac (by positivity)
  have hmain_M : ∀ M : ℕ, 1 ≤ M → ∀ s : Finset (Fin N → ℕ), s ⊆ sbox M →
      (∑ i ∈ s, 2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2) / 4 ≤
        ((eLpNorm V 2 volume).toReal +
          Real.sqrt (2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
            Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) *
            ∑ j ∈ sbox (L_of M) \ s, ‖shellPiece N j g'‖ ^ 2)) ^ 2 := by
    intro M _ s hs_sub
    have hsub_L : s ⊆ sbox (L_of M) :=
      hs_sub.trans (Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_mono (hM_lt_L M))
    let rL := sbox (L_of M) \ s
    let DL := (Ebox M).indicator (∑ i ∈ sbox (L_of M), diagP i)
    let Os := (Ebox M).indicator (∑ i ∈ s, offP i)
    let Or := (Ebox M).indicator (∑ i ∈ rL, offP i)
    have hDL_lp : MemLp DL 2 volume :=
      (memLp_diag_sum N (sbox (L_of M)) g).indicator (hEbox_meas M).nullMeasurableSet
    have hOs_res := offDiag_sum_norm_sq_le hN s g'
    have hOr_res := offDiag_sum_norm_sq_le hN rL g'
    have hOs_lp : MemLp Os 2 volume := hOs_res.1.indicator (hEbox_meas M).nullMeasurableSet
    have hOr_lp : MemLp Or 2 volume := hOr_res.1.indicator (hEbox_meas M).nullMeasurableSet
    have hsum_split : ∑ i ∈ sbox (L_of M), piece i =
        (∑ i ∈ sbox (L_of M), diagP i) + ((∑ i ∈ s, offP i) + ∑ i ∈ rL, offP i) := by
      have hs_eq : ∑ i ∈ sbox (L_of M), offP i = (∑ i ∈ s, offP i) + ∑ i ∈ rL, offP i := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_L]
      rw [← hs_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpiece_eq i
    have hE_sum : (Ebox M).indicator (∑ i ∈ sbox (L_of M), piece i) = DL + (Os + Or) := by
      rw [hsum_split]; ext x; by_cases hx : x ∈ Ebox M <;> simp [DL, Os, Or, hx]
    have hDL_ge_s : (∑ i ∈ s, 2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2) ≤
        (eLpNorm DL 2 volume).toReal ^ 2 := by
      have hs_diag_lp : MemLp (∑ i ∈ s, diagP i) 2 volume := memLp_diag_sum N s g
      have hsub_ae : (∑ i ∈ s, diagP i) =ᵐ[volume] (Ebox M).indicator (∑ i ∈ s, diagP i) := by
        filter_upwards [(eventually_all_finset s).mpr fun i hi ↦ hdiag_mem M i (hs_sub hi)]
          with x hx
        by_cases hxE : x ∈ Ebox M
        · rw [Set.indicator_of_mem hxE]
        · rw [Set.indicator_of_notMem hxE, Finset.sum_apply]
          exact Finset.sum_eq_zero fun i hi ↦ by by_contra h0; exact hxE (hx i hi h0)
      have hdisj : (Ebox M).indicator (∑ i ∈ s, diagP i) +
          (Ebox M).indicator (∑ i ∈ rL, diagP i) = DL := by
        have hs_eq : ∑ i ∈ sbox (L_of M), diagP i =
            (∑ i ∈ s, diagP i) + ∑ i ∈ rL, diagP i := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_L]
        ext x; by_cases hx : x ∈ Ebox M <;> simp [DL, hx, hs_eq]
      have hl_s : (eLpNorm (∑ i ∈ s, diagP i) 2 volume).toReal ^ 2 ≤
          (eLpNorm DL 2 volume).toReal ^ 2 := by
        rw [eLpNorm_congr_ae hsub_ae, ← ENNReal.toReal_pow, ← ENNReal.toReal_pow,
          ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq
            (hs_diag_lp.indicator (hEbox_meas M).nullMeasurableSet).aestronglyMeasurable,
          ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hDL_lp.aestronglyMeasurable]
        have hdisj_sr : ∀ᵐ x ∂volume,
            (Ebox M).indicator (∑ i ∈ s, diagP i) x = 0 ∨
              (Ebox M).indicator (∑ i ∈ rL, diagP i) x = 0 := by
          filter_upwards [hall_l] with x hx
          by_cases hx1 : (Ebox M).indicator (∑ i ∈ s, diagP i) x = 0
          · left; exact hx1
          · right
            by_cases hxE : x ∈ Ebox M
            · rw [Set.indicator_of_mem hxE] at hx1 ⊢
              rw [Finset.sum_apply] at hx1 ⊢
              have hne : ∃ i ∈ s, diagP i x ≠ 0 := by
                by_contra h0; push Not at h0; exact hx1 (Finset.sum_eq_zero h0)
              obtain ⟨i₀, hi₀s, hi₀⟩ := hne
              have hne_r : ∃ r : Fin (N + 1),
                  (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
                    (aPlusTerm N r (shellPiece N i₀ g')) x ≠ 0 := by
                by_contra h0; push Not at h0
                exact hi₀ (by
                  dsimp [diagP]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun r _ ↦ h0 r)
              obtain ⟨r₀, hr₀⟩ := hne_r
              have hxF : x ∈ setFAt N r₀ ×ˢ (Set.univ : Set Vec3) := by
                by_contra hm; exact hr₀ (Set.indicator_of_notMem hm _)
              have hx_box : removeCoord r₀ x.1 ∈ shellBox N i₀ := by
                by_contra hm
                have hnb : (removeCoord r₀ x.1, x.2 + x.1 r₀) ∉
                    shellBox N i₀ ×ˢ (Set.univ : Set Vec3) := fun h ↦ hm h.1
                apply hr₀; rw [Set.indicator_of_mem hxF, aPlusTerm_apply, hx r₀ i₀,
                  Set.indicator_of_notMem hnb, mul_zero]
              refine Finset.sum_eq_zero fun j hjr ↦ ?_
              have hne_j : j ≠ i₀ := fun h ↦ (Finset.mem_sdiff.mp hjr).2 (h ▸ hi₀s)
              dsimp only [diagP]; rw [Finset.sum_apply]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              by_cases hrr : r = r₀
              · subst hrr
                have hnb : (removeCoord r x.1, x.2 + x.1 r) ∉
                    shellBox N j ×ˢ (Set.univ : Set Vec3) :=
                  fun h ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne hne_j) h.1 hx_box
                by_cases hxr : x ∈ setFAt N r ×ˢ (Set.univ : Set Vec3)
                · rw [Set.indicator_of_mem hxr, aPlusTerm_apply, hx r j,
                    Set.indicator_of_notMem hnb, mul_zero]
                · exact Set.indicator_of_notMem hxr _
              · exact Set.indicator_of_notMem
                  (fun (hm : x ∈ setFAt N r ×ˢ Set.univ) ↦
                    Set.disjoint_left.mp (disjoint_setFAt_of_ne hrr) hm.1 hxF.1) _
            · exact Set.indicator_of_notMem hxE _
        have hr_lp : MemLp ((Ebox M).indicator (∑ i ∈ rL, diagP i)) 2 volume :=
          (memLp_diag_sum N rL g).indicator (hEbox_meas M).nullMeasurableSet
        have hsum_eq_2 : (∫⁻ x, ENNReal.ofReal (‖DL x‖ ^ 2) ∂volume) =
            (∫⁻ x, ENNReal.ofReal (‖(Ebox M).indicator (∑ i ∈ s, diagP i) x‖ ^ 2) ∂volume) +
              (∫⁻ x, ENNReal.ofReal (‖(Ebox M).indicator (∑ i ∈ rL, diagP i) x‖ ^ 2) ∂volume) := by
          have hl2 := lintegral_norm_sq_sum_of_ae_disjoint (Finset.univ : Finset (Fin 2))
            (f := fun b ↦ if b = 0 then (Ebox M).indicator (∑ i ∈ s, diagP i)
              else (Ebox M).indicator (∑ i ∈ rL, diagP i))
            (fun b _ ↦ by
              fin_cases b
              · exact (hs_diag_lp.indicator (hEbox_meas M).nullMeasurableSet).aestronglyMeasurable
              · exact hr_lp.aestronglyMeasurable)
            (fun b₁ _ b₂ _ hne ↦ by
              fin_cases b₁ <;> fin_cases b₂
              · exact False.elim (hne rfl)
              · exact hdisj_sr
              · exact hdisj_sr.mono fun _ h ↦ h.symm
              · exact False.elim (hne rfl))
          have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
          simp only [Fin.sum_univ_two, ↓reduceIte, h10] at hl2
          rwa [hdisj] at hl2
        rw [hsum_eq_2, ENNReal.toReal_add]
        · exact le_add_of_nonneg_right ENNReal.toReal_nonneg
        · rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq
            (hs_diag_lp.indicator (hEbox_meas M).nullMeasurableSet).aestronglyMeasurable]
          exact ENNReal.pow_ne_top
            (hs_diag_lp.indicator (hEbox_meas M).nullMeasurableSet).eLpNorm_lt_top.ne
        · rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq hr_lp.aestronglyMeasurable]
          exact ENNReal.pow_ne_top hr_lp.eLpNorm_lt_top.ne
      exact (diag_sum_norm_sq_ge hN s g).trans hl_s
    let A := ∑ i ∈ s, 2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2
    let Q := 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
      Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) * ∑ j ∈ rL, ‖shellPiece N j g'‖ ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hOs_le : (eLpNorm Os 2 volume).toReal ^ 2 ≤ (1 / 4 : ℝ) * A := by
      have hind_le : eLpNorm Os 2 volume ≤ eLpNorm (∑ i ∈ s, offP i) 2 volume :=
        eLpNorm_indicator_le (∑ i ∈ s, offP i) (hEbox_meas M).nullMeasurableSet
      have hind_sq : (eLpNorm Os 2 volume).toReal ^ 2 ≤
          (eLpNorm (∑ i ∈ s, offP i) 2 volume).toReal ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hOs_res.1.eLpNorm_lt_top.ne hind_le) 2
      refine hind_sq.trans (hOs_res.2.trans ?_)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hzero : shellPiece N i g' = 0
      · simp [hzero]
      · obtain ⟨n'₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          (fun n' : Fin N ↦ ((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)))
        rw [hsup_eq]
        have hcoeff := offDiag_coeff_le_eps_of_pWeightNat_ge i n'₀ (by norm_num : (0 : ℝ) < 1 / 4)
          (by linarith [hthresh i hzero])
        linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖shellPiece N i g'‖)]
    have hOr_le : (eLpNorm Or 2 volume).toReal ^ 2 ≤ Q := by
      have hind_le : eLpNorm Or 2 volume ≤ eLpNorm (∑ i ∈ rL, offP i) 2 volume :=
        eLpNorm_indicator_le (∑ i ∈ rL, offP i) (hEbox_meas M).nullMeasurableSet
      have hind_sq : (eLpNorm Or 2 volume).toReal ^ 2 ≤
          (eLpNorm (∑ i ∈ rL, offP i) 2 volume).toReal ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hOr_res.1.eLpNorm_lt_top.ne hind_le) 2
      refine hind_sq.trans (hOr_res.2.trans ?_)
      dsimp [Q]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨n'₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
        (fun n' : Fin N ↦ ((j n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((j n' : ℝ) + 1)))
      rw [hsup_eq]
      exact mul_le_mul_of_nonneg_right (hQ_bound M j n'₀ (Finset.mem_sdiff.mp hj).1) (sq_nonneg _)
    have hD_sqrt : Real.sqrt A ≤ (eLpNorm DL 2 volume).toReal :=
      (Real.sqrt_le_sqrt hDL_ge_s).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)
    have hOs_sqrt : (eLpNorm Os 2 volume).toReal ≤ Real.sqrt A / 2 :=
      (Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt hA_nn]; linarith)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hOr_sqrt : (eLpNorm Or 2 volume).toReal ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le hOr_le
    have hV_ge : eLpNorm (DL + (Os + Or)) 2 volume ≤ eLpNorm V 2 volume := by
      rw [← hE_sum, eLpNorm_congr_ae (h_trunc M)]
      exact eLpNorm_indicator_le V (hEbox_meas M).nullMeasurableSet
    have hV_real : (eLpNorm (DL + (Os + Or)) 2 volume).toReal ≤ (eLpNorm V 2 volume).toReal :=
      ENNReal.toReal_mono hlp.eLpNorm_lt_top.ne hV_ge
    have htri1 := eLpNorm_sub_le_add hDL_lp (hOs_lp.add hOr_lp)
    have htri2 : (eLpNorm (Os + Or) 2 volume).toReal ≤
        (eLpNorm Os 2 volume).toReal + (eLpNorm Or 2 volume).toReal := by
      have hsum_ne := (ENNReal.add_lt_top.mpr ⟨hOs_lp.eLpNorm_lt_top, hOr_lp.eLpNorm_lt_top⟩).ne
      exact (ENNReal.toReal_mono hsum_ne (eLpNorm_add_le one_le_two)).trans_eq
        (ENNReal.toReal_add hOs_lp.eLpNorm_lt_top.ne hOr_lp.eLpNorm_lt_top.ne)
    have hsqrt_le : Real.sqrt A / 2 ≤ (eLpNorm V 2 volume).toReal + Real.sqrt Q := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt_le 2
    rw [div_pow, Real.sq_sqrt hA_nn] at hsq
    simpa [A, Q, rL, div_eq_mul_inv, show (4 : ℝ) = 2 ^ 2 by norm_num] using hsq
  -- Bootstrap Step 1: coarse super-exponential decay `‖shellPiece N j g'‖^2 ≤ C_c * exp(-P_j / 2)`
  have hcoarse : ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ j : Fin N → ℕ,
      ‖shellPiece N j g'‖ ^ 2 ≤ C_c * Real.exp (-pWeightNat N j / 2) := by
    let B₁ : ℝ := 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 * ‖g'‖ ^ 2
    have hB1_nn : 0 ≤ B₁ := by positivity
    let C_rad : ℝ := Real.sqrt (2 * Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N * (2 * (N : ℝ)) ^ N)
    let C_c : ℝ := 2 * (eLpNorm V 2 volume).toReal ^ 2 + 2 * B₁ * C_rad
    refine ⟨C_c, by positivity, fun j ↦ ?_⟩
    obtain ⟨k₀, _, hsup_eq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ j
    let M : ℕ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ j + 1
    have hj_mem : j ∈ sbox M := Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup' j (Finset.mem_univ k)))
    have hres := hmain_M M (Nat.succ_pos _) {j} (Finset.singleton_subset_iff.mpr hj_mem)
    simp only [Finset.sum_singleton] at hres
    have hsum_le : ∑ k ∈ sbox (L_of M) \ {j}, ‖shellPiece N k g'‖ ^ 2 ≤ ‖g'‖ ^ 2 :=
      (summable_norm_shellPiece_sq N g').sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
        |>.trans_eq (tsum_norm_shellPiece_sq N g')
    have hQ_le : 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
        Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) *
          (∑ k ∈ sbox (L_of M) \ {j}, ‖shellPiece N k g'‖ ^ 2) ≤
        B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) := by
      rw [show B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) =
        2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
          Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) * ‖g'‖ ^ 2 by dsimp [B₁]; ring]
      exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have h2pi4 : (1 : ℝ) ≤ 2 * Real.pi / 4 := by linarith [Real.two_le_pi]
    have hexp_lhs : Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 ≤
        (eLpNorm V 2 volume).toReal ^ 2 * 2 +
          2 * (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M))) := by
      have h1 : Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 ≤
          2 * Real.pi * Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 / 4 := by
        have hnn : 0 ≤ Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 := by positivity
        nlinarith
      have h2 := hres.trans (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Real.sqrt_le_sqrt hQ_le) (eLpNorm V 2 volume).toReal) 2)
      have h3 : ((eLpNorm V 2 volume).toReal +
          Real.sqrt (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)))) ^ 2 ≤
          2 * (eLpNorm V 2 volume).toReal ^ 2 +
            2 * (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M))) := by
        have hsq_b := Real.sq_sqrt (show 0 ≤ B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) by
          positivity)
        nlinarith [sq_nonneg ((eLpNorm V 2 volume).toReal -
          Real.sqrt (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M))))]
      linarith [h1.trans (h2.trans h3)]
    have hM_sq : ((M : ℝ) ^ 2 + 1) ^ 2 ≤ 9 * pWeightNat N j := by
      have hM_eq : (M : ℝ) = (j k₀ : ℝ) + 1 := by
        dsimp [M]; rw [hsup_eq]; push_cast; ring
      have h1 : (M : ℝ) ^ 2 + 1 ≤ 3 * ((j k₀ : ℝ) ^ 2 + 1) := by
        rw [hM_eq]; nlinarith [sq_nonneg ((j k₀ : ℝ) - 1)]
      have h2 : (M : ℝ) ^ 2 + 1 ≤ 3 * Real.sqrt (pWeightNat N j) :=
        h1.trans (mul_le_mul_of_nonneg_left (one_add_sq_le_sqrt_pWeightNat j k₀) (by norm_num))
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      rwa [mul_pow, Real.sq_sqrt (pWeightNat_pos N j).le, show (3 : ℝ) ^ 2 = 9 by norm_num] at hsq
    have hpM_le : pWeightNat N (fun _ ↦ M) ≤
        Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N * (pWeightNat N j) ^ N := by
      rw [pWeightNat_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc Real.exp ((N + 1 : ℕ) : ℝ) * (((M : ℝ) ^ 2 + 1) ^ 2) ^ N
          ≤ Real.exp ((N + 1 : ℕ) : ℝ) * (9 * pWeightNat N j) ^ N := by gcongr
        _ = Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N * (pWeightNat N j) ^ N := by rw [mul_pow]; ring
    have hpoly := pow_le_const_mul_exp hN (by norm_num : (0 : ℝ) < 1 / 2) (pWeightNat_pos N j).le
    have hpoly' : (pWeightNat N j) ^ N ≤ (2 * (N : ℝ)) ^ N * Real.exp (pWeightNat N j / 2) := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hpoly
    have hsqrt_pM : Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) ≤
        C_rad * Real.exp (pWeightNat N j / 2) := by
      have h1 : 2 * pWeightNat N (fun _ ↦ M) ≤
          (2 * Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N * (2 * (N : ℝ)) ^ N) *
            Real.exp (pWeightNat N j / 2) := by
        calc 2 * pWeightNat N (fun _ ↦ M)
            ≤ 2 * (Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N * (pWeightNat N j) ^ N) := by gcongr
          _ ≤ 2 * (Real.exp ((N + 1 : ℕ) : ℝ) * 9 ^ N *
                ((2 * (N : ℝ)) ^ N * Real.exp (pWeightNat N j / 2))) := by gcongr
          _ = _ := by ring
      have h2 := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_mul (by positivity) _)
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have hexp1 : 1 ≤ Real.exp (pWeightNat N j / 2) :=
        Real.one_le_exp (div_pos (pWeightNat_pos N j) zero_lt_two).le
      exact Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, by nlinarith⟩
    have hexp_1 : (1 : ℝ) ≤ Real.exp (pWeightNat N j / 2) :=
      Real.one_le_exp (div_pos (pWeightNat_pos N j) zero_lt_two).le
    have hexp_C : Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 ≤
        C_c * Real.exp (pWeightNat N j / 2) := by
      dsimp [C_c]
      have ha : (eLpNorm V 2 volume).toReal ^ 2 * 2 ≤
          2 * (eLpNorm V 2 volume).toReal ^ 2 * Real.exp (pWeightNat N j / 2) := by
        nlinarith [sq_nonneg (eLpNorm V 2 volume).toReal]
      have hb : 2 * (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M))) ≤
          2 * B₁ * C_rad * Real.exp (pWeightNat N j / 2) := by
        calc 2 * (B₁ * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)))
            ≤ 2 * (B₁ * (C_rad * Real.exp (pWeightNat N j / 2))) := by gcongr
          _ = 2 * B₁ * C_rad * Real.exp (pWeightNat N j / 2) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hexp_C (Real.exp_pos (-pWeightNat N j)).le
    have hlhs : Real.exp (pWeightNat N j) * ‖shellPiece N j g'‖ ^ 2 * Real.exp (-pWeightNat N j) =
        ‖shellPiece N j g'‖ ^ 2 := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hrhs : C_c * Real.exp (pWeightNat N j / 2) * Real.exp (-pWeightNat N j) =
        C_c * Real.exp (-pWeightNat N j / 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [hlhs, hrhs] at hmul
  -- Bootstrap Step 2: take `s = sbox M` and let `M → ∞`
  obtain ⟨C_c, hCc_nn, hcoarse_bd⟩ := hcoarse
  let M₀ : ℕ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ i₀ + 1
  let Q_fn : ℕ → ℝ := fun M ↦ 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
    Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) * ∑ j ∈ sbox (L_of M) \ sbox M, ‖shellPiece N j g'‖ ^ 2
  let S_exp : ℝ := ∑' j : Fin N → ℕ, Real.exp (-pWeightNat N j / 8)
  have hsum_exp : Summable (fun j : Fin N → ℕ ↦ Real.exp (-pWeightNat N j / 8)) := by
    simpa [div_eq_mul_inv, mul_comm] using
      summable_exp_neg_div_pWeightNat N (by norm_num : (0 : ℝ) < 1 / 8)
  let D_q : ℝ := 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
    Real.sqrt (2 * Real.exp ((N + 1 : ℕ) : ℝ)) * (4 * (N : ℝ)) ^ N * C_c
  have hDq_nn : 0 ≤ D_q := mul_nonneg (by positivity) hCc_nn
  have hQ_tail : ∀ M : ℕ, Q_fn M ≤ (D_q * S_exp) * Real.exp (-(M : ℝ) / 8) := fun M ↦ by
    have hterm : ∀ j ∈ sbox (L_of M) \ sbox M,
        2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) *
          ‖shellPiece N j g'‖ ^ 2 ≤
            D_q * Real.exp (-(M : ℝ) / 8) * Real.exp (-pWeightNat N j / 8) :=
      fun j hj ↦ by
      have hj_not : j ∉ sbox M := (Finset.mem_sdiff.mp hj).2
      have hk_ex : ∃ k : Fin N, M ≤ j k := by
        by_contra hlt; push Not at hlt
        exact hj_not (Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr (hlt k))
      obtain ⟨k, hkM⟩ := hk_ex
      have hM_le_Pj : (M : ℝ) ^ 2 + 1 ≤ pWeightNat N j := by
        have h1 : (M : ℝ) ^ 2 + 1 ≤ (j k : ℝ) ^ 2 + 1 := by
          have : (M : ℝ) ≤ (j k : ℝ) := by exact_mod_cast hkM
          gcongr
        have h2 : (1 : ℝ) + (j k : ℝ) ^ 2 ≤ 1 + ∑ l : Fin N, (j l : ℝ) ^ 2 :=
          add_le_add_right (Finset.single_le_sum (f := fun l : Fin N ↦ (j l : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) (1 : ℝ)
        linarith [pWeightNat_ge_one_add_sum_sq N j]
      have hpj_nn : 0 ≤ pWeightNat N j := (pWeightNat_pos N j).le
      have hpM_le : pWeightNat N (fun _ ↦ M) ≤
          Real.exp ((N + 1 : ℕ) : ℝ) * (pWeightNat N j) ^ (2 * N) := by
        rw [pWeightNat_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc Real.exp ((N + 1 : ℕ) : ℝ) * (((M : ℝ) ^ 2 + 1) ^ 2) ^ N
            ≤ Real.exp ((N + 1 : ℕ) : ℝ) * ((pWeightNat N j) ^ 2) ^ N := by gcongr
          _ = Real.exp ((N + 1 : ℕ) : ℝ) * (pWeightNat N j) ^ (2 * N) := by rw [← pow_mul]
      have hsqrt_le : Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) ≤
          Real.sqrt (2 * Real.exp ((N + 1 : ℕ) : ℝ)) * (pWeightNat N j) ^ N := by
        have h1 : 2 * pWeightNat N (fun _ ↦ M) ≤
            (2 * Real.exp ((N + 1 : ℕ) : ℝ)) * ((pWeightNat N j) ^ N) ^ 2 := by
          have : ((pWeightNat N j) ^ N) ^ 2 = (pWeightNat N j) ^ (2 * N) := by
            rw [← pow_mul, mul_comm N 2]
          rw [this]; linarith
        exact (Real.sqrt_le_sqrt h1).trans_eq
          ((Real.sqrt_mul (by positivity) _).trans (by rw [Real.sqrt_sq (by positivity)]))
      have hpoly := pow_le_const_mul_exp hN (by norm_num : (0 : ℝ) < 1 / 4) hpj_nn
      have hpoly' : (pWeightNat N j) ^ N ≤ (4 * (N : ℝ)) ^ N * Real.exp (pWeightNat N j / 4) := by
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hpoly
      have hM_le_P : (M : ℝ) ≤ pWeightNat N j :=
        (show (M : ℝ) ≤ (M : ℝ) ^ 2 + 1 by nlinarith [sq_nonneg ((M : ℝ) - 1)]).trans hM_le_Pj
      have hexp_M : Real.exp (-pWeightNat N j / 8) ≤ Real.exp (-(M : ℝ) / 8) :=
        Real.exp_le_exp.mpr (by linarith)
      calc 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 * Real.sqrt (2 * pWeightNat N (fun _ ↦ M)) *
            ‖shellPiece N j g'‖ ^ 2
          ≤ (2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
              (Real.sqrt (2 * Real.exp ((N + 1 : ℕ) : ℝ)) * (pWeightNat N j) ^ N)) *
              (C_c * Real.exp (-pWeightNat N j / 2)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
              (hcoarse_bd j) (sq_nonneg _) (by positivity)
        _ ≤ (2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
              (Real.sqrt (2 * Real.exp ((N + 1 : ℕ) : ℝ)) *
                ((4 * (N : ℝ)) ^ N * Real.exp (pWeightNat N j / 4)))) *
              (C_c * Real.exp (-pWeightNat N j / 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly'
              (Real.sqrt_nonneg _)) (by positivity)) le_rfl
              (mul_nonneg hCc_nn (Real.exp_pos _).le) (by positivity)
        _ = D_q * (Real.exp (-pWeightNat N j / 8) * Real.exp (-pWeightNat N j / 8)) := by
            have he : Real.exp (pWeightNat N j / 4) * Real.exp (-pWeightNat N j / 2) =
                Real.exp (-pWeightNat N j / 8) * Real.exp (-pWeightNat N j / 8) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            dsimp [D_q]; rw [← he]; ring
        _ ≤ D_q * (Real.exp (-(M : ℝ) / 8) * Real.exp (-pWeightNat N j / 8)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_M (Real.exp_pos _).le) hDq_nn
        _ = D_q * Real.exp (-(M : ℝ) / 8) * Real.exp (-pWeightNat N j / 8) := by ring
    dsimp [Q_fn]; rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 : D_q * Real.exp (-(M : ℝ) / 8) *
        ∑ j ∈ sbox (L_of M) \ sbox M, Real.exp (-pWeightNat N j / 8) ≤
        D_q * Real.exp (-(M : ℝ) / 8) * S_exp :=
      mul_le_mul_of_nonneg_left (hsum_exp.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le)
        (mul_nonneg hDq_nn (Real.exp_pos _).le)
    exact h1.trans_eq (by ring)
  have hSexp_nn : 0 ≤ S_exp := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hQ_lim : Tendsto Q_fn atTop (𝓝 0) := by
    have hlin : Tendsto (fun M : ℕ ↦ -(M : ℝ) / 8) atTop atBot := by
      have h1 : Tendsto (fun M : ℕ ↦ (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp h1).atBot_div_const (by norm_num : (0 : ℝ) < 8)
    have hexp : Tendsto (fun M : ℕ ↦ (D_q * S_exp) * Real.exp (-(M : ℝ) / 8)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ by dsimp [Q_fn]; positivity)
      (Eventually.of_forall hQ_tail)
  have hrhs_lim : Tendsto (fun M : ℕ ↦ ((eLpNorm V 2 volume).toReal + Real.sqrt (Q_fn M)) ^ 2)
      atTop (𝓝 ((eLpNorm V 2 volume).toReal ^ 2)) := by
    have hsqrt_lim := (Real.continuous_sqrt.continuousAt.tendsto.comp hQ_lim)
    rw [Real.sqrt_zero] at hsqrt_lim
    simpa using ((tendsto_const_nhds.add hsqrt_lim).pow 2)
  refine ge_of_tendsto hrhs_lim ?_
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hi₀_mem : i₀ ∈ sbox M := Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
    (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup' i₀ (Finset.mem_univ k))) hM)
  have hM1 : 1 ≤ M := le_trans (Nat.succ_pos _) hM
  have hM_bound := hmain_M M hM1 (sbox M) Subset.rfl
  have hsingle : 2 * Real.pi * (1 / 4 : ℝ) * Real.exp (pWeightNat N i₀) *
      ‖shellPiece N i₀ g'‖ ^ 2 ≤
      (∑ i ∈ sbox M, 2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2) / 4 := by
    have hs := Finset.single_le_sum (f := fun i ↦
      2 * Real.pi * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2)
      (fun _ _ ↦ by positivity) hi₀_mem
    linarith
  exact hsingle.trans hM_bound

/-- **Main Super-Exponential Shell Lower Bound** (`main.tex` Eq. `\label{hat_J_norm_lower_bound}`
and Eq. `\label{hat_J_norm_lower_bound_v2}`). -/
theorem exists_shell_lower_bound :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (g : SectorHilbert N),
        MemLp (indicatorT (N + 1) (aPlusSector N (projTComplSector N g))) 2 volume →
        ∀ i : Fin N → ℕ,
          2 * Real.pi * C₃ * Real.exp (pWeightNat N i) *
              ‖shellPiece N i (projTComplSector N g)‖ ^ 2 ≤
            (eLpNorm (indicatorT (N + 1)
              (aPlusSector N (projTComplSector N g))) 2 volume).toReal ^ 2 := by
  obtain ⟨N₀, hN₀, hthresh⟩ := exists_nat_offDiag_coeff_le_eps (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨N₀, hN₀, 1 / 4, by norm_num, fun N hN g hlp i ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀.trans hN
  refine shellPiece_lower_bound_of_threshold hN1 g hlp (fun j _ ↦ ?_) i
  have hbase := (hthresh N hN).trans (exp_le_pWeightNat N j)
  linarith

private theorem shellPiece_sub_finset {N : ℕ} (S : Finset (Fin N → ℕ)) (g : SectorHilbert N)
    (i₀ : Fin N → ℕ) :
    shellPiece N i₀ (g - ∑ i ∈ S, shellPiece N i g) =
      if i₀ ∈ S then 0 else shellPiece N i₀ g := by
  classical
  apply Lp.ext
  filter_upwards [coeFn_shellPiece N i₀ (g - ∑ i ∈ S, shellPiece N i g),
    Lp.coeFn_sub g (∑ i ∈ S, shellPiece N i g),
    coeFn_finsetSum_lp_loc S (fun i ↦ shellPiece N i g),
    (eventually_all_finset S).mpr (fun i _ ↦ coeFn_shellPiece N i g),
    coeFn_shellPiece N i₀ g, Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace N))]
    with y hres hsub hsum hall hi₀ hzero
  rw [hres]
  split_ifs with hmem
  · rw [hzero, Pi.zero_apply]
    by_cases hy : y ∈ shellBox N i₀ ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hy, hsub, Pi.sub_apply, hsum]
      rw [Finset.sum_eq_single i₀]
      · rw [hall i₀ hmem, Set.indicator_of_mem hy, sub_self]
      · intro i hi hne
        have hnb : y ∉ shellBox N i ×ˢ (Set.univ : Set Vec3) :=
          fun hm ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne hne) hm.1 hy.1
        rw [hall i hi, Set.indicator_of_notMem hnb]
      · intro hn; exact False.elim (hn hmem)
    · exact Set.indicator_of_notMem hy _
  · rw [hi₀]
    by_cases hy : y ∈ shellBox N i₀ ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hsub, Pi.sub_apply, hsum]
      have h0 : ∑ i ∈ S, shellPiece N i g y = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hne : i ≠ i₀ := fun h ↦ hmem (h ▸ hi)
        have hnb : y ∉ shellBox N i ×ˢ (Set.univ : Set Vec3) :=
          fun hm ↦ Set.disjoint_left.mp (disjoint_shellBox_of_ne hne) hm.1 hy.1
        rw [hall i hi, Set.indicator_of_notMem hnb]
      rw [h0, sub_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

private theorem memLp_indicatorT_aPlusSector_shellPiece {N : ℕ} (i : Fin N → ℕ)
    (g : SectorHilbert N) :
    MemLp (indicatorT (N + 1) (aPlusSector N (shellPiece N i g))) 2 volume := by
  let R : ℝ := ((Finset.univ.sup i + 1 : ℕ) : ℝ)
  have hR : 0 < R := by positivity
  let R₀ : ℝ := Real.exp (Real.exp (N + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * N))
  let f₀ : ConfigSpace N → ℂ := (shellBox N i ×ˢ (Set.univ : Set Vec3)).indicator g
  have hf₀_ae : (shellPiece N i g : ConfigSpace N → ℂ) =ᵐ[volume] f₀ := coeFn_shellPiece N i g
  have hf₀_van : ∀ y : ConfigSpace N, (∃ j : Fin N, R ≤ ‖y.1 j‖) → f₀ y = 0 := by
    intro y ⟨j, hj⟩
    have hnot : y ∉ shellBox N i ×ˢ (Set.univ : Set Vec3) := fun hm ↦ by
      have hlt : ‖y.1 j‖ < (i j : ℝ) + 1 :=
        ((mem_unitShell3_iff (i j) (y.1 j)).mp ((mem_shellBox_iff N i _).mp hm.1 j)).1
      have hle : (i j : ℝ) + 1 ≤ R := by
        dsimp only [R]; push_cast
        exact_mod_cast Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j))
      linarith
    exact Set.indicator_of_notMem hnot _
  have hball : MemLp ((ballBox (N + 1) R₀ ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusSector N (shellPiece N i g))) 2 volume :=
    memLp_indicator_ballBox_aPlusSector N R₀ (shellPiece N i g)
  have hind : MemLp (indicatorT (N + 1) ((ballBox (N + 1) R₀ ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusSector N (shellPiece N i g)))) 2 volume := by
    rw [indicatorT_def]
    exact hball.indicator ((MeasurableSet.setF (N + 1)).prod MeasurableSet.univ).nullMeasurableSet
  refine hind.ae_eq ?_
  have hae1 : indicatorT (N + 1) (aPlusSector N (shellPiece N i g)) =ᵐ[volume]
      indicatorT (N + 1) (aPlusSector N f₀) := by
    rw [indicatorT_def, indicatorT_def]
    exact (aPlusSector_congr_ae hf₀_ae).indicator
  have hae2 : indicatorT (N + 1) ((ballBox (N + 1) R₀ ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusSector N (shellPiece N i g))) =ᵐ[volume]
      indicatorT (N + 1) ((ballBox (N + 1) R₀ ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusSector N f₀)) := by
    rw [indicatorT_def, indicatorT_def]
    exact ((aPlusSector_congr_ae hf₀_ae).indicator).indicator
  refine hae2.trans (EventuallyEq.trans (ae_of_all volume fun x ↦ ?_) hae1.symm)
  by_cases hxF : x ∈ setF (N + 1) ×ˢ (Set.univ : Set Vec3)
  · by_cases hxB : x ∈ ballBox (N + 1) R₀ ×ˢ (Set.univ : Set Vec3)
    · simp [indicatorT_apply, hxF, hxB]
    · have h0 := indicator_setF_aPlusSector_eq_zero_of_notMem_ballBox hR hf₀_van hxB
      simp only [indicatorT_apply]
      rw [Set.indicator_of_mem hxF, Set.indicator_of_notMem hxB, Set.indicator_of_mem hxF]
      rw [Set.indicator_of_mem hxF] at h0; exact h0.symm
  · simp [indicatorT_apply, Set.indicator_of_notMem hxF]

/-- **All-sector super-exponential shell decay for states in $V$**: valid for **every** $N \ge 1$
and $\psi \in V$ (extending Eq. `\label{hat_J_norm_lower_bound}` below the asymptotic threshold
$N_0$ by subtracting the finitely many sub-threshold unit shells). -/
theorem exists_shellPiece_decay_of_inDomainV {N : ℕ} (hN : 1 ≤ N)
    {ψ : FockHilbert} (hψ : inDomainV ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin N → ℕ,
      ‖shellPiece N i (projTComplSector N (ψ N))‖ ^ 2 ≤ C * Real.exp (-pWeightNat N i) := by
  classical
  let g := ψ N
  let g' := projTComplSector N g
  have hlp_g' : MemLp (indicatorT (N + 1) (aPlusSector N g')) 2 volume := by
    have hv := (inDomainV_iff ψ).mp hψ |>.1 N
    rw [vSectorFn_eq_indicatorT_aPlusSector] at hv
    have hae : indicatorT (N + 1) (aPlusSector N (ψ N)) =ᵐ[volume]
        indicatorT (N + 1) (aPlusSector N g') := by
      have hc := (indicator_setF_aPlusSector_indicator_compl_eq N (ψ N)).symm
      simp only [← indicatorT_def, ← indicatorTCompl_def] at hc
      have hae_comp : indicatorT (N + 1) (aPlusSector N (indicatorTCompl N (ψ N))) =ᵐ[volume]
          indicatorT (N + 1) (aPlusSector N g') := by
        rw [indicatorT_def, indicatorT_def]
        exact (aPlusSector_congr_ae (coeFn_projTComplSector N (ψ N)).symm).indicator
      exact EventuallyEq.trans (EventuallyEq.of_eq hc) hae_comp
    exact hv.ae_eq hae
  let K_th : ℝ := 4 * (Real.sqrt 2 * 6 ^ 6 * 27)
  let M_bad : ℕ := ⌈K_th⌉₊ + 1
  let S_bad : Finset (Fin N → ℕ) :=
    (Fintype.piFinset (fun _ : Fin N ↦ Finset.range M_bad)).filter (fun i ↦ pWeightNat N i < K_th)
  let g_bad : SectorHilbert N := ∑ i ∈ S_bad, shellPiece N i g'
  let g_good : SectorHilbert N := g' - g_bad
  have hproj_bad : projTComplSector N g_bad = g_bad := by
    dsimp [g_bad]; rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [projTComplSector_shellPiece]; dsimp [g']; rw [projTComplSector_idem]
  have hproj_good : projTComplSector N g_good = g_good := by
    dsimp [g_good]; rw [map_sub, hproj_bad]; dsimp [g']; rw [projTComplSector_idem]
  have hlp_bad : MemLp (indicatorT (N + 1) (aPlusSector N g_bad)) 2 volume := by
    let Sfn : ConfigSpace N → ℂ := fun y ↦ ∑ i ∈ S_bad, shellPiece N i g' y
    have hsum_lp : MemLp (∑ i ∈ S_bad, indicatorT (N + 1) (aPlusSector N (shellPiece N i g'))) 2
        volume :=
      memLp_finset_sum_local S_bad fun i _ ↦ memLp_indicatorT_aPlusSector_shellPiece i g'
    have hpt_eq : (∑ i ∈ S_bad, indicatorT (N + 1) (aPlusSector N (shellPiece N i g'))) =
        indicatorT (N + 1) (aPlusSector N Sfn) := by
      ext x
      rw [Finset.sum_apply]
      by_cases hxF : x ∈ setF (N + 1) ×ˢ (Set.univ : Set Vec3)
      · have hexp : (∑ i ∈ S_bad, indicatorT (N + 1) (aPlusSector N (shellPiece N i g')) x) =
            ∑ i ∈ S_bad, aPlusSector N (shellPiece N i g') x :=
          Finset.sum_congr rfl fun i _ ↦ by rw [indicatorT_apply, Set.indicator_of_mem hxF]
        rw [hexp, indicatorT_apply, Set.indicator_of_mem hxF, aPlusSector_apply]
        simp_rw [aPlusSector_apply, aPlusTerm_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp [Sfn]; rw [Finset.mul_sum]
      · rw [indicatorT_apply, Set.indicator_of_notMem hxF]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [indicatorT_apply, Set.indicator_of_notMem hxF]
    have hae_bad : indicatorT (N + 1) (aPlusSector N Sfn) =ᵐ[volume]
        indicatorT (N + 1) (aPlusSector N g_bad) := by
      rw [indicatorT_def, indicatorT_def]
      exact (aPlusSector_congr_ae
        (coeFn_finsetSum_lp_loc S_bad (fun i ↦ shellPiece N i g')).symm).indicator
    rw [hpt_eq] at hsum_lp
    exact hsum_lp.ae_eq hae_bad
  have hlp_good : MemLp (indicatorT (N + 1) (aPlusSector N g_good)) 2 volume := by
    have hae_good : indicatorT (N + 1) (aPlusSector N g') -
        indicatorT (N + 1) (aPlusSector N g_bad) =ᵐ[volume]
        indicatorT (N + 1) (aPlusSector N g_good) := by
      have hae1 : (g' : ConfigSpace N → ℂ) - (g_bad : ConfigSpace N → ℂ) =ᵐ[volume]
          (g_good : ConfigSpace N → ℂ) := by
        dsimp only [g_good]; simpa [Pi.sub_apply] using (Lp.coeFn_sub g' g_bad).symm
      have hae2 : indicatorT (N + 1) (aPlusSector N ((g' : ConfigSpace N → ℂ) - g_bad)) =ᵐ[volume]
          indicatorT (N + 1) (aPlusSector N g_good) := by
        rw [indicatorT_def, indicatorT_def]
        exact (aPlusSector_congr_ae hae1).indicator
      have hpt : indicatorT (N + 1) (aPlusSector N g') -
          indicatorT (N + 1) (aPlusSector N g_bad) =
          indicatorT (N + 1) (aPlusSector N ((g' : ConfigSpace N → ℂ) - g_bad)) := by
        ext x
        have hsub_pt : ((g' : ConfigSpace N → ℂ) - g_bad) =
            (g' : ConfigSpace N → ℂ) + (-1 : ℂ) • (g_bad : ConfigSpace N → ℂ) := by
          ext y; simp [sub_eq_add_neg]
        rw [hsub_pt, aPlusSector_add, aPlusSector_smul, indicatorT_add, indicatorT_smul]
        simp [sub_eq_add_neg]
      exact (EventuallyEq.of_eq hpt).trans hae2
    exact (hlp_g'.sub hlp_bad).ae_eq hae_good
  have hlp_proj_good :
      MemLp (indicatorT (N + 1) (aPlusSector N (projTComplSector N g_good))) 2 volume := by
    rwa [hproj_good]
  have hthresh_good : ∀ i : Fin N → ℕ, shellPiece N i (projTComplSector N g_good) ≠ 0 →
      K_th ≤ pWeightNat N i := by
    intro i hi_ne
    rw [hproj_good] at hi_ne
    dsimp only [g_good, g_bad] at hi_ne
    rw [shellPiece_sub_finset] at hi_ne
    by_cases himem : i ∈ S_bad
    · simp only [himem, ↓reduceIte] at hi_ne; exact False.elim (hi_ne rfl)
    · by_contra hlt; push Not at hlt; apply himem
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_, hlt⟩
      have h1 : (i k : ℝ) ≤ (i k : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((i k : ℝ) - 1)]
      have h2 : (1 : ℝ) + (i k : ℝ) ^ 2 ≤ 1 + ∑ l : Fin N, (i l : ℝ) ^ 2 :=
        add_le_add_right (Finset.single_le_sum (f := fun l : Fin N ↦ (i l : ℝ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) (1 : ℝ)
      have h3 : (i k : ℝ) < (M_bad : ℝ) := by
        have hc : K_th ≤ (⌈K_th⌉₊ : ℝ) := Nat.le_ceil K_th
        have hm : (M_bad : ℝ) = (⌈K_th⌉₊ : ℝ) + 1 := by dsimp [M_bad]; push_cast; ring
        linarith [pWeightNat_ge_one_add_sum_sq N i]
      exact_mod_cast h3
  let V_good := indicatorT (N + 1) (aPlusSector N (projTComplSector N g_good))
  let C : ℝ := max ((eLpNorm V_good 2 volume).toReal ^ 2) (‖g'‖ ^ 2 * Real.exp K_th)
  refine ⟨C, le_max_of_le_left (sq_nonneg _), fun i ↦ ?_⟩
  by_cases hi : i ∈ S_bad
  · have hlt : pWeightNat N i < K_th := (Finset.mem_filter.mp hi).2
    have hnorm_le : ‖shellPiece N i g'‖ ^ 2 ≤ ‖g'‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_shellPiece_le N i g') 2
    have hexp_le : (1 : ℝ) ≤ Real.exp K_th * Real.exp (-pWeightNat N i) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖shellPiece N i g'‖ ^ 2
        ≤ ‖g'‖ ^ 2 * 1 := by linarith
      _ ≤ ‖g'‖ ^ 2 * (Real.exp K_th * Real.exp (-pWeightNat N i)) :=
          mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      _ = (‖g'‖ ^ 2 * Real.exp K_th) * Real.exp (-pWeightNat N i) := by ring
      _ ≤ C * Real.exp (-pWeightNat N i) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have heq_piece : shellPiece N i (projTComplSector N g_good) = shellPiece N i g' := by
      rw [hproj_good]; dsimp only [g_good, g_bad]; rw [shellPiece_sub_finset]; simp [hi]
    have hlb := shellPiece_lower_bound_of_threshold hN g_good hlp_proj_good hthresh_good i
    rw [heq_piece] at hlb
    have h2pi4 : (1 : ℝ) ≤ 2 * Real.pi * (1 / 4 : ℝ) := by linarith [Real.two_le_pi]
    have hle1 : Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 ≤
        (eLpNorm V_good 2 volume).toReal ^ 2 := by
      have hnn : 0 ≤ Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 := by positivity
      have h1 : Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 ≤
          2 * Real.pi * (1 / 4 : ℝ) * Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right h2pi4 hnn
      exact h1.trans (by simpa [V_good] using hlb)
    have hmul :
        Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 * Real.exp (-pWeightNat N i) ≤
          C * Real.exp (-pWeightNat N i) :=
      mul_le_mul_of_nonneg_right (hle1.trans (le_max_left _ _))
        (Real.exp_pos (-pWeightNat N i)).le
    have hlhs : Real.exp (pWeightNat N i) * ‖shellPiece N i g'‖ ^ 2 * Real.exp (-pWeightNat N i) =
        ‖shellPiece N i g'‖ ^ 2 := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hlhs] at hmul

end Papers.arxiv_2311_12870
end
end
