module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.ShellLowerBound

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Unit-Shell $A^+$ Upper Bounds, Constant $C_4$, and Termwise $F_{n+1}$ Membership

This module formalizes the Section 7 unit-shell $\hat A^+$ upper bounds, the uniform shell series
constant $C_4$, the local measurable $L^2$ projection `projBoxSector`, and termwise $L^2$
membership of $1_{F_{n+1}\times\mathbb{R}^3}\hat A^+_{n,l}\psi_n$ for states $\psi \in V$ from
Mads J. Damgaard, *Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Local $L^2$ subset projection: `projBoxSector`, `coeFn_projBoxSector`,
  `projBoxSector_eq_self_of_ae`, `inner_projBoxSector_left_of_ae`.
* Section 7, Eq. `\label{braket_bound_v1}` and lines 1756–1848:
  `memLp_shellBox_aPlusTerm`, `memLp_shellBox_aPlusSector`, `norm_shellPiece_cutoffAPlusLp_sq_le`,
  `constC4`, `summable_shell_sqrt_exp_neg_pWeightNat`, `tsum_shell_sqrt_exp_neg_pWeightNat_le`.
* Section 7 termwise $L^2$ membership on $F_{n+1}$: `memLp_indicatorT_aPlusTerm_of_inDomainV`.

## Formalization notes

* Section 7, lines 1812–1832 (`\label{braket_bound_v1}`): after summing over $l \in \{1,\dots,N\}$,
  the right-hand side retains a free coordinate index $i_l$; taking `Finset.univ.sup i` repairs the
  uniform shell bound and leaves the summable bound `constC4` intact.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem one_le_prod_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private theorem coeFn_finsetSum_lp_us {n : ℕ} {ι : Type*} (s : Finset ι)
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

/-- Orthogonal $L^2$ projection onto a measurable subset $S \subseteq \mathrm{ConfigSpace}\, n$. -/
def projBoxSector {n : ℕ} (S : Set (ConfigSpace n)) (hS : MeasurableSet S) :
    SectorHilbert n →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).toLp (S.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp (f + g))),
          Lp.coeFn_add ((MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).toLp (S.indicator f))
            ((MemLp.indicator hS.nullMeasurableSet (Lp.memLp g)).toLp (S.indicator g)),
          MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)),
          MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp g)),
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hxs : x ∈ S
        · simp only [Set.indicator_of_mem hxs, hfg_in, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hxs, add_zero]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]; apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp (c • f))),
          Lp.coeFn_smul c
            ((MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)).toLp (S.indicator f)),
          MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)),
          Lp.coeFn_smul c f] with x hcf hsmul hf hcf_in
        by_cases hxs : x ∈ S <;> simp [hxs, hcf, hsmul, hf, hcf_in] }
    1 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp _ (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f)), Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (f : ConfigSpace n → ℂ) hS.nullMeasurableSet))

theorem coeFn_projBoxSector {n : ℕ} (S : Set (ConfigSpace n)) (hS : MeasurableSet S)
    (f : SectorHilbert n) : projBoxSector S hS f =ᵐ[volume] S.indicator f :=
  MemLp.coeFn_toLp (MemLp.indicator hS.nullMeasurableSet (Lp.memLp f))

theorem projBoxSector_eq_self_of_ae {n : ℕ} (S : Set (ConfigSpace n))
    (hS : MeasurableSet S) {f : SectorHilbert n}
    (hf : S.indicator (f : ConfigSpace n → ℂ) =ᵐ[volume] f) :
    projBoxSector S hS f = f :=
  Lp.ext ((coeFn_projBoxSector S hS f).trans hf)

theorem inner_projBoxSector_left_of_ae {n : ℕ} (S : Set (ConfigSpace n)) (hS : MeasurableSet S)
    (f : SectorHilbert n) {g : SectorHilbert n}
    (hg : S.indicator (g : ConfigSpace n → ℂ) =ᵐ[volume] g) :
    inner ℂ (projBoxSector S hS f) g = inner ℂ f g := by
  rw [sector_inner_eq_integral, sector_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_projBoxSector S hS f, hg] with x hfx hgx
  by_cases hxs : x ∈ S
  · simp [hfx, hxs]
  · have hg0 : g x = 0 := by rw [← hgx, Set.indicator_of_notMem hxs]
    simp [hg0]

/-! ### 1. Section 7 Unit-Shell $A^+$ Bounds and Uniform Constant $C_4$ -/

/-- Unit-shell $L^2$ upper bound for a single creation summand $\hat A^+_{m, l} g$ on
$X_{m+1, i} \times \mathbb{R}^3$. -/
theorem memLp_shellBox_aPlusTerm (m : ℕ) (l : Fin (m + 1)) (i : Fin (m + 1) → ℕ)
    (g : SectorHilbert m) :
    MemLp ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l g))
        2 volume ∧
      (eLpNorm ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l g))
          2 volume).toReal ^ 2 ≤
        2 * Real.pi * (2 * (i l : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
  have hmain := memLp_and_norm_sq_indicator_aPlusTerm_le l (measurableSet_shellBox (m + 1) i) g
    (C := 2 * Real.pi * (2 * (i l : ℝ) + 1)) (by positivity) (by
      refine Eventually.of_forall fun y _ ↦ ⟨shellIcc3 (i l : ℝ) ((i l : ℝ) + 1),
        measurableSet_shellIcc3 _ _, integrableOn_inv_norm_shellIcc3 _ _, fun q hq ↦ ?_,
        (integral_unitShell_inv_norm (i l)).le⟩
      have hql : q ∈ unitShell3 (i l) := by
        simpa [insertCoord_apply_self] using (mem_shellBox_iff (m + 1) i _).mp hq l
      rw [mem_unitShell3_iff] at hql
      exact (mem_shellIcc3_iff _ _ _).mpr ⟨hql.2, hql.1.le⟩)
  refine ⟨hmain.1, hmain.2.trans_eq ?_⟩
  push_cast; ring

/-- Unit-shell $L^2$ upper bound for $\hat A^+_m g$ on $X_{m+1, i} \times \mathbb{R}^3$
(`main.tex` Section 7, lines 1809–1817, repaired with `Finset.univ.sup i`). -/
theorem memLp_shellBox_aPlusSector (m : ℕ) (i : Fin (m + 1) → ℕ) (g : SectorHilbert m) :
    MemLp ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g))
        2 volume ∧
      (eLpNorm ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g))
          2 volume).toReal ^ 2 ≤
        2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * ‖g‖ ^ 2 := by
  let term : Fin (m + 1) → ConfigSpace (m + 1) → ℂ := fun l ↦
    (shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm m l g)
  have hsum_eq : (shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g) =
      ∑ l : Fin (m + 1), term l := by
    ext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)
    · simp [term, hx, aPlusSector_apply]
    · simp [term, hx]
  have hlp : ∀ l ∈ (Finset.univ : Finset (Fin (m + 1))), MemLp (term l) 2 volume :=
    fun l _ ↦ (memLp_shellBox_aPlusTerm m l i g).1
  rw [hsum_eq]
  refine ⟨memLp_finset_sum_local Finset.univ hlp, ?_⟩
  have hsq := eLpNorm_sum_sq_le_card_mul_sum Finset.univ hlp
  have hcard : ((Finset.univ : Finset (Fin (m + 1))).card : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hterm : ∀ l : Fin (m + 1),
      (eLpNorm (term l) 2 volume).toReal ^ 2 ≤
        2 * Real.pi * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) /
          ((m + 1 : ℕ) : ℝ) * ‖g‖ ^ 2 := fun l ↦ by
    refine (memLp_shellBox_aPlusTerm m l i g).2.trans ?_
    have hsup : (i l : ℝ) ≤ ((Finset.univ.sup i : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (Finset.mem_univ l)
    gcongr
  have hsum_le : ∑ l : Fin (m + 1), (eLpNorm (term l) 2 volume).toReal ^ 2 ≤
      ((m + 1 : ℕ) : ℝ) * (2 * Real.pi * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) /
        ((m + 1 : ℕ) : ℝ) * ‖g‖ ^ 2) := by
    refine (Finset.sum_le_sum fun l _ ↦ hterm l).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  refine hsq.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_)
  rw [hcard]; field_simp [hm1_pos.ne']

/-- Unit-shell $L^2$ upper bound for cutoff creation `cutoffAPlusLp m r R g` matching Section 7
(`main.tex` line 1812). -/
theorem norm_shellPiece_cutoffAPlusLp_sq_le (m : ℕ) (r R : ℝ) (i : Fin (m + 1) → ℕ)
    (g : SectorHilbert m) :
    ‖shellPiece (m + 1) i (cutoffAPlusLp m r R g)‖ ^ 2 ≤
      2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * ‖g‖ ^ 2 := by
  have hcut_eq : cutoffAPlusFn m r R (g : ConfigSpace m → ℂ) =
      (annulusBox (m + 1) r R ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g) :=
    funext (cutoffAPlusFn_apply m r R g)
  have hae : (shellPiece (m + 1) i (cutoffAPlusLp m r R g) : ConfigSpace (m + 1) → ℂ) =ᵐ[volume]
      (shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (cutoffAPlusFn m r R g) := by
    filter_upwards [coeFn_shellPiece (m + 1) i (cutoffAPlusLp m r R g),
      coeFn_cutoffAPlusLp m r R g] with x hx1 hx2
    rw [hx1]
    by_cases hmem : x ∈ shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)
    · simp [hmem, hx2]
    · simp [hmem]
  have hm_cut : AEStronglyMeasurable
      ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (cutoffAPlusFn m r R g)) volume := by
    rw [hcut_eq]
    exact ((AEStronglyMeasurable.aPlusSector (Lp.aestronglyMeasurable g)).indicator
      ((measurableSet_annulusBox (m + 1) r R).prod MeasurableSet.univ)).indicator
        ((measurableSet_shellBox (m + 1) i).prod MeasurableSet.univ)
  have hmono : eLpNorm (shellPiece (m + 1) i (cutoffAPlusLp m r R g)) 2 volume ^ 2 ≤
      eLpNorm ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g))
        2 volume ^ 2 := by
    rw [eLpNorm_congr_ae hae,
      ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hm_cut,
      ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq
        (memLp_shellBox_aPlusSector m i g).1.aestronglyMeasurable]
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases hmem : x ∈ shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, cutoffAPlusFn_apply]
      have hle : ‖(annulusBox (m + 1) r R ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusSector m g) x‖ ≤ ‖aPlusSector m g x‖ := norm_indicator_le_norm_self _ _
      gcongr
    · simp [hmem]
  have hreal : (eLpNorm (shellPiece (m + 1) i (cutoffAPlusLp m r R g)) 2 volume).toReal ^ 2 ≤
      (eLpNorm ((shellBox (m + 1) i ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector m g))
        2 volume).toReal ^ 2 := by
    rw [← ENNReal.toReal_pow, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono
      (ENNReal.pow_ne_top (memLp_shellBox_aPlusSector m i g).1.eLpNorm_lt_top.ne) hmono
  rw [Lp.norm_def]
  exact hreal.trans (memLp_shellBox_aPlusSector m i g).2

/-- Exponentially weighted lower bound $e^{N+1}(1 + \sum_j i_j^2) \le p'_{N+1}(\mathbf{i})$. -/
theorem pWeightNat_ge_exp_mul_one_add_sum_sq (N : ℕ) (i : Fin N → ℕ) :
    Real.exp ((N + 1 : ℕ) : ℝ) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) ≤ pWeightNat N i := by
  have hprod : ∀ s : Finset (Fin N),
      1 + ∑ j ∈ s, (i j : ℝ) ^ 2 ≤ ∏ j ∈ s, ((i j : ℝ) ^ 2 + 1) ^ 2 := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have ha2 : 1 + (i a : ℝ) ^ 2 ≤ ((i a : ℝ) ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg (i a : ℝ)]
      have hs_nn : 0 ≤ ∑ j ∈ s, (i j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [sq_nonneg (i a : ℝ)]
  rw [pWeightNat_apply]
  exact mul_le_mul_of_nonneg_left (hprod Finset.univ) (Real.exp_pos _).le

/-- Uniform positive constant $C_4$ bounding the Section 7 unit-shell exponential sums across all
$N \ge 1$ (`main.tex` line 1845). -/
def constC4 : ℝ := Real.sqrt 2 * Real.exp 2

theorem constC4_def : constC4 = Real.sqrt 2 * Real.exp 2 := by rfl

theorem constC4_pos : 0 < constC4 := by dsimp [constC4]; positivity

private theorem shell_sqrt_le_exp_sum_sq (N : ℕ) (i : Fin N → ℕ) :
    Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) * Real.exp (-pWeightNat N i / 2) ≤
      Real.sqrt (2 * (N : ℝ)) * Real.exp (-(Real.exp ((N + 1 : ℕ) : ℝ) / 2 - 1) *
        (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) := by
  have hsup_le_sum : ((Finset.univ.sup i : ℕ) : ℝ) ≤ ∑ j : Fin N, (i j : ℝ) ^ 2 := by
    have hs1 : Finset.univ.sup i ≤ ∑ j : Fin N, i j :=
      Finset.sup_le fun j hj ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    have hs2 : ∑ j : Fin N, i j ≤ ∑ j : Fin N, i j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow two_ne_zero (i j)
    exact_mod_cast hs1.trans hs2
  have hS_nn : 0 ≤ ∑ j : Fin N, (i j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2_le : 2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1 ≤ 2 * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) := by
    linarith
  have hsqrt_le : Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) ≤
      Real.sqrt (2 * (N : ℝ)) * Real.exp (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) := by
    have h1 : Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) ≤
        Real.sqrt (2 * (N : ℝ)) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) := by
      have hmul : (N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) ≤
          2 * (N : ℝ) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) ^ 2 := by
        have hsq : 1 + ∑ j : Fin N, (i j : ℝ) ^ 2 ≤ (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) ^ 2 := by
          nlinarith
        calc (N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)
            ≤ (N : ℝ) * (2 * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left h2_le (Nat.cast_nonneg N)
          _ = 2 * (N : ℝ) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) := by ring
          _ ≤ 2 * (N : ℝ) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) ^ 2 := by gcongr
      calc Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1))
          ≤ Real.sqrt (2 * (N : ℝ) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt hmul
        _ = Real.sqrt (2 * (N : ℝ)) * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)]) (Real.sqrt_nonneg _))
  calc Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
        Real.exp (-pWeightNat N i / 2)
      ≤ (Real.sqrt (2 * (N : ℝ)) * Real.exp (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) *
          Real.exp (-pWeightNat N i / 2) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
    _ = Real.sqrt (2 * (N : ℝ)) *
          Real.exp ((1 + ∑ j : Fin N, (i j : ℝ) ^ 2) - pWeightNat N i / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.sqrt (2 * (N : ℝ)) * Real.exp (-(Real.exp ((N + 1 : ℕ) : ℝ) / 2 - 1) *
          (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        have hp := pWeightNat_ge_exp_mul_one_add_sum_sq N i
        linarith

private theorem exp_neg_mul_sum_sq_bound (N : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun i : Fin N → ℕ ↦ Real.exp (-c * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2))) ∧
      (∑' i : Fin N → ℕ, Real.exp (-c * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2))) ≤
        Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ^ N := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos (-c)).le hr
  have h1d : Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    nlinarith
  have h1d_le : (∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2)) ≤ (1 - Real.exp (-c))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos (-c)).le hr]
    refine h1d.tsum_le_tsum (fun k ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    nlinarith
  have hprod_bound : ∀ u : Finset (Fin N → ℕ),
      (∑ i ∈ u, ∏ j : Fin N, Real.exp (-c * (i j : ℝ) ^ 2)) ≤ (1 - Real.exp (-c))⁻¹ ^ N := by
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
      ((h1d.sum_le_tsum _ (fun _ _ ↦ (Real.exp_pos _).le)).trans h1d_le) N
  have hprod_sum : Summable (fun i : Fin N → ℕ ↦ ∏ j : Fin N, Real.exp (-c * (i j : ℝ) ^ 2)) :=
    summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hprod_bound
  have heq : (fun i : Fin N → ℕ ↦ Real.exp (-c * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2))) =
      fun i ↦ Real.exp (-c) * ∏ j : Fin N, Real.exp (-c * (i j : ℝ) ^ 2) := by
    funext i; rw [← Real.exp_sum, ← Real.exp_add, mul_add, mul_one, ← Finset.mul_sum]
  rw [heq]
  refine ⟨hprod_sum.mul_left (Real.exp (-c)), ?_⟩
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact le_of_tendsto hprod_sum.hasSum (Eventually.of_forall hprod_bound)

/-- Summability of the Section 7 unit-shell weight $\sqrt{N (2 \sup_j i_j + 1)}
e^{-p'_{N+1}(\mathbf{i})/2}$ over $\mathbf{i} \in \mathbb{N}^N$. -/
theorem summable_shell_sqrt_exp_neg_pWeightNat (N : ℕ) :
    Summable (fun i : Fin N → ℕ ↦
      Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
        Real.exp (-pWeightNat N i / 2)) := by
  let c : ℝ := Real.exp ((N + 1 : ℕ) : ℝ) / 2 - 1
  have hexp1 : (2 : ℝ) < Real.exp ((N + 1 : ℕ) : ℝ) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact he1.trans_le (Real.exp_le_exp.mpr (by exact_mod_cast Nat.succ_pos N))
  have hc : 0 < c := by dsimp [c]; linarith
  exact ((exp_neg_mul_sum_sq_bound N hc).1.mul_left (Real.sqrt (2 * (N : ℝ)))).of_nonneg_of_le
    (fun _ ↦ by positivity) (shell_sqrt_le_exp_sum_sq N)

/-- Uniform bound across all $N \ge 1$ on the Section 7 unit-shell sum (`main.tex` line 1845). -/
theorem tsum_shell_sqrt_exp_neg_pWeightNat_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' i : Fin N → ℕ,
        Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
          Real.exp (-pWeightNat N i / 2)) ≤ constC4 := by
  let c : ℝ := Real.exp ((N + 1 : ℕ) : ℝ) / 2 - 1
  have he2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hN2 : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hN
  have he_N : (7 : ℝ) ≤ Real.exp ((N + 1 : ℕ) : ℝ) := he2.trans (Real.exp_le_exp.mpr hN2)
  have hc_ge2 : (2 : ℝ) ≤ c := by dsimp [c]; linarith
  have hquad : 1 + ((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) ^ 2 / 2 ≤
      Real.exp ((N + 1 : ℕ) : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    push_cast; norm_num at h; linarith
  have hc_geN : (N : ℝ) ≤ c := by
    dsimp [c]; push_cast at hquad ⊢; nlinarith [sq_nonneg (N : ℝ)]
  have hc : 0 < c := by linarith
  have hbound := exp_neg_mul_sum_sq_bound N hc
  have htsum_le : (∑' i : Fin N → ℕ,
      Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
        Real.exp (-pWeightNat N i / 2)) ≤
      Real.sqrt (2 * (N : ℝ)) * (Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ^ N) := by
    calc (∑' i : Fin N → ℕ,
          Real.sqrt ((N : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
            Real.exp (-pWeightNat N i / 2))
        ≤ ∑' i : Fin N → ℕ, Real.sqrt (2 * (N : ℝ)) *
            Real.exp (-c * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) :=
          (summable_shell_sqrt_exp_neg_pWeightNat N).tsum_le_tsum
            (shell_sqrt_le_exp_sum_sq N) (hbound.1.mul_left _)
      _ = Real.sqrt (2 * (N : ℝ)) *
            ∑' i : Fin N → ℕ, Real.exp (-c * (1 + ∑ j : Fin N, (i j : ℝ) ^ 2)) := tsum_mul_left
      _ ≤ Real.sqrt (2 * (N : ℝ)) * (Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ^ N) :=
          mul_le_mul_of_nonneg_left hbound.2 (Real.sqrt_nonneg _)
  have hexp_c_le : Real.exp (-c) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 : (1 / 2 : ℝ)⁻¹ ≤ Real.exp 2 := by norm_num; linarith
    exact h1.trans (Real.exp_le_exp.mpr hc_ge2)
  have hpos : 0 < 1 - Real.exp (-c) := by linarith
  have hinv_le : (1 - Real.exp (-c))⁻¹ ≤ Real.exp (2 * Real.exp (-c)) := by
    have h2 : (1 - Real.exp (-c))⁻¹ ≤ 1 + 2 * Real.exp (-c) := by
      rw [← one_div, div_le_iff₀ hpos]
      nlinarith [Real.exp_pos (-c)]
    exact h2.trans (by linarith [Real.add_one_le_exp (2 * Real.exp (-c))])
  have hpow_le : (1 - Real.exp (-c))⁻¹ ^ N ≤ Real.exp 2 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv_le N
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hNexp : (N : ℝ) * Real.exp (-c) ≤ 1 := by
      have hN_le : (N : ℝ) ≤ Real.exp (N : ℝ) := by linarith [Real.add_one_le_exp (N : ℝ)]
      have hec : Real.exp (-c) ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      calc (N : ℝ) * Real.exp (-c) ≤ Real.exp (N : ℝ) * Real.exp (-(N : ℝ)) :=
            mul_le_mul hN_le hec (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hfront : Real.sqrt (2 * (N : ℝ)) * Real.exp (-c) ≤ Real.sqrt 2 := by
    have hN_le : (N : ℝ) ≤ Real.exp (N : ℝ) := by linarith [Real.add_one_le_exp (N : ℝ)]
    have hsqrtN : Real.sqrt (N : ℝ) ≤ Real.exp (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp (N : ℝ) := Real.one_le_exp (Nat.cast_nonneg N)
      have hsq : (N : ℝ) ≤ Real.exp (N : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.exp_pos _).le)
    have hec : Real.exp (-c) ≤ Real.exp (-(N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    calc Real.sqrt (2 * (N : ℝ)) * Real.exp (-c)
        = Real.sqrt 2 * (Real.sqrt (N : ℝ) * Real.exp (-c)) := by
          rw [Real.sqrt_mul zero_le_two, mul_assoc]
      _ ≤ Real.sqrt 2 * (Real.exp (N : ℝ) * Real.exp (-(N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsqrtN hec (Real.exp_pos _).le
            (Real.exp_pos _).le) (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine htsum_le.trans ?_
  calc Real.sqrt (2 * (N : ℝ)) * (Real.exp (-c) * (1 - Real.exp (-c))⁻¹ ^ N)
      = (Real.sqrt (2 * (N : ℝ)) * Real.exp (-c)) * (1 - Real.exp (-c))⁻¹ ^ N := by ring
    _ ≤ Real.sqrt 2 * Real.exp 2 :=
        mul_le_mul hfront hpow_le (by positivity) (Real.sqrt_nonneg _)

/-! ### 2. Termwise $L^2$ Membership on $F_{n+1}$ for States in $V$ -/

private theorem aPlusTerm_indicatorTCompl_eq_on_setFAt {n : ℕ} (r l : Fin (n + 1))
    (h : ConfigSpace n → ℂ) :
    (setFAt n r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l (indicatorTCompl n h)) =
      (setFAt n r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l h) := by
  ext x
  by_cases hx : x ∈ setFAt n r ×ˢ (Set.univ : Set Vec3)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, aPlusTerm_apply, aPlusTerm_apply]
    have hmem : (removeCoord l x.1, x.2 + x.1 l) ∈ (setF n)ᶜ ×ˢ (Set.univ : Set Vec3) :=
      ⟨removeCoord_notMem_setF_of_mem_setF ((mem_setFAt_iff n r _).mp hx.1).1 l, trivial⟩
    rw [indicatorTCompl_apply, Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hx]

private theorem offDiag_coeff_mul_exp_neg_le {n : ℕ} (i : Fin n → ℕ) (n' : Fin n) :
    ((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) / Real.sqrt (pWeightNat n i) *
        Real.exp (-pWeightNat n i) ≤
      2 * Real.exp (-pWeightNat n i / 2) := by
  have hp_pos : 0 < pWeightNat n i := pWeightNat_pos n i
  have hp_ge1 : (1 : ℝ) ≤ pWeightNat n i := by
    have := exp_le_pWeightNat n i
    exact (Real.one_le_exp (by positivity)).trans this
  have h1 : ((i n' : ℝ) ^ 2 + 1) ^ 2 ≤ pWeightNat n i := by
    rw [pWeightNat_apply]
    have hfac : ((i n' : ℝ) ^ 2 + 1) ^ 2 ≤ ∏ j : Fin n, ((i j : ℝ) ^ 2 + 1) ^ 2 := by
      classical
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ ((i j : ℝ) ^ 2 + 1) ^ 2)
        (Finset.mem_univ n')]
      exact le_mul_of_one_le_right (by positivity)
        (one_le_prod_loc _ _ fun j _ ↦ by nlinarith [sq_nonneg (i j : ℝ)])
    exact hfac.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))
  have hdiv1 : ((i n' : ℝ) ^ 2 + 1) / Real.sqrt (pWeightNat n i) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hp_pos)).mpr (by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (i n' : ℝ) ^ 2 + 1)]
      exact Real.sqrt_le_sqrt h1)
  have hlog_le : Real.log ((i n' : ℝ) + 1) ≤ pWeightNat n i := by
    have h0 : Real.log ((i n' : ℝ) + 1) ≤ (i n' : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (i n' : ℝ) + 1)]
    have h2 : (i n' : ℝ) ≤ 1 + ∑ j : Fin n, (i j : ℝ) ^ 2 := by
      have hsq : (i n' : ℝ) ≤ (i n' : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero (i n')
      have hs := Finset.single_le_sum (f := fun j : Fin n ↦ (i j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n')
      linarith
    exact (h0.trans h2).trans (pWeightNat_ge_one_add_sum_sq n i)
  have hsqrt_le : Real.sqrt (Real.log ((i n' : ℝ) + 1)) ≤ pWeightNat n i := by
    have hsq : Real.log ((i n' : ℝ) + 1) ≤ pWeightNat n i ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hexp_half :
      pWeightNat n i * Real.exp (-pWeightNat n i) ≤ 2 * Real.exp (-pWeightNat n i / 2) := by
    have hle : pWeightNat n i / 2 ≤ Real.exp (pWeightNat n i / 2) :=
      by linarith [Real.add_one_le_exp (pWeightNat n i / 2)]
    calc pWeightNat n i * Real.exp (-pWeightNat n i)
        = (2 * (pWeightNat n i / 2)) * Real.exp (-pWeightNat n i) := by ring
      _ ≤ (2 * Real.exp (pWeightNat n i / 2)) * Real.exp (-pWeightNat n i) := by gcongr
      _ = 2 * Real.exp (-pWeightNat n i / 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hcoef_le : ((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) /
      Real.sqrt (pWeightNat n i) ≤ pWeightNat n i := by
    rw [mul_div_right_comm]
    exact (mul_le_mul hdiv1 hsqrt_le (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul_of_nonneg_right hcoef_le (Real.exp_pos _).le).trans hexp_half

private theorem memLp_indicator_setFAt_aPlusTerm_offDiag {n : ℕ} (r l : Fin (n + 1))
    (hrl : r ≠ l) {ψ : FockHilbert} (hψ : inDomainV ψ) :
    MemLp ((setFAt n r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l (ψ n))) 2 volume := by
  classical
  cases n with
  | zero => exact False.elim (hrl (Fin.ext (by omega)))
  | succ m =>
    let n' := m + 1
    have hn1 : 1 ≤ n' := Nat.succ_pos m
    obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hrl
    obtain ⟨C, hC_nn, hC⟩ := exists_shellPiece_decay_of_inDomainV hn1 hψ
    let g' : SectorHilbert n' := projTComplSector n' (ψ n')
    let u : (Fin n' → ℕ) → SectorHilbert (n' + 1) := fun i ↦
      (offDiag_shell_norm_sq_le hk' i g').1.toLp
        ((setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l (shellPiece n' i g')))
    let K : ℝ := Real.sqrt (4 * Real.sqrt 2 * Real.pi * C)
    have hnorm_u : ∀ i : Fin n' → ℕ, ‖u i‖ ≤ K * Real.exp (-pWeightNat n' i / 4) := fun i ↦ by
      have hsq : ‖u i‖ ^ 2 ≤ (K * Real.exp (-pWeightNat n' i / 4)) ^ 2 := by
        have hb := (offDiag_shell_norm_sq_le hk' i g').2
        rw [← Lp.norm_toLp _ (offDiag_shell_norm_sq_le hk' i g').1] at hb
        change ‖u i‖ ^ 2 ≤ _ at hb
        have hc := offDiag_coeff_mul_exp_neg_le i k'
        have hmul : 2 * Real.sqrt 2 * Real.pi *
            (((i k' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i k' : ℝ) + 1)) /
              Real.sqrt (pWeightNat n' i)) * (C * Real.exp (-pWeightNat n' i)) ≤
            (4 * Real.sqrt 2 * Real.pi * C) * Real.exp (-pWeightNat n' i / 2) := by
          calc 2 * Real.sqrt 2 * Real.pi *
                (((i k' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i k' : ℝ) + 1)) /
                  Real.sqrt (pWeightNat n' i)) * (C * Real.exp (-pWeightNat n' i))
              = (2 * Real.sqrt 2 * Real.pi * C) *
                  (((i k' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i k' : ℝ) + 1)) /
                    Real.sqrt (pWeightNat n' i) * Real.exp (-pWeightNat n' i)) := by ring
            _ ≤ (2 * Real.sqrt 2 * Real.pi * C) * (2 * Real.exp (-pWeightNat n' i / 2)) :=
                mul_le_mul_of_nonneg_left hc (by positivity)
            _ = _ := by ring
        have heq_sq : (K * Real.exp (-pWeightNat n' i / 4)) ^ 2 =
            (4 * Real.sqrt 2 * Real.pi * C) * Real.exp (-pWeightNat n' i / 2) := by
          dsimp [K]; rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; ring_nf
        rw [heq_sq]
        exact hb.trans ((mul_le_mul_of_nonneg_left (hC i) (by positivity)).trans hmul)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsum_u : Summable u := Summable.of_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_u
        ((summable_exp_neg_div_pWeightNat n' (by norm_num : (0 : ℝ) < 1 / 4)).congr
          (fun i ↦ by congr 1; ring) |>.mul_left K))
    let U : SectorHilbert (n' + 1) := ∑' i : Fin n' → ℕ, u i
    have hhas : HasSum u U := hsum_u.hasSum
    have hall_i : ∀ᵐ y : ConfigSpace n' ∂volume, ∀ i : Fin n' → ℕ,
        shellPiece n' i g' y = (shellBox n' i ×ˢ (Set.univ : Set Vec3)).indicator g' y :=
      eventually_countable_forall.mpr fun i ↦ coeFn_shellPiece n' i g'
    have hall_l : ∀ᵐ x : ConfigSpace (n' + 1) ∂volume, ∀ i : Fin n' → ℕ,
        shellPiece n' i g' (removeCoord l x.1, x.2 + x.1 l) =
          (shellBox n' i ×ˢ (Set.univ : Set Vec3)).indicator g'
            (removeCoord l x.1, x.2 + x.1 l) :=
      (quasiMeasurePreserving_removeCoord_add l).ae hall_i
    have hU_ae : (U : ConfigSpace (n' + 1) → ℂ) =ᵐ[volume]
        (setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l g') := by
      have hsingle_eval : ∀ (M : ℕ) (S : Finset (Fin n' → ℕ)) (x : ConfigSpace (n' + 1)),
          x ∈ ballBox (n' + 1) (M : ℝ) ×ˢ (Set.univ : Set Vec3) →
          Fintype.piFinset (fun _ : Fin n' ↦ Finset.range (M + 1)) ⊆ S →
          (∀ i : Fin n' → ℕ, u i x =
            (setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusTerm n' l (shellPiece n' i g')) x) →
          (∀ i : Fin n' → ℕ, shellPiece n' i g' (removeCoord l x.1, x.2 + x.1 l) =
            (shellBox n' i ×ˢ (Set.univ : Set Vec3)).indicator g'
              (removeCoord l x.1, x.2 + x.1 l)) →
          (∑ i ∈ S, u i x) =
            (setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l g') x := by
        intro M S x hxE hS hui hsh
        let i₀ : Fin n' → ℕ := fun j ↦ ⌊‖removeCoord l x.1 j‖⌋₊
        have hi₀_mem : i₀ ∈ S := hS (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (by
          have hlt : ‖removeCoord l x.1 j‖ < (M : ℝ) := by
            rw [removeCoord_apply]; exact (mem_ballBox_iff (n' + 1) _ _).mp hxE.1 _
          have hfl : (i₀ j : ℝ) ≤ ‖removeCoord l x.1 j‖ := Nat.floor_le (norm_nonneg _)
          exact_mod_cast (by push_cast; linarith : (i₀ j : ℝ) < ((M + 1 : ℕ) : ℝ))))
        rw [Finset.sum_eq_single i₀]
        · rw [hui i₀]
          by_cases hxF : x ∈ setFAt n' r ×ˢ (Set.univ : Set Vec3)
          · have hmem : (removeCoord l x.1, x.2 + x.1 l) ∈
                shellBox n' i₀ ×ˢ (Set.univ : Set Vec3) := ⟨mem_shellBox_floor n' _, trivial⟩
            rw [Set.indicator_of_mem hxF, Set.indicator_of_mem hxF, aPlusTerm_apply,
              aPlusTerm_apply, hsh i₀, Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hxF]
        · intro i _ hne
          rw [hui i]
          by_cases hxF : x ∈ setFAt n' r ×ˢ (Set.univ : Set Vec3)
          · have hnot : (removeCoord l x.1, x.2 + x.1 l) ∉
                shellBox n' i ×ˢ (Set.univ : Set Vec3) :=
              fun hm ↦ hne (eq_floor_of_mem_shellBox hm.1)
            rw [Set.indicator_of_mem hxF, aPlusTerm_apply, hsh i,
              Set.indicator_of_notMem hnot, mul_zero]
          · simp [Set.indicator_of_notMem hxF]
        · intro hn; exact False.elim (hn hi₀_mem)
      have hbox_eq : ∀ M : ℕ,
          let E : Set (ConfigSpace (n' + 1)) := ballBox (n' + 1) (M : ℝ) ×ˢ (Set.univ : Set Vec3)
          have hE : MeasurableSet E := (measurableSet_ballBox (n' + 1) _).prod MeasurableSet.univ
          (projBoxSector E hE U : ConfigSpace (n' + 1) → ℂ) =ᵐ[volume]
            E.indicator ((setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l g')) := by
        intro M E hE
        let s₀ : Finset (Fin n' → ℕ) := Fintype.piFinset (fun _ : Fin n' ↦ Finset.range (M + 1))
        let w : SectorHilbert (n' + 1) := projBoxSector E hE (∑ i ∈ s₀, u i)
        have ht_ev : ∀ᶠ S : Finset (Fin n' → ℕ) in atTop,
            projBoxSector E hE (∑ i ∈ S, u i) = w := by
          filter_upwards [eventually_ge_atTop s₀] with S hS
          apply Lp.ext
          filter_upwards [coeFn_projBoxSector E hE (∑ i ∈ S, u i),
            coeFn_projBoxSector E hE (∑ i ∈ s₀, u i),
            coeFn_finsetSum_lp_us S u, coeFn_finsetSum_lp_us s₀ u,
            eventually_countable_forall.mpr fun i ↦ MemLp.coeFn_toLp
              (offDiag_shell_norm_sq_le hk' i g').1,
            hall_l] with x hPS hPs0 hsumS hsums0 hui hsh
          rw [hPS, hPs0]
          by_cases hxE : x ∈ E
          · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, hsumS, hsums0,
              hsingle_eval M S x hxE hS hui hsh, hsingle_eval M s₀ x hxE Subset.rfl hui hsh]
          · simp [Set.indicator_of_notMem hxE]
        have ht_lim : Tendsto (fun S : Finset (Fin n' → ℕ) ↦ projBoxSector E hE (∑ i ∈ S, u i))
            atTop (𝓝 (projBoxSector E hE U)) :=
          (projBoxSector E hE).continuous.continuousAt.tendsto.comp hhas
        have hP_eq : projBoxSector E hE U = w :=
          tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' (ht_ev.mono fun _ h ↦ h.symm))
        rw [hP_eq]
        filter_upwards [coeFn_projBoxSector E hE (∑ i ∈ s₀, u i), coeFn_finsetSum_lp_us s₀ u,
          eventually_countable_forall.mpr fun i ↦ MemLp.coeFn_toLp
            (offDiag_shell_norm_sq_le hk' i g').1,
          hall_l] with x hPs0 hsums0 hui hsh
        rw [hPs0]
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE, hsums0,
            hsingle_eval M s₀ x hxE Subset.rfl hui hsh]
        · simp [Set.indicator_of_notMem hxE]
      filter_upwards [eventually_countable_forall.mpr hbox_eq,
        eventually_countable_forall.mpr fun M : ℕ ↦ coeFn_projBoxSector
          (ballBox (n' + 1) (M : ℝ) ×ˢ (Set.univ : Set Vec3))
          ((measurableSet_ballBox (n' + 1) _).prod MeasurableSet.univ) U] with x hx1 hx2
      let M : ℕ := ⌈‖x.1‖⌉₊ + 1
      have hxE : x ∈ ballBox (n' + 1) (M : ℝ) ×ˢ (Set.univ : Set Vec3) :=
        ⟨(mem_ballBox_iff (n' + 1) _ _).mpr fun j ↦ by
          have h1 : ‖x.1 j‖ ≤ ‖x.1‖ := norm_le_pi_norm x.1 j
          have h2 : ‖x.1‖ ≤ (⌈‖x.1‖⌉₊ : ℝ) := Nat.le_ceil ‖x.1‖
          have hM : (M : ℝ) = (⌈‖x.1‖⌉₊ : ℝ) + 1 := by dsimp [M]; push_cast; ring
          linarith, trivial⟩
      have hMx := (hx2 M).symm.trans (hx1 M)
      simpa [hxE] using hMx
    have hred_ae : (setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l g') =ᵐ[volume]
        (setFAt n' r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n' l (ψ n')) := by
      have hae1 := (aPlusTerm_congr_ae l (coeFn_projTComplSector n' (ψ n'))).indicator
        (s := setFAt n' r ×ˢ (Set.univ : Set Vec3))
      exact hae1.trans (EventuallyEq.of_eq (aPlusTerm_indicatorTCompl_eq_on_setFAt r l (ψ n')))
    exact (Lp.memLp U).ae_eq (hU_ae.trans hred_ae)

/-- For every state $\psi \in V$, every sector $n$, and every creation index $l$, the truncated
term $1_{F_{n+1} \times \mathbb{R}^3} \hat A^+_{n, l} \psi_n$ belongs to
$L^2(\mathrm{ConfigSpace}(n + 1))$. -/
theorem memLp_indicatorT_aPlusTerm_of_inDomainV {ψ : FockHilbert} (hψ : inDomainV ψ)
    (n : ℕ) (l : Fin (n + 1)) :
    MemLp (indicatorT (n + 1) (aPlusTerm n l (ψ n))) 2 volume := by
  classical
  have hdiag : MemLp ((setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm n l (ψ n))) 2 volume := by
    have hv := ((inDomainV_iff ψ).mp hψ).1 n
    rw [vSectorFn_eq_indicatorT_aPlusSector, indicatorT_def] at hv
    have hv_at : MemLp ((setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusSector n (ψ n))) 2 volume := by
      have hind :=
        hv.indicator ((measurableSet_setFAt n l).prod MeasurableSet.univ).nullMeasurableSet
      refine hind.ae_eq (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ setFAt n l ×ˢ (Set.univ : Set Vec3)
      · have hxF : x ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3) :=
          ⟨((mem_setFAt_iff n l _).mp hx.1).1, trivial⟩
        simp [hx, hxF]
      · simp [hx]
    have hoff_sum : MemLp (∑ j ∈ Finset.univ.erase l,
        (setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n j (ψ n))) 2 volume :=
      memLp_finset_sum_local _ fun j hj ↦
        memLp_indicator_setFAt_aPlusTerm_offDiag l j (Finset.ne_of_mem_erase hj).symm hψ
    have hpt : (setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l (ψ n)) =
        (setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n (ψ n)) -
          ∑ j ∈ Finset.univ.erase l,
            (setFAt n l ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n j (ψ n)) := by
      ext x; rw [Pi.sub_apply, Finset.sum_apply]
      by_cases hx : x ∈ setFAt n l ×ˢ (Set.univ : Set Vec3)
      · simp only [Set.indicator_of_mem hx, aPlusSector_apply]
        have hadd := Finset.add_sum_erase Finset.univ
          (fun j ↦ aPlusTerm n j (ψ n) x) (Finset.mem_univ l)
        exact eq_sub_of_add_eq hadd
      · simp [Set.indicator_of_notMem hx]
    rw [hpt]; exact hv_at.sub hoff_sum
  have hall_r : ∀ r : Fin (n + 1), MemLp ((setFAt n r ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm n l (ψ n))) 2 volume := fun r ↦ by
    by_cases hrl : r = l
    · exact hrl ▸ hdiag
    · exact memLp_indicator_setFAt_aPlusTerm_offDiag r l hrl hψ
  have hsum : indicatorT (n + 1) (aPlusTerm n l (ψ n)) = ∑ r : Fin (n + 1),
      (setFAt n r ×ˢ (Set.univ : Set Vec3)).indicator (aPlusTerm n l (ψ n)) := by
    ext x; rw [indicatorT_apply, Finset.sum_apply]
    by_cases hxF : x.1 ∈ setF (n + 1)
    · have hmem : x ∈ setF (n + 1) ×ˢ (Set.univ : Set Vec3) := ⟨hxF, trivial⟩
      rw [← iUnion_setFAt n, mem_iUnion] at hxF
      obtain ⟨r₀, hr₀⟩ := hxF
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single r₀]
      · exact (Set.indicator_of_mem (⟨hr₀, trivial⟩ : x ∈ setFAt n r₀ ×ˢ _) _).symm
      · intro r _ hne
        exact Set.indicator_of_notMem (fun (hm : x ∈ setFAt n r ×ˢ Set.univ) ↦
          Set.disjoint_left.mp (disjoint_setFAt_of_ne hne) hm.1 hr₀) _
      · intro hn; exact False.elim (hn (Finset.mem_univ r₀))
    · rw [Set.indicator_of_notMem (fun (hm : x ∈ setF (n + 1) ×ˢ Set.univ) ↦ hxF hm.1)]
      exact (Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem
        (fun (hm : x ∈ setFAt n r ×ˢ Set.univ) ↦
          hxF (iUnion_setFAt n ▸ Set.mem_iUnion.mpr ⟨r, hm.1⟩)) _).symm
  rw [hsum]; exact memLp_finset_sum_local Finset.univ fun r _ ↦ hall_r r

end Papers.arxiv_2311_12870
end
end
