module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2305_04378.GeneralLineLowerProb

import Papers.arxiv_2305_04378.SetBernoulliTools
import Papers.arxiv_2305_04378.GeneralLineUpper
import Papers.arxiv_2305_04378.SymmetricLineUpper
import Papers.arxiv_2305_04378.GeneralLineLower

/-!
# Symmetric Line-Growth Lower Bound and Main Theorem

This module formalizes the general symmetric line-growth lower bound ($2 \le s = r$, $\gamma =
r - 1$) and combines the upper and lower bounds to prove Theorem `\label{thm-line}` under standard
Lean axioms:

1. **Symmetric inductive clump-count upper-power bounds**: `symLower_ind` proves by induction on
   $\ell \ge 1$ (using transpose symmetry of `setBer(univ, p)` to transfer vertical bounds to
   horizontal bounds) that for $\varepsilon \in (0, 1/2)$ and $n \ll p^{-(r - 1 - \varepsilon)}$,
   $V^{(\ell)}_m, H^{(\ell)}_m \le_{\mathrm{p}} \alpha(m)$ and
   $\Delta V^{(\ell)}_m, \Delta H^{(\ell)}_m \le_{\mathrm{p}} \alpha'(\ell, m)$ for all
   $m \in \mathbb{N}$, with $V^{(\ell)}_{r - 1} = H^{(\ell)}_{r - 1} = 0$ with high probability.
2. **Symmetric periodic density and lower power**:
   `lemma_line_sym_lower` proves $|\xi_\infty| = o(n^2)$ in probability on $B_n$ with periodic
   boundary when $p^{-(r - 3/2 - \varepsilon)} \ll n \ll p^{-(r - 1 - \varepsilon)}$, yielding
   `isLowerPower_lineGrowthZeroSet_symm`.
3. **Critical power for general line growth**: `thm_line` and
   `thm_line_of_isSupercriticalCrossRange` establish
   `IsCriticalPower (lineGrowthZeroSet r s) ρ (asymLineGamma r s)` for all $2 \le s \le r \le \rho$.

## Main declarations

- `Papers.arxiv_2305_04378.symLower_ind`.
- `Papers.arxiv_2305_04378.lemma_line_sym_lower`.
- `Papers.arxiv_2305_04378.isLowerPower_lineGrowthZeroSet_symm`.
- `Papers.arxiv_2305_04378.thm_line`,
  `Papers.arxiv_2305_04378.thm_line_of_isSupercriticalCrossRange`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

namespace Papers.arxiv_2305_04378

/-! ### 1. Transpose invariance and box congruence helpers -/

section Helpers

private lemma symLowerVertCount_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    symLowerVertCount r ρ n ξ₀ ℓ m = symLowerVertCount r ρ n ξ₀' ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [symLowerVertCount_zero_m]
  · rw [symLowerVertCount_pos_m hm, symLowerVertCount_pos_m hm,
      symLowerState_congr_box heq ℓ]

private lemma symLowerHorizCount_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    symLowerHorizCount r ρ n ξ₀ ℓ m = symLowerHorizCount r ρ n ξ₀' ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [symLowerHorizCount_zero_m]
  · rw [symLowerHorizCount_pos_m hm, symLowerHorizCount_pos_m hm,
      symLowerState_congr_box heq ℓ]

private lemma symLowerDeltaVertCount_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    symLowerDeltaVertCount r ρ n ξ₀ ℓ m = symLowerDeltaVertCount r ρ n ξ₀' ℓ m := by
  rw [symLowerDeltaVertCount_def, symLowerDeltaVertCount_def,
    symLowerVertCount_congr_box heq, symLowerVertCount_congr_box heq]

private lemma symLowerDeltaHorizCount_congr_box {r ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    symLowerDeltaHorizCount r ρ n ξ₀ ℓ m = symLowerDeltaHorizCount r ρ n ξ₀' ℓ m := by
  rw [symLowerDeltaHorizCount_def, symLowerDeltaHorizCount_def,
    symLowerHorizCount_congr_box heq, symLowerHorizCount_congr_box heq]

private lemma powerUpper_swap_image {X : unitInterval → Set (ℤ × ℤ) → ℝ≥0∞} {α : ℝ}
    (hmeas : ∀ p (c : ℝ≥0∞), MeasurableSet {ξ₀ : Set (ℤ × ℤ) | c ≤ X p ξ₀})
    (hX : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p)) X α) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ X p (Prod.swap '' ξ₀)) α := by
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hms : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    measurable_image_set_of_injective hbi.injective
  rw [powerUpper_def] at hX ⊢
  intro c hc
  refine (hX c hc).congr' (Eventually.of_forall fun p ↦ ?_)
  have hset := hmeas p (ENNReal.ofReal (c * (p : ℝ) ^ (-α)))
  calc
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ENNReal.ofReal (c * (p : ℝ) ^ (-α)) ≤ X p ξ₀}
      = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
          {ξ₀ | ENNReal.ofReal (c * (p : ℝ) ^ (-α)) ≤ X p ξ₀} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
    _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          (Set.image Prod.swap ⁻¹'
            {ξ₀ | ENNReal.ofReal (c * (p : ℝ) ^ (-α)) ≤ X p ξ₀}) :=
          map_measureReal_apply hms hset
    _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ENNReal.ofReal (c * (p : ℝ) ^ (-α)) ≤ X p (Prod.swap '' ξ₀)} := rfl

private lemma swap_image_involutive (ξ₀ : Set (ℤ × ℤ)) :
    Prod.swap '' (Prod.swap '' ξ₀) = ξ₀ := by
  rw [Set.image_image]; simp [Prod.swap_swap]

private lemma powerUpper_symLowerHoriz_of_vert {r ρ ℓ m : ℕ} {α : ℝ} {n : unitInterval → ℕ}
    (hV : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) α) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) α := by
  have hsw := powerUpper_swap_image (fun p c ↦
    measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
      simp [symLowerVertCount_congr_box heq]) hV
  refine hsw.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
  have heq : symLowerHorizCount r ρ (n p) ξ₀ ℓ m =
      symLowerVertCount r ρ (n p) (Prod.swap '' ξ₀) ℓ m := by
    rw [← symLowerHorizCount_swap_image, swap_image_involutive]
  rw [heq]

private lemma powerUpper_symLowerDeltaHoriz_of_vert {r ρ ℓ m : ℕ} {α : ℝ} {n : unitInterval → ℕ}
    (hDV : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaVertCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) α) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaHorizCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) α := by
  have hsw := powerUpper_swap_image (fun p c ↦
    measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
      simp [symLowerDeltaVertCount_congr_box heq]) hDV
  refine hsw.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
  have heq : symLowerDeltaHorizCount r ρ (n p) ξ₀ ℓ m =
      symLowerDeltaVertCount r ρ (n p) (Prod.swap '' ξ₀) ℓ m := by
    rw [← symLowerDeltaHorizCount_swap_image, swap_image_involutive]
  rw [heq]

end Helpers

/-! ### 2. Symmetric inductive clump-count bounds -/

section SymmetricInduction

/-- Base vertical step ($\ell = 1$) in the symmetric comparison dynamics:
$V^{(1)}_m \le_{\mathrm{p}} \alpha(m)$. -/
private lemma symLower_base_vert {r ρ : ℕ} {ε : ℝ} {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1 - ε)))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (symLowerAlpha r ε m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_rw [symLowerVertCount_zero_m, symLowerAlpha_zero]
    exact powerUpper_of_isLittleO_natCast hn
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 0 0) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (r + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_vert_step (H := Fin 1 → Finset ℤ × Finset ℤ)
    (thresh := r) (ρ := ρ) (m := m) (a_min := 0) (a_max := 0) (n := n)
    (hist := fun p ξ₀ ↦ symLowerHistory r ρ (n p) ξ₀ 0)
    (R := fun _ h ↦ (h (Fin.last 0)).1) (C_fn := fun _ h ↦ (h (Fin.last 0)).2)
    (avail := fun _ _ _ ↦ ∅) (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ symLowerVertCount_congr_box heq 1 m) ?_
  intro η hη0 hη1
  let h0 : Fin 1 → Finset ℤ × Finset ℤ := fun _ ↦ (∅, ∅)
  let G : unitInterval → Finset (Fin 1 → Finset ℤ × Finset ℤ) := fun _ ↦ {h0}
  have hhist_eq : ∀ p ξ₀, symLowerHistory r ρ (n p) ξ₀ 0 = h0 := fun p ξ₀ ↦ by
    funext j; fin_cases j; simp [symLowerHistory_apply, symLowerState_zero, h0]
  refine ⟨G, ?_, ?_⟩
  · rw [withHighProb_def]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun p ↦ ?_)
    have huniv : {ξ₀ : Set (ℤ × ℤ) | symLowerHistory r ρ (n p) ξ₀ 0 ∈ G p} = Set.univ := by
      ext ξ₀; simp [G, hhist_eq]
    dsimp only; rw [huniv, probReal_univ]
  · filter_upwards [eventually_pos_smallProbFilter,
      eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
    refine ⟨fun h _ ↦ measurableSet_symLowerHistory_eq r ρ (n p) 0 h,
      fun _ _ _ _ heqL hsubLc hξ' ↦
        symLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
      fun ξ₀ _ ↦ ?_, fun h hh ξ₀ _ c hc ↦ ?_, fun h hh ↦ ?_⟩
    · rw [symLowerVertCount_pos_m hm, symLowerState_succ]
      have h1 : symLowerHistory r ρ (n p) ξ₀ 0 (Fin.last 0) = (∅, ∅) := by rw [hhist_eq]
      rw [h1, periodicClumpsIn_empty_of_pos hm, Finset.sdiff_empty]
      simp [symLowerState_zero]
    · have hh0 : h = h0 := Finset.mem_singleton.mp hh
      subst hh0
      rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
      · have hsub := lineLowerVertSat_subset_Ico (thresh := r) (ρ := ρ) (n := 0)
          (R := ∅) (C := ∅) (by simp) ξ₀
        have hcI : c ∈ Finset.Ico (0 : ℤ) 0 :=
          hsub (by simpa [hn0, h0] using (Finset.mem_sdiff.mp hc).1)
        simp at hcI
      · have hno : periodicClumpsIn (n p) (3 * ρ) 1 (∅ : Finset ℤ) = ∅ :=
          periodicClumpsIn_empty_of_pos le_rfl
        obtain ⟨y, hyI, A, _, hAle, _, K, hKsub, hKcard, hKξ⟩ :=
          exists_vert_sat_witness_bounded (R_prev := ∅) (a_max := 0) hn1 hno hc
        have hA0 : #A = 0 := by omega
        exact ⟨0, by simp, y, hyI, Or.inl rfl, K, hKsub, by rwa [hA0] at hKcard, hKξ⟩
    · have hh0 : h = h0 := Finset.mem_singleton.mp hh
      subst hh0
      refine fkg_sum_bound_of_inner_outer (baseExp := symLowerAlpha r ε)
        (availExp := fun _ ↦ (r : ℝ) - 1 - ε)
        (α_inner := ((r : ℝ) - 1 - ε) - (r : ℝ)) (α_out := symLowerAlpha r ε m)
        hp hη0 hη1 ?_ ?_ ?_ ?_
      · intro b _
        rcases Nat.eq_zero_or_pos b with rfl | hb1
        · simp only [↓reduceIte, symLowerAlpha_zero]; exact hnp
        · simp only [Nat.ne_of_gt hb1, ↓reduceIte]
          change (#(periodicClumpsIn (n p) (3 * ρ) b ∅) : ℝ) ≤ _
          rw [periodicClumpsIn_empty_of_pos hb1]
          simp only [Finset.card_empty, Nat.cast_zero]; positivity
      · intro a ha
        have ha0 : a = 0 := by have := Finset.mem_Icc.mp ha; omega
        subst ha0; simp only [↓reduceIte]; exact hnp
      · intro a ha; have ha0 : a = 0 := by have := Finset.mem_Icc.mp ha; omega
        subst ha0; simp only [Nat.sub_zero]; exact le_rfl
      · intro b hb; have hbm : b < m := Finset.mem_range.mp hb
        rw [symLowerAlpha_def, symLowerAlpha_def, Nat.cast_sub hbm.le]; ring_nf; exact le_rfl

/-- Inductive vertical step ($k + 1 \to k + 2$) in the symmetric comparison dynamics:
$\Delta V^{(k + 2)}_m \le_{\mathrm{p}} \alpha'(k + 2, m)$. -/
private lemma symLower_step_vert {r ρ k : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1 - ε)))
    (hV : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞)) (symLowerAlpha r ε m))
    (hH : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞)) (symLowerAlpha r ε m))
    (hDH : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaHorizCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
      (symLowerAlphaPrime r ε (k + 1) m))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaVertCount r ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
      (symLowerAlphaPrime r ε (k + 2) m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (powerUpper_zero_natCast (symLowerAlphaPrime r ε (k + 2) 0)).mono
      (Eventually.of_forall fun p ξ₀ ↦ ?_)
    rw [symLowerDeltaVertCount_def, symLowerVertCount_zero_m, symLowerVertCount_zero_m,
      Nat.sub_self]
  let step : ℕ := k + 1
  let prevIdx : Fin (step + 1) := ⟨k, by dsimp [step]; omega⟩
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 1 (r - 2)) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (r + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_vert_step (H := Fin (step + 1) → Finset ℤ × Finset ℤ)
    (thresh := r) (ρ := ρ) (m := m) (a_min := 1) (a_max := r - 2) (n := n)
    (hist := fun p ξ₀ ↦ symLowerHistory r ρ (n p) ξ₀ step)
    (R := fun _ h ↦ (h (Fin.last step)).1) (C_fn := fun _ h ↦ (h (Fin.last step)).2)
    (avail := fun p h a ↦
      periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).1 \
        periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).1)
    (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ symLowerDeltaVertCount_congr_box heq (k + 2) m) ?_
  intro η hη0 hη1
  let G : unitInterval → Finset (Fin (step + 1) → Finset ℤ × Finset ℤ) := fun p ↦
    (lineLowerHistSpace (n p) step).filter fun h ↦
      periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last step)).1 = ∅ ∧
      (∀ b ∈ Finset.Icc 1 (m - 1),
        (#(periodicClumpsIn (n p) (3 * ρ) b (h (Fin.last step)).2) : ℝ) ≤
          η * (p : ℝ) ^ (-symLowerAlpha r ε b)) ∧
      (∀ a ∈ Finset.Icc 1 (r - 2),
        (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).1 \
          periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).1) : ℝ) ≤
          η * (p : ℝ) ^ (-symLowerAlphaPrime r ε (k + 1) a))
  have hwhp_no : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
        (symLowerState r ρ (n p) ξ₀ (k + 1)).1 = ∅}) := by
    have hpu0 := hH (r - 1)
    have h0 := (powerUpper_natCast_iff_of_nonpos
      (symLowerAlpha_pred_lt_zero (by omega : 1 ≤ r) hε0).le).mp hpu0
    have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ (k + 1)).1 = ∅} :=
      fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [symLowerState_congr_box heq]
    rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
    refine h0.congr' (Eventually.of_forall fun p ↦ ?_)
    congr 1; ext ξ₀
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
      symLowerHorizCount_pos_m (by omega : 1 ≤ r - 1), Finset.card_ne_zero,
      ← Finset.nonempty_iff_ne_empty]
  have hwhp_b : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ b ∈ Finset.Icc 1 (m - 1), {ξ₀ | (symLowerVertCount r ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
        η * (p : ℝ) ^ (-symLowerAlpha r ε b)}) := by
    refine withHighProb_biInter_finset (Finset.Icc 1 (m - 1))
      (fun b _ ↦ Eventually.of_forall fun p ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerVertCount_congr_box heq]) fun b _ ↦ ?_
    exact withHighProb_le_eta_rpow_of_powerUpper hη0
      (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [symLowerVertCount_congr_box heq]) (hV b)
  have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ a ∈ Finset.Icc 1 (r - 2),
        {ξ₀ | (symLowerDeltaHorizCount r ρ (n p) ξ₀ (k + 1) a : ℝ) ≤
          η * (p : ℝ) ^ (-symLowerAlphaPrime r ε (k + 1) a)}) := by
    refine withHighProb_biInter_finset (Finset.Icc 1 (r - 2))
      (fun a _ ↦ Eventually.of_forall fun p ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerDeltaHorizCount_congr_box heq]) fun a _ ↦ ?_
    exact withHighProb_le_eta_rpow_of_powerUpper hη0
      (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [symLowerDeltaHorizCount_congr_box heq]) (hDH a)
  have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | symLowerHistory r ρ (n p) ξ₀ step ∈ G p}) := by
    have hm_no : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ (k + 1)).1 = ∅} :=
      Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [symLowerState_congr_box heq]
    have hm_b : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ b ∈ Finset.Icc 1 (m - 1),
        {ξ₀ : Set (ℤ × ℤ) | (symLowerVertCount r ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
          η * (p : ℝ) ^ (-symLowerAlpha r ε b)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (m - 1)).measurableSet_biInter fun b _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerVertCount_congr_box heq]
    have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 (r - 2),
        {ξ₀ : Set (ℤ × ℤ) | (symLowerDeltaHorizCount r ρ (n p) ξ₀ (k + 1) a : ℝ) ≤
          η * (p : ℝ) ^ (-symLowerAlphaPrime r ε (k + 1) a)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun a _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [symLowerDeltaHorizCount_congr_box heq]
    have h12 := hwhp_no.inter hwhp_b hm_no hm_b
    have hm12 : ∀ᶠ p in smallProbFilter, MeasurableSet ({ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (symLowerState r ρ (n p) ξ₀ (k + 1)).1 = ∅} ∩
        ⋂ b ∈ Finset.Icc 1 (m - 1), {ξ₀ : Set (ℤ × ℤ) |
          (symLowerVertCount r ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
            η * (p : ℝ) ^ (-symLowerAlpha r ε b)}) := by
      filter_upwards [hm_no, hm_b] with p h1 h2; exact h1.inter h2
    refine (h12.inter hwhp_a hm12 hm_a).mono (Eventually.of_forall fun p ξ₀ ⟨⟨hno, hb⟩, ha⟩ ↦ ?_)
    simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
    refine ⟨fun j ↦ by
        rw [symLowerHistory_apply]
        exact symLowerState_subset_Ico r ρ (n p) ξ₀ j.1,
      by simpa [symLowerHistory_apply, step] using hno, fun b hbI ↦ ?_, fun a haI ↦ ?_⟩
    · have hmem := Set.mem_iInter₂.mp hb b hbI
      rw [Set.mem_ofPred_eq, symLowerVertCount_pos_m (Finset.mem_Icc.mp hbI).1] at hmem
      simpa [symLowerHistory_apply, step] using hmem
    · have hmem := Set.mem_iInter₂.mp ha a haI
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
      have hsub : periodicClumpsIn (n p) (3 * ρ) a (symLowerState r ρ (n p) ξ₀ k).1 ⊆
          periodicClumpsIn (n p) (3 * ρ) a (symLowerState r ρ (n p) ξ₀ (k + 1)).1 :=
        periodicClumpsIn_mono (symLowerState_mono_rows r ρ (n p) ξ₀ (Nat.le_succ k))
      rw [Set.mem_ofPred_eq, symLowerDeltaHorizCount_def, Nat.add_sub_cancel,
        symLowerHorizCount_pos_m ha1, symLowerHorizCount_pos_m ha1,
        ← Finset.card_sdiff_of_subset hsub] at hmem
      simpa [symLowerHistory_apply, step, prevIdx] using hmem
  refine ⟨G, hwhpG, ?_⟩
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
  refine ⟨fun h _ ↦ measurableSet_symLowerHistory_eq r ρ (n p) step h,
    fun _ _ _ _ heqL hsubLc hξ' ↦
      symLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
    fun ξ₀ _ ↦ ?_, fun h hh ξ₀ hξh c hc ↦ ?_, fun h hh ↦ ?_⟩
  · rw [symLowerDeltaVertCount_succ_eq_sdiff hm ξ₀ (k + 1), symLowerState_succ]
    simp [symLowerHistory_apply, step]
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨hsp, hno, _, _⟩ := hh
    rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
    · have hsubC := (mem_lineLowerHistSpace.mp hsp (Fin.last step)).2
      have hsub := lineLowerVertSat_subset_Ico (thresh := r) (ρ := ρ) (n := 0)
        (R := (h (Fin.last step)).1) (C := (h (Fin.last step)).2) (by simpa [hn0] using hsubC) ξ₀
      have hcI : c ∈ Finset.Ico (0 : ℤ) 0 := hsub (by simpa [hn0] using (Finset.mem_sdiff.mp hc).1)
      simp at hcI
    · have hno' : periodicClumpsIn (n p) (3 * ρ) (r - 2 + 1) (h (Fin.last step)).1 = ∅ := by
        simpa [show r - 2 + 1 = r - 1 by omega] using hno
      obtain ⟨y, hyI, A, hAsub, hAle, hnew, K, hKsub, hKcard, hKξ⟩ :=
        exists_vert_sat_witness_bounded (R_prev := (h prevIdx).1) hn1 hno' hc
      have hRp_sub : (h prevIdx).1 ⊆ (h (Fin.last step)).1 := by
        rw [← hξh, symLowerHistory_apply, symLowerHistory_apply]
        exact symLowerState_mono_rows r ρ (n p) ξ₀ (by dsimp [prevIdx, step]; omega)
      have hc_not_prev :
          c ∉ lineLowerVertSat r ρ (n p) (h prevIdx).1 (h (Fin.last step)).2 ξ₀ := by
        have hc_notC : c ∉ (h (Fin.last step)).2 := (Finset.mem_sdiff.mp hc).2
        have hCeq : (h (Fin.last step)).2 =
            lineLowerVertSat r ρ (n p) (h prevIdx).1 (h prevIdx).2 ξ₀ := by
          rw [← hξh, symLowerHistory_apply, symLowerHistory_apply]
          change (symLowerState r ρ (n p) ξ₀ (k + 1)).2 = _
          rw [symLowerState_succ]
        have hc_not1 : c ∉ lineLowerVertSat r ρ (n p) (h prevIdx).1 (h prevIdx).2 ξ₀ := by
          rwa [← hCeq]
        have hC_sub : (h prevIdx).2 ⊆ (h (Fin.last step)).2 := by
          rw [← hξh, symLowerHistory_apply, symLowerHistory_apply]
          exact symLowerState_mono_cols r ρ (n p) ξ₀ (by dsimp [prevIdx, step]; omega)
        exact notMem_lineLowerVertSat_of_subset hn1 hC_sub hc_notC hc_not1
      obtain ⟨hA1, hAnot⟩ := hnew hRp_sub hc_not_prev
      refine ⟨#A, Finset.mem_Icc.mpr ⟨hA1, hAle⟩, y, hyI,
        Or.inr ⟨A, ?_, Finset.card_pos.mp hA1, ?_⟩, K, hKsub, hKcard, hKξ⟩
      · rw [Finset.mem_sdiff, mem_periodicClumpsIn, mem_periodicClumpsIn]
        exact ⟨⟨fun u hu ↦ (Finset.mem_filter.mp (hAsub hu)).2,
          isPeriodicClump_of_subset_periodicBall hn1 (hAsub.trans (Finset.filter_subset _ _))⟩,
          fun hmem ↦ hAnot hmem.1⟩
      · rw [periodicDist_symm]
        exact (mem_periodicBall.mp (Finset.filter_subset _ _ (hAsub (Finset.min'_mem A _)))).2
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨_, _, hbBnd, haBnd⟩ := hh
    refine fkg_sum_bound_of_inner_outer (baseExp := symLowerAlpha r ε)
      (availExp := symLowerAlphaPrime r ε (k + 1))
      (α_inner := (((r : ℝ) - 1 - ε) - (r : ℝ)) - ((k + 1 : ℕ) : ℝ) * ε)
      (α_out := symLowerAlphaPrime r ε (k + 2) m)
      hp hη0 hη1 ?_ ?_ ?_ ?_
    · intro b hb
      rcases Nat.eq_zero_or_pos b with rfl | hb1
      · simp only [↓reduceIte, symLowerAlpha_zero]; exact hnp
      · simp only [Nat.ne_of_gt hb1, ↓reduceIte]
        have hbm : b < m := Finset.mem_range.mp hb
        exact hbBnd b (Finset.mem_Icc.mpr ⟨hb1, by omega⟩)
    · intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      simp only [Nat.ne_of_gt ha1, ↓reduceIte]
      exact haBnd a ha
    · intro a ha; have haI := Finset.mem_Icc.mp ha
      exact symLower_step_inner_le hε0 haI.1 (by omega)
    · intro b hb; have hbm : b < m := Finset.mem_range.mp hb
      exact symLower_step_outer_le hε0 hbm

/-- Inductive clump-count upper-power bounds for symmetric line growth ($2 \le r$,
$\varepsilon > 0$, $n \ll p^{-(r - 1 - \varepsilon)}$): for every $\ell \ge 1$ and $m \in
\mathbb{N}$, $V^{(\ell)}_m, H^{(\ell)}_m \le_{\mathrm{p}} \alpha(m)$ and
$\Delta V^{(\ell)}_m, \Delta H^{(\ell)}_m \le_{\mathrm{p}} \alpha'(\ell, m)$, and both
$V^{(\ell)}_{r - 1}$ and $H^{(\ell)}_{r - 1}$ vanish with high probability. -/
theorem symLower_ind {r ρ : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1 - ε)))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) (symLowerAlpha r ε m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) (symLowerAlpha r ε m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaVertCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
      (symLowerAlphaPrime r ε ℓ m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (symLowerDeltaHorizCount r ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
      (symLowerAlphaPrime r ε ℓ m)) ∧
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | symLowerVertCount r ρ (n p) ξ₀ ℓ (r - 1) ≠ 0})
      smallProbFilter (nhds 0) ∧
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | symLowerHorizCount r ρ (n p) ξ₀ ℓ (r - 1) ≠ 0})
      smallProbFilter (nhds 0) := by
  have hind : ∀ k : ℕ,
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (symLowerAlpha r ε m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (symLowerAlpha r ε m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (symLowerDeltaVertCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (symLowerAlphaPrime r ε (k + 1) m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (symLowerDeltaHorizCount r ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (symLowerAlphaPrime r ε (k + 1) m)) := by
    intro k
    induction k with
    | zero =>
      have hV1 : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (symLowerAlpha r ε m) :=
        symLower_base_vert hn
      have hH1 : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (symLowerAlpha r ε m) :=
        fun m ↦ powerUpper_symLowerHoriz_of_vert (hV1 m)
      refine ⟨hV1, hH1, fun m ↦ ?_, fun m ↦ ?_⟩
      · rw [symLowerAlphaPrime_one]
        exact (hV1 m).mono (Eventually.of_forall fun p ξ₀ ↦ by
          rw [symLowerDeltaVertCount_def]
          exact_mod_cast Nat.sub_le (symLowerVertCount r ρ (n p) ξ₀ 1 m) _)
      · rw [symLowerAlphaPrime_one]
        exact (hH1 m).mono (Eventually.of_forall fun p ξ₀ ↦ by
          rw [symLowerDeltaHorizCount_def]
          exact_mod_cast Nat.sub_le (symLowerHorizCount r ρ (n p) ξ₀ 1 m) _)
    | succ k ih =>
      obtain ⟨hVk, hHk, _, hDHk⟩ := ih
      have hDV_next := symLower_step_vert hr hε0 hn hVk hHk hDHk
      have hDH_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (symLowerDeltaHorizCount r ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
          (symLowerAlphaPrime r ε (k + 2) m) :=
        fun m ↦ powerUpper_symLowerDeltaHoriz_of_vert (hDV_next m)
      have hV_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (symLowerVertCount r ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
          (symLowerAlpha r ε m) := fun m ↦ by
        have hadd := powerUpper_add_natCast (hVk m)
          ((hDV_next m).mono_exponent (symLowerAlphaPrime_le_alpha hε0 (by omega)))
        refine hadd.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
        have hmono : symLowerVertCount r ρ (n p) ξ₀ (k + 1) m ≤
            symLowerVertCount r ρ (n p) ξ₀ (k + 2) m :=
          symLowerVertCount_mono r ρ (n p) ξ₀ m (by omega)
        have heq : symLowerVertCount r ρ (n p) ξ₀ (k + 2) m =
            symLowerVertCount r ρ (n p) ξ₀ (k + 1) m +
              symLowerDeltaVertCount r ρ (n p) ξ₀ (k + 2) m := by
          rw [symLowerDeltaVertCount_def, show k + 2 - 1 = k + 1 by omega]; omega
        exact_mod_cast heq.le
      have hH_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (symLowerHorizCount r ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
          (symLowerAlpha r ε m) := fun m ↦ powerUpper_symLowerHoriz_of_vert (hV_next m)
      exact ⟨hV_next, hH_next, hDV_next, hDH_next⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hV, hH, hDV, hDH⟩ := hind k
  have hlt := symLowerAlpha_pred_lt_zero (by omega : 1 ≤ r) hε0
  exact ⟨hV, hH, hDV, hDH,
    (powerUpper_natCast_iff_of_nonpos hlt.le).mp (hV (r - 1)),
    (powerUpper_natCast_iff_of_nonpos hlt.le).mp (hH (r - 1))⟩

end SymmetricInduction

/-! ### 3. Symmetric lower bound and Theorem `\label{thm-line}` -/

section SymmetricLowerAndMainTheorem

/-- **`\label{lemma-line-sym-lower}`**: For $r \ge 2$, $\varepsilon \in (0, 1/2)$, and
$p^{-(r - 3/2 - \varepsilon)} \ll n(p) \ll p^{-(r - 1 - \varepsilon)}$, the periodic symmetric
line-growth dynamics on $B_{n(p)}$ occupies $o(n(p)^2)$ sites in probability. -/
theorem lemma_line_sym_lower {r ρ : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-((r : ℝ) - 3 / 2 - ε))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-((r : ℝ) - 1 - ε))) :
    ∀ δ > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | δ * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (lineGrowthZeroSet r r) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (symLowerAlpha r ε 1 / ε)
  let ℓ : ℕ := max 1 ℓ₀
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hα'_nonpos : symLowerAlphaPrime r ε (ℓ + 1) 1 ≤ 0 := by
    have hℓ_gt : symLowerAlpha r ε 1 / ε < (ℓ : ℝ) :=
      hℓ₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : symLowerAlpha r ε 1 < (ℓ : ℝ) * ε := (div_lt_iff₀ hε0).mp hℓ_gt
    rw [symLowerAlphaPrime_def, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨hVℓ, hHℓ, _, _, _, _⟩ := symLower_ind (ρ := ρ) hr hε0 hn_ub hℓ1
  obtain ⟨_, _, hDV, hDH, _, _⟩ := symLower_ind (ρ := ρ) hr hε0 hn_ub (by omega : 1 ≤ ℓ + 1)
  have hDV0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | symLowerDeltaVertCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDV 1)
  have hDH0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | symLowerDeltaHorizCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDH 1)
  have hdom : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ¬ crossGrowthPeriodicInf (lineGrowthZeroSet r r) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
          (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀})
      smallProbFilter (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hDV0.add hDH0) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun p ↦ ?_)
    have hsub : {ξ₀ : Set (ℤ × ℤ) | ¬ crossGrowthPeriodicInf (lineGrowthZeroSet r r) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (symLowerState r ρ (n p) ξ₀ ℓ).1
          (symLowerState r ρ (n p) ξ₀ ℓ).2 ξ₀} ⊆
        {ξ₀ | symLowerDeltaVertCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} ∪
        {ξ₀ | symLowerDeltaHorizCount r ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} := by
      intro ξ₀ hnot; by_contra hboth
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hboth
      obtain ⟨hVf, hHf⟩ := symLowerState_fixed_of_delta_zero hboth.1 hboth.2
      exact hnot (crossGrowthPeriodicInf_lineGrowthZeroSet_subset_of_fixed hVf hHf)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)
  have hlb_pos : 0 < (r : ℝ) - 3 / 2 - ε := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hn1 := eventually_one_le_of_rpow_pos_isLittleO hlb_pos hn_lb
  have hα1_le : symLowerAlpha r ε 1 ≤ (r : ℝ) - 3 / 2 - ε := by
    rw [symLowerAlpha_def]; push_cast; linarith
  have hR_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(symLowerState r ρ (n p) ξ₀ ℓ).1 : ℝ≥0∞)) ((r : ℝ) - 3 / 2 - ε) := by
    simpa [symLowerHorizCount_one] using (hHℓ 1).mono_exponent hα1_le
  have hC_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(symLowerState r ρ (n p) ξ₀ ℓ).2 : ℝ≥0∞)) ((r : ℝ) - 3 / 2 - ε) := by
    simpa [symLowerVertCount_one] using (hVℓ 1).mono_exponent hα1_le
  exact periodic_density_tendsto_zero_of_fixed_and_counts hn1 hn_lb hdom hR_pu hC_pu

/-- **Symmetric line-growth lower power**: for $2 \le r$ and $1 \le \rho$, $r - 1$ is a lower
power for `lineGrowthZeroSet r r`. -/
theorem isLowerPower_lineGrowthZeroSet_symm {r ρ : ℕ} (hr : 2 ≤ r) (hρ : 1 ≤ ρ) :
    IsLowerPower (lineGrowthZeroSet r r) ρ ((r : ℝ) - 1) := by
  have hγ1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  refine isLowerPower_of_sym_periodic_density hρ hγ1 fun {ε} hε0 hε1 {n} hn_lb hn_ub ↦ ?_
  have heq : -((r : ℝ) - 1 - 1 / 2 - ε) = -((r : ℝ) - 3 / 2 - ε) := by ring
  rw [heq] at hn_lb
  exact lemma_line_sym_lower hr hε0 hε1 hn_lb hn_ub

/-- **`\label{thm-line}`**: For line growth `lineGrowthZeroSet r s` with parameters
$2 \le s \le r$ and range $\rho \ge r$, the critical power is
$\gamma_c = (r - 1) s / r$ (`asymLineGamma r s`). -/
theorem thm_line {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r) (hrρ : r ≤ ρ) :
    IsCriticalPower (lineGrowthZeroSet r s) ρ (asymLineGamma r s) := by
  rw [isCriticalPower_def]
  rcases lt_or_eq_of_le hsr with hlt | rfl
  · exact ⟨isLowerPower_lineGrowthZeroSet_asym hs hlt (by omega),
      isUpperPower_lineGrowthZeroSet_asym hs hlt hrρ⟩
  · rw [asymLineGamma_self (by omega)]
    exact ⟨isLowerPower_lineGrowthZeroSet_symm hs (by omega),
      isUpperPower_lineGrowthZeroSet_symm hs hrρ⟩

/-- Reformulation of `\label{thm-line}` assuming `IsSupercriticalCrossRange`. -/
theorem thm_line_of_isSupercriticalCrossRange {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s ≤ r)
    (hρ : IsSupercriticalCrossRange (lineGrowthZeroSet r s) ρ) :
    IsCriticalPower (lineGrowthZeroSet r s) ρ (asymLineGamma r s) := by
  have hrρ : r ≤ ρ := ((isSupercriticalCrossRange_lineGrowthZeroSet (by omega) (by omega)).mp hρ).2
  exact thm_line hs hsr hrρ

end SymmetricLowerAndMainTheorem

end Papers.arxiv_2305_04378
