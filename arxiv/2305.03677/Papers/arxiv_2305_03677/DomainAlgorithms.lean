module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03677.Transplantation
public import Papers.arxiv_2305_03677.UnitDiskAAALoop

/-!
# Domain-Specific Continuum AAA Algorithms: `aaai` and Half-Line `[0, ∞)`

This module formalizes the domain-specific continuum AAA transplantation shells from Sections 4
and 5 of Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`):

1. **Imaginary-axis / right-half-plane `aaai` shell (`aaaiReachable_transplant`)**:
   `AaaiBadPole`, Cayley--Möbius pole correspondence between `closedBall 0 1 \ {1}` (resp.
   `sphere 0 1 \ {1}`) and `{0 ≤ z.re}` (resp. `{z.re = 0}`), the undetected pole at `z = -M`
   corresponding to `∑ j, w j = 0` and degree drop in `barycentricDenPoly`, real-axis `±I`
   rotations, and the concrete `aaaiReachable_witness`.
2. **Semi-infinite half-line `[0, ∞)` transplant (`aaaxReachable_halfLine_transplant`)**:
   lifting `AaaxReachable` approximants on `[-1, 1]` to `[0, ∞)` with real-analyticity on
   `Set.Ici 0`, nodal interpolation, sample-grid error preservation, and a concrete witness.

## Source correspondence

`p.tex`:
* Section 4 (lines 781--819, 877--882): `AaaiBadPole`, `aaai_cayley_pole_correspondence`,
  `aaai_undetected_neg_scale_pole_and_degree_drop`, `aaaiReachable_transplant`,
  `aaaiReachable_witness`.
* Section 5 (lines 886--890): `aaaxReachable_halfLine_transplant`,
  `aaaxReachable_halfLine_witness`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### 1. `aaai` Shell Calling `aaaz` via Cayley--Möbius Transplantation -/

section AaaiShell

/-- Bad-pole predicate for `aaai`: roots of active-support `barycentricDenPoly` on
`{z : ℂ | z.re = 0}` when `mero = true`, or `{z : ℂ | 0 ≤ z.re}` when `mero = false`. -/
def AaaiBadPole (_M : ℝ) (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) : Prop :=
  if mero then
    ∃ z : ℂ, z.re = 0 ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0
  else
    ∃ z : ℂ, 0 ≤ z.re ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0

/-- Definitional expansion of `Papers.arxiv_2305_03677.AaaiBadPole`. -/
theorem aaaiBadPole_def (M : ℝ) (mero : Bool) {m : ℕ} (s w : Fin m → ℂ) :
    AaaiBadPole M mero s w =
      if mero then
        ∃ z : ℂ, z.re = 0 ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0
      else
        ∃ z : ℂ, 0 ≤ z.re ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by rfl

/-- Characterization of `AaaiBadPole` when `mero = false` (closed right half-plane). -/
@[simp, grind =]
theorem aaaiBadPole_false_iff {M : ℝ} {m : ℕ} {s w : Fin m → ℂ} :
    AaaiBadPole M false s w ↔
      ∃ z : ℂ, 0 ≤ z.re ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by
  simp [aaaiBadPole_def]

/-- Characterization of `AaaiBadPole` when `mero = true` (imaginary axis). -/
@[simp, grind =]
theorem aaaiBadPole_true_iff {M : ℝ} {m : ℕ} {s w : Fin m → ℂ} :
    AaaiBadPole M true s w ↔
      ∃ z : ℂ, z.re = 0 ∧ (barycentricDenPoly (activeSupport w) s w).eval z = 0 := by
  simp [aaaiBadPole_def]

/-- The zero weight vector always satisfies `AaaiBadPole`. -/
theorem aaaiBadPole_zero_weights (M : ℝ) (mero : Bool) {m : ℕ} (s : Fin m → ℂ) :
    AaaiBadPole M mero s 0 := by
  cases mero <;> [rw [aaaiBadPole_false_iff]; rw [aaaiBadPole_true_iff]]
  · exact ⟨0, le_rfl, by simp⟩
  · exact ⟨0, rfl, by simp⟩

/-- Absence of `aaai` bad poles forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_aaaiBadPole (M : ℝ) (mero : Bool) {m : ℕ} {s w : Fin m → ℂ}
    (hpole : ¬ AaaiBadPole M mero s w) : w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hpole (h0 ▸ aaaiBadPole_zero_weights M mero s)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

/-- For `M > 0`, `aaaiCayley M` maps `closedBall 0 1 \ {1}` bijectively onto `{z | 0 ≤ z.re}`. -/
theorem bijOn_aaaiCayley_closedBall_diff_one {M : ℝ} (hM : 0 < M) :
    Set.BijOn (aaaiCayley M) (closedBall (0 : ℂ) 1 \ {1}) {z : ℂ | 0 ≤ z.re} := by
  have h1ne : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) 1 \ {1} → 1 - w ≠ 0 := fun hw ↦
    sub_ne_zero.mpr (Ne.symm hw.2)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have hw_le : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw.1
    have hnum : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    change 0 ≤ (aaaiCayley M w).re
    rw [aaaiCayley_re (h1ne hw)]
    exact div_nonneg (mul_nonneg hM.le hnum) (sq_nonneg _)
  · intro w₁ hw₁ w₂ hw₂ hEq
    have h := congrArg (aaaiCayleyInv M) hEq
    rwa [aaaiCayleyInv_aaaiCayley hM.ne' (h1ne hw₁),
      aaaiCayleyInv_aaaiCayley hM.ne' (h1ne hw₂)] at h
  · intro z (hz : 0 ≤ z.re)
    rcases eq_or_lt_of_le hz with hz0 | hzpos
    · obtain ⟨w, hwS, hwz⟩ := (bijOn_aaaiCayley_sphere_diff_one hM).surjOn hz0.symm
      exact ⟨w, ⟨sphere_subset_closedBall hwS.1, hwS.2⟩, hwz⟩
    · obtain ⟨w, hwB, hwz⟩ := (bijOn_aaaiCayley_ball hM).surjOn hzpos
      have hw1 : w ≠ 1 := fun h ↦ by
        rw [h, mem_ball_zero_iff, norm_one] at hwB
        exact lt_irrefl 1 hwB
      exact ⟨w, ⟨ball_subset_closedBall hwB, hw1⟩, hwz⟩

/-- Multiplying weights by `1 - σ j` preserves `activeSupport` when `σ j ≠ 1` on the support. -/
theorem activeSupport_mul_one_sub {m : ℕ} {σ w : Fin m → ℂ}
    (hσ : ∀ j ∈ activeSupport w, σ j ≠ 1) :
    activeSupport (fun j ↦ w j * (1 - σ j)) = activeSupport w := by
  ext j
  simp only [mem_activeSupport, mul_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hσ j (mem_activeSupport.mpr h)).symm⟩⟩

/-- Dividing weights by `1 - σ j` preserves `activeSupport` when `σ j ≠ 1` on the support. -/
theorem activeSupport_div_one_sub {m : ℕ} {σ w : Fin m → ℂ}
    (hσ : ∀ j ∈ activeSupport w, σ j ≠ 1) :
    activeSupport (fun j ↦ w j / (1 - σ j)) = activeSupport w := by
  ext j
  simp only [mem_activeSupport, div_ne_zero_iff, sub_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hσ j (mem_activeSupport.mpr h)).symm⟩⟩

private theorem eval_barycentricDenPoly_aaaiCayley_eq_zero_iff {M : ℝ} (hM : 0 < M)
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {σ s_z w_z : ι → ℂ}
    (hwz : ∀ j ∈ s, w_z j ≠ 0) (hσ : ∀ j ∈ s, σ j ≠ 1)
    (hs : ∀ j ∈ s, s_z j = aaaiCayley M (σ j)) {u : ℂ} (hu : u ≠ 1) :
    (barycentricDenPoly s s_z w_z).eval (aaaiCayley M u) = 0 ↔
      (barycentricDenPoly s σ (fun j ↦ w_z j * (1 - σ j))).eval u = 0 := by
  let e : ↥s ↪ ι := Function.Embedding.subtype fun x ↦ x ∈ s
  have he : ∀ k : ↥s, e k = k.1 := fun _ ↦ rfl
  have hs_map : s.attach.map e = s := Finset.attach_map_val
  have h1 : barycentricDenPoly s s_z w_z =
      barycentricDenPoly Finset.univ (s_z ∘ e) (w_z ∘ e) := by
    rw [← barycentricDenPoly_map Finset.univ e, ← Finset.attach_eq_univ, hs_map]
  have h2 : barycentricDenPoly s σ (fun j ↦ w_z j * (1 - σ j)) =
      barycentricDenPoly Finset.univ (σ ∘ e) ((fun j ↦ w_z j * (1 - σ j)) ∘ e) := by
    rw [← barycentricDenPoly_map Finset.univ e, ← Finset.attach_eq_univ, hs_map]
  rw [h1, h2]
  have hdet : (M : ℂ) * 1 - (M : ℂ) * (-1) ≠ 0 := by
    have hM2 : (2 : ℂ) * (M : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')
    simpa [sub_neg_eq_add] using hM2
  have hσe : ∀ k : ↥s, σ (e k) ≠ 1 := fun k ↦ hσ k.1 k.2
  have hσ_den : ∀ k : ↥s, (-1 : ℂ) * (σ ∘ e) k + 1 ≠ 0 := fun k h ↦
    hσe k (by dsimp only [Function.comp_apply] at h; linear_combination -h)
  have hsk : ∀ k : ↥s, (s_z ∘ e) k = aaaiCayley M (σ (e k)) := fun k ↦ hs k.1 k.2
  have hs_mob : ∀ k : ↥s, (s_z ∘ e) k = mobiusTransform (M : ℂ) (M : ℂ) (-1) 1 ((σ ∘ e) k) :=
    fun k ↦ by rw [hsk k, aaaiCayley_eq_mobiusTransform]; rfl
  have hu_den : (-1 : ℂ) * u + 1 ≠ 0 := fun h ↦ hu (by linear_combination -h)
  have hmul : (fun k : ↥s ↦ (w_z ∘ e) k * ((-1 : ℂ) * (σ ∘ e) k + 1)) =
      (fun j ↦ w_z j * (1 - σ j)) ∘ e := by
    ext k; simp [add_comm, ← sub_eq_add_neg]
  by_cases hu_mem : ∃ k₀ : ↥s, u = σ (e k₀)
  · rcases hu_mem with ⟨k₀, rfl⟩
    by_cases hdup : ∃ k₁ : ↥s, k₁ ≠ k₀ ∧ σ (e k₁) = σ (e k₀)
    · rcases hdup with ⟨k₁, hne, hsig⟩
      have hLHS : (barycentricDenPoly Finset.univ (s_z ∘ e) (w_z ∘ e)).eval
          (aaaiCayley M (σ (e k₀))) = 0 := by
        rw [barycentricDenPoly_def, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        by_cases hk : k = k₀
        · subst hk
          have hk1 : k₁ ∈ (Finset.univ : Finset ↥s).erase k := Finset.mem_erase.mpr ⟨hne, by simp⟩
          rw [Finset.prod_eq_zero hk1 (by
              simp only [hsk k₁, hsig, sub_self]),
            mul_zero]
        · have hk0 : k₀ ∈ (Finset.univ : Finset ↥s).erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hk, by simp⟩
          rw [Finset.prod_eq_zero hk0 (by
              simp only [hsk k₀, sub_self]),
            mul_zero]
      have hRHS : (barycentricDenPoly Finset.univ (σ ∘ e)
          ((fun j ↦ w_z j * (1 - σ j)) ∘ e)).eval (σ (e k₀)) = 0 := by
        rw [barycentricDenPoly_def, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        by_cases hk : k = k₀
        · subst hk
          have hk1 : k₁ ∈ (Finset.univ : Finset ↥s).erase k := Finset.mem_erase.mpr ⟨hne, by simp⟩
          rw [Finset.prod_eq_zero hk1 (by
              simp only [Function.comp_apply, hsig, sub_self]),
            mul_zero]
        · have hk0 : k₀ ∈ (Finset.univ : Finset ↥s).erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hk, by simp⟩
          rw [Finset.prod_eq_zero hk0 (by
              simp only [Function.comp_apply, sub_self]),
            mul_zero]
      rw [hLHS, hRHS]
    · push Not at hdup
      have hLHS : (barycentricDenPoly Finset.univ (s_z ∘ e) (w_z ∘ e)).eval
          (aaaiCayley M (σ (e k₀))) ≠ 0 := by
        rw [← hsk k₀, barycentricDenPoly_eval_node (s_z ∘ e) (w_z ∘ e) (Finset.mem_univ k₀)]
        refine mul_ne_zero (hwz k₀.1 k₀.2) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
        have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        have hsig_ne : σ (e k) ≠ σ (e k₀) := hdup k hkne
        refine sub_ne_zero.mpr fun heq ↦ hsig_ne ?_
        rw [hsk k₀, hsk k] at heq
        have hinj := congrArg (aaaiCayleyInv M) heq
        rw [aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr (hσe k₀).symm),
          aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr (hσe k).symm)] at hinj
        exact hinj.symm
      have hRHS : (barycentricDenPoly Finset.univ (σ ∘ e)
          ((fun j ↦ w_z j * (1 - σ j)) ∘ e)).eval (σ (e k₀)) ≠ 0 := by
        change (barycentricDenPoly Finset.univ (σ ∘ e)
          ((fun j ↦ w_z j * (1 - σ j)) ∘ e)).eval ((σ ∘ e) k₀) ≠ 0
        rw [barycentricDenPoly_eval_node _ _ (Finset.mem_univ k₀)]
        refine mul_ne_zero (mul_ne_zero (hwz k₀.1 k₀.2) (sub_ne_zero.mpr (hσ k₀.1 k₀.2).symm))
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
        exact sub_ne_zero.mpr fun heq ↦ hdup k (Finset.mem_erase.mp hk).1 heq.symm
      exact iff_of_false hLHS hRHS
  · have hu_not : u ∉ (σ ∘ e) '' ↑(Finset.univ : Finset ↥s) := by
      rintro ⟨k, -, hk⟩
      exact hu_mem ⟨k, hk.symm⟩
    rw [aaaiCayley_eq_mobiusTransform, ← hmul]
    exact barycentric_clearedDenomPoly_mobiusTransform_eq_zero_iff hdet hσ_den hs_mob hu_den
      fun k hk ↦ hu_not ⟨k, Finset.mem_univ k, hk.symm⟩

/-- Cayley--Möbius pole correspondence (pullback form): pulling weights back via
`w_σ j = w_z j * (1 - σ j)` preserves active support and matches roots on `closedBall 0 1 \ {1}`
and `sphere 0 1 \ {1}` with `AaaiBadPole M false` and `AaaiBadPole M true`. -/
theorem aaai_cayley_pole_correspondence_pullback {M : ℝ} (hM : 0 < M) {m : ℕ}
    {σ s_z w_z : Fin m → ℂ} (hσ : ∀ j ∈ activeSupport w_z, σ j ≠ 1)
    (hs : ∀ j ∈ activeSupport w_z, s_z j = aaaiCayley M (σ j)) :
    let w_σ : Fin m → ℂ := fun j ↦ w_z j * (1 - σ j)
    activeSupport w_σ = activeSupport w_z ∧
      ((∃ u ∈ closedBall (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w_σ) σ w_σ).eval u = 0) ↔
        AaaiBadPole M false s_z w_z) ∧
      ((∃ u ∈ sphere (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w_σ) σ w_σ).eval u = 0) ↔
        AaaiBadPole M true s_z w_z) := by
  intro w_σ
  have hsupp : activeSupport w_σ = activeSupport w_z := activeSupport_mul_one_sub hσ
  have hwz : ∀ j ∈ activeSupport w_z, w_z j ≠ 0 := fun _ hj ↦ mem_activeSupport.mp hj
  refine ⟨hsupp, ?_, ?_⟩
  · rw [aaaiBadPole_false_iff, hsupp]
    constructor
    · rintro ⟨u, hu, hev⟩
      refine ⟨aaaiCayley M u, (bijOn_aaaiCayley_closedBall_diff_one hM).mapsTo hu, ?_⟩
      exact (eval_barycentricDenPoly_aaaiCayley_eq_zero_iff hM hwz hσ hs hu.2).mpr hev
    · rintro ⟨z, hz, hev⟩
      obtain ⟨u, hu, rfl⟩ := (bijOn_aaaiCayley_closedBall_diff_one hM).surjOn hz
      exact ⟨u, hu, (eval_barycentricDenPoly_aaaiCayley_eq_zero_iff hM hwz hσ hs hu.2).mp hev⟩
  · rw [aaaiBadPole_true_iff, hsupp]
    constructor
    · rintro ⟨u, hu, hev⟩
      refine ⟨aaaiCayley M u, (bijOn_aaaiCayley_sphere_diff_one hM).mapsTo hu, ?_⟩
      exact (eval_barycentricDenPoly_aaaiCayley_eq_zero_iff hM hwz hσ hs hu.2).mpr hev
    · rintro ⟨z, hz, hev⟩
      obtain ⟨u, hu, rfl⟩ := (bijOn_aaaiCayley_sphere_diff_one hM).surjOn hz
      exact ⟨u, hu, (eval_barycentricDenPoly_aaaiCayley_eq_zero_iff hM hwz hσ hs hu.2).mp hev⟩

/-- Cayley--Möbius pole correspondence (pushforward form): given circle weights `w` with
`σ j ≠ 1` on `activeSupport w`, `s_z j = aaaiCayley M (σ j)`, and `v_z j = w j / (1 - σ j)`,
`activeSupport v_z = activeSupport w` and roots on `closedBall 0 1 \ {1}` (resp.
`sphere 0 1 \ {1}`) match `AaaiBadPole M false s_z v_z` (resp. `AaaiBadPole M true s_z v_z`). -/
theorem aaai_cayley_pole_correspondence {M : ℝ} (hM : 0 < M) {m : ℕ}
    {σ s_z w : Fin m → ℂ} (hσ : ∀ j ∈ activeSupport w, σ j ≠ 1)
    (hs : ∀ j ∈ activeSupport w, s_z j = aaaiCayley M (σ j)) :
    let v_z : Fin m → ℂ := fun j ↦ w j / (1 - σ j)
    activeSupport v_z = activeSupport w ∧
      ((∃ u ∈ closedBall (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w) σ w).eval u = 0) ↔
        AaaiBadPole M false s_z v_z) ∧
      ((∃ u ∈ sphere (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w) σ w).eval u = 0) ↔
        AaaiBadPole M true s_z v_z) := by
  intro v_z
  have hsupp : activeSupport v_z = activeSupport w := activeSupport_div_one_sub hσ
  have hσ' : ∀ j ∈ activeSupport v_z, σ j ≠ 1 := fun j hj ↦ hσ j (hsupp ▸ hj)
  have hs' : ∀ j ∈ activeSupport v_z, s_z j = aaaiCayley M (σ j) := fun j hj ↦ hs j (hsupp ▸ hj)
  have hpull := aaai_cayley_pole_correspondence_pullback hM hσ' hs'
  have hw_eq : barycentricDenPoly (activeSupport (fun j ↦ v_z j * (1 - σ j))) σ
      (fun j ↦ v_z j * (1 - σ j)) = barycentricDenPoly (activeSupport w) σ w := by
    rw [hpull.1, hsupp, barycentricDenPoly_def, barycentricDenPoly_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : 1 - σ j ≠ 0 := sub_ne_zero.mpr (hσ j hj).symm
    dsimp only [v_z]
    rw [div_mul_cancel₀ _ h1]
  have h1 := hpull.2.1
  have h2 := hpull.2.2
  rw [hw_eq] at h1 h2
  exact ⟨hsupp, h1, h2⟩

/-- Scaled `(s_z j + M)` pushforward form of the Cayley--Möbius pole correspondence. -/
theorem aaai_cayley_pole_correspondence_add_scale {M : ℝ} (hM : 0 < M) {m : ℕ}
    {σ s_z w : Fin m → ℂ} (hσ : ∀ j ∈ activeSupport w, σ j ≠ 1)
    (hs : ∀ j ∈ activeSupport w, s_z j = aaaiCayley M (σ j)) :
    let v_z : Fin m → ℂ := fun j ↦ w j * (s_z j + (M : ℂ))
    activeSupport v_z = activeSupport w ∧
      ((∃ u ∈ closedBall (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w) σ w).eval u = 0) ↔
        AaaiBadPole M false s_z v_z) ∧
      ((∃ u ∈ sphere (0 : ℂ) 1 \ {1},
          (barycentricDenPoly (activeSupport w) σ w).eval u = 0) ↔
        AaaiBadPole M true s_z v_z) := by
  intro v_z
  have h2M : (2 : ℂ) * (M : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hM.ne')
  let u_z : Fin m → ℂ := fun j ↦ w j / (1 - σ j)
  have hrel : ∀ j ∈ activeSupport w, v_z j = (2 * (M : ℂ)) * u_z j := fun j hj ↦ by
    have h1 : 1 - σ j ≠ 0 := sub_ne_zero.mpr (hσ j hj).symm
    dsimp only [v_z, u_z]
    rw [hs j hj, aaaiCayley_apply]
    field_simp [h1]
    ring
  have hsupp : activeSupport v_z = activeSupport w := by
    ext j
    simp only [mem_activeSupport]
    constructor
    · intro hv hw0
      apply hv
      dsimp only [v_z]
      rw [hw0, zero_mul]
    · intro hw0
      rw [hrel j (mem_activeSupport.mpr hw0)]
      exact mul_ne_zero h2M
        (div_ne_zero hw0 (sub_ne_zero.mpr (hσ j (mem_activeSupport.mpr hw0)).symm))
  have hden : barycentricDenPoly (activeSupport v_z) s_z v_z =
      Polynomial.C (2 * (M : ℂ)) * barycentricDenPoly (activeSupport u_z) s_z u_z := by
    have hsu : activeSupport u_z = activeSupport w := activeSupport_div_one_sub hσ
    rw [hsupp, hsu, barycentricDenPoly_def, barycentricDenPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hrel j hj, map_mul, mul_assoc]
  have hcorr := aaai_cayley_pole_correspondence hM hσ hs
  have hu_eq : (fun j ↦ w j / (1 - σ j)) = u_z := rfl
  refine ⟨hsupp, ?_, ?_⟩
  · rw [hcorr.2.1, aaaiBadPole_false_iff, aaaiBadPole_false_iff, hu_eq, hden]
    simp [h2M]
  · rw [hcorr.2.2, aaaiBadPole_true_iff, aaaiBadPole_true_iff, hu_eq, hden]
    simp [h2M]

/-- **Undetected `z = -M` pole & `prz` degree drop**: when `z_s j + M ≠ 0` and
`σ j = aaaiCayleyInv M (z_s j)` with `v_z j = w j * (z_s j + M)`, `z = -M` lies in the open
left half-plane and is a pole of `(z_s, v_z)` iff `∑ j, w j = 0`, which holds iff
`barycentricDenPoly univ σ w` drops degree below `m - 1` (`m ≥ 2`), connecting directly to the
infinite limit of `barycentricPolyQuot Finset.univ σ w g`. -/
theorem aaai_undetected_neg_scale_pole_and_degree_drop {M : ℝ} (hM : 0 < M) {m : ℕ}
    {z_s w : Fin m → ℂ} (hzs : ∀ j, z_s j + (M : ℂ) ≠ 0) :
    let σ := fun j ↦ aaaiCayleyInv M (z_s j)
    let v_z := fun j ↦ w j * (z_s j + (M : ℂ))
    (-(M : ℂ)).re < 0 ∧
      ((barycentricDenPoly Finset.univ z_s v_z).eval (-(M : ℂ)) = 0 ↔ ∑ j : Fin m, w j = 0) ∧
      (∑ j : Fin m, w j = 0 ↔ (barycentricDenPoly Finset.univ σ w).coeff (m - 1) = 0) ∧
      (2 ≤ m →
        (∑ j : Fin m, w j = 0 ↔ (barycentricDenPoly Finset.univ σ w).natDegree < m - 1)) ∧
      (∀ g : Fin m → ℂ,
        barycentricPolyQuot Finset.univ z_s v_z g (-(M : ℂ)) =
          (∑ j : Fin m, w j * g j) / ∑ j : Fin m, w j) ∧
      (∑ j : Fin m, w j ≠ 0 → ∀ g : Fin m → ℂ,
        Tendsto (barycentricPolyQuot Finset.univ σ w g) (Bornology.cobounded ℂ)
          (𝓝 (barycentricPolyQuot Finset.univ z_s v_z g (-(M : ℂ))))) := by
  intro σ v_z
  have hnot : -(M : ℂ) ∉ z_s '' ↑(Finset.univ : Finset (Fin m)) := by
    rintro ⟨j, -, hEq⟩
    exact hzs j (by rw [hEq, neg_add_cancel])
  have hden_eval :
      barycentricDen Finset.univ z_s v_z (-(M : ℂ)) = -∑ j : Fin m, w j := by
    rw [barycentricDen_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzj := hzs j
    have hsub : -(M : ℂ) - z_s j = -(z_s j + (M : ℂ)) := by ring
    dsimp only [v_z]
    rw [hsub, div_neg, mul_div_cancel_right₀ _ hzj]
  have hcoeff : (barycentricDenPoly Finset.univ σ w).coeff (m - 1) = ∑ j : Fin m, w j := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      barycentricDenPoly_coeff_card_sub_one Finset.univ σ w
  have hdeg_le : (barycentricDenPoly Finset.univ σ w).natDegree ≤ m - 1 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      barycentricDenPoly_natDegree_le Finset.univ σ w
  have hz_pole : ∀ g : Fin m → ℂ,
      barycentricPolyQuot Finset.univ z_s v_z g (-(M : ℂ)) =
        (∑ j : Fin m, w j * g j) / ∑ j : Fin m, w j := fun g ↦ by
    have h := barycentric_eval_mobiusTransform_pole (c := (1 : ℂ)) (d := (M : ℂ)) one_ne_zero
      (σ := z_s) (w := w) (f := g) (fun j ↦ by simpa using hzs j)
    simpa [v_z] using h
  refine ⟨by simpa using hM, ?_, ?_, ?_, hz_pole, ?_⟩
  · rw [barycentricDenPoly_eval_eq_zero_iff v_z hnot, hden_eval, neg_eq_zero]
  · rw [hcoeff]
  · intro hm
    rw [← hcoeff]
    constructor
    · intro hc
      rcases eq_or_ne (barycentricDenPoly Finset.univ σ w) 0 with h0 | hne
      · rw [h0, Polynomial.natDegree_zero]; omega
      · refine lt_of_le_of_ne hdeg_le fun hnd ↦ ?_
        have hlc : (barycentricDenPoly Finset.univ σ w).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hnd, hc]
        exact hne (Polynomial.leadingCoeff_eq_zero.mp hlc)
    · intro hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  · intro hw g
    simpa [v_z] using
      tendsto_barycentric_eval_cobounded_eq_mobiusTransform_pole (c := (1 : ℂ)) (d := (M : ℂ))
        one_ne_zero (σ := z_s) (w := w) (f := g) σ (fun j ↦ by simpa using hzs j) hw

/-- **`aaai` shell theorem**: any `AaazReachable` state for `g w = f (aaaiCayley M w)`
transplants via `r_z z = r_w (aaaiCayleyInv M z)` to an imaginary-axis interpolant preserving
sample-grid errors, right-half-plane analyticity (`mero = false`) together with `±I` real-axis
rotations, and imaginary-axis analyticity (`mero = true`). -/
theorem aaaiReachable_transplant {M : ℝ} (hM : 0 < M) {f g : ℂ → ℂ}
    (hfg : ∀ w ∈ Metric.sphere (0 : ℂ) 1 \ {1}, g w = f (aaaiCayley M w))
    {mero : Bool} {deg : ℕ} {tol : ℝ} {n : ℕ} {θ : Fin (n + 1) → ℝ}
    {n0 : ℕ} {θ0 : Fin (n0 + 1) → ℝ} {w0 : Fin (n0 + 1) → ℂ} {err0 : ℝ}
    (hreach : AaazReachable g mero deg tol n θ n0 θ0 w0 err0) :
    let r_w := barycentricReval (activeSupport w0) (circleNode θ0) w0 (g ∘ circleNode θ0)
    let r_z : ℂ → ℂ := fun z ↦ r_w (aaaiCayleyInv M z)
    w0 ≠ 0 ∧ (activeSupport w0).Nonempty ∧
      (∀ j : Fin (n0 + 1), w0 j ≠ 0 → circleNode θ0 j ≠ 1 →
        (aaaiCayley M (circleNode θ0 j)).re = 0 ∧
          r_z (aaaiCayley M (circleNode θ0 j)) = f (aaaiCayley M (circleNode θ0 j))) ∧
      (∀ ik : Fin (n + 1) × Fin (aaaxSamplePerInterval (n + 1)),
        let u := circleSampleGrid θ (aaaxSamplePerInterval (n + 1)) ik
        u ≠ 1 →
          (aaaiCayley M u).re = 0 ∧
            ‖f (aaaiCayley M u) - r_z (aaaiCayley M u)‖ = ‖g u - r_w u‖) ∧
      (mero = false →
        AnalyticOnNhd ℂ r_z {z : ℂ | 0 ≤ z.re} ∧
          AnalyticOnNhd ℂ (fun z ↦ r_z ((-Complex.I) * z)) {z : ℂ | 0 ≤ z.im} ∧
          AnalyticOnNhd ℂ (fun z ↦ r_z (Complex.I * z)) {z : ℂ | z.im ≤ 0}) ∧
      (mero = true → AnalyticOnNhd ℂ r_z {z : ℂ | z.re = 0}) := by
  intro r_w r_z
  rcases hreach.invariant with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hw0, hsupp0, heval0, _, han, _⟩
  refine ⟨hw0, hsupp0, ?_, ?_, ?_, ?_⟩
  · intro j hwj hj1
    have huS : circleNode θ0 j ∈ sphere (0 : ℂ) 1 \ {1} := ⟨circleNode_mem_sphere θ0 j, hj1⟩
    have hre : (aaaiCayley M (circleNode θ0 j)).re = 0 :=
      (bijOn_aaaiCayley_sphere_diff_one hM).mapsTo huS
    have hinv : aaaiCayleyInv M (aaaiCayley M (circleNode θ0 j)) = circleNode θ0 j :=
      aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr hj1.symm)
    refine ⟨hre, ?_⟩
    dsimp only [r_z, r_w]
    rw [hinv, heval0 j hwj, hfg _ huS]
  · intro ik u hu1
    have huS : u ∈ sphere (0 : ℂ) 1 \ {1} := ⟨circleSampleGrid_mem_sphere θ _ ik, hu1⟩
    have hre : (aaaiCayley M u).re = 0 := (bijOn_aaaiCayley_sphere_diff_one hM).mapsTo huS
    have hinv : aaaiCayleyInv M (aaaiCayley M u) = u :=
      aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr hu1.symm)
    refine ⟨hre, ?_⟩
    dsimp only [r_z]
    rw [hinv, hfg _ huS]
  · intro hm
    subst hm
    simp only [Bool.false_eq_true, ↓reduceIte] at han
    rcases han with ⟨⟨U, -, hUs, hUa⟩, _⟩
    have hrhp : AnalyticOnNhd ℂ r_z {z : ℂ | 0 ≤ z.re} := fun z hz ↦
      (hUa _ (hUs (aaaiCayleyInv_mem_closedBall_of_re_nonneg hM hz))).comp
        (analyticOnNhd_aaaiCayleyInv_closedRightHalfPlane hM z hz)
    refine ⟨hrhp, ?_, ?_⟩
    · intro z hz
      have hre : 0 ≤ ((-Complex.I) * z).re := by simpa using hz
      exact (hrhp _ hre).comp (analyticAt_const.mul analyticAt_id)
    · intro z hz
      have hre : 0 ≤ (Complex.I * z).re := by simpa using hz
      exact (hrhp _ hre).comp (analyticAt_const.mul analyticAt_id)
  · intro hm
    subst hm
    simp only [↓reduceIte] at han
    rcases han with ⟨⟨U, -, hUs, hUa⟩, _⟩
    intro z (hz : z.re = 0)
    have hz_eq : z = ((z.im : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simpa using hz) (by simp)
    have hnorm : aaaiCayleyInv M z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, hz_eq]
      exact (norm_aaaiCayleyInv_mul_I hM z.im).1
    exact (hUa _ (hUs hnorm)).comp
      (analyticOnNhd_aaaiCayleyInv_closedRightHalfPlane hM z (le_of_eq hz.symm))

/-- Concrete `aaai` non-vacuity witness using `aaaiDefaultScale` (`M = 1.207`) and
`aaazReachable_step_save_witness`. -/
theorem aaaiReachable_witness (mero : Bool) :
    let M : ℝ := aaaiDefaultScale
    let g : ℂ → ℂ := fun w ↦ (4 / 5 : ℂ) * w + (1 / 5 : ℂ) * w ^ 3
    let f : ℂ → ℂ := fun z ↦ g (aaaiCayleyInv M z)
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let w := aaazWeights g circleInitAngles
    ∃ θ' : Fin 3 → ℝ,
      let r_w := barycentricReval (activeSupport w) (circleNode circleInitAngles) w
        (g ∘ circleNode circleInitAngles)
      let r_z : ℂ → ℂ := fun z ↦ r_w (aaaiCayleyInv M z)
      AaazReachable g mero 10 tol 2 θ' 1 circleInitAngles w (aaazStepError g circleInitAngles) ∧
        (∀ z : ℂ, r_z z = aaaiCayleyInv M z) ∧
        r_z 0 = f 0 ∧
        (mero = false →
          AnalyticOnNhd ℂ r_z {z : ℂ | 0 ≤ z.re} ∧
            AnalyticOnNhd ℂ (fun z ↦ r_z ((-Complex.I) * z)) {z : ℂ | 0 ≤ z.im} ∧
            AnalyticOnNhd ℂ (fun z ↦ r_z (Complex.I * z)) {z : ℂ | z.im ≤ 0}) ∧
        (mero = true → AnalyticOnNhd ℂ r_z {z : ℂ | z.re = 0}) := by
  intro M g f tol w
  have hM : 0 < M := aaaiDefaultScale_pos_and_ne_one.1
  have hfg : ∀ u ∈ sphere (0 : ℂ) 1 \ {1}, g u = f (aaaiCayley M u) := by
    intro u hu
    dsimp only [f]
    rw [aaaiCayleyInv_aaaiCayley hM.ne' (sub_ne_zero.mpr (Ne.symm hu.2))]
  obtain ⟨hsym, hw0, _, hrw, _, _, _, θ', hreach⟩ := aaazReachable_step_save_witness mero
  have htrans := aaaiReachable_transplant hM hfg hreach
  rcases htrans with ⟨_, _, hinterp, _, han_false, han_true⟩
  refine ⟨θ', hreach, fun z ↦ hrw _, ?_, han_false, han_true⟩
  have hc1 : circleNode circleInitAngles 1 = -1 := by
    rw [circleNode_circleInitAngles_eq, circleInitNodes_def]; rfl
  have hw1 : w 1 ≠ 0 := by
    dsimp only [w]
    rw [hsym]
    exact neg_ne_zero.mpr hw0
  have h1ne : circleNode circleInitAngles 1 ≠ 1 := by rw [hc1]; norm_num
  have hi := (hinterp 1 hw1 h1ne).2
  rwa [hc1, aaaiCayley_neg_one] at hi

end AaaiShell

/-! ### 2. Semi-Infinite Half-Line `[0, ∞)` Transplant -/

section HalfLineTransplant

/-- **Half-line `[0, ∞)` transplant theorem**: any `AaaxReachable` state for
`g x = f (intervalToHalfLine x)` on `[-1, 1)` transplants via `r_s t = r_x (halfLineToInterval t)`
to a real-analytic approximant on `[0, ∞)` preserving nodal interpolation and sample errors. -/
theorem aaaxReachable_halfLine_transplant {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ico (-1 : ℝ) 1, g x = f (intervalToHalfLine x))
    {deg : ℕ} {tol : ℝ} {N : ℕ} {s : Fin (N + 1) → ℝ}
    {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
    (hreach : AaaxReachable g deg tol N s N0 s0 w0 err0) :
    let r_x := barycentricReval (activeSupport w0) s0 w0 (g ∘ s0)
    let r_s : ℝ → ℝ := fun t ↦ r_x (halfLineToInterval t)
    w0 ≠ 0 ∧ (activeSupport w0).Nonempty ∧
      ContinuousOn r_s (Set.Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ r_s t) ∧
      (∀ j : Fin (N0 + 1), w0 j ≠ 0 → s0 j < 1 →
        0 ≤ intervalToHalfLine (s0 j) ∧
          r_s (intervalToHalfLine (s0 j)) = f (intervalToHalfLine (s0 j))) ∧
      (∀ ik : Fin N × Fin (aaaxSamplePerInterval (N + 1)),
        let x := intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ik
        0 ≤ intervalToHalfLine x ∧
          |f (intervalToHalfLine x) - r_s (intervalToHalfLine x)| = |g x - r_x x|) := by
  intro r_x r_s
  rcases hreach.invariant with
    ⟨_, _, _, hs, _, _, _, hs0, _, _, _, hw0, han, _, heval, _⟩
  have hsupp : (activeSupport w0).Nonempty := activeSupport_nonempty_of_ne_zero hw0
  have han_s : ∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ r_s t := fun t ht ↦ by
    have ht_map : halfLineToInterval t ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.Ico_subset_Icc_self (bijOn_halfLineToInterval.mapsTo ht)
    have hhalf_an : AnalyticAt ℝ halfLineToInterval t := by
      rw [halfLineToInterval_def]
      exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
        (by linarith)
    exact (han _ ht_map).comp hhalf_an
  refine ⟨hw0, hsupp, fun t ht ↦ (han_s t ht).continuousAt.continuousWithinAt, han_s, ?_, ?_⟩
  · intro j hwj hjlt
    have hj_mem : s0 j ∈ Set.Ico (-1 : ℝ) 1 :=
      ⟨(hs0.isIntervalSubdivision.mem_Icc j).1, hjlt⟩
    refine ⟨bijOn_intervalToHalfLine.mapsTo hj_mem, ?_⟩
    dsimp only [r_s, r_x]
    rw [halfLineToInterval_intervalToHalfLine hjlt.ne, heval j hwj, hfg _ hj_mem]
  · intro ik x
    have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := intervalSampleGrid_mem_Ioo hs _ ik
    have hx_Ico : x ∈ Set.Ico (-1 : ℝ) 1 := ⟨hx_Ioo.1.le, hx_Ioo.2⟩
    refine ⟨bijOn_intervalToHalfLine.mapsTo hx_Ico, ?_⟩
    dsimp only [r_s]
    rw [halfLineToInterval_intervalToHalfLine hx_Ioo.2.ne, hfg _ hx_Ico]

/-- Concrete non-vacuity witness for `aaaxReachable_halfLine_transplant` with
`f t = halfLineToInterval t` and `g = id`. -/
theorem aaaxReachable_halfLine_witness :
    let f : ℝ → ℝ := halfLineToInterval
    let g : ℝ → ℝ := id
    let tol : ℝ := (10 : ℝ) ^ (-13 : ℤ)
    let r_x := barycentricReval (activeSupport initWeights) initSupport initWeights
      (g ∘ initSupport)
    let r_s : ℝ → ℝ := fun t ↦ r_x (halfLineToInterval t)
    AaaxReachable g 10 tol 1 initSupport 1 initSupport initWeights (aaaxInitStd g) ∧
      ContinuousOn r_s (Set.Ici (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ r_s t) ∧
      r_s (intervalToHalfLine (initSupport 0)) = f (intervalToHalfLine (initSupport 0)) := by
  intro f g tol r_x r_s
  have hmean_abs : |aaaxInitMean g| ≤ 1 := by
    rw [aaaxInitMean_def, abs_div, show |(12 : ℝ)| = 12 by norm_num, div_le_one (by norm_num)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r : Fin 2 ⊕ (Fin 1 × Fin 10), |g (aaaxInitGrid r)| ≤ (1 : ℝ) := fun r ↦
      abs_le.mpr (aaaxInitGrid_mem_Icc r)
    calc ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), |g (aaaxInitGrid r)|
        ≤ ∑ _r : Fin 2 ⊕ (Fin 1 × Fin 10), (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hterm r
      _ = 12 := by simp
  have hstd_gt : 1 / 3 < aaaxInitStd g := by
    have htwo : (2 : ℝ) ≤
        ∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (g (aaaxInitGrid r) - aaaxInitMean g) ^ 2 := by
      have hl := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun r : Fin 2 ⊕ (Fin 1 × Fin 10) ↦ (g (aaaxInitGrid r) - aaaxInitMean g) ^ 2)
        (Finset.subset_univ ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ (Fin 1 × Fin 10))))
        fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair (by decide)] at hl
      have h0 : g (aaaxInitGrid (Sum.inl 0)) = -1 := by simp [g, aaaxInitGrid_def, initSupport_def]
      have h1 : g (aaaxInitGrid (Sum.inl 1)) = 1 := by simp [g, aaaxInitGrid_def, initSupport_def]
      rw [h0, h1] at hl
      nlinarith [sq_nonneg (aaaxInitMean g)]
    have hlt : (1 / 3 : ℝ) ^ 2 < 2 / 11 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), aaaxInitStd_def]
    exact Real.sqrt_lt_sqrt (by norm_num) (lt_of_lt_of_le hlt (by linarith))
  have hnot : ¬ AaaxEarlyExit 10 tol g := by
    rw [aaaxEarlyExit_iff]
    push Not
    refine ⟨by decide, by linarith, ?_⟩
    have htol_le : tol * |aaaxInitMean g| ≤ 1 / 3 := by
      have htol_pos : 0 ≤ tol := by norm_num [tol]
      calc tol * |aaaxInitMean g| ≤ tol * 1 := mul_le_mul_of_nonneg_left hmean_abs htol_pos
        _ ≤ 1 / 3 := by norm_num [tol]
    exact lt_of_le_of_lt htol_le hstd_gt
  have hreach := AaaxReachable.init hnot
  have htrans := aaaxReachable_halfLine_transplant
    (fun x hx ↦ by
      dsimp only [f, g]
      exact (halfLineToInterval_intervalToHalfLine hx.2.ne).symm)
    hreach
  rcases htrans with ⟨_, _, hcont, han, hinterp, _⟩
  refine ⟨hreach, hcont, han, (hinterp 0 (by simp [initWeights_def]) ?_).2⟩
  rw [initSupport_def]
  norm_num

end HalfLineTransplant

end Papers.arxiv_2305_03677
