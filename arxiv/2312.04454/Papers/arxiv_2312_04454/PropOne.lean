module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PeriodicScale
public import Papers.arxiv_2312_04454.SignChange
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 1 and Macroscopic Block Oscillation Helpers (Section 5)

Formalization of Proposition 1 (`prop1`, `main.tex:329-406`), discrete Parseval bounds on `D`-th
roots of unity (`sum_norm_sq_eUnit_block`, `sum_im_sq_eUnit_block_le`), aligned block geometric
series identities (`geom_block_eval_eq`, `prop1BlockEnd`), and intermediate-value oscillation
transfer (`oscillatesOn_of_alt_bounds`, `exists_gt_trigZeroCount_of_pm_structure`) for Benjamin
Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under
standard Lean axioms and `Fourier.sahasrabudhe_boundedComplexity`.

## Main declarations

- `prop1`: Proposition 1 (`main.tex:329-406`), establishing linear-amplitude oscillations `±c₀ N`
  on `[0, 1]` near a root-of-unity angle `m / D` via `signchange` and pole avoidance.
- `exists_gt_trigZeroCount_of_pm_structure`: shared contradiction deduction from `structurelem` and
  `prop1` when macroscopic blocks satisfy a uniform ±-coefficient sign/amplitude ratio.
- `infinite_le_of_not_eventually_lt`, `exists_le_of_sInf_le`: filter/sInf extraction helpers.

## Source correspondence

- `main.tex:329-406`: Proposition 1 and its proof.
- `main.tex:310-371, 445-456`: shared Proposition 1 contradiction kernel used for even and odd
  degrees.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

private lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (x : ℂ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := map_sum (Polynomial.evalRingHom x) f s

private lemma continuous_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma summation_by_parts_fin :
    ∀ (m : ℕ) (B : Fin (m + 1) → ℂ) (E : Fin (m + 2) → ℂ),
      ∑ j : Fin (m + 1), B j * (E j.succ - E j.castSucc) =
        (-B 0) * E 0 +
          ∑ j : Fin m, (B ⟨j.val, by omega⟩ - B ⟨j.val + 1, by omega⟩) *
            E ⟨j.val + 1, by omega⟩ +
          B ⟨m, Nat.lt_succ_self m⟩ * E ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
  | 0, B, E => by simp; ring
  | m + 1, B, E => by
    have ih := summation_by_parts_fin m (fun j ↦ B j.castSucc) (fun i ↦ E i.castSucc)
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∑ j : Fin (m + 1), B j.castSucc * (E j.succ.castSucc - E j.castSucc.castSucc) =
        (-B 0) * E 0 + ∑ j : Fin m,
          (B ⟨j.val, by omega⟩ - B ⟨j.val + 1, by omega⟩) * E ⟨j.val + 1, by omega⟩ +
          B ⟨m, by omega⟩ * E ⟨m + 1, by omega⟩ := by simpa [Fin.castSucc_succ] using ih
    have hsum_succ : ∑ j : Fin (m + 1),
          (B ⟨j.val, by omega⟩ - B ⟨j.val + 1, by omega⟩) * E ⟨j.val + 1, by omega⟩ =
        (∑ j : Fin m, (B ⟨j.val, by omega⟩ - B ⟨j.val + 1, by omega⟩) *
            E ⟨j.val + 1, by omega⟩) +
          (B ⟨m, by omega⟩ - B ⟨m + 1, by omega⟩) * E ⟨m + 1, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hcast_eq : ∀ j : Fin (m + 1), E j.castSucc.succ = E j.succ.castSucc := fun _ ↦ rfl
    simp_rw [hcast_eq]; rw [hsplit, hsum_succ]
    change _ + B ⟨m + 1, by omega⟩ * (E ⟨m + 2, by omega⟩ - E ⟨m + 1, by omega⟩) = _; ring

private lemma sin_nat_mul_pi_add (m : ℕ) (x : ℝ) :
    Real.sin (Real.pi * (m : ℝ) + x) = (-1 : ℝ) ^ m * Real.sin x := by
  rw [Real.sin_add, show Real.pi * (m : ℝ) = (m : ℝ) * Real.pi by ring,
    Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring

private lemma eUnit_neg_nat_div_two (m : ℕ) :
    eUnit (-(m : ℝ) / 2) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
  rw [eUnit_apply, show 2 * (Real.pi : ℂ) * ((-(m : ℝ) / 2 : ℝ) : ℂ) * Complex.I =
    ((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_nat_mul_pi,
    Real.sin_nat_mul_pi]; simp

private lemma exists_alt_pos_seq {H : ℝ → ℝ} {η s : ℝ} (hη : 0 < η) (hs : s = 1 ∨ s = -1)
    (hosc : ∀ M : ℝ, ∃ u₁ u₂ : ℝ, M < u₁ ∧ M < u₂ ∧ η ≤ H u₁ ∧ H u₂ ≤ -η) :
    ∀ K : ℕ, ∃ u : Fin K → ℝ, StrictMono u ∧ (∀ i, 0 < u i) ∧
      ∀ i : Fin K, (Even i.val → s * H (u i) ≤ -η) ∧ (Odd i.val → η ≤ s * H (u i))
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | K + 1 => by
    rcases exists_alt_pos_seq hη hs hosc K with ⟨u, hu_mono, hu_pos, hu_alt⟩
    let M : ℝ := if hK : K = 0 then 0 else u ⟨K - 1, by omega⟩
    rcases hosc M with ⟨u₁, u₂, hu₁M, hu₂M, hu₁H, hu₂H⟩
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; split_ifs <;> [exact le_rfl; exact (hu_pos _).le]
    have hex_last : ∃ uLast, M < uLast ∧
        (Even K → s * H uLast ≤ -η) ∧ (Odd K → η ≤ s * H uLast) := by
      rcases Nat.even_or_odd K with hK | hK <;> rcases hs with rfl | rfl
      · exact ⟨u₂, hu₂M, fun _ ↦ by linarith, fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hK)⟩
      · exact ⟨u₁, hu₁M, fun _ ↦ by linarith, fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hK)⟩
      · exact ⟨u₁, hu₁M, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hK), fun _ ↦ by linarith⟩
      · exact ⟨u₂, hu₂M, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hK), fun _ ↦ by linarith⟩
    rcases hex_last with ⟨uLast, huLast_gt, huLast_alt⟩
    let u' : Fin (K + 1) → ℝ := fun i ↦ if hi : i.val < K then u ⟨i.val, hi⟩ else uLast
    have huLast_lt : ∀ i : Fin K, u i < uLast := fun i ↦
      lt_of_le_of_lt (by
        have hK0 : K ≠ 0 := Nat.ne_zero_of_lt i.isLt
        dsimp only [M]; rw [dite_eq_right hK0]
        exact hu_mono.monotone (Fin.le_def.mpr (by dsimp; omega))) huLast_gt
    refine ⟨u', fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi₂ : i₂.val < K
      · have hi₁ : i₁.val < K := lt_trans hlt hi₂
        simp only [u', hi₁, hi₂, ↓reduceDIte]; exact hu_mono (Fin.lt_def.mpr hlt)
      · have hi₁ : i₁.val < K := by omega
        simp only [u', hi₁, hi₂, ↓reduceDIte]; exact huLast_lt ⟨i₁.val, hi₁⟩
    · by_cases hi : i.val < K
      · simp only [u', hi, ↓reduceDIte]; exact hu_pos ⟨i.val, hi⟩
      · simp only [u', hi, ↓reduceDIte]; exact lt_of_le_of_lt hM_nn huLast_gt
    · by_cases hi : i.val < K
      · simp only [u', hi, ↓reduceDIte]; exact hu_alt ⟨i.val, hi⟩
      · have hK : i.val = K := by omega
        simp only [u', hK, lt_self_iff_false, ↓reduceDIte]; exact huLast_alt

private lemma sum_eUnit_div_eq (D : ℕ) (hD : 1 ≤ D) (a : ℤ) :
    ∑ r ∈ Finset.range D, eUnit ((a : ℝ) * (r : ℝ) / (D : ℝ)) =
      if (D : ℤ) ∣ a then (D : ℂ) else 0 := by
  let ζ : ℂ := eUnit ((a : ℝ) / (D : ℝ))
  have hpow : ∀ r : ℕ, eUnit ((a : ℝ) * (r : ℝ) / (D : ℝ)) = ζ ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ, show (a : ℝ) * ((r : ℝ) + 1) / (D : ℝ) =
        (a : ℝ) * (r : ℝ) / (D : ℝ) + (a : ℝ) / (D : ℝ) by ring, eUnit_add, ih, pow_succ]
  simp_rw [hpow]
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show (((D : ℤ) * q : ℤ) : ℝ) / (D : ℝ) = (q : ℝ) by push_cast; field_simp, eUnit_int]
    simp [hζ]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      apply hdvd; dsimp only [ζ] at h1
      rw [eUnit_apply, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨k, hk⟩
      have him := congrArg Complex.im hk
      rw [show 2 * (Real.pi : ℂ) * (((a : ℝ) / (D : ℝ) : ℝ) : ℂ) * Complex.I =
          (((2 * Real.pi * ((a : ℝ) / (D : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re,
        show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_im, Complex.ofReal_re] at him
      have hreal : (a : ℝ) / (D : ℝ) = (k : ℝ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
      exact ⟨k, by exact_mod_cast ((div_eq_iff hDne).mp hreal).trans (mul_comm _ _)⟩
    have hζ_pow : ζ ^ D = 1 := by
      rw [← hpow D, show (a : ℝ) * (D : ℝ) / (D : ℝ) = (a : ℝ) by field_simp, eUnit_int]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hζ_pow, sub_self])).resolve_right
      (sub_ne_zero.mpr hζ_ne)

public section

/-- Largest multiple of `D` strictly below `⌈ρ j * N⌉₊` (or `0` when `j = 0`). -/
@[expose] noncomputable def prop1BlockEnd (D : ℕ) {l : ℕ} (ρ : Fin (l + 1) → ℝ)
    (N : ℕ) (j : Fin (l + 1)) : ℕ :=
  if j.val = 0 then 0 else ((⌈ρ j * (N : ℝ)⌉₊ - 1) / D) * D

theorem prop1BlockEnd_def (D : ℕ) {l : ℕ} (ρ : Fin (l + 1) → ℝ) (N : ℕ) (j : Fin (l + 1)) :
    prop1BlockEnd D ρ N j = if j.val = 0 then 0 else ((⌈ρ j * (N : ℝ)⌉₊ - 1) / D) * D := rfl

theorem prop1BlockEnd_dvd (D : ℕ) {l : ℕ} (ρ : Fin (l + 1) → ℝ)
    (N : ℕ) (j : Fin (l + 1)) : D ∣ prop1BlockEnd D ρ N j := by
  dsimp only [prop1BlockEnd]; split_ifs <;> [exact dvd_zero D; exact dvd_mul_left D _]

theorem prop1BlockEnd_le_floor {D l : ℕ} (ρ : Fin (l + 1) → ℝ)
    (N : ℕ) (j : Fin (l + 1)) : prop1BlockEnd D ρ N j ≤ ⌊ρ j * (N : ℝ)⌋₊ := by
  dsimp only [prop1BlockEnd]; split_ifs
  · exact Nat.zero_le _
  · refine (Nat.div_mul_le_self _ D).trans ?_
    rcases Nat.eq_zero_or_pos ⌈ρ j * (N : ℝ)⌉₊ with h0 | _
    · simp [h0]
    · have h1 : ((⌈ρ j * (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) < ρ j * (N : ℝ) := by
        by_contra hge; push Not at hge; exact absurd (Nat.ceil_le.mpr hge) (by omega)
      have h2 : ((⌈ρ j * (N : ℝ)⌉₊ - 1 : ℕ) : ℝ) < ((⌊ρ j * (N : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact h1.trans (Nat.lt_floor_add_one _)
      have h3 : ⌈ρ j * (N : ℝ)⌉₊ - 1 < ⌊ρ j * (N : ℝ)⌋₊ + 1 := by exact_mod_cast h2
      omega

theorem ceil_le_prop1BlockEnd_add {D l : ℕ} (hD : 1 ≤ D) {ρ : Fin (l + 1) → ℝ}
    (hρ0 : ρ 0 = 0) (N : ℕ) (j : Fin (l + 1)) : ⌈ρ j * (N : ℝ)⌉₊ ≤ prop1BlockEnd D ρ N j + D := by
  dsimp only [prop1BlockEnd]; split_ifs with hj0
  · have hj : j = 0 := Fin.ext hj0; subst hj; simp [hρ0]
  · have hdiv := Nat.div_add_mod (⌈ρ j * (N : ℝ)⌉₊ - 1) D
    have hmod := Nat.mod_lt (⌈ρ j * (N : ℝ)⌉₊ - 1) hD
    rw [mul_comm D] at hdiv; omega

theorem tendsto_prop1BlockEnd_div {D l : ℕ} (hD : 1 ≤ D) {ρ : Fin (l + 1) → ℝ}
    (hρ0 : ρ 0 = 0) (hρ_mono : StrictMono ρ) (j : Fin (l + 1)) :
    Filter.Tendsto (fun N : ℕ ↦ (prop1BlockEnd D ρ N j : ℝ) / (N : ℝ))
      Filter.atTop (nhds (ρ j)) := by
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0; subst hj
    simp only [prop1BlockEnd, Fin.val_zero, ↓reduceIte, Nat.cast_zero, zero_div, hρ0]
    exact tendsto_const_nhds
  · have hρj_pos : 0 < ρ j :=
      hρ0 ▸ hρ_mono (Fin.pos_iff_ne_zero.mpr fun h ↦ hj0 (congrArg Fin.val h))
    have hdiv : Filter.Tendsto (fun N : ℕ ↦ (D : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)
    have hlow : Filter.Tendsto (fun N : ℕ ↦ ρ j - (D : ℝ) / (N : ℝ))
        Filter.atTop (nhds (ρ j)) := by simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h1 : ρ j * (N : ℝ) ≤ (prop1BlockEnd D ρ N j : ℝ) + (D : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ceil_le_prop1BlockEnd_add hD hρ0 N j)
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; exact h1
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr (prop1BlockEnd_le_floor ρ N j)).trans
        (Nat.floor_le (mul_nonneg hρj_pos.le hNpos.le)))

theorem eUnit_D_sub_one_eq (D : ℕ) (θ : ℝ) :
    eUnit ((D : ℝ) * θ) - 1 =
      eUnit (((D : ℝ) / 2) * θ) * (2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ)) := by
  have h1 : eUnit ((D : ℝ) * θ) = eUnit (((D : ℝ) / 2) * θ) * eUnit (((D : ℝ) / 2) * θ) := by
    rw [← eUnit_add]; congr 1; ring
  have h2 : (1 : ℂ) = eUnit (((D : ℝ) / 2) * θ) * eUnit (-(((D : ℝ) / 2) * θ)) := by
    rw [← eUnit_add]; simp
  have ha : eUnit (((D : ℝ) / 2) * θ) =
      (Real.cos (Real.pi * (D : ℝ) * θ) : ℂ) +
        (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ) * Complex.I := by
    rw [eUnit_apply, show 2 * (Real.pi : ℂ) * ((((D : ℝ) / 2 * θ : ℝ) : ℂ)) * Complex.I =
      ((Real.pi * (D : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I _
  have hb : eUnit (-(((D : ℝ) / 2) * θ)) =
      (Real.cos (Real.pi * (D : ℝ) * θ) : ℂ) -
        (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ) * Complex.I := by
    rw [eUnit_neg, ha]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h1, h2, ← mul_sub, ha, hb]; ring

theorem oscillatesOn_of_alt_bounds {f : ℝ → ℝ} {a b C₁ C₂ : ℝ} {k : ℕ}
    (hC : C₁ < C₂) (hf : ContinuousOn f (Set.Icc a b))
    {α : Fin (2 * k) → ℝ} (hmono : StrictMono α) (hmem : ∀ i, α i ∈ Set.Icc a b)
    (halt : ∀ j : Fin k, f (α ⟨2 * j.val, by omega⟩) ≤ C₁ ∧
      C₂ ≤ f (α ⟨2 * j.val + 1, by omega⟩)) :
    OscillatesOn f a b C₁ C₂ k := by
  have hex : ∀ j : Fin k, ∃ θ₀ θ₁ : ℝ,
      α ⟨2 * j.val, by omega⟩ ≤ θ₀ ∧ θ₀ < θ₁ ∧ θ₁ ≤ α ⟨2 * j.val + 1, by omega⟩ ∧
        f θ₀ = C₁ ∧ f θ₁ = C₂ := fun j ↦ by
    let x₀ := α ⟨2 * j.val, by omega⟩; let x₁ := α ⟨2 * j.val + 1, by omega⟩
    have hlt : x₀ < x₁ := hmono (Fin.lt_def.mpr (by dsimp; omega))
    have hsub := Set.Icc_subset_Icc (hmem ⟨2 * j.val, by omega⟩).1
      (hmem ⟨2 * j.val + 1, by omega⟩).2
    rcases halt j with ⟨hx₀, hx₁⟩
    rcases intermediate_value_Icc hlt.le (hf.mono hsub) ⟨hx₀, hC.le.trans hx₁⟩ with
      ⟨θ₀, hθ₀_mem, hfθ₀⟩
    have hθ₀_lt : θ₀ < x₁ := lt_of_le_of_ne hθ₀_mem.2 fun h ↦ by rw [h] at hfθ₀; linarith
    have hsub' := Set.Icc_subset_Icc ((hmem ⟨2 * j.val, by omega⟩).1.trans hθ₀_mem.1)
      (hmem ⟨2 * j.val + 1, by omega⟩).2
    rcases intermediate_value_Icc hθ₀_lt.le (hf.mono hsub') ⟨hfθ₀ ▸ hC.le, hx₁⟩ with
      ⟨θ₁, hθ₁_mem, hfθ₁⟩
    have hθ₀_lt_θ₁ : θ₀ < θ₁ := lt_of_le_of_ne hθ₁_mem.1 fun h ↦ by rw [← h, hfθ₀] at hfθ₁; linarith
    exact ⟨θ₀, θ₁, hθ₀_mem.1, hθ₀_lt_θ₁, hθ₁_mem.2, hfθ₀, hfθ₁⟩
  choose θ₀ θ₁ hθ₀_ge hθ_lt hθ₁_le hfθ₀ hfθ₁ using hex
  let θ : Fin (2 * k) → ℝ := fun i ↦
    if i.val % 2 = 0 then θ₀ ⟨i.val / 2, by omega⟩ else θ₁ ⟨i.val / 2, by omega⟩
  have hθ_ge : ∀ i : Fin (2 * k), α ⟨2 * (i.val / 2), by omega⟩ ≤ θ i := fun i ↦ by
    dsimp only [θ]; split_ifs
    · exact hθ₀_ge ⟨i.val / 2, by omega⟩
    · exact (hθ₀_ge ⟨i.val / 2, by omega⟩).trans (hθ_lt ⟨i.val / 2, by omega⟩).le
  have hθ_le : ∀ i : Fin (2 * k), θ i ≤ α ⟨2 * (i.val / 2) + 1, by omega⟩ := fun i ↦ by
    dsimp only [θ]; split_ifs
    · exact (hθ_lt ⟨i.val / 2, by omega⟩).le.trans (hθ₁_le ⟨i.val / 2, by omega⟩)
    · exact hθ₁_le ⟨i.val / 2, by omega⟩
  refine ⟨θ, fun i₁ i₂ hlt ↦ ?_,
    fun i ↦ ⟨(hmem _).1.trans (hθ_ge i), (hθ_le i).trans (hmem _).2⟩, fun j ↦ ?_⟩
  · by_cases hdiv : i₁.val / 2 = i₂.val / 2
    · have hi₁ : i₁.val % 2 = 0 := by omega
      have hi₂ : i₂.val % 2 ≠ 0 := by omega
      simp only [θ, hi₁, hi₂, ↓reduceIte, hdiv]; exact hθ_lt ⟨i₂.val / 2, by omega⟩
    · exact lt_of_le_of_lt (hθ_le i₁)
        (lt_of_lt_of_le (hmono (Fin.lt_def.mpr (by dsimp; omega))) (hθ_ge i₂))
  · have hm1 : (2 * j.val) % 2 = 0 := by omega
    have hm2 : ¬(2 * j.val + 1) % 2 = 0 := by omega
    have hidx1 : (⟨(2 * j.val) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hidx2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    exact ⟨by simp only [θ, hm1, ↓reduceIte, hidx1]; exact hfθ₀ j,
      by simp only [θ, hm2, ↓reduceIte, hidx2]; exact hfθ₁ j⟩

theorem sum_norm_sq_eUnit_block {D : ℕ} (hD : 1 ≤ D) {ε : Fin D → ℤ}
    (hε : ∀ m, ε m = 1 ∨ ε m = -1) :
    ∑ r ∈ Finset.range D, ‖∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))‖ ^ 2 =
      (D : ℝ) ^ 2 := by
  let A : ℕ → ℂ := fun r ↦ ∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))
  have hC : ((∑ r ∈ Finset.range D, ‖A r‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsumC : ∑ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) = (((D : ℝ) ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ r ∈ Finset.range D, A r * starRingEnd ℂ (A r) =
        ∑ m₁ : Fin D, ∑ m₂ : Fin D,
          (ε m₁ : ℂ) * (ε m₂ : ℂ) * eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) := by
      intro r _; dsimp only [A]; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [map_mul, map_intCast, ← eUnit_neg, mul_mul_mul_comm, ← eUnit_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hswap : ∑ m₁ : Fin D, ∑ r ∈ Finset.range D, ∑ m₂ : Fin D,
          (ε m₁ : ℂ) * (ε m₂ : ℂ) * eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) =
        ∑ m₁ : Fin D, ∑ m₂ : Fin D, (ε m₁ : ℂ) * (ε m₂ : ℂ) *
          ∑ r ∈ Finset.range D, eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) := by
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hinner : ∀ m₁ m₂ : Fin D,
        ∑ r ∈ Finset.range D, eUnit (((m₁.val : ℤ) - (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) =
          if m₁ = m₂ then (D : ℂ) else 0 := fun m₁ m₂ ↦ by
      rw [sum_eUnit_div_eq D hD]; split_ifs with hdvd hEq hEq
      · rfl
      · exfalso; rcases hdvd with ⟨q, hq⟩
        have hlt1 : -(D : ℤ) < (m₁.val : ℤ) - (m₂.val : ℤ) := by have := m₂.isLt; omega
        have hlt2 : (m₁.val : ℤ) - (m₂.val : ℤ) < (D : ℤ) := by have := m₁.isLt; omega
        have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        subst hq0; apply hEq; ext; omega
      · exfalso; subst hEq; exact hdvd ⟨0, by simp⟩
      · rfl
    rw [hswap]; simp_rw [hinner]
    have hdiag : ∑ m₁ : Fin D, ∑ m₂ : Fin D,
          (ε m₁ : ℂ) * (ε m₂ : ℂ) * (if m₁ = m₂ then (D : ℂ) else 0) =
        ∑ m₁ : Fin D, (D : ℂ) := Finset.sum_congr rfl fun m₁ _ ↦
      (Finset.sum_eq_single m₁ (fun _ _ hne ↦ by simp [hne.symm])
        fun h ↦ absurd (Finset.mem_univ m₁) h).trans (by
          simp only [↓reduceIte]; rcases hε m₁ with h | h <;> simp [h])
    rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  exact Complex.ofReal_inj.mp (hC.trans hsumC)

theorem sum_im_sq_eUnit_block_le {D : ℕ} (hD : 1 ≤ D) {ε : Fin D → ℤ}
    (hε : ∀ m, ε m = 1 ∨ ε m = -1) :
    ∑ r ∈ Finset.range D,
        ((∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))).im) ^ 2 ≤
      (D : ℝ) * ((D : ℝ) - 1) := by
  let A : ℕ → ℂ := fun r ↦ ∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * ((r : ℝ) / D))
  have him_eq : ∀ z : ℂ, z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq, Complex.mul_re]; ring
  have hsum_im : ∑ r ∈ Finset.range D, (A r).im ^ 2 =
      ((∑ r ∈ Finset.range D, ‖A r‖ ^ 2) - (∑ r ∈ Finset.range D, A r ^ 2).re) / 2 := by
    simp_rw [him_eq, ← Finset.sum_div, Finset.sum_sub_distrib, Complex.re_sum]
  have hsq_eq : ∑ r ∈ Finset.range D, A r ^ 2 =
      ∑ m₁ : Fin D, ∑ m₂ : Fin D, (ε m₁ : ℂ) * (ε m₂ : ℂ) *
        if (D : ℤ) ∣ (m₁.val : ℤ) + (m₂.val : ℤ) then (D : ℂ) else 0 := by
    have hterm : ∀ r ∈ Finset.range D, A r ^ 2 =
        ∑ m₁ : Fin D, ∑ m₂ : Fin D,
          (ε m₁ : ℂ) * (ε m₂ : ℂ) * eUnit (((m₁.val : ℤ) + (m₂.val : ℤ) : ℤ) * (r : ℝ) / D) := by
      intro r _; dsimp only [A]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [mul_mul_mul_comm, ← eUnit_add]; congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m₂ _ ↦ by rw [← Finset.mul_sum, sum_eUnit_div_eq D hD]
  let negFin : Fin D → Fin D := fun m ↦ if hm : m.val = 0 then ⟨0, hD⟩ else ⟨D - m.val, by omega⟩
  have hdvd_iff : ∀ m₁ m₂ : Fin D, (D : ℤ) ∣ (m₁.val : ℤ) + (m₂.val : ℤ) ↔ m₂ = negFin m₁ := by
    intro m₁ m₂; constructor
    · rintro ⟨q, hq⟩
      have hq_ge : 0 ≤ q := by nlinarith [m₁.isLt, m₂.isLt]
      have hq_lt : q < 2 := by nlinarith [m₁.isLt, m₂.isLt]
      have hq01 : q = 0 ∨ q = 1 := by omega
      ext; dsimp only [negFin]; split_ifs with h0
      · rcases hq01 with rfl | rfl <;> simp <;> omega
      · have hm₁ := m₁.isLt; have hm₂ := m₂.isLt
        rcases hq01 with rfl | rfl <;> simp <;> omega
    · rintro rfl; dsimp only [negFin]; split_ifs with h0
      · simp [h0]
      · refine ⟨1, ?_⟩; have hm₁ := m₁.isLt; dsimp; omega
  let z0 : Fin D := ⟨0, hD⟩
  have hre_sq : (∑ r ∈ Finset.range D, A r ^ 2).re ≥ 2 * (D : ℝ) - (D : ℝ) ^ 2 := by
    rw [hsq_eq, Complex.re_sum]
    have hinner : ∀ m₁ : Fin D, (∑ m₂ : Fin D, (ε m₁ : ℂ) * (ε m₂ : ℂ) *
          if (D : ℤ) ∣ (m₁.val : ℤ) + (m₂.val : ℤ) then (D : ℂ) else 0).re =
        (ε m₁ : ℝ) * (ε (negFin m₁) : ℝ) * (D : ℝ) := fun m₁ ↦ by
      rw [Finset.sum_eq_single (negFin m₁)
        (fun m₂ _ hne ↦ by
          rw [ite_eq_right_iff.mpr fun hd ↦ False.elim (hne ((hdvd_iff m₁ m₂).mp hd)), mul_zero])
        fun h ↦ absurd (Finset.mem_univ _) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ((hdvd_iff m₁ (negFin m₁)).mpr rfl) h]
      simp
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hz0 : (ε z0 : ℝ) * (ε (negFin z0) : ℝ) * (D : ℝ) = (D : ℝ) := by
      have hnz : negFin z0 = z0 := by ext; simp [negFin, z0]
      rw [hnz]; rcases hε z0 with h | h <;> simp [h]
    have hrest : -((D - 1 : ℕ) : ℝ) * (D : ℝ) ≤
        ∑ m₁ ∈ Finset.univ.erase z0, (ε m₁ : ℝ) * (ε (negFin m₁) : ℝ) * (D : ℝ) := by
      calc -((D - 1 : ℕ) : ℝ) * (D : ℝ)
          = ∑ _m₁ ∈ Finset.univ.erase z0, -(D : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun m₁ _ ↦ by
            rcases hε m₁ with h1 | h1 <;> rcases hε (negFin m₁) with h2 | h2 <;>
              simp [h1, h2]
    rw [Nat.cast_sub hD, Nat.cast_one] at hrest; linarith
  rw [hsum_im, sum_norm_sq_eUnit_block hD hε]; linarith

theorem geom_block_eval_eq (D : ℕ) (hD : 1 ≤ D) (ε : Fin D → ℤ) (θ : ℝ)
    (hdenom : eUnit ((D : ℝ) * θ) - 1 ≠ 0) :
    ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      ∑ n ∈ Finset.Ico (k₁ * D) (k₂ * D),
        (ε ⟨n % D, Nat.mod_lt n hD⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
      (∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
        (eUnit (((k₂ * D : ℕ) : ℝ) * θ) - eUnit (((k₁ * D : ℕ) : ℝ) * θ)) /
          (eUnit ((D : ℝ) * θ) - 1) := by
  intro k₁ k₂ hk
  induction k₂, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIco : Finset.Ico (k₁ * D) ((k + 1) * D) =
        Finset.Ico (k₁ * D) (k * D) ∪ Finset.Ico (k * D) ((k + 1) * D) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : k₁ * D ≤ k * D := Nat.mul_le_mul_right D hk
      have h2 : k * D ≤ (k + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hdisj : Disjoint (Finset.Ico (k₁ * D) (k * D)) (Finset.Ico (k * D) ((k + 1) * D)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    rw [hIco, Finset.sum_union hdisj, ih]
    have hchunk : ∑ n ∈ Finset.Ico (k * D) ((k + 1) * D),
          (ε ⟨n % D, Nat.mod_lt n hD⟩ : ℂ) * eUnit ((n : ℝ) * θ) =
        (∑ m : Fin D, (ε m : ℂ) * eUnit ((m.val : ℝ) * θ)) *
          eUnit (((k * D : ℕ) : ℝ) * θ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun n hn ↦ ⟨n - k * D, by
        rw [Finset.mem_Ico, add_mul, one_mul] at hn; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          rw [Finset.mem_Ico] at hn₁ hn₂; have hv := congrArg Fin.val heq; dsimp at hv; omega)
        (fun m _ ↦ ⟨k * D + m.val, Finset.mem_Ico.mpr ⟨by omega, by
          have := m.isLt; rw [add_mul, one_mul]; omega⟩, by ext; dsimp; omega⟩)
        (fun n hn ↦ by
          rw [Finset.mem_Ico, add_mul, one_mul] at hn
          have hmod : n % D = n - k * D := by
            conv_lhs => rw [← Nat.add_sub_of_le hn.1]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hidx : (⟨n % D, Nat.mod_lt n hD⟩ : Fin D) = ⟨n - k * D, by omega⟩ := Fin.ext hmod
          rw [hidx, mul_assoc, ← eUnit_add]; congr 2; rw [Nat.cast_sub hn.1]; ring)
    rw [hchunk]; apply eq_div_of_mul_eq hdenom
    have hstep : eUnit (((k * D : ℕ) : ℝ) * θ) * (eUnit ((D : ℝ) * θ) - 1) =
        eUnit ((((k + 1) * D : ℕ) : ℝ) * θ) - eUnit (((k * D : ℕ) : ℝ) * θ) := by
      rw [mul_sub, mul_one, ← eUnit_add]; congr 2; push_cast; ring
    rw [add_mul, div_mul_cancel₀ _ hdenom, mul_assoc, hstep]; ring

theorem card_sdiff_Ioo_Ico_le {D l : ℕ} (hD : 1 ≤ D) {ρ : Fin (l + 1) → ℝ}
    (hρ0 : ρ 0 = 0) (N : ℕ) (j : Fin l) :
    let A := Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊
    let B := Finset.Ico (prop1BlockEnd D ρ N j.castSucc) (prop1BlockEnd D ρ N j.succ)
    (A \ B).card + (B \ A).card ≤ 2 * D + 1 := by
  intro A B
  have h1 : A \ B ⊆ Finset.Ico (prop1BlockEnd D ρ N j.succ) ⌈ρ j.succ * (N : ℝ)⌉₊ := by
    intro n hn; rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnB⟩
    rw [Finset.mem_Ioo] at hnA; rw [Finset.mem_Ico] at hnB ⊢
    have hle : prop1BlockEnd D ρ N j.castSucc ≤ n :=
      (prop1BlockEnd_le_floor ρ N j.castSucc).trans_lt hnA.1 |>.le
    refine ⟨?_, hnA.2⟩; by_contra hlt; push Not at hlt; exact hnB ⟨hle, hlt⟩
  have h2 : B \ A ⊆
      Finset.Ico (prop1BlockEnd D ρ N j.castSucc) (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) := by
    intro n hn; rcases Finset.mem_sdiff.mp hn with ⟨hnB, hnA⟩
    rw [Finset.mem_Ico] at hnB ⊢; rw [Finset.mem_Ioo] at hnA
    have hlt_ceil : n < ⌈ρ j.succ * (N : ℝ)⌉₊ := by
      have hrc := prop1BlockEnd_le_floor (D := D) ρ N j.succ
      have hfc : ⌊ρ j.succ * (N : ℝ)⌋₊ ≤ ⌈ρ j.succ * (N : ℝ)⌉₊ := Nat.floor_le_ceil _
      omega
    refine ⟨hnB.1, ?_⟩; by_contra hge; push Not at hge; exact hnA ⟨by omega, hlt_ceil⟩
  have hc1 : (A \ B).card ≤ D := by
    refine (Finset.card_le_card h1).trans ?_; rw [Nat.card_Ico]
    have hceil := ceil_le_prop1BlockEnd_add hD hρ0 N j.succ; omega
  have hc2 : (B \ A).card ≤ D + 1 := by
    refine (Finset.card_le_card h2).trans ?_; rw [Nat.card_Ico]
    have hceil := ceil_le_prop1BlockEnd_add hD hρ0 N j.castSucc
    have hfc : ⌊ρ j.castSucc * (N : ℝ)⌋₊ ≤ ⌈ρ j.castSucc * (N : ℝ)⌉₊ := Nat.floor_le_ceil _
    omega
  omega

/-- Proposition 1 (`main.tex:329-406`): if `B j` are trigonometric polynomials of degree `≤ D`
with coefficients in `R` and `‖B ⟨l-1, _⟩ (m/D)‖ ≥ |(B ⟨0, _⟩ (m/D)).im|` (with `B j ≠ B (j+1)`
at `m/D` for some `j` when equality holds), then for every `C ≥ 1` there exists `c₀ > 0` such that
`f_N` oscillates between `-c₀ N` and `c₀ N` at least `C` times on `[0, 1]` for all large `N`. -/
theorem prop1 {l D : ℕ} (hl : 1 ≤ l) (hD : 1 ≤ D) (R : Finset ℂ) (ρ : Fin (l + 1) → ℝ)
    (hρ_mono : StrictMono ρ) (hρ0 : ρ 0 = 0) (hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1)
    (c : Fin l → ℤ → ℂ) (hc : ∀ j k, Int.natAbs k ≤ D → c j k ∈ R)
    (hm : ∃ m : ℤ,
      let B : Fin l → ℝ → ℂ := fun j θ ↦
        ∑ k ∈ Finset.Icc (-(D : ℤ)) D, c j k * eUnit ((k : ℝ) * θ)
      ‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ ≥ |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| ∧
      (‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ = |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| →
        ∃ j : Fin l, ∃ hj : j.val + 1 < l,
          B ⟨j.val + 1, hj⟩ ((m : ℝ) / D) ≠ B j ((m : ℝ) / D)))
    (C : ℕ) (hC : 1 ≤ C) :
    let B : Fin l → ℝ → ℂ := fun j θ ↦
      ∑ k ∈ Finset.Icc (-(D : ℤ)) D, c j k * eUnit ((k : ℝ) * θ)
    let r : ℕ → Fin (l + 1) → ℕ := fun N j ↦
      if j.val = 0 then 0 else ((⌈ρ j * (N : ℝ)⌉₊ - 1) / D) * D
    let f : ℕ → ℝ → ℝ := fun N θ ↦
      ((∑ j : Fin l, B j θ *
        (eUnit ((r N j.succ : ℝ) * θ) - eUnit ((r N j.castSucc : ℝ) * θ))) /
          (eUnit ((D : ℝ) * θ) - 1)).re
    ∃ c₀ > (0 : ℝ), ∀ᶠ N in Filter.atTop,
      OscillatesOn (f N) 0 1 (-c₀ * (N : ℝ)) (c₀ * (N : ℝ)) C := by
  classical
  intro B r f
  rcases hm with ⟨m, hm_ge, hm_eq⟩
  let m' : ℕ := (m % (D : ℤ)).toNat
  have hDZpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hm'_eq : (m' : ℤ) = m % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hDZpos.ne')
  have hm'_lt : m' < D := by exact_mod_cast (hm'_eq ▸ Int.emod_lt_of_pos m hDZpos)
  let qm : ℤ := m / (D : ℤ)
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  have hm_split : (m : ℝ) / (D : ℝ) = (qm : ℝ) + (m' : ℝ) / (D : ℝ) := by
    have hdiv : m = (D : ℤ) * qm + (m' : ℤ) := by
      rw [hm'_eq]; exact (Int.mul_ediv_add_emod m D).symm
    have hdivR : (m : ℝ) = (D : ℝ) * (qm : ℝ) + (m' : ℝ) := by exact_mod_cast hdiv
    rw [hdivR]; field_simp
  let γ : ℝ := (m' : ℝ) / (D : ℝ)
  have hB_per : ∀ j : Fin l, B j ((m : ℝ) / (D : ℝ)) = B j γ := fun j ↦ by
    dsimp only [B]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    rw [hm_split, mul_add, eUnit_add,
      show (k : ℝ) * (qm : ℝ) = ((k * qm : ℤ) : ℝ) by push_cast; ring, eUnit_int, one_mul]
  change ‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ ≥ |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| at hm_ge
  change (‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ = |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| →
    ∃ j : Fin l, ∃ hj : j.val + 1 < l,
      B ⟨j.val + 1, hj⟩ ((m : ℝ) / D) ≠ B j ((m : ℝ) / D)) at hm_eq
  simp only [hB_per] at hm_ge hm_eq
  obtain ⟨l₀, rfl⟩ : ∃ l₀ : ℕ, l = l₀ + 1 := ⟨l - 1, by omega⟩
  let P : Fin (l₀ + 2) → ℝ → ℂ := fun i θ ↦
    if i.val = 0 then -B 0 θ
    else if hi : i.val = l₀ + 1 then B ⟨l₀, Nat.lt_succ_self l₀⟩ θ
    else B ⟨i.val - 1, by omega⟩ θ - B ⟨i.val, by omega⟩ θ
  let H_N : ℕ → ℝ → ℝ := fun N θ ↦
    (∑ i : Fin (l₀ + 2), P i θ * eUnit (((r N i : ℝ) - (D : ℝ) / 2) * θ)).im
  have hH_N_eq : ∀ N θ, H_N N θ =
      (eUnit (-(((D : ℝ) / 2) * θ)) *
        ∑ j : Fin (l₀ + 1), B j θ *
          (eUnit ((r N j.succ : ℝ) * θ) - eUnit ((r N j.castSucc : ℝ) * θ))).im := fun N θ ↦ by
    have hE : ∀ i : Fin (l₀ + 2), eUnit (((r N i : ℝ) - (D : ℝ) / 2) * θ) =
        eUnit (-(((D : ℝ) / 2) * θ)) * eUnit ((r N i : ℝ) * θ) := fun i ↦ by
      rw [← eUnit_add]; congr 1; ring
    have hsbp := summation_by_parts_fin l₀ (fun j ↦ B j θ) (fun i ↦ eUnit ((r N i : ℝ) * θ))
    have hP_sum : ∑ i : Fin (l₀ + 2), P i θ * eUnit ((r N i : ℝ) * θ) =
        (-B 0 θ) * eUnit ((r N 0 : ℝ) * θ) +
          ∑ j : Fin l₀, (B ⟨j.val, by omega⟩ θ - B ⟨j.val + 1, by omega⟩ θ) *
            eUnit ((r N ⟨j.val + 1, by omega⟩ : ℝ) * θ) +
          B ⟨l₀, Nat.lt_succ_self l₀⟩ θ *
            eUnit ((r N ⟨l₀ + 1, Nat.lt_succ_self (l₀ + 1)⟩ : ℝ) * θ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hP0 : P 0 θ = -B 0 θ := by simp [P]
      have hPlast : P (Fin.last l₀).succ θ = B ⟨l₀, Nat.lt_succ_self l₀⟩ θ := by simp [P]
      have hPmid : ∀ j : Fin l₀, P j.castSucc.succ θ =
          B ⟨j.val, by omega⟩ θ - B ⟨j.val + 1, by omega⟩ θ := fun j ↦ by
        have hjl : j.val ≠ l₀ := by omega
        simp [P, hjl]
      have hidx1 : ∀ j : Fin l₀, j.castSucc.succ = ⟨j.val + 1, by omega⟩ := fun _ ↦ rfl
      have hidx2 : (Fin.last l₀).succ = ⟨l₀ + 1, Nat.lt_succ_self (l₀ + 1)⟩ := rfl
      rw [hP0, hPlast, hidx2]; simp_rw [hPmid, hidx1]; ring
    dsimp only [H_N]; congr 1; rw [hsbp, ← hP_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hE i]; ring
  have hf_eq : ∀ N θ, Real.sin (Real.pi * (D : ℝ) * θ) ≠ 0 →
      f N θ = H_N N θ / (2 * Real.sin (Real.pi * (D : ℝ) * θ)) := fun N θ hsin ↦ by
    rw [hH_N_eq N θ]; dsimp only [f]; rw [eUnit_D_sub_one_eq D θ]
    set S := ∑ j : Fin (l₀ + 1), B j θ *
      (eUnit ((r N j.succ : ℝ) * θ) - eUnit ((r N j.castSucc : ℝ) * θ))
    have he_inv : eUnit (((D : ℝ) / 2) * θ) * eUnit (-(((D : ℝ) / 2) * θ)) = 1 := by
      rw [← eUnit_add]; simp
    have hsinC : (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
    have h2sinC : ((2 * Real.sin (Real.pi * (D : ℝ) * θ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero two_ne_zero hsin
    have he_ne : eUnit (((D : ℝ) / 2) * θ) ≠ 0 := by rw [eUnit_apply]; exact Complex.exp_ne_zero _
    have hden_ne : eUnit (((D : ℝ) / 2) * θ) *
        (2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ)) ≠ 0 :=
      mul_ne_zero he_ne (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsinC)
    have hdiv : S / (eUnit (((D : ℝ) / 2) * θ) *
        (2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ))) =
        (-Complex.I * (eUnit (-(((D : ℝ) / 2) * θ)) * S)) /
          ((2 * Real.sin (Real.pi * (D : ℝ) * θ) : ℝ) : ℂ) := by
      rw [div_eq_div_iff hden_ne h2sinC, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc S * (2 * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ))
          = (-Complex.I * Complex.I) *
              (eUnit (((D : ℝ) / 2) * θ) * eUnit (-(((D : ℝ) / 2) * θ))) *
              (S * (2 * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ))) := by
            rw [neg_mul, Complex.I_mul_I, neg_neg, he_inv, one_mul, one_mul]
        _ = (-Complex.I * (eUnit (-(((D : ℝ) / 2) * θ)) * S)) *
              (eUnit (((D : ℝ) / 2) * θ) *
                (2 * Complex.I * (Real.sin (Real.pi * (D : ℝ) * θ) : ℂ))) := by ring
    rw [hdiv, Complex.div_ofReal_re]; simp [Complex.I_re, Complex.I_im]
  let b : Fin (l₀ + 2) → ℂ := fun i ↦ P i γ * eUnit (-(m' : ℝ) / 2)
  let a₀ : ℝ := (b 0).im
  let a : Fin (l₀ + 1) → ℂ := fun j ↦ -(Complex.I / 2) * b j.succ
  let ρ' : Fin (l₀ + 1) → ℝ := fun j ↦ ρ j.succ
  let H : ℝ → ℝ := fun u ↦
    a₀ + ∑ j : Fin (l₀ + 1), (a j * eUnit (ρ' j * u) + starRingEnd ℂ (a j) * eUnit (-ρ' j * u)).re
  have hH_eq : ∀ u : ℝ, H u = (∑ i : Fin (l₀ + 2), b i * eUnit (ρ i * u)).im := fun u ↦ by
    dsimp only [H, a₀, a, ρ']
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Complex.add_im, hρ0, zero_mul, eUnit_zero, mul_one]; congr 1
    rw [Complex.im_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    set z := b j.succ * eUnit (ρ j.succ * u)
    have hconj : starRingEnd ℂ (-(Complex.I / 2) * b j.succ) * eUnit (-ρ j.succ * u) =
        starRingEnd ℂ (-(Complex.I / 2) * z) := by
      have heu : eUnit (-ρ j.succ * u) = starRingEnd ℂ (eUnit (ρ j.succ * u)) := by
        rw [← eUnit_neg]; ring_nf
      rw [heu, map_mul (starRingEnd ℂ) (-(Complex.I / 2)) (b j.succ)]
      dsimp only [z]; rw [map_mul (starRingEnd ℂ) (-(Complex.I / 2)),
        map_mul (starRingEnd ℂ) (b j.succ)]; ring
    have hre_z : (-(Complex.I / 2) * z).re = z.im / 2 := by
      simp [Complex.mul_re, div_eq_mul_inv]; ring
    rw [hconj, show -(Complex.I / 2) * b j.succ * eUnit (ρ j.succ * u) =
      -(Complex.I / 2) * z by dsimp [z]; ring, add_conj_eq_re, Complex.ofReal_re,
      show (-(Complex.I / 2) * z + starRingEnd ℂ (-(Complex.I / 2) * z)).re =
        2 * (-(Complex.I / 2) * z).re by rw [Complex.add_re, Complex.conj_re]; ring, hre_z]
    ring
  have he_sign : eUnit (-(m' : ℝ) / 2) = (((-1 : ℝ) ^ m' : ℝ) : ℂ) := eUnit_neg_nat_div_two m'
  have ha0_abs : |a₀| = |(B 0 γ).im| := by
    dsimp only [a₀, b, P]
    simp only [Fin.val_zero, ↓reduceIte, he_sign, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im, abs_neg, abs_mul, abs_pow,
      abs_one, one_pow, mul_one]
  have halast_norm : 2 * ‖a ⟨l₀, Nat.lt_succ_self l₀⟩‖ = ‖B ⟨l₀, Nat.lt_succ_self l₀⟩ γ‖ := by
    dsimp only [a, b, P]
    rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_mul, he_sign,
      Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ↓reduceDIte]
    ring
  have hsign_cond : 2 * ‖a ⟨l₀, Nat.lt_succ_self l₀⟩‖ > |a₀| ∨
      (2 * ‖a ⟨l₀, Nat.lt_succ_self l₀⟩‖ ≥ |a₀| ∧
        ∃ j : Fin (l₀ + 1), j.val + 1 < l₀ + 1 ∧ a j ≠ 0) := by
    rw [halast_norm, ha0_abs]; rcases lt_or_eq_of_le hm_ge with hgt | heq
    · exact Or.inl hgt
    · refine Or.inr ⟨hm_ge, ?_⟩; rcases hm_eq heq.symm with ⟨j, hj, hne⟩; refine ⟨j, hj, ?_⟩
      dsimp only [a, b, P]
      have hj1 : j.succ.val ≠ 0 := by simp
      have hj2 : j.succ.val ≠ l₀ + 1 := by simp; omega
      simp only [hj1, hj2, ↓reduceDIte]
      refine mul_ne_zero (by simp) (mul_ne_zero ?_
        (by rw [eUnit_apply]; exact Complex.exp_ne_zero _))
      have h1 : (⟨j.succ.val - 1, by omega⟩ : Fin (l₀ + 1)) = j := by ext; simp
      have h2 : (⟨j.succ.val, by omega⟩ : Fin (l₀ + 1)) = ⟨j.val + 1, hj⟩ := by ext; simp
      rw [h1, h2]; exact sub_ne_zero.mpr hne.symm
  obtain ⟨η, hη, hosc⟩ := signchange (by omega : 1 ≤ l₀ + 1) a₀ a ρ'
    (fun j₁ j₂ hj ↦ hρ_mono (Fin.succ_lt_succ_iff.mpr hj))
    (fun j ↦ hρ0 ▸ hρ_mono (Fin.succ_pos j)) hρl hsign_cond
  let s : ℝ := (-1 : ℝ) ^ m'
  have hs : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℝ m'
  rcases exists_alt_pos_seq hη hs hosc (2 * C) with ⟨u, hu_mono, hu_pos, hu_alt⟩
  let iZero : Fin (2 * C) := ⟨0, by omega⟩
  let iLast : Fin (2 * C) := ⟨2 * C - 1, by omega⟩
  let C' : ℝ := u iLast + 1
  have hC'_pos : 0 < C' := by linarith [hu_pos iLast]
  have hu_lt_C' : ∀ i : Fin (2 * C), u i < C' := fun i ↦ by
    have hle : i ≤ iLast := Fin.le_def.mpr (by have := i.isLt; dsimp [iLast]; omega)
    exact lt_of_le_of_lt (hu_mono.monotone hle) (by dsimp only [C']; linarith)
  let M_R : ℝ := if hR : R.Nonempty then R.sup' hR (fun z ↦ ‖z‖) else 0
  have hM_R_nn : 0 ≤ M_R := by
    dsimp only [M_R]; split_ifs with hR
    · rcases hR with ⟨z, hz⟩; exact (norm_nonneg z).trans (Finset.le_sup' (fun z ↦ ‖z‖) hz)
    · exact le_rfl
  have hc_le : ∀ (j : Fin (l₀ + 1)) (k : ℤ), k ∈ Finset.Icc (-(D : ℤ)) D → ‖c j k‖ ≤ M_R :=
    fun j k hk ↦ by
      rw [Finset.mem_Icc] at hk; have hmem := hc j k (by omega)
      have hne : R.Nonempty := ⟨c j k, hmem⟩
      simp only [M_R, hne, ↓reduceDIte]; exact Finset.le_sup' (fun z ↦ ‖z‖) hmem
  have hB_unif : ∀ (j : Fin (l₀ + 1)) (N : ℕ) (uval : ℝ), 1 ≤ N → |uval| ≤ C' →
      ‖B j (γ + uval / (N : ℝ)) - B j γ‖ ≤
        (2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) :=
    fun j N uval hN huval ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp only [B]; rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.Icc (-(D : ℤ)) D,
          (c j k * eUnit ((k : ℝ) * (γ + uval / (N : ℝ))) - c j k * eUnit ((k : ℝ) * γ))‖
        ≤ ∑ k ∈ Finset.Icc (-(D : ℤ)) D,
            ‖c j k * (eUnit ((k : ℝ) * (γ + uval / (N : ℝ))) - eUnit ((k : ℝ) * γ))‖ := by
          simp_rw [← mul_sub]; exact norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc (-(D : ℤ)) D, M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_; rw [norm_mul]
          have hed := norm_eUnit_sub_le ((k : ℝ) * (γ + uval / (N : ℝ))) ((k : ℝ) * γ)
          rw [show (k : ℝ) * (γ + uval / (N : ℝ)) - (k : ℝ) * γ =
            (k : ℝ) * (uval / (N : ℝ)) by ring, abs_mul, abs_div, abs_of_pos hNpos] at hed
          have hk_le : |(k : ℝ)| ≤ (D : ℝ) := by
            rw [Finset.mem_Icc] at hk
            exact abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
          have hed' : ‖eUnit ((k : ℝ) * (γ + uval / (N : ℝ))) - eUnit ((k : ℝ) * γ)‖ ≤
              2 * Real.pi * (D : ℝ) * C' / (N : ℝ) := calc
            _ ≤ 2 * Real.pi * (|(k : ℝ)| * (|uval| / (N : ℝ))) := hed
            _ ≤ 2 * Real.pi * ((D : ℝ) * (C' / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hk_le
                (div_le_div_of_nonneg_right huval hNpos.le) (by positivity) (by positivity))
                (by positivity)
            _ = 2 * Real.pi * (D : ℝ) * C' / (N : ℝ) := by ring
          exact mul_le_mul (hc_le j k hk) hed' (norm_nonneg _) hM_R_nn
      _ = (2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
            show (((D : ℤ) + 1 - -(D : ℤ)).toNat : ℝ) = 2 * (D : ℝ) + 1 by
              have hnn : (0 : ℤ) ≤ (D : ℤ) + 1 - -(D : ℤ) := by omega
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring]
          ring
  have hP_unif : ∀ i : Fin (l₀ + 2), Filter.Tendsto
      (fun N : ℕ ↦ 2 * ((2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ))) +
        ‖P i γ‖ * (2 * Real.pi * (|((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ) - ρ i| * C')))
      Filter.atTop (nhds 0) := fun i ↦ by
    have h1 : Filter.Tendsto
        (fun N : ℕ ↦ 2 * ((2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop) :
        Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)).const_mul
        (2 * ((2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C')))).congr fun N ↦ by ring
    have hr_lim : Filter.Tendsto (fun N ↦ ((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ))
        Filter.atTop (nhds (ρ i)) := by
      have hsub := (tendsto_prop1BlockEnd_div hD hρ0 hρ_mono i).sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
          Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop) :
          Filter.Tendsto (fun N : ℕ ↦ ((D : ℝ) / 2) / (N : ℝ)) Filter.atTop (nhds 0))
      rw [sub_zero] at hsub; exact hsub.congr fun N ↦ by simp only [prop1BlockEnd, r]; ring
    have h2 : Filter.Tendsto (fun N ↦ ‖P i γ‖ *
        (2 * Real.pi * (|((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ) - ρ i| * C')))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self, abs_zero, zero_mul, mul_zero] using
        ((((hr_lim.sub_const (ρ i)).abs).mul_const C').const_mul (2 * Real.pi)).const_mul ‖P i γ‖
    simpa only [add_zero] using h1.add h2
  have hHN_approx : ∀ᶠ N in Filter.atTop, ∀ uval ∈ Set.Ioo (0 : ℝ) C',
      |H_N N (γ + uval / (N : ℝ)) - H uval| < η / 2 := by
    have hterm : ∀ i : Fin (l₀ + 2), ∀ᶠ N : ℕ in Filter.atTop, ∀ uval ∈ Set.Ioo (0 : ℝ) C',
        ‖P i (γ + uval / (N : ℝ)) * eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) -
          b i * eUnit (ρ i * uval)‖ < η / (2 * ((l₀ + 2 : ℕ) : ℝ)) := fun i ↦ by
      filter_upwards [(hP_unif i).eventually (gt_mem_nhds (by positivity :
        0 < η / (2 * ((l₀ + 2 : ℕ) : ℝ)))), Filter.eventually_ge_atTop 1] with N hN hN1 uval huval
      have hu_abs : |uval| ≤ C' := abs_le.mpr ⟨by linarith [huval.1, hC'_pos], huval.2.le⟩
      have hP_diff : ‖P i (γ + uval / (N : ℝ)) - P i γ‖ ≤
          2 * ((2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ))) := by
        have hnn : 0 ≤ (2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) := by
          positivity
        dsimp only [P]; split_ifs
        · rw [neg_sub_neg, norm_sub_rev]; linarith [hB_unif 0 N uval hN1 hu_abs]
        · linarith [hB_unif ⟨l₀, Nat.lt_succ_self l₀⟩ N uval hN1 hu_abs]
        · rw [show (B ⟨i.val - 1, _⟩ (γ + uval / (N : ℝ)) - B ⟨i.val, _⟩ (γ + uval / (N : ℝ))) -
              (B ⟨i.val - 1, _⟩ γ - B ⟨i.val, _⟩ γ) =
              (B ⟨i.val - 1, _⟩ (γ + uval / (N : ℝ)) - B ⟨i.val - 1, _⟩ γ) -
              (B ⟨i.val, _⟩ (γ + uval / (N : ℝ)) - B ⟨i.val, _⟩ γ) by ring]
          exact (norm_sub_le _ _).trans (by
            linarith [hB_unif ⟨i.val - 1, by omega⟩ N uval hN1 hu_abs,
              hB_unif ⟨i.val, by omega⟩ N uval hN1 hu_abs])
      rcases prop1BlockEnd_dvd D ρ N i with ⟨q, hq⟩
      have he_split : eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) =
          eUnit (-(m' : ℝ) / 2) * eUnit ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) := by
        have hrq : (r N i : ℝ) = (D : ℝ) * (q : ℝ) := by exact_mod_cast hq
        have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [show ((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ)) = ((q * m' : ℤ) : ℝ) +
            (-(m' : ℝ) / 2 + (((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) by
          dsimp only [γ]; push_cast; rw [hrq]; field_simp; ring,
          eUnit_add, eUnit_int, one_mul, eUnit_add]
      rw [show P i (γ + uval / (N : ℝ)) *
            eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) -
            b i * eUnit (ρ i * uval) =
          (P i (γ + uval / (N : ℝ)) - P i γ) * eUnit (-(m' : ℝ) / 2) *
            eUnit ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) +
          (P i γ * eUnit (-(m' : ℝ) / 2)) *
            (eUnit ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) - eUnit (ρ i * uval)) by
        dsimp only [b]; rw [he_split]; ring]
      have h1 : ‖(P i (γ + uval / (N : ℝ)) - P i γ) * eUnit (-(m' : ℝ) / 2) *
            eUnit ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval)‖ ≤
          2 * ((2 * (D : ℝ) + 1) * M_R * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ))) := by
        rw [norm_mul, norm_mul, norm_eUnit, norm_eUnit, mul_one, mul_one]; exact hP_diff
      have h2 : ‖(P i γ * eUnit (-(m' : ℝ) / 2)) *
            (eUnit ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) - eUnit (ρ i * uval))‖ ≤
          ‖P i γ‖ * (2 * Real.pi * (|((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ) - ρ i| * C')) := by
        rw [norm_mul, norm_mul, norm_eUnit, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hed := norm_eUnit_sub_le ((((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval) (ρ i * uval)
        rw [show (((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ)) * uval - ρ i * uval =
          (((r N i : ℝ) - (D : ℝ) / 2) / (N : ℝ) - ρ i) * uval by ring, abs_mul] at hed
        exact hed.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_abs
          (abs_nonneg _)) (by positivity))
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_lt hN
    filter_upwards [Filter.eventually_all.mpr hterm] with N hN uval huval
    rw [hH_eq uval]; dsimp only [H_N]; rw [← Complex.sub_im, ← Finset.sum_sub_distrib]
    calc |(∑ i : Fin (l₀ + 2), (P i (γ + uval / (N : ℝ)) *
            eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) -
            b i * eUnit (ρ i * uval))).im|
        ≤ ‖∑ i : Fin (l₀ + 2), (P i (γ + uval / (N : ℝ)) *
            eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) -
            b i * eUnit (ρ i * uval))‖ := Complex.abs_im_le_norm _
      _ ≤ ∑ i : Fin (l₀ + 2), ‖P i (γ + uval / (N : ℝ)) *
            eUnit (((r N i : ℝ) - (D : ℝ) / 2) * (γ + uval / (N : ℝ))) -
            b i * eUnit (ρ i * uval)‖ := norm_sum_le _ _
      _ < ∑ _i : Fin (l₀ + 2), (η / (2 * ((l₀ + 2 : ℕ) : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hN i uval huval
      _ = η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  let c₀ : ℝ := η / (4 * Real.pi * (D : ℝ) * C')
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, ?_⟩
  have hN_big : ∀ᶠ N : ℕ in Filter.atTop, 2 * (D : ℝ) * C' < (N : ℝ) :=
    (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop).eventually
        (Filter.eventually_gt_atTop (2 * (D : ℝ) * C'))
  filter_upwards [hHN_approx, hN_big, Filter.eventually_ge_atTop 1] with N hHN hbig hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let α : Fin (2 * C) → ℝ := fun i ↦ γ + u i / (N : ℝ)
  have hα_mono : StrictMono α := fun i₁ i₂ hi ↦ by
    dsimp only [α]; linarith [div_lt_div_of_pos_right (hu_mono hi) hNpos]
  have hα_mem : ∀ i : Fin (2 * C), α i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    dsimp only [α]
    have hγ0 : 0 ≤ γ := by positivity
    have hγ_ub : γ ≤ 1 - 1 / (D : ℝ) := by
      have hm'_le : (m' : ℝ) ≤ (D : ℝ) - 1 := by exact_mod_cast (by omega : m' ≤ D - 1)
      dsimp only [γ]; rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith
    have hu_lb : 0 < u i / (N : ℝ) := div_pos (hu_pos i) hNpos
    have hu_ub : u i / (N : ℝ) < 1 / (2 * (D : ℝ)) := by
      rw [div_lt_div_iff₀ hNpos (by positivity)]; nlinarith [hu_lt_C' i]
    have hD2 : 1 / (2 * (D : ℝ)) ≤ 1 / (D : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hsin_nz : ∀ θ ∈ Set.Icc (α iZero) (α iLast),
      Real.sin (Real.pi * (D : ℝ) * θ) = s * Real.sin (Real.pi * (D : ℝ) * (θ - γ)) ∧
      0 < Real.sin (Real.pi * (D : ℝ) * (θ - γ)) ∧
      Real.sin (Real.pi * (D : ℝ) * (θ - γ)) ≤ Real.pi * (D : ℝ) * C' / (N : ℝ) ∧
      eUnit ((D : ℝ) * θ) - 1 ≠ 0 := fun θ hθ ↦ by
    have hδ_pos : 0 < θ - γ := by
      have : α iZero = γ + u iZero / (N : ℝ) := rfl; linarith [hθ.1, div_pos (hu_pos iZero) hNpos]
    have hδ_lt : θ - γ < C' / (N : ℝ) := by
      have : α iLast = γ + u iLast / (N : ℝ) := rfl
      linarith [hθ.2, div_lt_div_of_pos_right (hu_lt_C' iLast) hNpos]
    have harg_pos : 0 < Real.pi * (D : ℝ) * (θ - γ) := by positivity
    have harg_lt : Real.pi * (D : ℝ) * (θ - γ) < Real.pi / 2 := by
      have h1 : Real.pi * (D : ℝ) * (θ - γ) < Real.pi * (D : ℝ) * (C' / (N : ℝ)) :=
        mul_lt_mul_of_pos_left hδ_lt (by positivity)
      have h2 : Real.pi * (D : ℝ) * (C' / (N : ℝ)) < Real.pi / 2 := by
        rw [show Real.pi * (D : ℝ) * (C' / (N : ℝ)) =
          Real.pi * (2 * (D : ℝ) * C' / (N : ℝ)) / 2 by ring]
        nlinarith [(div_lt_one hNpos).mpr hbig, Real.pi_pos]
      exact h1.trans h2
    have hsin_eq : Real.sin (Real.pi * (D : ℝ) * θ) =
        s * Real.sin (Real.pi * (D : ℝ) * (θ - γ)) := by
      rw [show Real.pi * (D : ℝ) * θ = Real.pi * (m' : ℝ) + Real.pi * (D : ℝ) * (θ - γ) by
        dsimp only [γ]; field_simp; ring]
      exact sin_nat_mul_pi_add m' _
    have hsin_pos : 0 < Real.sin (Real.pi * (D : ℝ) * (θ - γ)) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (Real.pi * (D : ℝ) * (θ - γ)) ≤ Real.pi * (D : ℝ) * C' / (N : ℝ) := by
      have habs := Real.abs_sin_le_abs (x := Real.pi * (D : ℝ) * (θ - γ))
      rw [abs_of_pos hsin_pos, abs_of_pos harg_pos] at habs
      have hle : Real.pi * (D : ℝ) * (θ - γ) ≤ Real.pi * (D : ℝ) * (C' / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ_lt.le (by positivity)
      linarith [habs, hle, show Real.pi * (D : ℝ) * (C' / (N : ℝ)) =
        Real.pi * (D : ℝ) * C' / (N : ℝ) by ring]
    have hsin_ne : Real.sin (Real.pi * (D : ℝ) * θ) ≠ 0 := by
      rw [hsin_eq]; rcases hs with hs1 | hs1 <;> simp [hs1, hsin_pos.ne']
    have hdenom_ne : eUnit ((D : ℝ) * θ) - 1 ≠ 0 := by
      rw [eUnit_D_sub_one_eq D θ]
      exact mul_ne_zero (by rw [eUnit_apply]; exact Complex.exp_ne_zero _)
        (mul_ne_zero (by norm_num) (by exact_mod_cast hsin_ne))
    exact ⟨hsin_eq, hsin_pos, hsin_le, hdenom_ne⟩
  have hf_cont : ContinuousOn (f N) (Set.Icc (α iZero) (α iLast)) := by
    have he_cont : ∀ ω : ℝ, Continuous (fun θ : ℝ ↦ eUnit (ω * θ)) := fun ω ↦ by
      simp_rw [eUnit_apply]
      exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
          continuous_const))
    have hB_cont : ∀ j : Fin (l₀ + 1), Continuous (B j) := fun j ↦
      continuous_sum' (Finset.Icc (-(D : ℤ)) D) (fun k θ ↦ c j k * eUnit ((k : ℝ) * θ))
        fun k _ ↦ continuous_const.mul (he_cont (k : ℝ))
    have hnum_cont : Continuous (fun θ : ℝ ↦ ∑ j : Fin (l₀ + 1), B j θ *
        (eUnit ((r N j.succ : ℝ) * θ) - eUnit ((r N j.castSucc : ℝ) * θ))) :=
      continuous_sum' _ _ fun j _ ↦ (hB_cont j).mul ((he_cont _).sub (he_cont _))
    exact Complex.continuous_re.continuousOn.comp (ContinuousOn.div hnum_cont.continuousOn
      ((he_cont _).sub continuous_const).continuousOn fun θ hθ ↦ (hsin_nz θ hθ).2.2.2)
      (fun _ _ ↦ Set.mem_univ _)
  have hmem_sub : ∀ i, α i ∈ Set.Icc (α iZero) (α iLast) := fun i ↦
    ⟨hα_mono.monotone (Fin.le_def.mpr (Nat.zero_le _)),
     hα_mono.monotone (Fin.le_def.mpr (by dsimp [iLast]; omega))⟩
  have heval_pt : ∀ i : Fin (2 * C),
      f N (α i) = (s * H_N N (γ + u i / (N : ℝ))) /
        (2 * Real.sin (Real.pi * (D : ℝ) * (u i / (N : ℝ)))) ∧
      0 < 2 * Real.sin (Real.pi * (D : ℝ) * (u i / (N : ℝ))) ∧
      2 * Real.sin (Real.pi * (D : ℝ) * (u i / (N : ℝ))) ≤
        2 * Real.pi * (D : ℝ) * C' / (N : ℝ) ∧
      |s * H_N N (γ + u i / (N : ℝ)) - s * H (u i)| < η / 2 := fun i ↦ by
    rcases hsin_nz (α i) (hmem_sub i) with ⟨hsin_eq, hsin_pos, hsin_le, _⟩
    have hδ : α i - γ = u i / (N : ℝ) := by dsimp [α]; ring
    rw [hδ] at hsin_eq hsin_pos hsin_le
    have hf_i := hf_eq N (α i) (by rw [hsin_eq]; rcases hs with h1 | h1 <;> simp [h1, hsin_pos.ne'])
    rw [hsin_eq] at hf_i
    have hH := hHN (u i) ⟨hu_pos i, hu_lt_C' i⟩
    have herr : |s * H_N N (γ + u i / (N : ℝ)) - s * H (u i)| < η / 2 := by
      rw [← mul_sub, abs_mul]; rcases hs with h1 | h1 <;> simpa [h1] using hH
    have hring : 2 * (Real.pi * (D : ℝ) * C' / (N : ℝ)) = 2 * Real.pi * (D : ℝ) * C' / (N : ℝ) := by
      ring
    refine ⟨hf_i.trans (by rcases hs with h1 | h1 <;> simp [h1] <;> ring),
      by linarith, by linarith [hring], herr⟩
  have hden_val : (c₀ * (N : ℝ)) * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) = η / 2 := by
    dsimp only [c₀]; field_simp [hNpos.ne', hDne, hC'_pos.ne', Real.pi_ne_zero]; ring
  have halt : ∀ j : Fin C,
      f N (α ⟨2 * j.val, by omega⟩) ≤ -c₀ * (N : ℝ) ∧
      c₀ * (N : ℝ) ≤ f N (α ⟨2 * j.val + 1, by omega⟩) := fun j ↦ by
    constructor
    · let i0 : Fin (2 * C) := ⟨2 * j.val, by omega⟩
      rcases heval_pt i0 with ⟨hf0, hden_pos, hden_le, herr⟩
      have halt0 := (hu_alt i0).1 ⟨j.val, by have hi0 : i0.val = 2 * j.val := rfl; omega⟩
      have hnum_le : s * H_N N (γ + u i0 / (N : ℝ)) ≤ -(η / 2) := by linarith [(abs_lt.mp herr).2]
      have hm : (-c₀ * (N : ℝ)) * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) ≤
          (-c₀ * (N : ℝ)) * (2 * Real.sin (Real.pi * (D : ℝ) * (u i0 / (N : ℝ)))) :=
        mul_le_mul_of_nonpos_left hden_le (by nlinarith [hc₀_pos, hNpos])
      rw [hf0, div_le_iff₀ hden_pos]; linarith
    · let i1 : Fin (2 * C) := ⟨2 * j.val + 1, by omega⟩
      rcases heval_pt i1 with ⟨hf1, hden_pos, hden_le, herr⟩
      have halt1 := (hu_alt i1).2 ⟨j.val, rfl⟩
      have hnum_ge : η / 2 ≤ s * H_N N (γ + u i1 / (N : ℝ)) := by linarith [(abs_lt.mp herr).1]
      have hm : (c₀ * (N : ℝ)) * (2 * Real.sin (Real.pi * (D : ℝ) * (u i1 / (N : ℝ)))) ≤
          (c₀ * (N : ℝ)) * (2 * Real.pi * (D : ℝ) * C' / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (mul_nonneg hc₀_pos.le hNpos.le)
      rw [hf1, le_div_iff₀ hden_pos]; linarith
  rcases oscillatesOn_of_alt_bounds (by nlinarith [hc₀_pos] : -c₀ * (N : ℝ) < c₀ * (N : ℝ))
      hf_cont hα_mono hmem_sub halt with ⟨θ, hθ_mono, hθ_mem, hθ_val⟩
  exact ⟨θ, hθ_mono, fun i ↦ ⟨(hα_mem iZero).1.trans (hθ_mem i).1,
    (hθ_mem i).2.trans (hα_mem iLast).2⟩, hθ_val⟩

/-- Shared contradiction deduction from `structurelem` and `prop1` when all macroscopic blocks of
`Q N` lie in `R` and satisfy `Q N = scale * (ε' - periodic) + o(N)` with `scale > 0`. -/
theorem exists_gt_trigZeroCount_of_pm_structure (R : Finset ℤ) (d : ℕ)
    {S : Set ℕ} (hS : S.Infinite) (Q : ℕ → ℂ[X])
    (hQ_deg : ∀ N ∈ S, (Q N).natDegree = N)
    (hQ_R : ∀ N ∈ S, ∀ n ≤ N, ∃ c ∈ R, (Q N).coeff n = (c : ℂ))
    {scale : ℤ} (hscale_pos : 0 < scale)
    (hQ_pm : ∀ N ∈ S, ∀ n, 1 ≤ n → n ≤ N →
      (Q N).coeff n = (scale : ℂ) ∨ (Q N).coeff n = -(scale : ℂ))
    (hQ_roots : ∀ N ∈ S,
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d) :
    False := by
  obtain ⟨D, hD2, _, _, hstruct⟩ := structurelem R d
  have hD1 : 1 ≤ D := by omega
  have hDpos : 0 < D := by omega
  obtain ⟨S', hS'_sub, hS'_inf, l, hl1, _, ρ, hρ_mono, hρ0, hρl, ε, _, E, _, hQN, hE_card,
      hE_norm⟩ := hstruct S hS Q (fun N hN ↦ ⟨hQ_deg N hN, hQ_R N hN, hQ_roots N hN⟩)
  have hNeBot : (Filter.atTop ⊓ Filter.principal S').NeBot := neBot_inf_princ hS'_inf
  have h_inv_lim : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S') (nhds 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop)).mono_left inf_le_left
  have hε_pm : ∀ (j : Fin l) (m : Fin D), ε j m = scale ∨ ε j m = -scale := fun j m ↦ by
    have hgap : 0 < ρ j.succ - ρ j.castSucc :=
      sub_pos.mpr (hρ_mono (Fin.lt_def.mpr (by dsimp; omega)))
    have hE_lim : Filter.Tendsto
        (fun N : ℕ ↦ ((D * (E N).support.card + 2 * D + 4 : ℕ) : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
      have h1 := (hE_card.const_mul (D : ℝ)).add (h_inv_lim.const_mul ((2 * D + 4 : ℕ) : ℝ))
      simp only [mul_zero, add_zero] at h1
      exact h1.congr' (Filter.Eventually.of_forall fun N ↦ by push_cast; ring)
    have hev1 := hE_lim.eventually (gt_mem_nhds (half_pos hgap))
    have hev2 : ∀ᶠ N : ℕ in Filter.atTop ⊓ Filter.principal S',
        (2 : ℝ) / (N : ℝ) < (ρ j.succ - ρ j.castSucc) / 2 := by
      have h2 : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
        simpa only [mul_zero] using (h_inv_lim.const_mul (2 : ℝ)).congr'
          (Filter.Eventually.of_forall fun N ↦ by ring)
      exact h2.eventually (gt_mem_nhds (half_pos hgap))
    have hev3 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', N ∈ S' ∧ 1 ≤ N :=
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
        (Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1))
    rcases hNeBot.nonempty_of_mem (hev1.and (hev2.and hev3)) with ⟨N, h1, h2, hNS', hN1⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hIoo_big : D * (E N).support.card + 2 * D + 2 <
        ⌈ρ j.succ * (N : ℝ)⌉₊ - (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) := by
      have hlt : ((D * (E N).support.card + 2 * D + 4 : ℕ) : ℝ) / (N : ℝ) <
          ρ j.succ - ρ j.castSucc := by linarith
      have hlen : ((D * (E N).support.card + 2 * D + 4 : ℕ) : ℝ) <
          (ρ j.succ - ρ j.castSucc) * (N : ℝ) := (div_lt_iff₀ hNpos).mp hlt
      have ha_le : (⌊ρ j.castSucc * (N : ℝ)⌋₊ : ℝ) ≤ ρ j.castSucc * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (hρ0 ▸ hρ_mono.monotone (Fin.zero_le _)) hNpos.le)
      have hb_ge : ρ j.succ * (N : ℝ) ≤ (⌈ρ j.succ * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hnat_lt : D * (E N).support.card + 2 * D + 4 + ⌊ρ j.castSucc * (N : ℝ)⌋₊ <
          ⌈ρ j.succ * (N : ℝ)⌉₊ := by exact_mod_cast (by linarith :
        ((D * (E N).support.card + 2 * D + 4 : ℕ) : ℝ) + (⌊ρ j.castSucc * (N : ℝ)⌋₊ : ℝ) <
          (⌈ρ j.succ * (N : ℝ)⌉₊ : ℝ))
      omega
    let k₀ : ℕ := (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) / D + 1
    let pts : Finset ℕ := (Finset.range ((E N).support.card + 1)).image fun t ↦ (k₀ + t) * D + m.val
    have hpts_card : pts.card = (E N).support.card + 1 :=
      (Finset.card_image_of_injective _ fun t₁ t₂ ht ↦ by
        have h2 := Nat.mul_right_cancel hDpos (Nat.add_right_cancel ht); omega).trans
        (Finset.card_range _)
    rcases Finset.exists_mem_notMem_of_card_lt_card
        (show (E N).support.card < pts.card by rw [hpts_card]; omega) with ⟨n, hn_pts, hn_notE⟩
    rcases Finset.mem_image.mp hn_pts with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
    have hdiv := Nat.div_add_mod (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) D
    have hmod := Nat.mod_lt (⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) hDpos
    have hn_low : ⌊ρ j.castSucc * (N : ℝ)⌋₊ < (k₀ + t) * D + m.val := by
      have hk0_gt : ⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1 < k₀ * D := by
        dsimp only [k₀]
        rw [add_mul, one_mul, mul_comm ((⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) / D) D]; omega
      have hk_le : k₀ * D ≤ (k₀ + t) * D := Nat.mul_le_mul_right D (by omega)
      omega
    have hn_high : (k₀ + t) * D + m.val < ⌈ρ j.succ * (N : ℝ)⌉₊ := by
      have hk0_le : k₀ * D ≤ ⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1 + D := by
        dsimp only [k₀]
        rw [add_mul, one_mul, mul_comm ((⌊ρ j.castSucc * (N : ℝ)⌋₊ + 1) / D) D]; omega
      have htD : t * D ≤ (E N).support.card * D := Nat.mul_le_mul_right D (by omega)
      rw [mul_comm ((E N).support.card) D] at htD
      have hm_lt := m.isLt; rw [add_mul]; omega
    have hn_Ioo : (k₀ + t) * D + m.val ∈
        Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊ :=
      Finset.mem_Ioo.mpr ⟨hn_low, hn_high⟩
    have hn_le_N : (k₀ + t) * D + m.val ≤ N := by
      have hρ_le : ρ j.succ ≤ 1 := hρl ▸ hρ_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
      have hceil_le : ⌈ρ j.succ * (N : ℝ)⌉₊ ≤ N :=
        Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hρ_le hNpos.le)
      omega
    have hE0 : (E N).coeff ((k₀ + t) * D + m.val) = 0 :=
      not_ne_iff.mp (Polynomial.mem_support_iff.not.mp hn_notE)
    have hQc := congrArg (fun P : ℂ[X] ↦ P.coeff ((k₀ + t) * D + m.val)) (hQN N hNS')
    rw [coeff_add, hE0, add_zero, finsetSum_coeff] at hQc
    have hsum_single : (∑ j' : Fin l,
        (∑ n ∈ Finset.Ioo ⌊ρ j'.castSucc * (N : ℝ)⌋₊ ⌈ρ j'.succ * (N : ℝ)⌉₊,
          C (ε j' ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) * X ^ n).coeff
            ((k₀ + t) * D + m.val)) = (ε j m : ℂ) := by
      simp_rw [coeff_sum_C_X_pow]
      rw [Finset.sum_eq_single j]
      · simp only [hn_Ioo, ↓reduceIte]
        congr 2; ext; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m.isLt]
      · intro j' _ hj'
        exact ite_eq_right_iff.mpr fun hm_mem ↦ absurd hm_mem
          (Finset.disjoint_left.mp
            (disjoint_Ioo_floor_ceil hρ_mono (hρ0 ▸ le_rfl) N hj'.symm) hn_Ioo)
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum_single] at hQc
    rcases hQ_pm N (hS'_sub hNS') ((k₀ + t) * D + m.val) (by omega) hn_le_N with h2 | h2
    · exact Or.inl (Int.cast_inj.mp (hQc.symm.trans (by simpa using h2)))
    · exact Or.inr (Int.cast_inj.mp (hQc.symm.trans (by simpa using h2)))
  let ε' : Fin l → Fin D → ℤ := fun j m ↦ if ε j m = scale then 1 else -1
  have hε'_pm : ∀ j m, ε' j m = 1 ∨ ε' j m = -1 := fun j m ↦ by dsimp only [ε']; split_ifs <;> simp
  have hε_eq : ∀ j m, ε j m = scale * ε' j m := fun j m ↦ by
    rcases hε_pm j m with h | h <;> simp [ε', h]
  let cB : Fin l → ℤ → ℂ := fun j k ↦
    if hk : 0 ≤ k ∧ k < (D : ℤ) then (ε' j ⟨k.toNat, by omega⟩ : ℂ) else 0
  let RB : Finset ℂ := {-1, 0, 1}
  have hcB_mem : ∀ j k, Int.natAbs k ≤ D → cB j k ∈ RB := fun j k _ ↦ by
    dsimp only [cB, RB]; split_ifs with hk
    · rcases hε'_pm j ⟨k.toNat, by omega⟩ with h | h <;> simp [h]
    · simp
  let B : Fin l → ℝ → ℂ := fun j θ ↦ ∑ k ∈ Finset.Icc (-(D : ℤ)) D, cB j k * eUnit ((k : ℝ) * θ)
  have hB_eq : ∀ j θ, B j θ = ∑ m : Fin D, (ε' j m : ℂ) * eUnit ((m.val : ℝ) * θ) := fun j θ ↦ by
    dsimp only [B]
    have hsub : Finset.Ico (0 : ℤ) (D : ℤ) ⊆ Finset.Icc (-(D : ℤ)) D := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_subset hsub (fun k _ hnot ↦ by rw [Finset.mem_Ico] at hnot; simp [cB, hnot])]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.toNat, by rw [Finset.mem_Ico] at hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        rw [Finset.mem_Ico] at hk₁ hk₂; have hv := congrArg Fin.val heq; dsimp at hv; omega)
      (fun m _ ↦ ⟨(m.val : ℤ), Finset.mem_Ico.mpr ⟨by omega, by have := m.isLt; omega⟩,
        by ext; simp⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; simp only [cB, hk.1, hk.2, and_self, ↓reduceDIte]
        rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.1]])
  have hsum_last : ∑ r ∈ Finset.range D, ‖B ⟨l - 1, by omega⟩ ((r : ℝ) / D)‖ ^ 2 = (D : ℝ) ^ 2 := by
    simp_rw [hB_eq]; exact sum_norm_sq_eUnit_block hD1 (hε'_pm ⟨l - 1, by omega⟩)
  have hsum_first : ∑ r ∈ Finset.range D,
      ((B ⟨0, by omega⟩ ((r : ℝ) / D)).im) ^ 2 ≤ (D : ℝ) * ((D : ℝ) - 1) := by
    simp_rw [hB_eq]; exact sum_im_sq_eUnit_block_le hD1 (hε'_pm ⟨0, by omega⟩)
  have hm_prop1 : ∃ m : ℤ,
      ‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ ≥ |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| ∧
      (‖B ⟨l - 1, by omega⟩ ((m : ℝ) / D)‖ = |(B ⟨0, by omega⟩ ((m : ℝ) / D)).im| →
        ∃ j : Fin l, ∃ hj : j.val + 1 < l,
          B ⟨j.val + 1, hj⟩ ((m : ℝ) / D) ≠ B j ((m : ℝ) / D)) := by
    have hm_ex : ∃ m₀ ∈ Finset.range D,
        |(B ⟨0, by omega⟩ ((m₀ : ℝ) / D)).im| < ‖B ⟨l - 1, by omega⟩ ((m₀ : ℝ) / D)‖ := by
      by_contra! hall
      have hle : ∑ r ∈ Finset.range D, ‖B ⟨l - 1, by omega⟩ ((r : ℝ) / D)‖ ^ 2 ≤
          ∑ r ∈ Finset.range D, ((B ⟨0, by omega⟩ ((r : ℝ) / D)).im) ^ 2 :=
        Finset.sum_le_sum fun r hr ↦ by
          rw [← sq_abs ((B ⟨0, by omega⟩ ((r : ℝ) / D)).im)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hall r hr) 2
      have hD2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      nlinarith
    rcases hm_ex with ⟨m₀, _, hm₀⟩
    exact ⟨(m₀ : ℤ), by simpa using hm₀.le, fun heq ↦ by
      exfalso; simp only [Int.cast_natCast] at heq; linarith⟩
  let C : ℕ := d + 1
  have hC1 : 1 ≤ C := by omega
  obtain ⟨c₀, hc₀_pos, hprop1⟩ := prop1 hl1 hD1 RB ρ hρ_mono hρ0 hρl cB hcB_mem hm_prop1 C hC1
  have hscaleR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale_pos
  let M_R : ℝ := ((R.sup fun r ↦ Int.natAbs r : ℕ) : ℝ)
  let K_bdry : ℝ := (l : ℝ) * (2 * (D : ℝ) + 1) * (scale : ℝ)
  have hE_small : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S',
      ((E N).support.card : ℝ) * (2 * M_R) + K_bdry < (scale : ℝ) * c₀ * (N : ℝ) / 2 := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ (((E N).support.card : ℝ) * (2 * M_R) + K_bdry) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S') (nhds 0) := by
      have h1 := (hE_card.mul_const (2 * M_R)).add (h_inv_lim.const_mul K_bdry)
      simp only [zero_mul, mul_zero, add_zero] at h1
      exact h1.congr' (Filter.Eventually.of_forall fun N ↦ by ring)
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (mul_pos hscaleR hc₀_pos))),
      Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have := (div_lt_iff₀ hNpos).mp hlt; linarith
  have hr_ord : ∀ᶠ N in Filter.atTop, ∀ j : Fin l,
      prop1BlockEnd D ρ N j.castSucc ≤ prop1BlockEnd D ρ N j.succ := by
    rw [Filter.eventually_all]; intro j
    have hgap : 0 < ρ j.succ - ρ j.castSucc :=
      sub_pos.mpr (hρ_mono (Fin.lt_def.mpr (by dsimp; omega)))
    have h1 := ((tendsto_prop1BlockEnd_div hD1 hρ0 hρ_mono j.succ).sub
      (tendsto_prop1BlockEnd_div hD1 hρ0 hρ_mono j.castSucc)).eventually (lt_mem_nhds hgap)
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hnat_lt : prop1BlockEnd D ρ N j.castSucc < prop1BlockEnd D ρ N j.succ := by
      exact_mod_cast (div_lt_div_iff_of_pos_right hNpos).mp (by linarith :
        (prop1BlockEnd D ρ N j.castSucc : ℝ) / (N : ℝ) <
          (prop1BlockEnd D ρ N j.succ : ℝ) / (N : ℝ))
    exact hnat_lt.le
  have hev_S' : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', N ∈ S' :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
  rcases hNeBot.nonempty_of_mem (hE_small.and ((hprop1.filter_mono inf_le_left).and
      ((hr_ord.filter_mono inf_le_left).and ((Filter.Eventually.filter_mono inf_le_left
        (Filter.eventually_ge_atTop 1)).and hev_S')))) with
    ⟨N, hEN, hoscN, hrN, hN1, hNS'⟩
  let r := prop1BlockEnd D ρ N
  let fN : ℝ → ℝ := fun θ ↦ ((∑ j : Fin l, B j θ *
    (eUnit ((r j.succ : ℝ) * θ) - eUnit ((r j.castSucc) * θ))) /
      (eUnit ((D : ℝ) * θ) - 1)).re
  rcases hoscN with ⟨θ, hθ_mono, hθ_mem, hθ_val⟩
  have hQ_approx : ∀ θ₀ : ℝ, eUnit ((D : ℝ) * θ₀) - 1 ≠ 0 →
      |((Q N).eval (eUnit θ₀)).re - (scale : ℝ) * fN θ₀| < (scale : ℝ) * c₀ * (N : ℝ) / 2 :=
    fun θ₀ hden ↦ by
    have heval_Q : (Q N).eval (eUnit θ₀) =
        (∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
          ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)) +
        (E N).eval (eUnit θ₀) := by
      have hq := congrArg (fun P : ℂ[X] ↦ P.eval (eUnit θ₀)) (hQN N hNS')
      rw [eval_add, eval_finset_sum'] at hq; rw [hq]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [eval_finset_sum']
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, hε_eq j _]
      congr 1
      · push_cast; rfl
      · rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]
        congr 1; rw [Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    have hE_bd : ‖(E N).eval (eUnit θ₀)‖ ≤ ((E N).support.card : ℝ) * (2 * M_R) := by
      rw [eval_eq_sum]; refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ (E N).support, ‖(E N).coeff n * eUnit θ₀ ^ n‖
          ≤ ∑ _n ∈ (E N).support, 2 * M_R := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_pow, norm_eUnit, one_pow, mul_one]; exact hE_norm N n
        _ = ((E N).support.card : ℝ) * (2 * M_R) := by rw [Finset.sum_const, nsmul_eq_mul]
    let Q_Ico : ℂ := ∑ j : Fin l, ∑ n ∈ Finset.Ico (r j.castSucc) (r j.succ),
      ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)
    have hQ_Ico_eq : Q_Ico = (scale : ℂ) * ((∑ j : Fin l, B j θ₀ *
        (eUnit ((r j.succ : ℝ) * θ₀) - eUnit ((r j.castSucc : ℝ) * θ₀))) /
          (eUnit ((D : ℝ) * θ₀) - 1)) := by
      dsimp only [Q_Ico]; rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases prop1BlockEnd_dvd D ρ N j.castSucc with ⟨k₁, hk₁⟩
      rcases prop1BlockEnd_dvd D ρ N j.succ with ⟨k₂, hk₂⟩
      have hk_le : k₁ ≤ k₂ := by
        have hle := hrN j; rw [hk₁, hk₂] at hle; exact Nat.le_of_mul_le_mul_left hle hDpos
      have hsum2 : ∑ n ∈ Finset.Ico (r j.castSucc) (r j.succ),
            ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀) =
          (scale : ℂ) * ∑ n ∈ Finset.Ico (k₁ * D) (k₂ * D),
            (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) * eUnit ((n : ℝ) * θ₀) := by
        dsimp only [r]; rw [hk₁, hk₂, mul_comm D k₁, mul_comm D k₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
      rw [hsum2, geom_block_eval_eq D hD1 (ε' j) θ₀ hden k₁ k₂ hk_le, ← hB_eq j θ₀]
      have hr₁ : ((k₁ * D : ℕ) : ℝ) = (r j.castSucc : ℝ) := by dsimp only [r]; rw [hk₁, mul_comm]
      have hr₂ : ((k₂ * D : ℕ) : ℝ) = (r j.succ : ℝ) := by dsimp only [r]; rw [hk₂, mul_comm]
      rw [hr₁, hr₂]
    have hdiff_bd : ‖(∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊
          ⌈ρ j.succ * (N : ℝ)⌉₊,
          ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)) -
          Q_Ico‖ ≤ K_bdry := by
      dsimp only [Q_Ico]; rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ j : Fin l,
          ‖(∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
              ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)) -
            ∑ n ∈ Finset.Ico (r j.castSucc) (r j.succ),
              ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)‖ ≤
            (2 * (D : ℝ) + 1) * (scale : ℝ) := fun j ↦ by
        let A := Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊
        let Bs := Finset.Ico (r j.castSucc) (r j.succ)
        let g : ℕ → ℂ := fun n ↦
          ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)
        have hg_norm : ∀ n, ‖g n‖ = (scale : ℝ) := fun n ↦ by
          dsimp only [g]; rw [norm_mul, norm_mul, norm_eUnit, mul_one, Complex.norm_intCast,
            ← Int.cast_abs, abs_of_pos hscale_pos]
          rcases hε'_pm j ⟨n % D, Nat.mod_lt n hDpos⟩ with h | h <;> simp [h]
        have hA := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := Bs)) (f := g)
        have hB := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := Bs)) (f := g)
        rw [Finset.sdiff_inter_self_left] at hA; rw [Finset.sdiff_inter_self_right] at hB
        rw [show (∑ n ∈ A, g n) - ∑ n ∈ Bs, g n = (∑ n ∈ A \ Bs, g n) - ∑ n ∈ Bs \ A, g n by
          rw [← hA, ← hB]; ring]
        have hc := card_sdiff_Ioo_Ico_le hD1 hρ0 N j
        have h1 : ‖∑ n ∈ A \ Bs, g n‖ ≤ ((A \ Bs).card : ℝ) * (scale : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ (hg_norm n).le).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))
        have h2 : ‖∑ n ∈ Bs \ A, g n‖ ≤ ((Bs \ A).card : ℝ) * (scale : ℝ) :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ (hg_norm n).le).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))
        calc ‖(∑ n ∈ A \ Bs, g n) - ∑ n ∈ Bs \ A, g n‖
            ≤ ‖∑ n ∈ A \ Bs, g n‖ + ‖∑ n ∈ Bs \ A, g n‖ := norm_sub_le _ _
          _ ≤ (((A \ Bs).card + (Bs \ A).card : ℕ) : ℝ) * (scale : ℝ) := by
              push_cast; linarith
          _ ≤ (2 * (D : ℝ) + 1) * (scale : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hscaleR.le
      refine (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K_bdry]
      linarith
    have hsf : (scale : ℝ) * fN θ₀ = Q_Ico.re := by
      dsimp only [fN]; rw [hQ_Ico_eq, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero]
    rw [hsf, ← Complex.sub_re]
    calc |((Q N).eval (eUnit θ₀) - Q_Ico).re|
        ≤ ‖(Q N).eval (eUnit θ₀) - Q_Ico‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(∑ j : Fin l, ∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
            ((scale : ℂ) * (ε' j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)) * eUnit ((n : ℝ) * θ₀)) -
            Q_Ico‖ +
          ‖(E N).eval (eUnit θ₀)‖ := by rw [heval_Q, add_sub_right_comm]; exact norm_add_le _ _
      _ < (scale : ℝ) * c₀ * (N : ℝ) / 2 := by linarith
  have hden_nz : ∀ i : Fin (2 * C), eUnit ((D : ℝ) * θ i) - 1 ≠ 0 := fun i hden ↦ by
    have hfz : fN (θ i) = 0 := by dsimp only [fN]; rw [hden, div_zero, Complex.zero_re]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hidx : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv := (hθ_val ⟨k, by omega⟩).1; rw [← hidx] at hv
      change fN (θ i) = -c₀ * (N : ℝ) at hv; nlinarith
    · have hidx : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hv := (hθ_val ⟨k, by omega⟩).2; rw [← hidx] at hv
      change fN (θ i) = c₀ * (N : ℝ) at hv; nlinarith
  let g : ℝ → ℝ := fun t ↦ ((Q N).eval (Complex.exp ((t : ℂ) * Complex.I))).re
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (Complex.continuous_re.comp ((Q N).continuous.comp
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
  let β : Fin (2 * C) → ℝ := fun i ↦ 2 * Real.pi * θ i
  have hβ_mono : StrictMono β := fun i₁ i₂ hi ↦ mul_lt_mul_of_pos_left (hθ_mono hi) (by positivity)
  have hβ_mem : ∀ i : Fin (2 * C), β i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun i ↦
    ⟨mul_nonneg (by positivity) (hθ_mem i).1, by nlinarith [(hθ_mem i).2, Real.pi_pos]⟩
  have hβ_alt : ∀ j : Fin C,
      g (β ⟨2 * j.val, by omega⟩) ≤ -((scale : ℝ) * c₀ * (N : ℝ) / 2) ∧
      (scale : ℝ) * c₀ * (N : ℝ) / 2 ≤ g (β ⟨2 * j.val + 1, by omega⟩) := fun j ↦ by
    have hg_eq : ∀ i : Fin (2 * C), g (β i) = ((Q N).eval (eUnit (θ i))).re := fun i ↦ by
      dsimp only [g, β]; congr 2; rw [eUnit_apply]; congr 1; push_cast; ring
    constructor
    · let i0 : Fin (2 * C) := ⟨2 * j.val, by omega⟩
      rw [hg_eq i0]; have happrox := hQ_approx (θ i0) (hden_nz i0)
      have hv0 : fN (θ i0) = -c₀ * (N : ℝ) := (hθ_val j).1
      rw [hv0, show (scale : ℝ) * (-c₀ * (N : ℝ)) = -((scale : ℝ) * c₀ * (N : ℝ)) by ring]
        at happrox
      linarith [(abs_lt.mp happrox).2]
    · let i1 : Fin (2 * C) := ⟨2 * j.val + 1, by omega⟩
      rw [hg_eq i1]; have happrox := hQ_approx (θ i1) (hden_nz i1)
      have hv1 : fN (θ i1) = c₀ * (N : ℝ) := (hθ_val j).2
      rw [hv1, ← mul_assoc] at happrox
      linarith [(abs_lt.mp happrox).1]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hamp : 0 < (scale : ℝ) * c₀ * (N : ℝ) / 2 := by positivity
  have hosc_g := oscillatesOn_of_alt_bounds (by linarith : -((scale : ℝ) * c₀ * (N : ℝ) / 2) <
      (scale : ℝ) * c₀ * (N : ℝ) / 2) hg_cont hβ_mono hβ_mem hβ_alt
  have hroots_ge := hosc_g.encard_roots_ge hg_cont (by linarith) hamp hC1
  rw [← trigZeroCount_apply] at hroots_ge
  have hle_nat : 2 * C - 1 ≤ d :=
    ENat.natCast_le_natCast.mp (hroots_ge.trans (hQ_roots N (hS'_sub hNS')))
  omega

theorem infinite_le_of_not_eventually_lt {F : ℕ → ℕ∞} {d : ℕ}
    (hnot : ¬ ∀ᶠ N in Filter.atTop, (d : ℕ∞) < F N) :
    ({N : ℕ | 1 ≤ N ∧ F N ≤ (d : ℕ∞)}).Infinite := by
  rw [Filter.not_eventually] at hnot; rw [Set.infinite_iff_exists_gt]; intro a
  rcases (hnot.and_eventually (Filter.eventually_ge_atTop (max (a + 1) 1))).exists with ⟨N, h1, h2⟩
  exact ⟨N, ⟨le_trans (le_max_right _ _) h2, not_lt.mp h1⟩,
    lt_of_lt_of_le (Nat.lt_succ_self a) (le_trans (le_max_left _ _) h2)⟩

theorem exists_le_of_sInf_le {α : Type*} {P : α → Prop} {f : α → ℕ∞} {d : ℕ}
    (h : sInf {f a | (a : α) (_ : P a)} ≤ (d : ℕ∞)) : ∃ a : α, P a ∧ f a ≤ (d : ℕ∞) := by
  have hlt : sInf {f a | (a : α) (_ : P a)} < ((d + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self d)
  rcases sInf_lt_iff.mp hlt with ⟨_, ⟨a, ha, rfl⟩, halt⟩; refine ⟨a, ha, ?_⟩
  by_cases htop : f a = ⊤
  · rw [htop] at halt; exact absurd halt (not_lt_of_ge le_top)
  · lift f a to ℕ using htop with m; rw [Nat.cast_lt] at halt; exact_mod_cast (by omega : m ≤ d)

end

end Papers.arxiv_2312_04454
