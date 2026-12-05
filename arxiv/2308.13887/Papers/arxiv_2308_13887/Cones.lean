module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2308_13887.PGSTAndPST
public import Papers.arxiv_2308_13887.Periodicity

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Real.Irrational

/-!
# Blow-Ups of Cones over Regular Graphs (Section 10)

This module formalizes Section 10 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), under standard Lean axioms.

## Main declarations

- **Theorem 13**:
  `Papers.arxiv_2308_13887.zero_notMem_eigenvalueSupport_coneGraph_apex`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_zero`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_pos`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_coneGraph_apex_iff`,
  `Papers.arxiv_2308_13887.hasProperPGST_blowUp_two_coneGraph_apex_iff`.
- **Example 4**:
  `Papers.arxiv_2308_13887.hasPerfectStateTransferAt_blowUp_two_coneGraph_bot`,
  `Papers.arxiv_2308_13887.hasPerfectStateTransfer_blowUp_two_coneGraph_cycleGraph_iff_odd`,
  `Papers.arxiv_2308_13887.hasProperPGST_blowUp_two_coneGraph_cycleGraph_of_not_isSquare`,
  `Papers.arxiv_2308_13887.isRegularOfDegree_completeBipartiteGraph_same`,
  `Papers.arxiv_2308_13887.not_isSquare_sq_add_eight_mul`,
  `Papers.arxiv_2308_13887.hasProperPGST_blowUp_two_coneGraph_completeBipartite`,
  `Papers.arxiv_2308_13887.coneGraph_completeBipartite_discriminant_ne`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`),
Section 10.

## Formalization Notes

- **Example 4(3) (`arXiv_Version_2.tex:602`)**: For `H = K_{r, r}` (`2 ≤ r`), `H` is
  `r`-regular on `2r` vertices, so the discriminant is `k^2 + 4m = r^2 + 8r` rather than
  `(r - 1)^2 + 4(2r) = r^2 + 6r + 1` as printed in the source (formalized in
  `coneGraph_completeBipartite_discriminant_ne`). Both expressions are non-square for `r ≥ 2`, and
  the conclusion (proper PGST in `blowUp 2 (coneGraph K_{r,r})`) remains valid.
-/

public section

open Filter SimpleGraph
open scoped Matrix Topology

namespace Papers.arxiv_2308_13887

/-! ### 1. Theorem 13 — PST and Proper PGST between Cone Apexes -/

section TheoremThirteen

/-- For any `k`-regular graph `H` on `m ≥ 1` vertices, `0` is not in the eigenvalue support of the
apex `none` in `coneGraph H`. -/
theorem zero_notMem_eigenvalueSupport_coneGraph_apex {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} (hk : H.IsRegularOfDegree k)
    (hm : 1 ≤ Fintype.card V) :
    (0 : ℝ) ∉ (coneGraph H).eigenvalueSupport none := by
  rw [eigenvalueSupport_coneGraph_apex hk hm]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  let m : ℕ := Fintype.card V
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk_lt : (k : ℝ) < Real.sqrt D := by
    rw [Real.lt_sqrt (Nat.cast_nonneg k)]
    dsimp [D]; linarith
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hp_pos : 0 < ((k : ℝ) + Real.sqrt D) / 2 := by linarith [Real.sqrt_pos.mpr hD_pos]
  have hm_neg : ((k : ℝ) - Real.sqrt D) / 2 < 0 := by linarith
  exact ⟨hp_pos.ne, hm_neg.ne'⟩

/-- Helper: PST at `τ > 0` follows when every `θ ∈ σ_{none}(coneGraph H)` satisfies
`exp (-2i θ τ) = -1`. -/
private lemma hasPSTAt_blowUp_two_coneGraph_of_exp {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {τ : ℝ} (hτ_pos : 0 < τ)
    (hexp : ∀ θ ∈ (coneGraph H).eigenvalueSupport none,
      Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1) :
    (blowUp 2 (coneGraph H)).HasPerfectStateTransferAt (0, none) (1, none) τ := by
  have h01 : ((0 : ZMod 2), (none : Option V)) ≠ (1, none) := fun h ↦ by cases h
  refine ((blowUp 2 (coneGraph H)).hasPerfectStateTransferAt_def (0, none) (1, none) τ).mpr
    ⟨h01, hτ_pos, -1, by simp,
      ((blowUp 2 (coneGraph H)).quantumWalk_mulVec_single_eq_smul_iff
        τ (0, none) (1, none) (-1)).mpr ⟨?_, by simp⟩⟩
  rw [quantumWalk_blowUp_apply_of_ne (le_rfl : 2 ≤ 2) (coneGraph H) τ
    (by decide : (0 : ZMod 2) ≠ 1) none]
  have hcongr : ∑ θ ∈ (coneGraph H).eigenvalueSupport none,
      (Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ : ℂ) * (τ : ℂ)) - 1) *
        ((coneGraph H).spectralProj θ none none : ℂ) =
      ∑ θ ∈ (coneGraph H).eigenvalueSupport none,
        (-2 : ℂ) * ((coneGraph H).spectralProj θ none none : ℂ) := by
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hconj := congrArg star (hexp θ hθ)
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat, map_one] at hconj
    have heq : Complex.exp (Complex.I * ((2 : ℕ) : ℂ) * (θ : ℂ) * (τ : ℂ)) = -1 := by
      convert hconj using 2; push_cast; ring
    rw [heq]; ring
  have hdiag : ∑ θ ∈ (coneGraph H).eigenvalueSupport none,
      ((coneGraph H).spectralProj θ none none : ℂ) = 1 := by
    exact_mod_cast (coneGraph H).sum_spectralProj_eigenvalueSupport_diag none
  rw [hcongr, ← Finset.mul_sum, hdiag, mul_one]; norm_num

/-- **Theorem 13(1), `k = 0` PST time**: When `H` is `0`-regular on `m ≥ 1`
vertices, `blowUp 2 (coneGraph H)` has PST between `(0, none)` and `(1, none)` at
`τ = π / (2 * √m)`. -/
theorem hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_zero
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hk : H.IsRegularOfDegree 0) (hm : 1 ≤ Fintype.card V) :
    let m : ℕ := Fintype.card V
    (blowUp 2 (coneGraph H)).HasPerfectStateTransferAt (0, none) (1, none)
      (Real.pi / (2 * Real.sqrt m)) := by
  intro m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  let τ : ℝ := Real.pi / (2 * Real.sqrt m)
  refine hasPSTAt_blowUp_two_coneGraph_of_exp (by positivity) fun θ hθ ↦ ?_
  rw [eigenvalueSupport_coneGraph_apex hk hm] at hθ
  have hsqrt_D : Real.sqrt ((0 : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ)) = 2 * Real.sqrt m := by
    have hD : (0 : ℝ) ^ 2 + 4 * (m : ℝ) = (2 * Real.sqrt m) ^ 2 := by
      rw [zero_pow two_ne_zero, zero_add, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    change Real.sqrt ((0 : ℝ) ^ 2 + 4 * (m : ℝ)) = 2 * Real.sqrt m
    rw [hD, Real.sqrt_sq (by positivity)]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_zero, zero_add, zero_sub] at hθ
  rcases hθ with rfl | rfl
  · rw [hsqrt_D]
    have harg : -2 * Complex.I * ((2 * Real.sqrt m / 2 : ℝ) : ℂ) * (τ : ℂ) =
        -(Real.pi * Complex.I) := by
      have hreal : -2 * (2 * Real.sqrt m / 2) * τ = -Real.pi := by
        dsimp [τ]; field_simp [hsqrt_pos.ne']
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
      push_cast at h1 ⊢; linear_combination h1
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · rw [hsqrt_D]
    have harg : -2 * Complex.I * ((-(2 * Real.sqrt m) / 2 : ℝ) : ℂ) * (τ : ℂ) =
        Real.pi * Complex.I := by
      have hreal : -2 * (-(2 * Real.sqrt m) / 2) * τ = Real.pi := by
        dsimp [τ]; field_simp [hsqrt_pos.ne']
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
      push_cast at h1 ⊢; linear_combination h1
    rw [harg, Complex.exp_pi_mul_I]

/-- **Theorem 13(1), `k > 0` PST time**: When `H` is `k`-regular (`0 < k`) on
`m ≥ 1` vertices and `4 * m = s * (2 * k + s)` for an even nonzero integer `s` with
`padicValInt 2 s < padicValInt 2 (2 * k)`, `blowUp 2 (coneGraph H)` exhibits PST between
`(0, none)` and `(1, none)` at `π / Int.gcd (2 * k) s`. -/
theorem hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_pos
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V) (hk_pos : 0 < k)
    {s : ℤ} (_hs_even : Even s) (hs0 : s ≠ 0)
    (hm_eq : 4 * (Fintype.card V : ℤ) = s * (2 * (k : ℤ) + s))
    (hval : padicValInt 2 s < padicValInt 2 (2 * (k : ℤ))) :
    let g : ℕ := Int.gcd (2 * (k : ℤ)) s
    (blowUp 2 (coneGraph H)).HasPerfectStateTransferAt (0, none) (1, none)
      (Real.pi / (g : ℝ)) := by
  intro g
  let m : ℕ := Fintype.card V
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inr hs0)
  have hg_r_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
  have hg_dvd_2k : (g : ℤ) ∣ 2 * (k : ℤ) := Int.gcd_dvd_left _ _
  have hg_dvd_s : (g : ℤ) ∣ s := Int.gcd_dvd_right _ _
  obtain ⟨p, hp⟩ := hg_dvd_2k
  obtain ⟨q, hq⟩ := hg_dvd_s
  have hp0 : p ≠ 0 := fun h ↦ by rw [h, mul_zero] at hp; omega
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, mul_zero] at hq; exact hs0 hq
  have hg0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_lt : padicValInt 2 q < padicValInt 2 p := by
    have h1 : padicValInt 2 (2 * (k : ℤ)) = padicValInt 2 (g : ℤ) + padicValInt 2 p := by
      conv_lhs => rw [hp]
      exact padicValInt.mul hg0 hp0
    have h2 : padicValInt 2 s = padicValInt 2 (g : ℤ) + padicValInt 2 q := by
      conv_lhs => rw [hq]
      exact padicValInt.mul hg0 hq0
    omega
  have hp_even : Even p := by
    have h1_le : 1 ≤ padicValInt 2 p := by omega
    have hdvd : (2 : ℤ) ^ 1 ∣ p := (padicValInt_dvd_iff 1 p).mpr (Or.inr h1_le)
    rw [pow_one] at hdvd
    exact even_iff_two_dvd.mpr hdvd
  have hq_odd : Odd q := by
    rw [← Int.not_even_iff_odd]
    intro hq_ev
    obtain ⟨p', hp'⟩ := hp_even
    obtain ⟨q', hq'⟩ := hq_ev
    have hdvd1 : 2 * (g : ℤ) ∣ 2 * (k : ℤ) := ⟨p', by rw [hp, hp']; ring⟩
    have hdvd2 : 2 * (g : ℤ) ∣ s := ⟨q', by rw [hq, hq']; ring⟩
    have hdvd_g : 2 * (g : ℤ) ∣ (g : ℤ) := Int.dvd_coe_gcd hdvd1 hdvd2
    have hle : 2 * g ≤ g := Int.ofNat_dvd.mp (by simpa using hdvd_g) |> Nat.le_of_dvd hg_pos
    omega
  have hpq_odd : Odd (p + q) := hp_even.add_odd hq_odd
  have hnegq_odd : Odd (-q) := hq_odd.neg
  let τ : ℝ := Real.pi / (g : ℝ)
  refine hasPSTAt_blowUp_two_coneGraph_of_exp (by positivity) fun θ hθ ↦ ?_
  have hsq : ((k : ℝ) + (s : ℝ)) ^ 2 = (k : ℝ) ^ 2 + 4 * (m : ℝ) := by
    have hz : ((k : ℤ) + s) ^ 2 = (k : ℤ) ^ 2 + 4 * (m : ℤ) := by linarith
    exact_mod_cast hz
  have hsqrt_D : Real.sqrt ((k : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ)) = |(k : ℝ) + (s : ℝ)| := by
    change Real.sqrt ((k : ℝ) ^ 2 + 4 * (m : ℝ)) = |(k : ℝ) + (s : ℝ)|
    rw [← hsq, Real.sqrt_sq_eq_abs]
  have hexp_odd_div (z : ℤ) (hz_odd : Odd z) (hz_eq : 2 * θ = ((g : ℝ) * (z : ℝ))) :
      Complex.exp (-2 * Complex.I * (θ : ℂ) * (τ : ℂ)) = -1 := by
    obtain ⟨w, hw⟩ := hz_odd
    have hreal : -2 * θ * τ = ((-(2 * w + 1) : ℤ) : ℝ) * Real.pi := by
      calc -2 * θ * τ = -(2 * θ) * τ := by ring
        _ = -((g : ℝ) * (z : ℝ)) * (Real.pi / (g : ℝ)) := by rw [hz_eq]
        _ = -(z : ℝ) * Real.pi := by field_simp [hg_r_pos.ne']
        _ = ((-(2 * w + 1) : ℤ) : ℝ) * Real.pi := by
            have : (z : ℝ) = (2 * (w : ℝ) + 1) := by exact_mod_cast hw
            push_cast; rw [this]
    have harg : -2 * Complex.I * (θ : ℂ) * (τ : ℂ) =
        ((-w - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hreal
      push_cast at h1 ⊢; linear_combination h1
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  rw [eigenvalueSupport_coneGraph_apex hk hm] at hθ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases abs_choice ((k : ℝ) + (s : ℝ)) with hpos | hneg
  · rcases hθ with rfl | rfl
    · refine hexp_odd_div (p + q) hpq_odd ?_
      rw [hsqrt_D, hpos]
      have h2k : (2 * (k : ℝ)) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hp
      have hs' : (s : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
      push_cast; linarith
    · refine hexp_odd_div (-q) hnegq_odd ?_
      rw [hsqrt_D, hpos]
      have hs' : (s : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
      push_cast; linarith
  · rcases hθ with rfl | rfl
    · refine hexp_odd_div (-q) hnegq_odd ?_
      rw [hsqrt_D, hneg]
      have hs' : (s : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
      push_cast; linarith
    · refine hexp_odd_div (p + q) hpq_odd ?_
      rw [hsqrt_D, hneg]
      have h2k : (2 * (k : ℝ)) = (g : ℝ) * (p : ℝ) := by exact_mod_cast hp
      have hs' : (s : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
      push_cast; linarith

/-- **Theorem 13(1)**: For a `k`-regular graph `H` on `m ≥ 1` vertices,
`blowUp 2 (coneGraph H)` exhibits PST between `(0, none)` and `(1, none)` if and only if
either `k = 0`, or `0 < k` and there exists an even nonzero integer `s` with
`4 * m = s * (2 * k + s)` and `padicValInt 2 s < padicValInt 2 (2 * k)`. -/
theorem hasPerfectStateTransfer_blowUp_two_coneGraph_apex_iff
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V) :
    (blowUp 2 (coneGraph H)).HasPerfectStateTransfer (0, none) (1, none) ↔
      k = 0 ∨ (0 < k ∧ ∃ s : ℤ, Even s ∧ s ≠ 0 ∧
        4 * (Fintype.card V : ℤ) = s * (2 * (k : ℤ) + s) ∧
        padicValInt 2 s < padicValInt 2 (2 * (k : ℤ))) := by
  let m : ℕ := Fintype.card V
  let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
  let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
  let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  constructor
  · intro hpst
    have htfae := hasPerfectStateTransfer_blowUp_two_tfae (coneGraph H)
      (zero_notMem_eigenvalueSupport_coneGraph_apex hk hm)
    have h1 := (hasPerfectStateTransfer_blowUp_two_iff (coneGraph H)
      (zero_notMem_eigenvalueSupport_coneGraph_apex hk hm)).mp hpst
    have h4 : ∃ (Δ : ℕ) (v : ℕ), (Δ = 1 ∨ (1 < Δ ∧ Squarefree Δ)) ∧
        ∀ θ ∈ (coneGraph H).eigenvalueSupport none,
          ∃ b : ℤ, θ = (b : ℝ) * Real.sqrt Δ ∧ padicValInt 2 b = v :=
      (htfae.out 1 4).mp h1
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inl rfl
    · right
      refine ⟨Nat.pos_of_ne_zero hk0, ?_⟩
      obtain ⟨Δ, v, hΔ, hrep⟩ := h4
      have hsupp := eigenvalueSupport_coneGraph_apex hk hm
      obtain ⟨bp, hbp, hv_p⟩ := hrep lp (hsupp ▸ Finset.mem_insert_self _ _)
      obtain ⟨bm, hbm, hv_m⟩ := hrep lm (hsupp ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))
      have hsum : (k : ℝ) = ((bp + bm : ℤ) : ℝ) * Real.sqrt Δ := by
        have h1 : lp + lm = (k : ℝ) := by dsimp [lp, lm]; ring
        rw [hbp, hbm] at h1; push_cast; linarith
      have hΔ_eq_1 : Δ = 1 := by
        by_contra hne1
        have hsqf : 1 < Δ ∧ Squarefree Δ := hΔ.resolve_left hne1
        have hnot_sq : ¬ IsSquare Δ := by
          rintro ⟨a, ha⟩
          have hu : IsUnit a := hsqf.2 a ⟨1, by simpa [sq] using ha⟩
          rw [Nat.isUnit_iff.mp hu] at ha
          omega
        have hirr : Irrational (Real.sqrt Δ) := irrational_sqrt_natCast_iff.mpr hnot_sq
        have hsum_ne : (bp + bm : ℤ) ≠ 0 := fun h0 ↦ by
          rw [h0, Int.cast_zero, zero_mul] at hsum
          exact hk0 (by exact_mod_cast hsum)
        have hrat : Real.sqrt Δ = (((k : ℚ) / ((bp + bm : ℤ) : ℚ) : ℚ) : ℝ) := by
          have hr : ((bp + bm : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hsum_ne
          push_cast at hr hsum ⊢; rw [eq_div_iff hr]; linarith
        exact hirr ⟨(k : ℚ) / ((bp + bm : ℤ) : ℚ), hrat.symm⟩
      rw [hΔ_eq_1, Nat.cast_one, Real.sqrt_one, mul_one] at hbp hbm hsum
      have hsum_Z : bp + bm = (k : ℤ) := by exact_mod_cast hsum.symm
      have hprod_R : lp * lm = -(m : ℝ) := by
        have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
        calc lp * lm = ((k : ℝ) ^ 2 - Real.sqrt D ^ 2) / 4 := by dsimp [lp, lm]; ring
          _ = ((k : ℝ) ^ 2 - ((k : ℝ) ^ 2 + 4 * (m : ℝ))) / 4 := by rw [hsqD]
          _ = -(m : ℝ) := by ring
      have hprod_Z : bp * bm = -(m : ℤ) := by
        have hr : ((bp * bm : ℤ) : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) := by
          push_cast; rw [← hbp, ← hbm, hprod_R]
        exact_mod_cast hr
      have hbp0 : bp ≠ 0 := fun h ↦ by rw [h, zero_mul] at hprod_Z; omega
      have hbm0 : bm ≠ 0 := fun h ↦ by rw [h, mul_zero] at hprod_Z; omega
      refine ⟨-2 * bm, ⟨-bm, by ring⟩, by omega, ?_, ?_⟩
      · calc 4 * (m : ℤ) = -4 * (bp * bm) := by rw [hprod_Z]; ring
          _ = (-2 * bm) * (2 * (bp + bm) + (-2 * bm)) := by ring
          _ = (-2 * bm) * (2 * (k : ℤ) + (-2 * bm)) := by rw [hsum_Z]
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨a, ha⟩ := hv_p ▸ padicValInt_dvd bp
        obtain ⟨b, hb⟩ := hv_m ▸ padicValInt_dvd bm
        have ha_odd : Odd a := by
          rw [← Int.not_even_iff_odd]
          intro ⟨a', ha'⟩
          have hdvd : (2 : ℤ) ^ (v + 1) ∣ bp := ⟨a', by rw [ha, ha', pow_succ]; ring⟩
          rcases (padicValInt_dvd_iff (v + 1) bp).mp hdvd with h0 | hle
          · exact hbp0 h0
          · rw [hv_p] at hle; omega
        have hb_odd : Odd b := by
          rw [← Int.not_even_iff_odd]
          intro ⟨b', hb'⟩
          have hdvd : (2 : ℤ) ^ (v + 1) ∣ bm := ⟨b', by rw [hb, hb', pow_succ]; ring⟩
          rcases (padicValInt_dvd_iff (v + 1) bm).mp hdvd with h0 | hle
          · exact hbm0 h0
          · rw [hv_m] at hle; omega
        have hab_ev : Even (a + b) := ha_odd.add_odd hb_odd
        obtain ⟨w, hw⟩ := hab_ev
        have h2k_dvd : (2 : ℤ) ^ (v + 2) ∣ 2 * (k : ℤ) := ⟨w, by
          calc 2 * (k : ℤ) = 2 * (bp + bm) := by rw [hsum_Z]
            _ = 2 * ((2 : ℤ) ^ v * (a + b)) := by rw [ha, hb]; ring
            _ = (2 : ℤ) ^ (v + 2) * w := by rw [hw, pow_add]; ring⟩
        have h2k_le : v + 2 ≤ padicValInt 2 (2 * (k : ℤ)) := by
          rcases (padicValInt_dvd_iff (v + 2) (2 * (k : ℤ))).mp h2k_dvd with h0 | hle
          · omega
          · exact hle
        have hval_neg : padicValInt 2 (-(2 * bm)) = padicValInt 2 (2 * bm) := by
          simp [padicValInt]
        have h2_val : padicValInt 2 (2 : ℤ) = 1 := by
          simpa using (padicValInt_self (p := 2))
        have hs_val : padicValInt 2 (-2 * bm) = v + 1 := by
          rw [show (-2 * bm : ℤ) = -(2 * bm) by ring, hval_neg,
            padicValInt.mul two_ne_zero hbm0, h2_val, hv_m]
          omega
        omega
  · rintro (rfl | ⟨hk_pos, s, hs_ev, hs0, hm_eq, hval⟩)
    · exact ((blowUp 2 (coneGraph H)).hasPerfectStateTransfer_def (0, none) (1, none)).mpr
        ⟨_, hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_zero hk hm⟩
    · exact ((blowUp 2 (coneGraph H)).hasPerfectStateTransfer_def (0, none) (1, none)).mpr
        ⟨_, hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_pos hk hm hk_pos hs_ev hs0
          hm_eq hval⟩

/-- **Theorem 13(2)**: For a `k`-regular graph `H` on `m ≥ 1` vertices,
`blowUp 2 (coneGraph H)` admits proper PGST between `(0, none)` and `(1, none)` if and only if
`0 < k` and `¬ IsSquare (k ^ 2 + 4 * m)`. -/
theorem hasProperPGST_blowUp_two_coneGraph_apex_iff
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {k : ℕ} (hk : H.IsRegularOfDegree k) (hm : 1 ≤ Fintype.card V) :
    HasProperPGST (blowUp 2 (coneGraph H)) (0, none) (1, none) ↔
      0 < k ∧ ¬ IsSquare (k ^ 2 + 4 * Fintype.card V) := by
  rw [hasProperPGST_def]
  constructor
  · rintro ⟨_, hnper⟩
    refine ⟨?_, fun hsq ↦ hnper ⟨_, isPeriodicAt_blowUp_coneGraph_apex_of_isSquare hk hm
      hsq.exists_sq.choose_spec 0⟩⟩
    · by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      exact hnper ⟨_, isPeriodicAt_blowUp_coneGraph_apex_of_zero hk hm 0⟩
  · rintro ⟨hk_pos, hnsq⟩
    refine ⟨?_, fun ⟨τ, hτ⟩ ↦
      not_isPeriodicAt_blowUp_coneGraph_apex_of_pos_of_not_isSquare (le_rfl : 2 ≤ 2) hk hm
        hk_pos hnsq 0 τ hτ⟩
    have htfae := hasPGSTWith_blowUp_two_tfae (coneGraph H)
      (zero_notMem_eigenvalueSupport_coneGraph_apex hk hm)
    have h4 : ∀ c : (coneGraph H).eigenvalueSupport none → ℤ,
        (∑ θ : (coneGraph H).eigenvalueSupport none, (c θ : ℝ) * θ.1 = 0) →
        Even (∑ θ : (coneGraph H).eigenvalueSupport none, c θ) := by
      intro c hc
      let m : ℕ := Fintype.card V
      let D : ℝ := (k : ℝ) ^ 2 + 4 * (m : ℝ)
      let lp : ℝ := ((k : ℝ) + Real.sqrt D) / 2
      let lm : ℝ := ((k : ℝ) - Real.sqrt D) / 2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hD_pos : 0 < D := by dsimp [D]; positivity
      have hne : lp ≠ lm := by
        have hs := Real.sqrt_pos.mpr hD_pos
        dsimp [lp, lm]; linarith
      have hlp_mem : lp ∈ (coneGraph H).eigenvalueSupport none := by
        rw [eigenvalueSupport_coneGraph_apex hk hm]; exact Finset.mem_insert_self _ _
      have hlm_mem : lm ∈ (coneGraph H).eigenvalueSupport none := by
        rw [eigenvalueSupport_coneGraph_apex hk hm]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      let p_elt : (coneGraph H).eigenvalueSupport none := ⟨lp, hlp_mem⟩
      let m_elt : (coneGraph H).eigenvalueSupport none := ⟨lm, hlm_mem⟩
      have h_univ : (Finset.univ : Finset ((coneGraph H).eigenvalueSupport none)) =
          {p_elt, m_elt} := by
        ext ⟨θ, hθ⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff, p_elt, m_elt]
        have := eigenvalueSupport_coneGraph_apex hk hm
        rw [this] at hθ
        simpa using hθ
      have hp_ne_m : p_elt ≠ m_elt := fun h ↦ hne (congrArg Subtype.val h)
      have hsum_r : (c p_elt : ℝ) * lp + (c m_elt : ℝ) * lm = 0 := by
        have hc' := hc
        change ∑ θ ∈ Finset.univ, (c θ : ℝ) * θ.1 = 0 at hc'
        rw [h_univ, Finset.sum_pair hp_ne_m] at hc'
        exact hc'
      have hsum_z : ∑ θ : (coneGraph H).eigenvalueSupport none, c θ = c p_elt + c m_elt := by
        rw [h_univ, Finset.sum_pair hp_ne_m]
      have hirrD : Irrational (Real.sqrt D) := by
        have hcast : ((k ^ 2 + 4 * m : ℕ) : ℝ) = D := by push_cast; rfl
        rw [← hcast]
        exact irrational_sqrt_natCast_iff.mpr hnsq
      have hlin : (((c p_elt + c m_elt : ℤ) * (k : ℤ) : ℤ) : ℝ) +
          ((c p_elt - c m_elt : ℤ) : ℝ) * Real.sqrt D = 0 := by
        have h2 := congrArg (fun x : ℝ ↦ 2 * x) hsum_r
        push_cast; dsimp [lp, lm] at h2; linarith
      have hsub0 : c p_elt - c m_elt = 0 := by
        by_contra hne0
        let q : ℚ := -((c p_elt + c m_elt : ℤ) * (k : ℤ) : ℚ) / ((c p_elt - c m_elt : ℤ) : ℚ)
        have hr' : ((c p_elt : ℝ) - (c m_elt : ℝ)) ≠ 0 := by
          have : (c p_elt - c m_elt : ℤ) ≠ 0 := hne0
          exact_mod_cast this
        have hdiv : (q : ℝ) = Real.sqrt D := by
          dsimp [q]; push_cast at hlin ⊢; rw [div_eq_iff hr']; linarith
        exact hirrD ⟨q, hdiv⟩
      have hadd0 : (c p_elt + c m_elt : ℤ) * (k : ℤ) = 0 := by
        rw [hsub0, Int.cast_zero, zero_mul, add_zero] at hlin
        exact_mod_cast hlin
      have hsum0 : c p_elt + c m_elt = 0 := (mul_eq_zero.mp hadd0).resolve_right (by omega)
      rw [hsum_z, hsum0]
      exact ⟨0, rfl⟩
    obtain ⟨τ, hτ⟩ := (htfae.out 4 1).mp h4
    exact ((blowUp 2 (coneGraph H)).hasPrettyGoodStateTransfer_def (0, none) (1, none)).mpr
      ⟨-1, τ, hτ⟩

end TheoremThirteen

/-! ### 2. Example 4 — Empty Graphs, Cycles, and Complete Bipartite Graphs -/

section ExampleFour

/-- **Example 4(1)**: For `1 ≤ m`, `blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))`
has PST between `(0, none)` and `(1, none)` at `τ = π / (2 * √m)`. -/
theorem hasPerfectStateTransferAt_blowUp_two_coneGraph_bot {m : ℕ} (hm : 1 ≤ m) :
    (blowUp 2 (coneGraph (⊥ : SimpleGraph (Fin m)))).HasPerfectStateTransferAt
      (0, none) (1, none) (Real.pi / (2 * Real.sqrt m)) := by
  have hdeg : (⊥ : SimpleGraph (Fin m)).IsRegularOfDegree 0 := fun _ ↦ by simp
  simpa using hasPerfectStateTransferAt_blowUp_two_coneGraph_apex_of_zero hdeg
    (by simpa using hm)

/-- **Example 4(2a)**: For `3 ≤ m` with `IsSquare (m + 1)`,
`blowUp 2 (coneGraph (cycleGraph m))` has PST between `(0, none)` and `(1, none)` iff `Odd m`. -/
theorem hasPerfectStateTransfer_blowUp_two_coneGraph_cycleGraph_iff_odd {m : ℕ} (hm : 3 ≤ m)
    (hsq : IsSquare (m + 1)) :
    (blowUp 2 (coneGraph (cycleGraph m))).HasPerfectStateTransfer (0, none) (1, none) ↔
      Odd m := by
  have hk : (cycleGraph m).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by omega)
  have hm1 : 1 ≤ Fintype.card (Fin m) := by simp; omega
  rw [hasPerfectStateTransfer_blowUp_two_coneGraph_apex_iff hk hm1]
  simp only [OfNat.ofNat_ne_zero, zero_lt_two, Fintype.card_fin, true_and, false_or]
  obtain ⟨r, hr⟩ := hsq
  have hr_eq : m + 1 = r ^ 2 := by simpa [sq] using hr
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_val : padicValInt 2 (2 : ℤ) = 1 := by
    simpa using (padicValInt_self (p := 2))
  have h4_val : padicValInt 2 (2 * ((2 : ℕ) : ℤ)) = 2 := by
    rw [Nat.cast_ofNat, padicValInt.mul two_ne_zero two_ne_zero, h2_val]
  constructor
  · rintro ⟨s, hs_ev, hs0, hm_eq, hval⟩
    rw [h4_val] at hval
    have hs_eq : (s + 2) ^ 2 = (2 * (r : ℤ)) ^ 2 := by
      have hm_z : (m : ℤ) + 1 = (r : ℤ) ^ 2 := by exact_mod_cast hr_eq
      push_cast at hm_eq
      calc (s + 2) ^ 2 = 4 * (m : ℤ) + 4 := by linarith [hm_eq]
        _ = (2 * (r : ℤ)) ^ 2 := by linear_combination 4 * hm_z
    have hnot4 : ¬ (4 : ℤ) ∣ s := fun hdvd ↦ by
      have h2_le : 2 ≤ padicValInt 2 s := by
        have hdvd2 : (2 : ℤ) ^ 2 ∣ s := by simpa using hdvd
        rcases (padicValInt_dvd_iff 2 s).mp hdvd2 with h0 | hle
        · exact absurd h0 hs0
        · exact hle
      omega
    obtain ⟨s₀, hs₀⟩ := hs_ev
    have hs₀_odd : Odd s₀ := by
      rw [← Int.not_even_iff_odd]
      intro ⟨t, ht⟩
      exact hnot4 ⟨t, by linarith⟩
    have hr_ev : Even (r : ℤ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_eq with heq | heq
      · have hs_val : s₀ + 1 = (r : ℤ) := by linarith
        rw [← hs_val]; exact hs₀_odd.add_odd odd_one
      · have hs_val : -(s₀ + 1) = (r : ℤ) := by linarith
        rw [← hs_val]; exact (hs₀_odd.add_odd odd_one).neg
    obtain ⟨t, ht⟩ := hr_ev
    have hrt_nat : Even r := ⟨t.natAbs, by
      zify at *; rw [abs_of_nonneg (by linarith)]
      have : (r : ℤ) = t + t := ht
      linarith⟩
    obtain ⟨u, hu⟩ := hrt_nat
    refine ⟨2 * u ^ 2 - 1, ?_⟩
    have h1 : r ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
    omega
  · rintro ⟨u, rfl⟩
    have hr_ev : Even r := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨t, rfl⟩ := hodd
      have hpar : 2 * u + 2 = 4 * (t * (t + 1)) + 1 := by linarith
      omega
    obtain ⟨t, rfl⟩ := hr_ev
    have ht_pos : 1 ≤ t := by nlinarith
    refine ⟨2 * ((t : ℤ) * 2 - 1), ⟨2 * (t : ℤ) - 1, by ring⟩, by omega, ?_, ?_⟩
    · have hm_z : (2 * (u : ℤ) + 1) + 1 = ((t : ℤ) + (t : ℤ)) ^ 2 := by exact_mod_cast hr_eq
      push_cast
      linear_combination 4 * hm_z
    · rw [h4_val]
      have hodd : Odd ((2 * (t : ℤ) - 1 : ℤ)) := ⟨(t : ℤ) - 1, by ring⟩
      have hnot2 : ¬ (2 : ℤ) ∣ (2 * (t : ℤ) - 1) := by
        rw [← even_iff_two_dvd, Int.not_even_iff_odd]; exact hodd
      have hval_odd : padicValInt 2 (2 * (t : ℤ) - 1) = 0 := by
        by_contra hne0
        have hd : (2 : ℤ) ^ 1 ∣ 2 * (t : ℤ) - 1 :=
          (padicValInt_dvd_iff 1 _).mpr (Or.inr (Nat.pos_of_ne_zero hne0))
        rw [pow_one] at hd; exact hnot2 hd
      rw [show 2 * ((t : ℤ) * 2 - 1) = 2 * (2 * (t : ℤ) - 1) by ring,
        padicValInt.mul two_ne_zero (by omega), h2_val, hval_odd]
      norm_num

/-- **Example 4(2b)**: For `3 ≤ m` with `¬ IsSquare (m + 1)`,
`blowUp 2 (coneGraph (cycleGraph m))` exhibits proper PGST between `(0, none)` and `(1, none)`. -/
theorem hasProperPGST_blowUp_two_coneGraph_cycleGraph_of_not_isSquare {m : ℕ} (hm : 3 ≤ m)
    (hnsq : ¬ IsSquare (m + 1)) :
    HasProperPGST (blowUp 2 (coneGraph (cycleGraph m))) (0, none) (1, none) := by
  have hk : (cycleGraph m).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph (by omega)
  have hm1 : 1 ≤ Fintype.card (Fin m) := by simp; omega
  rw [hasProperPGST_blowUp_two_coneGraph_apex_iff hk hm1]
  refine ⟨by norm_num, ?_⟩
  rintro ⟨r, hr⟩
  have hr_eq : 4 + 4 * m = r ^ 2 := by simpa [sq] using hr
  have hr_ev : 2 ∣ r := by
    by_contra hodd
    obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp (fun hev ↦ hodd (even_iff_two_dvd.mp hev))
    rw [ht] at hr_eq; ring_nf at hr_eq; omega
  obtain ⟨q, rfl⟩ := hr_ev
  exact hnsq ⟨q, by linarith⟩

/-- The balanced complete bipartite graph `K_{r, r}` is `r`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_same (r : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin r)).Adj] :
    (completeBipartiteGraph (Fin r) (Fin r)).IsRegularOfDegree r := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  rcases x with i | i
  · have hnb : (completeBipartiteGraph (Fin r) (Fin r)).neighborFinset (Sum.inl i) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | b) <;> simp
    rw [hnb, Finset.card_map, Finset.card_fin]
  · have hnb : (completeBipartiteGraph (Fin r) (Fin r)).neighborFinset (Sum.inr i) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (a | b) <;> simp
    rw [hnb, Finset.card_map, Finset.card_fin]

/-- For `2 ≤ r`, `r ^ 2 + 8 * r` is never a perfect square. -/
theorem not_isSquare_sq_add_eight_mul {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsSquare (r ^ 2 + 8 * r) := by
  rintro ⟨a, ha⟩
  have ha_eq : r ^ 2 + 8 * r = a ^ 2 := by simpa [sq] using ha
  have hlt_top : a < r + 4 := by nlinarith
  have hr5 : r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r := by omega
  rcases hr5 with rfl | rfl | rfl | hr_ge
  · have : 4 < a := by nlinarith
    have : a < 5 := by nlinarith
    omega
  · have : 5 < a := by nlinarith
    have : a < 6 := by nlinarith
    omega
  · have : 6 < a := by nlinarith
    have : a < 7 := by nlinarith
    omega
  · have hgt : r + 3 < a := by nlinarith
    omega

/-- **Example 4(3)**: For every `2 ≤ r`,
`blowUp 2 (coneGraph (completeBipartiteGraph (Fin r) (Fin r)))` exhibits proper PGST between
`(0, none)` and `(1, none)`. -/
theorem hasProperPGST_blowUp_two_coneGraph_completeBipartite {r : ℕ} (hr : 2 ≤ r)
    [DecidableRel (completeBipartiteGraph (Fin r) (Fin r)).Adj] :
    HasProperPGST (blowUp 2 (coneGraph (completeBipartiteGraph (Fin r) (Fin r))))
      (0, none) (1, none) := by
  have hk := isRegularOfDegree_completeBipartiteGraph_same r
  have hm1 : 1 ≤ Fintype.card (Fin r ⊕ Fin r) := by simp; omega
  rw [hasProperPGST_blowUp_two_coneGraph_apex_iff hk hm1]
  refine ⟨by omega, ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  simpa [show 4 * (r + r) = 8 * r by ring] using not_isSquare_sq_add_eight_mul hr

/-- **Example 4(3) (`arXiv_Version_2.tex:602`) erratum check**: The actual discriminant
`r^2 + 4 * (2r) = r^2 + 8r` differs from `(r - 1)^2 + 4 * (2r)` printed in the source for every
`2 ≤ r`. -/
theorem coneGraph_completeBipartite_discriminant_ne {r : ℕ} (hr : 2 ≤ r) :
    r ^ 2 + 4 * Fintype.card (Fin r ⊕ Fin r) ≠ (r - 1) ^ 2 + 4 * (2 * r) := by
  rw [Fintype.card_sum, Fintype.card_fin]
  intro h
  zify [show 1 ≤ r by omega] at h
  ring_nf at h
  omega

end ExampleFour

end Papers.arxiv_2308_13887
