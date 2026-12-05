module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Tuvi Etzion,
   "Permutations that Separate Close Elements, and Rectangle Packings in the Torus",
   arXiv:2306.03685, https://arxiv.org/abs/2306.03685, DOI: https://doi.org/10.37236/12711.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03685.JumpersMap

import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.GCD

/-!
# Jumper-Permutation Bijection (`thm:extremal_perms`)

This module completes Section 4 (`sec:morestructure`) of `arXiv:2306.03685` (Blackburn and Etzion,
"Permutations that Separate Close Elements, and Rectangle Packings in the Torus") under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), constructing `jumperToPerm`, verifying
that it produces a clockwise `(s, k)`-clash-free permutation fixing `0` (`jumperToPerm_spec`),
proving the two-sided inverse identities (`permToJumper_jumperToPerm` and
`jumperToPerm_permToJumper`), and establishing the explicit equivalence `extremalPermsEquiv` and
Theorem `thm_extremal_perms`.

## Main declarations

- `Papers.arxiv_2306_03685.jumperToPerm`,
  `Papers.arxiv_2306_03685.jumperToPerm_apply_coord`: permutation associated with an
  `(s, k, n)`-jumper.
- `Papers.arxiv_2306_03685.jumperToPerm_spec`: `jumperToPerm` is `(s, k)`-clash-free,
  clockwise, and fixes `0`.
- `Papers.arxiv_2306_03685.permToJumper_jumperToPerm`,
  `Papers.arxiv_2306_03685.jumperToPerm_permToJumper`: mutual inverse identities between
  `permToJumper` and `jumperToPerm`.
- `Papers.arxiv_2306_03685.extremalPermsEquiv`,
  `Papers.arxiv_2306_03685.thm_extremal_perms`: explicit bijection between clockwise
  `(s, k)`-clash-free permutations fixing `0` and `jumperSet s k n` (`thm:extremal_perms`).
-/

public section

namespace Papers.arxiv_2306_03685

/-! ### `jumperToPerm` and Shift Lemmas -/

/-- Permutation associated with an `(s, k, n)`-jumper `(a, b)` under `k < n`, `s = (n - 1) / k`,
and `d_s * d_k ∣ n`. -/
noncomputable def jumperToPerm {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    Equiv.Perm (ZMod n) :=
  jumperPerm hkn hs hdvd hJ

/-- Evaluation of `jumperToPerm` on coordinate `(α, ℓ, m)`. -/
theorem jumperToPerm_apply_coord {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (α : Fin (n / (Nat.gcd n s * Nat.gcd n k)))
    (ℓ : Fin (Nat.gcd n k)) (m : Fin (Nat.gcd n s)) :
    jumperToPerm hkn hs hdvd hJ
        ((((α.val * Nat.gcd n k + ℓ.val) * s : ℕ) : ℤ) +
          intPrefixSum a (m.val : ℤ) : ZMod n) =
      (((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
        (α.val : ℤ) * ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ℤ) : ZMod n) :=
  jumperPerm_coordFun hkn hs hdvd hJ (α, ℓ, m)

private theorem jumperToPerm_coordEquiv {n s k : ℕ} (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s)) :
    jumperToPerm hkn hs hdvd hJ (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 p) =
      jumperTargetFun n s k b p :=
  jumperPerm_coordEquiv hkn hs hdvd hJ p

private theorem jumperToPerm_coord_eq {n s k : ℕ} (hn_pos : 0 < n) (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) {x : ZMod n}
    (p : Fin (n / (Nat.gcd n s * Nat.gcd n k)) ×
      Fin (Nat.gcd n k) × Fin (Nat.gcd n s))
    (hx : x = jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 p) :
    jumperToPerm hkn hs hdvd hJ x = jumperTargetFun n s k b p := by
  subst hx
  exact jumperPerm_coordEquiv hkn hs hdvd hJ p

private theorem zmod_mul_M_dk_s_eq_zero {n s k : ℕ}
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) (q : ℤ) :
    ((q * ((n / (Nat.gcd n s * Nat.gcd n k) : ℕ) : ℤ) *
      (Nat.gcd n k : ℤ) * (s : ℤ) : ℤ) : ZMod n) = 0 := by
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  set M := n / (d_s * d_k)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, s = d_s * t := Nat.gcd_dvd_right n s
  have hn_eq : (d_s : ℤ) * (d_k : ℤ) * (M : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have h1 : q * (M : ℤ) * (d_k : ℤ) * (s : ℤ) = (q * (t : ℤ)) * (n : ℤ) := by
    calc q * (M : ℤ) * (d_k : ℤ) * (s : ℤ)
        = q * (M : ℤ) * (d_k : ℤ) * ((d_s : ℤ) * (t : ℤ)) := by rw [ht]; push_cast; rfl
      _ = (q * (t : ℤ)) * ((d_s : ℤ) * (d_k : ℤ) * (M : ℤ)) := by ring
      _ = (q * (t : ℤ)) * (n : ℤ) := by rw [hn_eq]
  rw [h1, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]

private theorem zmod_mul_M_sum_b_eq_zero {n s k : ℕ}
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {b : ℤ → ℤ}
    (hdvd_b : (Nat.gcd n s * Nat.gcd n k : ℤ) ∣
      ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ)) (q : ℤ) :
    ((q * ((n / (Nat.gcd n s * Nat.gcd n k) : ℕ) : ℤ) *
      ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ℤ) : ZMod n) = 0 := by
  set d_s := Nat.gcd n s
  set d_k := Nat.gcd n k
  set M := n / (d_s * d_k)
  obtain ⟨r_b, hrb⟩ := hdvd_b
  have hn_eq : (d_s : ℤ) * (d_k : ℤ) * (M : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have h1 : q * (M : ℤ) * ∑ t ∈ Finset.range d_k, b (t : ℤ) = (q * r_b) * (n : ℤ) := by
    calc q * (M : ℤ) * ∑ t ∈ Finset.range d_k, b (t : ℤ)
        = q * (M : ℤ) * ((d_s : ℤ) * (d_k : ℤ) * r_b) := by rw [hrb]
      _ = (q * r_b) * ((d_s : ℤ) * (d_k : ℤ) * (M : ℤ)) := by ring
      _ = (q * r_b) * (n : ℤ) := by rw [hn_eq]
  rw [h1, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]

private theorem jumperToPerm_shift_m {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (α : Fin (n / (Nat.gcd n s * Nat.gcd n k)))
    (ℓ : Fin (Nat.gcd n k)) (m : Fin (Nat.gcd n s)) :
    jumperToPerm hkn hs hdvd hJ
        (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 (α, ℓ, m) +
          (a (m.val : ℤ) : ZMod n)) =
      jumperToPerm hkn hs hdvd hJ
        (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 (α, ℓ, m)) + (k : ZMod n) := by
  have hn_pos : 0 < n := by omega
  let d_s := Nat.gcd n s
  let d_k := Nat.gcd n k
  let M := n / (Nat.gcd n s * Nat.gcd n k)
  obtain ⟨hds_pos, _, hM_pos⟩ := gcd_pos_triple hn_pos hdvd
  let σ_a := ∑ t ∈ Finset.range d_s, a (t : ℤ)
  let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  by_cases hm1 : m.val + 1 < d_s
  · have hx : jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ℓ, m) + (a (m.val : ℤ) : ZMod n) =
        jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ℓ, ⟨m.val + 1, hm1⟩) := by
      simp only [jumperCoordEquiv_apply, jumperCoordFun_apply]
      rw [show ((m.val + 1 : ℕ) : ℤ) = (m.val : ℤ) + 1 by push_cast; rfl, intPrefixSum_add_one]
      push_cast
      ring
    rw [jumperToPerm_coord_eq hn_pos hkn hs hdvd hJ _ hx, jumperToPerm_coordEquiv]
    simp only [jumperTargetFun_apply]
    push_cast
    ring
  · have hm_eq : m.val + 1 = d_s := by omega
    obtain ⟨Δα, hΔα1, hΔα2⟩ := jumper_wraparound_step hk hkn hs hdvd hJ
    have hM_pos_z : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
    let α' : Fin M := ⟨(((α.val : ℤ) + Δα) % (M : ℤ)).toNat, by
      have hnonneg := Int.emod_nonneg ((α.val : ℤ) + Δα) hM_pos_z.ne'
      have hlt := Int.emod_lt_of_pos ((α.val : ℤ) + Δα) hM_pos_z
      change (((α.val : ℤ) + Δα) % (M : ℤ)).toNat < M
      omega⟩
    have hα'_cast : (α'.val : ℤ) = ((α.val : ℤ) + Δα) % (M : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg ((α.val : ℤ) + Δα) hM_pos_z.ne')
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (α.val : ℤ) + Δα = (α'.val : ℤ) + q * (M : ℤ) := by
      refine ⟨((α.val : ℤ) + Δα) / (M : ℤ), ?_⟩
      rw [hα'_cast]
      linarith [Int.mul_ediv_add_emod ((α.val : ℤ) + Δα) (M : ℤ)]
    have hqM_n := zmod_mul_M_dk_s_eq_zero hdvd q
    have hqM_b := zmod_mul_M_sum_b_eq_zero hdvd hJ.2.2.1.2 q
    have hx : jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ℓ, m) + (a (m.val : ℤ) : ZMod n) =
        jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α', ℓ, ⟨0, hds_pos⟩) := by
      simp only [jumperCoordEquiv_apply, jumperCoordFun_apply]
      have hsum_full : intPrefixSum a (m.val : ℤ) + a (m.val : ℤ) = σ_a := by
        rw [← intPrefixSum_add_one, show (m.val : ℤ) + 1 = (d_s : ℤ) by omega,
          intPrefixSum_natCast]
      rw [add_assoc, ← Int.cast_add, hsum_full, Nat.cast_zero, intPrefixSum_zero,
        Int.cast_zero, add_zero]
      have hstep : ((((α.val * d_k + ℓ.val) * s : ℕ) : ℤ) + σ_a : ZMod n) =
          ((((α'.val * d_k + ℓ.val) * s : ℕ) : ℤ) : ZMod n) := by
        push_cast
        rw [← hΔα1]
        have hcalc : ((α.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) +
            Δα * (d_k : ℤ) * (s : ℤ) =
            ((α'.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) +
              q * (M : ℤ) * (d_k : ℤ) * (s : ℤ) := by
          calc ((α.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) +
                Δα * (d_k : ℤ) * (s : ℤ)
              = (((α.val : ℤ) + Δα) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) := by ring
            _ = (((α'.val : ℤ) + q * (M : ℤ)) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) := by
                rw [hq]
            _ = ((α'.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) +
                q * (M : ℤ) * (d_k : ℤ) * (s : ℤ) := by ring
        have h1 : (((((α.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) +
            Δα * (d_k : ℤ) * (s : ℤ) : ℤ)) : ZMod n) =
            ((((α'.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) : ℤ) : ZMod n) := by
          rw [hcalc, Int.cast_add, hqM_n, add_zero]
        simpa using h1
      exact hstep
    rw [jumperToPerm_coord_eq hn_pos hkn hs hdvd hJ _ hx, jumperToPerm_coordEquiv]
    simp only [jumperTargetFun_apply, Nat.cast_zero, zero_mul, zero_sub]
    have hm_z : ((m.val : ℤ) + 1) * (k : ℤ) = (d_s : ℤ) * (k : ℤ) := by
      rw [show (m.val : ℤ) + 1 = (d_s : ℤ) by omega]
    have hcalc : (((0 : ℤ) - intPrefixSum b (ℓ.val : ℤ) - (α'.val : ℤ) * σ_b : ℤ) : ZMod n) -
        ((((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
          (α.val : ℤ) * σ_b : ℤ) : ZMod n) + (k : ZMod n)) = 0 := by
      have h1 : (0 : ℤ) - intPrefixSum b (ℓ.val : ℤ) - (α'.val : ℤ) * σ_b -
          ((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
            (α.val : ℤ) * σ_b + (k : ℤ)) =
          -((d_s : ℤ) * (k : ℤ) + Δα * σ_b) + q * (M : ℤ) * σ_b := by
        have hα_sub : (α.val : ℤ) - (α'.val : ℤ) = q * (M : ℤ) - Δα := by linarith
        calc (0 : ℤ) - intPrefixSum b (ℓ.val : ℤ) - (α'.val : ℤ) * σ_b -
            ((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
              (α.val : ℤ) * σ_b + (k : ℤ))
            = -(((m.val : ℤ) + 1) * (k : ℤ)) + ((α.val : ℤ) - (α'.val : ℤ)) * σ_b := by ring
          _ = -((d_s : ℤ) * (k : ℤ)) + (q * (M : ℤ) - Δα) * σ_b := by rw [hm_z, hα_sub]
          _ = -((d_s : ℤ) * (k : ℤ) + Δα * σ_b) + q * (M : ℤ) * σ_b := by ring
      calc (((0 : ℤ) - intPrefixSum b (ℓ.val : ℤ) - (α'.val : ℤ) * σ_b : ℤ) : ZMod n) -
          ((((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
            (α.val : ℤ) * σ_b : ℤ) : ZMod n) + (k : ZMod n))
          = (((0 : ℤ) - intPrefixSum b (ℓ.val : ℤ) - (α'.val : ℤ) * σ_b -
              ((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
                (α.val : ℤ) * σ_b + (k : ℤ)) : ℤ) : ZMod n) := by push_cast; ring
        _ = ((-((d_s : ℤ) * (k : ℤ) + Δα * σ_b) + q * (M : ℤ) * σ_b : ℤ) : ZMod n) := by rw [h1]
        _ = -(((d_s : ℤ) * (k : ℤ) + Δα * σ_b : ℤ) : ZMod n) +
              ((q * (M : ℤ) * σ_b : ℤ) : ZMod n) := by push_cast; ring
        _ = 0 := by rw [hΔα2, hqM_b, neg_zero, add_zero]
    dsimp only [σ_b, d_k] at hcalc
    rw [zero_sub] at hcalc
    exact sub_eq_zero.mp hcalc

private theorem jumperToPerm_shift_ℓ {n s k : ℕ} (hkn : k < n)
    (hs : s = (n - 1) / k) (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {a b : ℤ → ℤ} (hJ : IsJumper n s k a b)
    (α : Fin (n / (Nat.gcd n s * Nat.gcd n k)))
    (ℓ : Fin (Nat.gcd n k)) (m : Fin (Nat.gcd n s)) :
    jumperToPerm hkn hs hdvd hJ
        (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 (α, ℓ, m) + (s : ZMod n)) +
        (b (ℓ.val : ℤ) : ZMod n) =
      jumperToPerm hkn hs hdvd hJ
        (jumperCoordEquiv (by omega) hdvd a hJ.2.2.2.1.1 (α, ℓ, m)) := by
  have hn_pos : 0 < n := by omega
  let d_k := Nat.gcd n k
  let M := n / (Nat.gcd n s * Nat.gcd n k)
  obtain ⟨_, hdk_pos, hM_pos⟩ := gcd_pos_triple hn_pos hdvd
  let σ_b := ∑ t ∈ Finset.range d_k, b (t : ℤ)
  by_cases hℓ1 : ℓ.val + 1 < d_k
  · have hx : jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ℓ, m) + (s : ZMod n) =
        jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ⟨ℓ.val + 1, hℓ1⟩, m) := by
      simp only [jumperCoordEquiv_apply, jumperCoordFun_apply]
      push_cast
      ring
    rw [jumperToPerm_coord_eq hn_pos hkn hs hdvd hJ _ hx, jumperToPerm_coordEquiv]
    simp only [jumperTargetFun_apply]
    rw [show ((ℓ.val + 1 : ℕ) : ℤ) = (ℓ.val : ℤ) + 1 by push_cast; rfl, intPrefixSum_add_one]
    push_cast
    ring
  · have hℓ_eq : ℓ.val + 1 = d_k := by omega
    let α' : Fin M := ⟨(α.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    have hα'_cast : (α'.val : ℤ) = ((α.val : ℤ) + 1) % (M : ℤ) :=
      (Int.natCast_emod (α.val + 1) M).trans (by push_cast; rfl)
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (α.val : ℤ) + 1 = (α'.val : ℤ) + q * (M : ℤ) := by
      refine ⟨((α.val : ℤ) + 1) / (M : ℤ), ?_⟩
      rw [hα'_cast]
      linarith [Int.mul_ediv_add_emod ((α.val : ℤ) + 1) (M : ℤ)]
    have hqM_n := zmod_mul_M_dk_s_eq_zero hdvd q
    have hqM_b := zmod_mul_M_sum_b_eq_zero hdvd hJ.2.2.1.2 q
    have hx : jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α, ℓ, m) + (s : ZMod n) =
        jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1 (α', ⟨0, hdk_pos⟩, m) := by
      simp only [jumperCoordEquiv_apply, jumperCoordFun_apply, add_zero]
      have hℓ_z : (ℓ.val : ℤ) + 1 = (d_k : ℤ) := by exact_mod_cast hℓ_eq
      have hcalc : ((((α.val * d_k + ℓ.val) * s : ℕ) : ℤ) + (s : ℤ)) =
          ((α'.val * d_k : ℕ) : ℤ) * (s : ℤ) + q * (M : ℤ) * (d_k : ℤ) * (s : ℤ) := by
        have hstep1 : (((α.val * d_k + ℓ.val) * s : ℕ) : ℤ) + (s : ℤ) =
            ((α.val : ℤ) + 1) * (d_k : ℤ) * (s : ℤ) := by
          push_cast
          calc ((α.val : ℤ) * (d_k : ℤ) + (ℓ.val : ℤ)) * (s : ℤ) + (s : ℤ)
              = ((α.val : ℤ) * (d_k : ℤ) + ((ℓ.val : ℤ) + 1)) * (s : ℤ) := by ring
            _ = ((α.val : ℤ) * (d_k : ℤ) + (d_k : ℤ)) * (s : ℤ) := by rw [hℓ_z]
            _ = ((α.val : ℤ) + 1) * (d_k : ℤ) * (s : ℤ) := by ring
        rw [hstep1, hq]
        push_cast
        ring
      have h1 : ((((((α.val * d_k + ℓ.val) * s : ℕ) : ℤ) + (s : ℤ) : ℤ)) : ZMod n) =
          ((((α'.val * d_k : ℕ) : ℤ) * (s : ℤ) : ℤ) : ZMod n) := by
        rw [hcalc, Int.cast_add, hqM_n, add_zero]
      push_cast at h1 ⊢
      calc (((α.val : ZMod n) * (d_k : ZMod n) + (ℓ.val : ZMod n)) * (s : ZMod n) +
            (intPrefixSum a (m.val : ℤ) : ZMod n)) + (s : ZMod n)
          = ((((α.val : ZMod n) * (d_k : ZMod n) + (ℓ.val : ZMod n)) * (s : ZMod n) +
              (s : ZMod n))) + (intPrefixSum a (m.val : ℤ) : ZMod n) := by ring
        _ = (α'.val : ZMod n) * (d_k : ZMod n) * (s : ZMod n) +
              (intPrefixSum a (m.val : ℤ) : ZMod n) := by rw [h1]
    rw [jumperToPerm_coord_eq hn_pos hkn hs hdvd hJ _ hx, jumperToPerm_coordEquiv]
    simp only [jumperTargetFun_apply, Nat.cast_zero, intPrefixSum_zero, sub_zero]
    have hsum_full : intPrefixSum b (ℓ.val : ℤ) + b (ℓ.val : ℤ) = σ_b := by
      rw [← intPrefixSum_add_one, show (ℓ.val : ℤ) + 1 = (d_k : ℤ) by omega,
        intPrefixSum_natCast]
    have hα_b : (((α'.val : ℤ) * σ_b : ℤ) : ZMod n) =
        ((((α.val + 1 : ℤ) * σ_b : ℤ)) : ZMod n) := by
      have h1 : ((α.val + 1 : ℤ) * σ_b : ℤ) = (α'.val : ℤ) * σ_b + q * (M : ℤ) * σ_b := by
        rw [hq]; ring
      rw [h1, Int.cast_add, hqM_b, add_zero]
    dsimp only [σ_b, d_k] at hα_b hsum_full
    have hsum_cast : (intPrefixSum b (ℓ.val : ℤ) : ZMod n) + (b (ℓ.val : ℤ) : ZMod n) =
        ∑ x ∈ Finset.range (Nat.gcd n k), (b (x : ℤ) : ZMod n) := by
      rw [← Int.cast_add, hsum_full, Int.cast_sum]
    push_cast at hα_b ⊢
    rw [hα_b, ← hsum_cast]
    ring

/-! ### `jumperToPerm_spec` and Two-Sided Inverse Identities -/

/-- The permutation `jumperToPerm` associated with an `(s, k, n)`-jumper is
`(s, k)`-clash-free, clockwise, and fixes `0`. -/
theorem jumperToPerm_spec {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hs : s = (n - 1) / k)
    (hrk : n - s * k < k) (hrs : n - s * k < s)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    IsClashFree n s k (jumperToPerm hkn hs hdvd hJ) ∧
      IsClockwise n s k (jumperToPerm hkn hs hdvd hJ) ∧
      jumperToPerm hkn hs hdvd hJ 0 = 0 := by
  have hs' : n = s * k + (n - s * k) ∧ 1 ≤ n - s * k := by
    obtain ⟨hn_eq, hr_ge⟩ := standing_of_div hk hkn
    rw [← hs] at hn_eq hr_ge
    exact ⟨hn_eq, hr_ge⟩
  have hn5 : 5 ≤ n := (standing_bounds hs'.1 hs'.2 hrs hrk).2.2.1
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hds_pos, hdk_pos, hM_pos⟩ := gcd_pos_triple hn_pos hdvd
  let π := jumperToPerm hkn hs hdvd hJ
  have hcf : IsClashFree n s k π := isClashFree_jumperPerm hk hkn hs hdvd hJ
  have h0 : π 0 = 0 := by
    have hcoord0 : jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1
        (⟨0, hM_pos⟩, ⟨0, hdk_pos⟩, ⟨0, hds_pos⟩) = 0 := by
      simp [jumperCoordFun_apply]
    have h := jumperToPerm_coordEquiv hkn hs hdvd hJ (⟨0, hM_pos⟩, ⟨0, hdk_pos⟩, ⟨0, hds_pos⟩)
    rw [hcoord0] at h
    simpa [π, jumperTargetFun_apply] using h
  refine ⟨hcf, fun i ↦ ?_, h0⟩
  obtain ⟨⟨α, ℓ, m⟩, rfl⟩ := (jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1).surjective i
  refine ⟨⟨(a (m.val : ℤ)).toNat, ?_, ?_, ?_⟩, ⟨(b (ℓ.val : ℤ)).toNat, ?_, ?_, ?_⟩⟩
  · have ha1 := (hJ.2.1.1 (m.val : ℤ)).1
    omega
  · have has := (hJ.2.1.1 (m.val : ℤ)).2
    omega
  · have hcast : ((a (m.val : ℤ)).toNat : ZMod n) = (a (m.val : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := (hJ.2.1.1 (m.val : ℤ)).1; omega)]
    rw [hcast]
    exact jumperToPerm_shift_m hk hkn hs hdvd hJ α ℓ m
  · have hb1 := (hJ.2.1.2 (ℓ.val : ℤ)).1
    omega
  · have hbk := (hJ.2.1.2 (ℓ.val : ℤ)).2
    omega
  · have hcast : ((b (ℓ.val : ℤ)).toNat : ZMod n) = (b (ℓ.val : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by have := (hJ.2.1.2 (ℓ.val : ℤ)).1; omega)]
    rw [hcast]
    exact jumperToPerm_shift_ℓ hkn hs hdvd hJ α ℓ m

private theorem periodic_eq_of_lt {f g : ℤ → ℤ} {d : ℕ} (hd : 0 < d)
    (hf : ∀ t : ℤ, f (t + (d : ℤ)) = f t) (hg : ∀ t : ℤ, g (t + (d : ℤ)) = g t)
    (hfg : ∀ m < d, f (m : ℤ) = g (m : ℤ)) : f = g := by
  ext t
  have hper : ∀ (h : ℤ → ℤ), (∀ x, h (x + (d : ℤ)) = h x) → ∀ q : ℤ,
      h (q * (d : ℤ) + t % (d : ℤ)) = h (t % (d : ℤ)) := by
    intro h hh q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k + 1) * (d : ℤ) + t % (d : ℤ) = (k * (d : ℤ) + t % (d : ℤ)) + (d : ℤ) by ring,
        hh, ih]
    | pred k ih =>
      have hs := hh ((-(k : ℤ) - 1) * (d : ℤ) + t % (d : ℤ))
      rw [show (-(k : ℤ) - 1) * (d : ℤ) + t % (d : ℤ) + (d : ℤ) =
        -(k : ℤ) * (d : ℤ) + t % (d : ℤ) by ring, ih] at hs
      exact hs.symm
  have hdiv : (t / (d : ℤ)) * (d : ℤ) + t % (d : ℤ) = t := by
    linarith [Int.mul_ediv_add_emod t (d : ℤ)]
  have hmod_nonneg : 0 ≤ t % (d : ℤ) := Int.emod_nonneg t (by omega)
  have hmod_lt : (t % (d : ℤ)).toNat < d := by
    have := Int.emod_lt_of_pos t (Int.natCast_pos.mpr hd)
    omega
  have h1 := hfg (t % (d : ℤ)).toNat hmod_lt
  rw [Int.toNat_of_nonneg hmod_nonneg] at h1
  calc f t = f ((t / (d : ℤ)) * (d : ℤ) + t % (d : ℤ)) := by rw [hdiv]
    _ = f (t % (d : ℤ)) := hper f hf (t / (d : ℤ))
    _ = g (t % (d : ℤ)) := h1
    _ = g ((t / (d : ℤ)) * (d : ℤ) + t % (d : ℤ)) := (hper g hg (t / (d : ℤ))).symm
    _ = g t := by rw [hdiv]

/-- Left-inverse property: extracting the jumper of `jumperToPerm hkn hs hdvd hJ`
recovers `(a, b)`. -/
theorem permToJumper_jumperToPerm {n s k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hs : s = (n - 1) / k)
    (hrk : n - s * k < k) (hrs : n - s * k < s)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) {a b : ℤ → ℤ} (hJ : IsJumper n s k a b) :
    permToJumper n s k (jumperToPerm hkn hs hdvd hJ) = (a, b) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hdiv : k * s + (n - 1) % k = n - 1 := by rw [hs]; exact Nat.div_add_mod (n - 1) k
  rw [mul_comm] at hdiv
  let r := n - s * k
  have hn : n = s * k + r := by omega
  have hr1 : 1 ≤ r := by omega
  obtain ⟨_, _, _, _, _, _, _⟩ := standing_bounds hn hr1 hrs hrk
  obtain ⟨hds_pos, hdk_pos, hM_pos⟩ := gcd_pos_triple hn_pos hdvd
  let π := jumperToPerm hkn hs hdvd hJ
  obtain ⟨_, hcw, _⟩ := jumperToPerm_spec hk hkn hs hrk hrs hdvd hJ
  have hcoord_m : ∀ (m : ℕ) (hm : m < Nat.gcd n s), (intPrefixSum a (m : ℤ) : ZMod n) =
      jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1
        (⟨0, hM_pos⟩, ⟨0, hdk_pos⟩, ⟨m, hm⟩) := by
    intro m _
    simp only [jumperCoordEquiv_apply, jumperCoordFun_apply, Nat.cast_zero,
      zero_mul, zero_add, Int.cast_zero]
  have hgw_prefix : ∀ m < Nat.gcd n s,
      gapWidth n s k π (intPrefixSum a (m : ℤ) : ZMod n) = (a (m : ℤ)).toNat := by
    intro m hm
    let u := (a (m : ℤ)).toNat
    have ha_rng := hJ.2.1.1 (m : ℤ)
    have hu_cast : (u : ZMod n) = (a (m : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hshift := jumperToPerm_shift_m hk hkn hs hdvd hJ
      ⟨0, hM_pos⟩ ⟨0, hdk_pos⟩ ⟨m, hm⟩
    rw [← hcoord_m m hm, ← hu_cast] at hshift
    have htop : topPerm n s k π (intPrefixSum a (m : ℤ) : ZMod n) =
        (intPrefixSum a (m : ℤ) : ZMod n) + (u : ZMod n) :=
      π.injective (by rw [pi_topPerm, hshift])
    rw [gapWidth_def, htop, add_sub_cancel_left, leeWeight_natCast_eq hn_pos (by omega)]
  have htop_pow_lt : ∀ m ≤ Nat.gcd n s,
      (topPerm n s k π ^ m) 0 = (intPrefixSum a (m : ℤ) : ZMod n) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        topPerm_eq_add_gapWidth_of_isClockwise hn hr1 hrs hrk hcw,
        hgw_prefix m (by omega)]
      have ha_nn : 0 ≤ a (m : ℤ) := by have := (hJ.2.1.1 (m : ℤ)).1; omega
      have ha_cast : ((a (m : ℤ)).toNat : ZMod n) = (a (m : ℤ) : ZMod n) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg ha_nn]
      rw [ha_cast, ← Int.cast_add, ← intPrefixSum_add_one]
      push_cast
      rfl
  have hcoord_ℓ : ∀ (ℓ : ℕ) (hℓ : ℓ < Nat.gcd n k), (rightPerm n s ^ ℓ) 0 =
      jumperCoordEquiv hn_pos hdvd a hJ.2.2.2.1.1
        (⟨0, hM_pos⟩, ⟨ℓ, hℓ⟩, ⟨0, hds_pos⟩) := by
    intro ℓ _
    simp only [jumperCoordEquiv_apply, jumperCoordFun_apply, rightPerm_pow_apply,
      Nat.cast_zero, zero_mul, zero_add, intPrefixSum_zero, Int.cast_zero, add_zero,
      Int.cast_natCast]
  have hgap_b_lt : ∀ ℓ < Nat.gcd n k,
      gapHeight n s k π ((rightPerm n s ^ ℓ) 0) = (b (ℓ : ℤ)).toNat := by
    intro ℓ hℓ
    let v := (b (ℓ : ℤ)).toNat
    have hb_rng := hJ.2.1.2 (ℓ : ℤ)
    have hv_cast : (v : ZMod n) = (b (ℓ : ℤ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hshift := jumperToPerm_shift_ℓ hkn hs hdvd hJ
      ⟨0, hM_pos⟩ ⟨ℓ, hℓ⟩ ⟨0, hds_pos⟩
    rw [← hcoord_ℓ ℓ hℓ, ← hv_cast] at hshift
    have hsub : π ((rightPerm n s ^ ℓ) 0) -
        π ((rightPerm n s ^ ℓ) 0 + (s : ZMod n)) = (v : ZMod n) := by
      rw [← hshift]
      ring
    rw [gapHeight_eq, hsub, leeWeight_natCast_eq hn_pos (by omega)]
  refine Prod.ext ?_ ?_
  · change permToJumperA n s k π = a
    refine periodic_eq_of_lt hds_pos (permToJumperA_periodic n s k π) hJ.1.1 fun m hm ↦ ?_
    rw [permToJumperA_natCast_of_lt hm π, htop_pow_lt m hm.le, hgw_prefix m hm]
    exact Int.toNat_of_nonneg (by have := (hJ.2.1.1 (m : ℤ)).1; omega)
  · change permToJumperB n s k π = b
    refine periodic_eq_of_lt hdk_pos (permToJumperB_periodic n s k π) hJ.1.2 fun ℓ hℓ ↦ ?_
    rw [permToJumperB_natCast_of_lt hℓ π, hgap_b_lt ℓ hℓ]
    exact Int.toNat_of_nonneg (by have := (hJ.2.1.2 (ℓ : ℤ)).1; omega)

/-- Right-inverse property: reconstructing a permutation from `permToJumper n s k π`
recovers `π` when `π` is clash-free, clockwise, and fixes `0`. -/
theorem jumperToPerm_permToJumper {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hkn : k < n) (hs : s = (n - 1) / k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n)
    {π : Equiv.Perm (ZMod n)} (hπ : IsClashFree n s k π)
    (hcw : IsClockwise n s k π) (h0 : π 0 = 0) :
    jumperToPerm hkn hs hdvd (isJumper_permToJumper hn hr1 hrs hrk hdvd hπ hcw) = π := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  let hJ := isJumper_permToJumper hn hr1 hrs hrk hdvd hπ hcw
  let a := permToJumperA n s k π
  let b := permToJumperB n s k π
  ext x
  obtain ⟨⟨α, ℓ, m⟩, rfl⟩ :=
    (jumperCoordEquiv hn_pos hdvd (permToJumper n s k π).1 hJ.2.2.2.1.1).surjective x
  rw [jumperToPerm_coordEquiv hkn hs hdvd hJ (α, ℓ, m)]
  simp only [jumperTargetFun_apply, jumperCoordEquiv_apply, jumperCoordFun_apply]
  change (((m.val : ℤ) * (k : ℤ) - intPrefixSum b (ℓ.val : ℤ) -
      (α.val : ℤ) * ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ℤ) : ZMod n) =
    π ((((α.val * Nat.gcd n k + ℓ.val) * s : ℕ) : ℤ) +
      intPrefixSum a (m.val : ℤ) : ZMod n)
  have ha_sum : (intPrefixSum a (m.val : ℤ) : ZMod n) = (topPerm n s k π ^ m.val) 0 := by
    rw [intPrefixSum_natCast, Int.cast_sum]
    have hcongr : ∑ t ∈ Finset.range m.val, (a (t : ℤ) : ZMod n) =
        ∑ t ∈ Finset.range m.val,
          (gapWidth n s k π ((topPerm n s k π ^ t) 0) : ZMod n) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_lt : t < Nat.gcd n s := lt_trans (Finset.mem_range.mp ht) m.isLt
      dsimp only [a]
      rw [permToJumperA_natCast_of_lt ht_lt π, Int.cast_natCast]
    rw [hcongr, ← Nat.cast_sum,
      topPerm_pow_eq_of_isClockwise hn hr1 hrs hrk hcw m.val 0, zero_add]
  have hcomm : Commute (rightPerm n s) (topPerm n s k π) :=
    Equiv.Perm.ext fun z ↦ (topPerm_rightPerm_comm hn hr1 hrs hrk hπ z).symm
  have harg : ((((α.val * Nat.gcd n k + ℓ.val) * s : ℕ) : ℤ) : ZMod n) +
      (intPrefixSum a (m.val : ℤ) : ZMod n) =
      (topPerm n s k π ^ m.val) ((rightPerm n s ^ (α.val * Nat.gcd n k + ℓ.val)) 0) := by
    rw [Int.cast_natCast, ha_sum, add_comm, ← rightPerm_pow_apply]
    simp only [← Equiv.Perm.mul_apply, (hcomm.pow_pow (α.val * Nat.gcd n k + ℓ.val) m.val).eq]
  rw [harg, pi_topPerm_pow, rightPerm_pow_apply,
    pi_add_mul_s_eq_of_isClockwise hn hr1 hrs hrk hcw (α.val * Nat.gcd n k + ℓ.val) 0, h0]
  have hb_sum : ((∑ t ∈ Finset.range (α.val * Nat.gcd n k + ℓ.val),
      gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) : ℕ) : ZMod n) =
      ((α.val : ℤ) * ∑ t ∈ Finset.range (Nat.gcd n k), b (t : ℤ) : ZMod n) +
        (intPrefixSum b (ℓ.val : ℤ) : ZMod n) := by
    rw [Nat.cast_sum]
    have hcongr : ∑ t ∈ Finset.range (α.val * Nat.gcd n k + ℓ.val),
        (gapHeight n s k π (0 + ((t * s : ℕ) : ZMod n)) : ZMod n) =
        ∑ t ∈ Finset.range (α.val * Nat.gcd n k + ℓ.val), (b (t : ℤ) : ZMod n) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← rightPerm_pow_apply, gapHeight_rightPerm_pow_mod hn hr1 hrs hrk hπ t 0]
      dsimp only [b]
      rw [permToJumperB_natCast n s k t π, Int.cast_natCast]
    rw [hcongr, ← Int.cast_sum, ← intPrefixSum_natCast,
      show ((α.val * Nat.gcd n k + ℓ.val : ℕ) : ℤ) =
        (α.val : ℤ) * (Nat.gcd n k : ℤ) + (ℓ.val : ℤ) by push_cast; rfl,
      intPrefixSum_periodic_add b (Nat.gcd n k) (permToJumperB_periodic n s k π)
        (α.val : ℤ) (ℓ.val : ℤ)]
    push_cast
    rfl
  rw [hb_sum]
  push_cast
  ring

/-! ### Explicit Equivalence `extremalPermsEquiv` and `thm:extremal_perms` -/

private theorem div_sub_one_eq_of_eq_mul_add {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrk : r < k) : s = (n - 1) / k := by
  have hk0 : 0 < k := by omega
  have h1 : n - 1 = k * s + (r - 1) := by rw [hn, mul_comm s k]; omega
  rw [h1, Nat.mul_add_div hk0, Nat.div_eq_of_lt (by omega), add_zero]

/-- Explicit bijection between clockwise `(s, k)`-clash-free permutations `π` with `π 0 = 0`
and the set `jumperSet s k n` of `(s, k, n)`-jumpers (`main.tex:545-548`). -/
noncomputable def extremalPermsEquiv {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    {π : Equiv.Perm (ZMod n) // IsClashFree n s k π ∧ IsClockwise n s k π ∧ π 0 = 0} ≃
      ↥(jumperSet s k n) where
  toFun π := ⟨permToJumper n s k π.1,
    (mem_jumperSet_iff s k n _).mpr (isJumper_permToJumper hn hr1 hrs hrk hdvd π.2.1 π.2.2.1)⟩
  invFun ab :=
    have hs : s = (n - 1) / k := div_sub_one_eq_of_eq_mul_add hn hr1 hrk
    have hkn : k < n := (standing_bounds hn hr1 hrs hrk).2.2.2.2.1
    have hJ : IsJumper n s k ab.1.1 ab.1.2 := (mem_jumperSet_iff s k n ab.1).mp ab.2
    ⟨jumperToPerm hkn hs hdvd hJ,
      jumperToPerm_spec (by omega) hkn hs (by omega) (by omega) hdvd hJ⟩
  left_inv π := by
    ext x
    exact congrArg (· x)
      (jumperToPerm_permToJumper hn hr1 hrs hrk
        (standing_bounds hn hr1 hrs hrk).2.2.2.2.1
        (div_sub_one_eq_of_eq_mul_add hn hr1 hrk) hdvd π.2.1 π.2.2.1 π.2.2.2)
  right_inv ab :=
    Subtype.ext (permToJumper_jumperToPerm (by omega)
      (standing_bounds hn hr1 hrs hrk).2.2.2.2.1
      (div_sub_one_eq_of_eq_mul_add hn hr1 hrk)
      (by omega) (by omega) hdvd ((mem_jumperSet_iff s k n ab.1).mp ab.2))

/-- Parametric form of `thm:extremal_perms`: under `n = s * k + r` with `1 ≤ r < s, k` and
`d_s * d_k ∣ n`, there is a bijection between clockwise `(s, k)`-clash-free permutations
fixing `0` and `(s, k, n)`-jumpers. -/
theorem thm_extremal_perms_of_params {n s k r : ℕ}
    (hn : n = s * k + r) (hr1 : 1 ≤ r) (hrs : r < s) (hrk : r < k)
    (hdvd : Nat.gcd n s * Nat.gcd n k ∣ n) :
    Nonempty
      ({π : Equiv.Perm (ZMod n) // IsClashFree n s k π ∧ IsClockwise n s k π ∧ π 0 = 0} ≃
        ↥(jumperSet s k n)) :=
  ⟨extremalPermsEquiv hn hr1 hrs hrk hdvd⟩

/-- Classification of extremal clockwise clash-free permutations (`thm:extremal_perms`):
for `1 ≤ k < n`, `s = (n - 1) / k`, `r = n - s * k` with `r < k` and `r < s`, and
`Nat.gcd n s * Nat.gcd n k ∣ n`, there is a bijection between clockwise `(s, k)`-clash-free
permutations `π` with `π 0 = 0` and `(s, k, n)`-jumpers `jumperSet s k n`. -/
theorem thm_extremal_perms {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hrk : n - (n - 1) / k * k < k) (hrs : n - (n - 1) / k * k < (n - 1) / k)
    (hdvd : Nat.gcd n ((n - 1) / k) * Nat.gcd n k ∣ n) :
    let s := (n - 1) / k
    Nonempty
      ({π : Equiv.Perm (ZMod n) // IsClashFree n s k π ∧ IsClockwise n s k π ∧ π 0 = 0} ≃
        ↥(jumperSet s k n)) := by
  intro s
  obtain ⟨hn, hr1⟩ := standing_of_div hk hkn
  exact thm_extremal_perms_of_params hn hr1 hrs hrk hdvd

end Papers.arxiv_2306_03685
