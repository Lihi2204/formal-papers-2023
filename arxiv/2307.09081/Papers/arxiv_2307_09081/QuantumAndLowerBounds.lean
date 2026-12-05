module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Papers.arxiv_2307_09081.SpecialFamilies

import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quantum Walk Periodicity, Perfect State Transfer Obstruction, and Lower-Bound Sharpness

Formalization of integral circulant graph spectral integrality, continuous-time quantum walk
periodicity, Section 4 perfect state transfer analysis (`n = 4` and `n = 24` boundary examples
and the `n > 4` minimal-connected obstruction), and Section 4 `diam = 2` lower-bound sharpness
in Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of integral
circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.icgEigenvalue`, `Papers.arxiv_2307_09081.icgEigenvalue_def`,
  `Papers.arxiv_2307_09081.adjMatrix_icgGraph_mulVec_char`,
  `Papers.arxiv_2307_09081.exists_int_eq_of_mem_spectrumMultiset_icgGraph`,
  `Papers.arxiv_2307_09081.isPeriodicAt_icgGraph_two_pi`,
  `Papers.arxiv_2307_09081.isPeriodicGraph_icgGraph`,
  `Papers.arxiv_2307_09081.quantumWalk_icgGraph_zero_apply`: Ramanujan-sum eigenvalues,
  spectral integrality, universal periodicity, and quantum walk Fourier expansion.
* `Papers.arxiv_2307_09081.hasPerfectStateTransfer_icgGraph_four_one`,
  `Papers.arxiv_2307_09081.hasPerfectStateTransfer_icgGraph_twentyFour_one_twelve`,
  `Papers.arxiv_2307_09081.not_hasPerfectStateTransfer_of_minimal_connected_gt_four`,
  `Papers.arxiv_2307_09081.not_diam_eq_maxDiamBound_of_minimal_pst_gt_four`: boundary examples
  attaining `maxDiamBound` with PST (`n = 4, D = {1}` and `n = 24, D = {1, 12}`) and
  non-existence for minimal-connected `icgGraph n D` with `n > 4`.
* `Papers.arxiv_2307_09081.diam_icgGraph_singleton_one_eq_two_iff`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_of_one_mem_ssubset`,
  `Papers.arxiv_2307_09081.diam_icgGraph_one_two_pow_eq_two`,
  `Papers.arxiv_2307_09081.diam_icgGraph_eq_two_of_one_two_pow_subset_ssubset`,
  `Papers.arxiv_2307_09081.counterexample_sec4_six_card_one`,
  `Papers.arxiv_2307_09081.exists_diam_eq_two_of_card`: sharp `diam = 2` attainability across
  order parities and cardinalities, plus the `n = 6, |D| = 1` obstruction.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 1 (lines 245–257) &
  Section 2 (lines 369–377): spectral integrality, periodicity, and quantum walk expansion.
* Section 4 (lines 1256–1268): PST boundary examples and `n > 4` minimal-connected obstruction.
* Section 4 (lines 1273–1300; Klotz and Sander 2007, Theorem 9): `diam = 2` sharpness.

## Formalization Notes

1. Section 4 (line 1257 of `arXiv:2307.09081v1`): no-PST at diameter `r(n)` has two exceptions,
   `n = 4, D = {1}` (minimal-connected, `diam = 2 = r(4)`, PST `0 ↔ 2`) and `n = 24, D = {1, 12}`
   (non-minimal connected, `diam = 3 = r(24)`, PST `0 ↔ 12`), holding for all `n > 4` under
   minimal connectedness (`not_hasPerfectStateTransfer_of_minimal_connected_gt_four`).
2. Section 4 (line 1273 of `arXiv:2307.09081v1`): `diam(ICG_n(D)) = 2` is unattainable at
   `|D| = 1` when `n` is even and not a power of `2` (e.g. `n = 6`, `D = {1}` has `diam = 3`;
   `counterexample_sec4_six_card_one`), requiring `2 ≤ |D| < |D_n|` (`exists_diam_eq_two_of_card`).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph
open scoped Matrix

/-! ### 1. Integral Spectrum, Character Eigenvectors, and Quantum Walk Periodicity -/

/-- Integer eigenvalue `λ_r = ∑ d ∈ D, c_{n / d}(r)` of `icgGraph n D` associated with the
additive character `x ↦ ZMod.stdAddChar (r * x)` via Ramanujan sums. -/
def icgEigenvalue (n : ℕ) (D : Finset ℕ) (r : ℕ) : ℤ :=
  ∑ d ∈ D, ZMod.intRamanujanSum (n / d) r

theorem icgEigenvalue_def (n : ℕ) (D : Finset ℕ) (r : ℕ) :
    icgEigenvalue n D r = ∑ d ∈ D, ZMod.intRamanujanSum (n / d) r := by rfl

private noncomputable def icgCharVec (n : ℕ) [NeZero n] (r : ZMod n) : ZMod n → ℂ :=
  fun x ↦ ZMod.stdAddChar (r * x)

private lemma stdAddChar_mul_div {n d : ℕ} [NeZero n] (hd : d ∣ n) (hq : 0 < n / d)
    (r : ZMod n) (y : ℕ) :
    let _ : NeZero (n / d) := ⟨hq.ne'⟩
    ZMod.stdAddChar (r * ((d * y : ℕ) : ZMod n)) =
      ZMod.stdAddChar ((r.val : ZMod (n / d)) * (y : ZMod (n / d))) := by
  intro _
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'
  have hq_ne : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hn_cast : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [show r * ((d * y : ℕ) : ZMod n) = (((d * (r.val * y) : ℕ) : ℤ) : ZMod n) by
      rw [Int.cast_natCast]; conv_lhs => rw [← ZMod.natCast_zmod_val r]
      simp only [Nat.cast_mul]; ring,
    show (r.val : ZMod (n / d)) * (y : ZMod (n / d)) =
      (((r.val * y : ℕ) : ℤ) : ZMod (n / d)) by rw [Int.cast_natCast, Nat.cast_mul],
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1; rw [hn_cast]; push_cast; field_simp

private lemma sum_gcd_layer_stdAddChar {n d : ℕ} [NeZero n] (hd : d ∈ n.properDivisors)
    (r : ZMod n) :
    (∑ s ∈ Finset.univ.filter (fun s : ZMod n ↦ s ≠ 0 ∧ Nat.gcd s.val n = d),
      ZMod.stdAddChar (r * s)) = (ZMod.intRamanujanSum (n / d) r.val : ℂ) := by
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n)
  have hnq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
  have hq_gt : 1 < n / d := by nlinarith
  let _ : NeZero (n / d) := ⟨by omega⟩
  rw [← ZMod.ramanujanSum_natCast_eq_intRamanujanSum (n / d) r.val,
    ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_bij (fun s _ ↦ s.val / d) ?_ ?_ ?_ ?_
  · intro s hs; have hs' := (Finset.mem_filter.mp hs).2
    have hd_vs : d ∣ s.val := hs'.2 ▸ Nat.gcd_dvd_left s.val n
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (hnq.symm ▸ s.val_lt)), Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
    exact Nat.eq_of_mul_eq_mul_left hd_pos
      (by rw [mul_one, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hd_vs, hnq, hs'.2])
  · intro s₁ hs₁ s₂ hs₂ heq
    have h₁ := (Finset.mem_filter.mp hs₁).2.2 ▸ Nat.gcd_dvd_left s₁.val n
    have h₂ := (Finset.mem_filter.mp hs₂).2.2 ▸ Nat.gcd_dvd_left s₂.val n
    apply ZMod.val_injective; rw [← Nat.mul_div_cancel' h₁, heq, Nat.mul_div_cancel' h₂]
  · intro y hy; rw [Finset.mem_filter, Finset.mem_range] at hy
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hy; omega
    let s : ZMod n := ((d * y : ℕ) : ZMod n)
    have hs_val : s.val = d * y :=
      ZMod.val_natCast_of_lt (hnq ▸ Nat.mul_lt_mul_of_pos_left hy.1 hd_pos)
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hs0 ↦ ?_,
      by rw [hs_val, ← hnq, Nat.gcd_mul_left, hy.2.gcd_eq_one, mul_one]⟩,
      by rw [hs_val, Nat.mul_div_right _ hd_pos]⟩
    rw [hs0, ZMod.val_zero] at hs_val; have := Nat.mul_pos hd_pos hy_pos; omega
  · intro s hs
    have hd_vs := (Finset.mem_filter.mp hs).2.2 ▸ Nat.gcd_dvd_left s.val n
    conv_lhs => rw [show s = ((d * (s.val / d) : ℕ) : ZMod n) by
      rw [Nat.mul_div_cancel' hd_vs, ZMod.natCast_zmod_val]]
    exact stdAddChar_mul_div hd_dvd (by omega) r (s.val / d)

/-- Each additive character `x ↦ ZMod.stdAddChar (r * x)` is an eigenvector of the complex
adjacency matrix of `icgGraph n D` (`D ⊆ n.properDivisors`) with integer eigenvalue
`icgEigenvalue n D r.val`. -/
theorem adjMatrix_icgGraph_mulVec_char {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj] (r : ZMod n) :
    ((icgGraph n (D : Set ℕ)).adjMatrix ℂ).mulVec (fun x : ZMod n ↦ ZMod.stdAddChar (r * x)) =
      (icgEigenvalue n D r.val : ℂ) • (fun x : ZMod n ↦ ZMod.stdAddChar (r * x)) := by
  classical
  ext x
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul, ite_mul,
    one_mul, zero_mul]
  have hbij : (∑ y : ZMod n,
      if (icgGraph n (D : Set ℕ)).Adj x y then ZMod.stdAddChar (r * y) else 0) =
      ∑ s : ZMod n,
        if s ≠ 0 ∧ Nat.gcd s.val n ∈ D then ZMod.stdAddChar (r * (x - s)) else 0 := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, icgGraph_adj, Finset.mem_coe]
    congr 1; exact propext (and_congr_left' sub_ne_zero.symm)
  have hset : Finset.univ.filter (fun s : ZMod n ↦ s ≠ 0 ∧ Nat.gcd s.val n ∈ D) =
      D.biUnion (fun d ↦ Finset.univ.filter (fun s : ZMod n ↦ s ≠ 0 ∧ Nat.gcd s.val n = d)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨h0, hd⟩ ↦ ⟨_, hd, h0, rfl⟩, fun ⟨d, hd, h0, heq⟩ ↦ ⟨h0, heq ▸ hd⟩⟩
  rw [hbij, ← Finset.sum_filter, hset, Finset.sum_biUnion (fun d₁ _ d₂ _ hne ↦
      Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
        hne ((Finset.mem_filter.mp hs₁).2.2.symm.trans (Finset.mem_filter.mp hs₂).2.2)),
    icgEigenvalue_def, Int.cast_sum, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hterm : (∑ s ∈ Finset.univ.filter (fun s : ZMod n ↦ s ≠ 0 ∧ Nat.gcd s.val n = d),
      ZMod.stdAddChar (r * (x - s))) = ZMod.stdAddChar (r * x) *
      ∑ s ∈ Finset.univ.filter (fun s : ZMod n ↦ s ≠ 0 ∧ Nat.gcd s.val n = d),
        ZMod.stdAddChar ((-r) * s) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show r * (x - s) = r * x + (-r) * s by ring, AddChar.map_add_eq_mul]
  rw [hterm, sum_gcd_layer_stdAddChar (hD hd) (-r)]; congr 2
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (((ZMod.intCast_eq_intCast_iff _ _ n).mp
    (by simp)).symm : -(r.val : ℤ) ≡ ((-r).val : ℤ) [ZMOD (n : ℤ)])
  have hnd : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_properDivisors.mp (hD hd)).1).symm
  rw [show ((-r).val : ℤ) = -(r.val : ℤ) + ((d : ℤ) * k) * ((n / d : ℕ) : ℤ) by
      linear_combination hk + k * hnd,
    ZMod.intRamanujanSum_add_mul_right, ZMod.intRamanujanSum_neg_right]

private lemma eq_zero_of_forall_mulVec_char_eq_zero {n : ℕ} [NeZero n]
    {M : Matrix (ZMod n) (ZMod n) ℂ}
    (h : ∀ r : ZMod n, M *ᵥ icgCharVec n r = 0) : M = 0 := by
  have hvec : ∀ Φ : ZMod n → ℂ, M *ᵥ Φ = 0 := fun Φ ↦ by
    have hinv : Φ = ∑ r : ZMod n, (((n : ℂ)⁻¹ * ZMod.dft Φ r) • icgCharVec n r) := by
      ext x; rw [← congrFun (ZMod.dft.symm_apply_apply Φ) x, ZMod.invDFT_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, icgCharVec, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hinv, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Matrix.mulVec_smul, h r, smul_zero]
  ext i j; simpa using congrFun (hvec (Pi.single j 1)) i

private lemma spectralProj_map_mulVec_char_eq_zero_of_ne {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj]
    (θ : ℝ) (r : ZMod n) (hne : (θ : ℂ) ≠ (icgEigenvalue n D r.val : ℂ)) :
    ((icgGraph n (D : Set ℕ)).spectralProj θ).map Complex.ofRealHom *ᵥ icgCharVec n r = 0 := by
  let G := icgGraph n (D : Set ℕ)
  let P : Matrix (ZMod n) (ZMod n) ℂ := (G.spectralProj θ).map Complex.ofRealHom
  have hPA : P * G.adjMatrix ℂ = (θ : ℂ) • P := by
    have hmap := congrArg (Matrix.map · Complex.ofRealHom) (G.spectralProj_mul_adjMatrix θ)
    rwa [Matrix.map_mul, show (G.adjMatrix ℝ).map Complex.ofRealHom = G.adjMatrix ℂ by
        ext i j; simp [adjMatrix_apply],
      show (θ • G.spectralProj θ).map Complex.ofRealHom = (θ : ℂ) • P by
        ext i j; simp [P]] at hmap
  have hsub : ((θ : ℂ) - (icgEigenvalue n D r.val : ℂ)) • (P *ᵥ icgCharVec n r) = 0 := by
    rw [sub_smul, ← Matrix.smul_mulVec, ← hPA, ← Matrix.mulVec_mulVec]
    dsimp only [G]
    rw [show icgCharVec n r = fun x ↦ ZMod.stdAddChar (r * x) from rfl,
      adjMatrix_icgGraph_mulVec_char hD r, Matrix.mulVec_smul, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Every eigenvalue of `icgGraph n D` (`1 ≤ n`, `D ⊆ n.properDivisors`) belongs to the range of
`r ↦ (icgEigenvalue n D r.val : ℝ)` and is therefore an integer. -/
theorem exists_int_eq_of_mem_spectrumMultiset_icgGraph {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj] {θ : ℝ}
    (hθ : θ ∈ (icgGraph n (D : Set ℕ)).spectrumMultiset) :
    θ ∈ Set.range (fun r : ZMod n ↦ (icgEigenvalue n D r.val : ℝ)) ∧ ∃ z : ℤ, (z : ℝ) = θ := by
  let G := icgGraph n (D : Set ℕ)
  have hPC_ne : (G.spectralProj θ).map Complex.ofRealHom ≠ 0 := fun h0 ↦
    ((G.spectralProj_eq_zero_iff θ).mp (by ext i j; simpa using congrArg (fun M ↦ M i j) h0))
      (by rwa [Multiset.mem_toFinset, ← G.spectrumMultiset_def])
  obtain ⟨r, hr⟩ : ∃ r : ZMod n,
      ((G.spectralProj θ).map Complex.ofRealHom) *ᵥ icgCharVec n r ≠ 0 := by
    by_contra hall; push Not at hall; exact hPC_ne (eq_zero_of_forall_mulVec_char_eq_zero hall)
  have heq_r : θ = (icgEigenvalue n D r.val : ℝ) := by exact_mod_cast (by
    by_contra hne; exact hr (spectralProj_map_mulVec_char_eq_zero_of_ne hD θ r hne) :
    (θ : ℂ) = (icgEigenvalue n D r.val : ℂ))
  exact ⟨⟨r, heq_r.symm⟩, icgEigenvalue n D r.val, heq_r.symm⟩

private lemma sum_spectralProj_map_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ θ ∈ G.spectrumMultiset.toFinset, (G.spectralProj θ).map Complex.ofRealHom = 1 := by
  rw [G.spectrumMultiset_def]
  have hsum := congrArg (Matrix.map · Complex.ofRealHom) G.sum_spectralProj_eq_one
  ext i j; have hij := congrArg (fun M ↦ M i j) hsum
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.one_apply] at hij ⊢
  rw [← map_sum, hij]; split_ifs <;> simp

/-- Every integral circulant graph `icgGraph n D` (`D ⊆ n.properDivisors`) is periodic at every
vertex at time `2 * Real.pi`, and hence is a periodic graph. -/
theorem isPeriodicAt_icgGraph_two_pi {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj] (u : ZMod n) :
    (icgGraph n (D : Set ℕ)).IsPeriodicAt u (2 * Real.pi) := by
  let G := icgGraph n (D : Set ℕ)
  have hwalk : G.quantumWalk (2 * Real.pi) = 1 := by
    rw [G.quantumWalk_eq_sum_spectralProj, Finset.sum_congr rfl fun θ hθ ↦ ?_,
      sum_spectralProj_map_eq_one]
    obtain ⟨_, z, rfl⟩ :=
      exists_int_eq_of_mem_spectrumMultiset_icgGraph hD (Multiset.mem_toFinset.mp hθ)
    rw [Complex.exp_eq_one_iff.mpr ⟨z, by push_cast; ring⟩, one_smul]
  rw [G.isPeriodicAt_iff_norm_eq_one]
  exact ⟨by positivity, by rw [hwalk, Matrix.one_apply_eq, norm_one]⟩

/-- Universal continuous-time quantum walk periodicity of integral circulant graphs: for every
`1 ≤ n` (`[NeZero n]`) and `D ⊆ n.properDivisors`, `icgGraph n D` is periodic. -/
theorem isPeriodicGraph_icgGraph {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj] :
    (icgGraph n (D : Set ℕ)).IsPeriodicGraph :=
  (icgGraph n (D : Set ℕ)).isPeriodicGraph_def.mpr
    ⟨2 * Real.pi, fun u ↦ isPeriodicAt_icgGraph_two_pi hD u⟩

/-- Discrete Fourier expansion of the continuous-time quantum walk transition amplitude from `0`
to `v` on `icgGraph n D` (`D ⊆ n.properDivisors`). -/
theorem quantumWalk_icgGraph_zero_apply {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) [DecidableRel (icgGraph n (D : Set ℕ)).Adj]
    (τ : ℝ) (v : ZMod n) :
    (icgGraph n (D : Set ℕ)).quantumWalk τ 0 v =
      (1 / (n : ℂ)) * ∑ r : ZMod n,
        Complex.exp (Complex.I * (τ : ℂ) * (icgEigenvalue n D r.val : ℂ)) *
          ZMod.stdAddChar (r * v) := by
  let G := icgGraph n (D : Set ℕ)
  have hwalk_char : ∀ r : ZMod n, G.quantumWalk τ *ᵥ icgCharVec n r =
      Complex.exp (Complex.I * (τ : ℂ) * (icgEigenvalue n D r.val : ℂ)) • icgCharVec n r := by
    intro r; rw [G.quantumWalk_eq_sum_spectralProj, Matrix.sum_mulVec]
    have hterm : ∀ θ ∈ G.spectrumMultiset.toFinset,
        (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) •
          (G.spectralProj θ).map Complex.ofRealHom) *ᵥ icgCharVec n r =
        Complex.exp (Complex.I * (τ : ℂ) * (icgEigenvalue n D r.val : ℂ)) •
          (((G.spectralProj θ).map Complex.ofRealHom) *ᵥ icgCharVec n r) := by
      intro θ _; rw [Matrix.smul_mulVec]
      by_cases hne : (θ : ℂ) = (icgEigenvalue n D r.val : ℂ)
      · rw [hne]
      · rw [spectralProj_map_mulVec_char_eq_zero_of_ne hD θ r hne, smul_zero, smul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Matrix.sum_mulVec,
      sum_spectralProj_map_eq_one, Matrix.one_mulVec]
  have hsingle : (Pi.single 0 1 : ZMod n → ℂ) = ∑ r : ZMod n, ((n : ℂ)⁻¹ • icgCharVec n r) := by
    ext x
    have hdft : ∀ r : ZMod n, ZMod.dft (Pi.single 0 (1 : ℂ)) r = 1 := fun r ↦ by
      rw [ZMod.dft_apply, Finset.sum_eq_single 0] <;> simp_all
    rw [← congrFun (ZMod.dft.symm_apply_apply (Pi.single 0 (1 : ℂ))) x, ZMod.invDFT_apply]
    simp [hdft, icgCharVec, Finset.mul_sum]
  have happ := congrFun (congrArg (G.quantumWalk τ *ᵥ ·) hsingle) v
  rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm,
    Matrix.mulVec_sum] at happ
  rw [happ, one_div, Finset.mul_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mulVec_smul, hwalk_char r]; simp only [Pi.smul_apply, smul_eq_mul, icgCharVec]

/-! ### 2. Perfect State Transfer Boundary Examples and Minimal-Connected Obstruction -/

private lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma exp_I_mul_eq_one_iff (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = 1 ↔ ∃ k : ℤ, x = 2 * Real.pi * (k : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hx⟩ ↦ ⟨k, by subst hx; push_cast; ring⟩⟩
  have him := congrArg Complex.im hk; simp at him; linarith

private lemma exp_I_mul_eq_neg_one_iff (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = -1 ↔ ∃ k : ℤ, x = Real.pi * (2 * (k : ℝ) + 1) := by
  have hiff : Complex.exp (Complex.I * (x : ℂ)) = -1 ↔
      Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((x - Real.pi : ℝ) : ℂ) =
          Complex.I * (x : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    exact ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [← neg_neg (Complex.exp _), h]⟩
  rw [hiff, exp_I_mul_eq_one_iff]
  exact exists_congr fun k ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma stdAddChar_half_mul {n : ℕ} [NeZero n] (h : ℕ) (hh : 2 * h = n) (r : ZMod n) :
    ZMod.stdAddChar (r * (h : ZMod n)) = (-1 : ℂ) ^ r.val := by
  have hh_ne : h ≠ 0 := fun h0 ↦ NeZero.ne n (by rw [h0, mul_zero] at hh; exact hh.symm)
  rw [show r * (h : ZMod n) = (((r.val * h : ℕ) : ℤ) : ZMod n) by
      rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
  have hn_cast : (n : ℂ) = ((2 * h : ℕ) : ℂ) := by exact_mod_cast hh.symm
  have hh_cast : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh_ne
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((r.val * h : ℕ) : ℤ) / (n : ℂ) =
      (r.val : ℂ) * ((Real.pi : ℂ) * Complex.I) by rw [hn_cast]; push_cast; field_simp,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma eq_const_of_norm_sum_eq_card {n : ℕ} [NeZero n] (f : ZMod n → ℂ)
    (hunit : ∀ r : ZMod n, ‖f r‖ = 1) (hsum : ‖∑ r : ZMod n, f r‖ = (n : ℝ)) :
    ∀ r : ZMod n, f r = f 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set S : ℂ := ∑ r : ZMod n, f r
  have hS_ne : S ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum; linarith
  set u : ℂ := S / (n : ℂ)
  have hu_norm : ‖u‖ = 1 := by rw [norm_div, Complex.norm_natCast, hsum, div_self hn_pos.ne']
  have hu_ne : u ≠ 0 := div_ne_zero hS_ne (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hre_sum : ∑ r : ZMod n, (1 - (f r / u).re) = 0 := by
    have hg_sum : ∑ r : ZMod n, f r / u = (n : ℂ) := by
      rw [← Finset.sum_div]; change S / (S / (n : ℂ)) = (n : ℂ)
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hS_ne]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ← Complex.re_sum, hg_sum, Complex.natCast_re, sub_self]
  have hf_eq : ∀ r : ZMod n, f r = u := fun r ↦ (div_eq_one_iff_eq hu_ne).mp <| by
    have hre : (f r / u).re = 1 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sub_nonneg.mpr
        ((Complex.re_le_norm (f s / u)).trans (by rw [norm_div, hunit s, hu_norm, div_one]))).mp
        hre_sum
      linarith [hall r (Finset.mem_univ r)]
    have hnsq : (f r / u).re * (f r / u).re + (f r / u).im * (f r / u).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_div, hunit r, hu_norm, div_one,
        one_pow]
    rw [hre] at hnsq; exact Complex.ext hre (mul_self_eq_zero.mp (by linarith))
  intro r; rw [hf_eq r, hf_eq 0]

private lemma hasPerfectStateTransferAt_congr_set {n : ℕ} [NeZero n] {D₁ D₂ : Set ℕ}
    [DecidableRel (icgGraph n D₁).Adj] [DecidableRel (icgGraph n D₂).Adj]
    (h : D₁ = D₂) (u v : ZMod n) (τ : ℝ) :
    (icgGraph n D₁).HasPerfectStateTransferAt u v τ ↔
      (icgGraph n D₂).HasPerfectStateTransferAt u v τ := by
  let e : icgGraph n D₁ ≃g icgGraph n D₂ :=
    { toEquiv := Equiv.refl (ZMod n), map_rel_iff' := by subst h; intro _ _; rfl }
  exact (SimpleGraph.Iso.hasPerfectStateTransferAt_iff e u v τ).symm

private lemma connected_of_one_mem {n : ℕ} [NeZero n] (hn : 2 ≤ n) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (h1 : 1 ∈ D) : (icgGraph n (D : Set ℕ)).Connected :=
  (icgGraph_connected_iff_gcd_eq_one hn hD).mpr (Nat.eq_one_of_dvd_one (Finset.gcd_dvd h1))

private lemma dist_zero_le_one_of_step {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    {y : ℤ} {l : ZMod n} (hmod : y ≡ (l.val : ℤ) [ZMOD (n : ℤ)]) (hg : Int.gcd y n ∈ D) :
    (icgGraph n D).dist 0 l ≤ 1 := by
  refine (reachable_and_dist_zero_le_of_int_steps hnD (fun _ : Fin 1 ↦ y) ?_
    (fun _ ↦ hg)).2
  rw [Fin.sum_univ_one, (ZMod.intCast_eq_intCast_iff y (l.val : ℤ) n).mpr hmod,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma dist_zero_le_two_of_two_steps {n : ℕ} [NeZero n] {D : Set ℕ} (hnD : n ∉ D)
    {y₁ y₂ : ℤ} {l : ZMod n} (hmod : y₁ + y₂ ≡ (l.val : ℤ) [ZMOD (n : ℤ)])
    (hg₁ : Int.gcd y₁ n ∈ D) (hg₂ : Int.gcd y₂ n ∈ D) :
    (icgGraph n D).dist 0 l ≤ 2 := by
  refine (reachable_and_dist_zero_le_of_int_steps hnD ![y₁, y₂] ?_
    (fun i ↦ by fin_cases i <;> assumption)).2
  rw [Fin.sum_univ_two]
  change (y₁ : ZMod n) + (y₂ : ZMod n) = l
  rw [← Int.cast_add, (ZMod.intCast_eq_intCast_iff (y₁ + y₂) (l.val : ℤ) n).mpr hmod,
    Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma two_le_diam_of_ssubset_properDivisors {n : ℕ} [NeZero n] {D : Finset ℕ}
    (hD : D ⊂ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    2 ≤ (icgGraph n (D : Set ℕ)).diam := by
  obtain ⟨d, hd_prop, hd_not⟩ := Finset.exists_of_ssubset hD
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
  refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (d : ZMod n))
    fun m hm x hx hsum ↦ ?_).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hd0 : d % n = 0 := by simpa [ZMod.val_natCast] using congrArg ZMod.val hsum.symm
    rw [Nat.mod_eq_of_lt hd_lt] at hd0
    have := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n); omega
  · rw [Fin.sum_univ_one] at hsum; have hg := hx 0
    rw [← nat_gcd_zmod_intCast (n := n) (x 0), hsum, ZMod.val_natCast_of_lt hd_lt,
      Nat.gcd_eq_left hd_dvd] at hg
    exact hd_not hg

/-- At `n = 4` and minimal-connected `D = {1}`, `icgGraph 4 {1}` exhibits perfect state transfer
between `0` and `2` at `τ = Real.pi / 2`, and attains `diam = maxDiamBound 4 = 2`. -/
theorem hasPerfectStateTransfer_icgGraph_four_one :
    (icgGraph 4 ({1} : Set ℕ)).HasPerfectStateTransfer (0 : ZMod 4) 2 ∧
      (icgGraph 4 ({1} : Set ℕ)).diam = maxDiamBound 4 ∧
      maxDiamBound 4 = 2 := by
  let D₄ : Finset ℕ := {1}
  have hset : ({1} : Set ℕ) = (D₄ : Set ℕ) := by simp [D₄]
  have hD₄_ssub : D₄ ⊂ (4 : ℕ).properDivisors := by decide
  have hr4 : maxDiamBound 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      maxDiamBound_prime_pow_of_one_lt Nat.prime_two (by decide)]
  have hconn : (icgGraph 4 ({1} : Set ℕ)).Connected := by
    rw [hset]; exact connected_of_one_mem (by decide) hD₄_ssub.subset (by simp [D₄])
  have hdiam : (icgGraph 4 ({1} : Set ℕ)).diam = 2 := by
    refine le_antisymm ((diam_icgGraph_le_iff_forall_dist_zero_le hconn 2).mpr fun l ↦ ?_)
      (by have hc : (icgGraph 4 (D₄ : Set ℕ)).Connected := by rwa [← hset]
          simpa [hset] using two_le_diam_of_ssubset_properDivisors hD₄_ssub hc)
    fin_cases l
    · exact SimpleGraph.dist_self.le.trans (by decide)
    · exact (dist_zero_le_one_of_step (by decide) (y := 1) Int.ModEq.rfl (by decide)).trans
        (by decide)
    · exact dist_zero_le_two_of_two_steps (by decide) (y₁ := 1) (y₂ := 1) Int.ModEq.rfl
        (by decide) (by decide)
    · exact (dist_zero_le_one_of_step (by decide) (y := 3) Int.ModEq.rfl (by decide)).trans
        (by decide)
  refine ⟨((icgGraph 4 ({1} : Set ℕ)).hasPerfectStateTransfer_def 0 2).mpr ⟨Real.pi / 2, ?_⟩,
    hdiam.trans hr4.symm, hr4⟩
  let _ : DecidableRel (icgGraph 4 (D₄ : Set ℕ)).Adj := Classical.decRel _
  rw [hasPerfectStateTransferAt_congr_set hset, hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [quantumWalk_icgGraph_zero_apply hD₄_ssub.subset]
  have heig4 : ∀ k : ℕ, icgEigenvalue 4 D₄ k = ZMod.intRamanujanSum 4 (k : ℤ) :=
    fun k ↦ by simp [icgEigenvalue_def, D₄]
  have he_cop : ∀ k : ℕ, Int.gcd (k : ℤ) 4 = 1 → icgEigenvalue 4 D₄ k = 0 := fun k hk ↦ by
    rw [heig4, ZMod.intRamanujanSum_of_coprime hk,
      show ArithmeticFunction.moebius 4 = ArithmeticFunction.moebius (2 ^ 2) by rfl,
      ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)]; norm_num
  have he0 : icgEigenvalue 4 D₄ 0 = 2 := by
    rw [heig4, Nat.cast_zero, ZMod.intRamanujanSum_zero_right]; decide
  have he2 : icgEigenvalue 4 D₄ 2 = -2 := by
    rw [heig4, ZMod.intRamanujanSum_eq_holder,
      show Int.gcd ((2 : ℕ) : ℤ) ((4 : ℕ) : ℤ) = 2 by decide, show (4 : ℕ) / 2 = 2 by norm_num,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      show Nat.totient 4 = 2 by decide, show Nat.totient 2 = 1 by decide]; norm_num
  have hsum4 : (∑ r : ZMod 4, Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
      (icgEigenvalue 4 D₄ r.val : ℂ)) * ZMod.stdAddChar (r * 2)) = -4 := by
    simp_rw [show ∀ r : ZMod 4, ZMod.stdAddChar (r * 2) = (-1 : ℂ) ^ r.val from
      fun r ↦ by simpa using stdAddChar_half_mul 2 rfl r]
    change (∑ r : Fin 4, Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
      (icgEigenvalue 4 D₄ r.val : ℂ)) * (-1 : ℂ) ^ r.val) = -4
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      he0, he_cop 1 (by decide), he2, he_cop 3 (by decide)]
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 : ℤ) : ℂ) = (Real.pi : ℂ) * Complex.I
        by push_cast; ring,
      show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((-2 : ℤ) : ℂ) = -((Real.pi : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [hsum4]; norm_num

private lemma intRamanujanSum_two_eq (r : ℕ) :
    ZMod.intRamanujanSum 2 (r : ℤ) = if 2 ∣ r then 1 else -1 := by
  by_cases h2 : 2 ∣ r
  · obtain ⟨k, rfl⟩ := h2
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨k, rfl⟩),
      show ((2 * k : ℕ) : ℤ) = 0 + (k : ℤ) * (2 : ℕ) by push_cast; ring,
      ZMod.intRamanujanSum_add_mul_right, ZMod.intRamanujanSum_zero_right,
      Nat.totient_prime Nat.prime_two]; norm_num
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h),
      show ((2 * k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) * (2 : ℕ) by push_cast; ring,
      ZMod.intRamanujanSum_add_mul_right, ZMod.intRamanujanSum_one_right,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]

private lemma two_pow_pred_dvd_intRamanujanSum_two_pow {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (2 ^ (m - 1) : ℤ) ∣ ZMod.intRamanujanSum (2 ^ m) (k : ℤ) := by
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Int.natCast_dvd_natCast.mp (by simpa using Int.gcd_dvd_right (k : ℤ) ((2 ^ m : ℕ) : ℤ)))
  have hj_eq' : Int.gcd (k : ℤ) ((2 ^ m : ℕ) : ℤ) = 2 ^ j := by simpa using hj_eq
  rw [ZMod.intRamanujanSum_eq_holder, hj_eq', Nat.pow_div hj_le (by decide)]
  rcases (by omega : m - j = 0 ∨ m - j = 1 ∨ 2 ≤ m - j) with h0 | h1 | h2
  · rw [h0, ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one,
      Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
  · rw [h1, pow_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      Nat.totient_prime Nat.prime_two, Nat.div_one,
      Nat.totient_prime_pow Nat.prime_two (by omega)]; norm_num
  · rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega),
      ite_eq_right (by omega), zero_mul]; exact dvd_zero _

private lemma two_pow_dvd_intRamanujanSum_two_pow (k : ℕ) :
    (2 : ℤ) ∣ ZMod.intRamanujanSum 4 (k : ℤ) ∧ (4 : ℤ) ∣ ZMod.intRamanujanSum 8 (k : ℤ) :=
  ⟨by simpa using two_pow_pred_dvd_intRamanujanSum_two_pow (by decide : 2 ≤ 2) k,
   by simpa using two_pow_pred_dvd_intRamanujanSum_two_pow (by decide : 2 ≤ 3) k⟩

/-- At `n = 24` and non-minimal connected `D = {1, 12}`, `icgGraph 24 {1, 12}` exhibits perfect
state transfer between `0` and `12` at `τ = Real.pi / 2`, and attains
`diam = maxDiamBound 24 = 3`. -/
theorem hasPerfectStateTransfer_icgGraph_twentyFour_one_twelve :
    (icgGraph 24 ({1, 12} : Set ℕ)).HasPerfectStateTransfer (0 : ZMod 24) 12 ∧
      (icgGraph 24 ({1, 12} : Set ℕ)).diam = maxDiamBound 24 ∧
      maxDiamBound 24 = 3 := by
  let D₂₄ : Finset ℕ := {1, 12}
  have hset : ({1, 12} : Set ℕ) = (D₂₄ : Set ℕ) := by simp [D₂₄]
  have hD₂₄ : D₂₄ ⊆ (24 : ℕ).properDivisors := by decide
  have hr24 : maxDiamBound 24 = 3 := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num, maxDiamBound_coprime_mul (by decide)
      (by decide) (by decide), maxDiamBound_prime_pow_of_one_lt Nat.prime_two (by decide),
      maxDiamBound_prime Nat.prime_three]
  have hconn : (icgGraph 24 ({1, 12} : Set ℕ)).Connected := by
    rw [hset]; exact connected_of_one_mem (by decide) hD₂₄ (by simp [D₂₄])
  have hdiam : (icgGraph 24 ({1, 12} : Set ℕ)).diam = 3 := by
    rw [diam_icgGraph_eq_iff hconn 3]
    refine ⟨fun l ↦ ?_, (3 : ZMod 24), ?_⟩
    · have h2_pair : ∀ c : ℤ, (2 : ℤ) ∣ c → ∃ y₁ y₂ : ℤ,
          y₁ + y₂ ≡ c [ZMOD (24 : ℕ)] ∧
            Int.gcd y₁ 24 ∈ ({1, 12} : Set ℕ) ∧ Int.gcd y₂ 24 ∈ ({1, 12} : Set ℕ) := fun c hc ↦
        let ⟨y₁, y₂, hmod, hg₁, hg₂⟩ :=
          exists_two_summands_of_two_mul_dvd (n := 24) (d := 1) (by decide) (one_dvd 24) c hc
        ⟨y₁, y₂, by simpa using hmod, Or.inl (by simpa using hg₁), Or.inl (by simpa using hg₂)⟩
      by_cases h2 : 2 ∣ l.val
      · obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ := h2_pair (l.val : ℤ) (by exact_mod_cast h2)
        exact (dist_zero_le_two_of_two_steps (by decide) (by simpa using hmod) hg₁ hg₂).trans
          (by decide)
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
        obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ := h2_pair ((l.val : ℤ) - 1) ⟨k, by omega⟩
        exact (reachable_and_dist_zero_le_of_int_steps (by decide) ![y₁, y₂, 1]
          (by rw [Fin.sum_univ_three]; change (y₁ : ZMod 24) + (y₂ : ZMod 24) + 1 = l
              rw [← Int.cast_add, (ZMod.intCast_eq_intCast_iff _ _ 24).mpr hmod]
              push_cast; rw [sub_add_cancel, ZMod.natCast_zmod_val])
          (fun i ↦ by fin_cases i <;> [exact hg₁; exact hg₂; exact Or.inl (by simp)])).2
    · refine le_dist_zero_of_forall_lt_int_steps hconn fun m hm x hgcd hsum ↦ ?_
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · rw [Fin.sum_univ_zero] at hsum; revert hsum; decide
      · rw [Fin.sum_univ_one] at hsum; have hg := hgcd 0
        rw [← nat_gcd_zmod_intCast (n := 24) (x 0), hsum] at hg; revert hg; decide
      · rw [Fin.sum_univ_two] at hsum
        have hg₀ := hgcd 0; have hg₁ := hgcd 1
        rw [← nat_gcd_zmod_intCast (n := 24)] at hg₀ hg₁; rw [eq_sub_of_add_eq' hsum] at hg₁
        generalize ((x 0 : ℤ) : ZMod 24) = u₀ at hg₀ hg₁
        fin_cases u₀ <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₀ hg₁ <;>
          revert hg₀ hg₁ <;> decide
  refine ⟨((icgGraph 24 ({1, 12} : Set ℕ)).hasPerfectStateTransfer_def 0 12).mpr
    ⟨Real.pi / 2, ?_⟩, hdiam.trans hr24.symm, hr24⟩
  let _ : DecidableRel (icgGraph 24 (D₂₄ : Set ℕ)).Adj := Classical.decRel _
  rw [hasPerfectStateTransferAt_congr_set hset, hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨by decide, by positivity, ?_⟩
  rw [quantumWalk_icgGraph_zero_apply hD₂₄]
  have h24_dvd : ∀ r : ZMod 24, (4 : ℤ) ∣ ZMod.intRamanujanSum 24 (r.val : ℤ) := fun r ↦ by
    change (4 : ℤ) ∣ ZMod.intRamanujanSum (8 * 3) (r.val : ℤ)
    rw [ZMod.intRamanujanSum_mul_of_coprime (by decide : Nat.Coprime 8 3)]
    exact dvd_mul_of_dvd_left (two_pow_dvd_intRamanujanSum_two_pow r.val).2 _
  have hterm : ∀ r : ZMod 24,
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (icgEigenvalue 24 D₂₄ r.val : ℂ)) *
        ZMod.stdAddChar (r * 12) = Complex.I := fun r ↦ by
    rw [show ZMod.stdAddChar (r * 12) = (-1 : ℂ) ^ r.val by
      simpa using stdAddChar_half_mul 12 rfl r]
    obtain ⟨m, hm⟩ := h24_dvd r
    have heig : icgEigenvalue 24 D₂₄ r.val = 4 * m + if 2 ∣ r.val then 1 else -1 := by
      dsimp only [D₂₄]
      rw [icgEigenvalue_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 12),
        Nat.div_one, show (24 : ℕ) / 12 = 2 by norm_num, hm, intRamanujanSum_two_eq]
    have hexp_q : ∀ s : ℤ,
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((4 * m + s : ℤ) : ℂ)) =
          Complex.exp ((s : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := fun s ↦ by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((4 * m + s : ℤ) : ℂ) =
            (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (s : ℂ) *
              (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩, one_mul]
    by_cases h2 : 2 ∣ r.val
    · obtain ⟨k, hk⟩ := h2
      rw [heig, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨k, hk⟩), hexp_q 1, Int.cast_one,
        one_mul, exp_pi_div_two_mul_I, hk, pow_mul]; norm_num
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
      rw [heig, ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h), hexp_q (-1), Int.cast_neg,
        Int.cast_one, neg_one_mul, Complex.exp_neg, exp_pi_div_two_mul_I, Complex.inv_I,
        hk, pow_add, pow_mul]; norm_num
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]; push_cast; norm_num

private lemma two_pow_dvd_of_exp_neg_one_pow {τ : ℝ} {z : ℕ → ℤ}
    (hz : ∀ r : ℕ, Complex.exp (Complex.I * (τ : ℂ) * (z r : ℂ)) = (-1 : ℂ) ^ r) :
    ∃ a : ℕ, (2 ^ a : ℤ) ∣ z 1 ∧ ¬ (2 ^ (a + 1) : ℤ) ∣ z 1 ∧
      ∀ r : ℕ, (2 ∣ r → (2 ^ (a + 1) : ℤ) ∣ z r) ∧
        (¬ 2 ∣ r → (2 ^ (a + 1) : ℤ) ∣ z r - z 1) := by
  obtain ⟨k₁, hk₁⟩ := (exp_I_mul_eq_neg_one_iff (τ * (z 1 : ℝ))).mp
    (by simpa [mul_assoc] using hz 1)
  have hz1_ne : z 1 ≠ 0 := fun h0 ↦ by
    rw [h0, Int.cast_zero, mul_zero] at hk₁
    exact mul_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : (2 * k₁ + 1 : ℤ) ≠ 0))
      hk₁.symm
  let a : ℕ := (z 1).natAbs.factorization 2
  have ha_dvd : (2 ^ a : ℤ) ∣ z 1 := Int.ofNat_dvd_left.mpr (Nat.ordProj_dvd (z 1).natAbs 2)
  have ha_not : ¬ (2 ^ (a + 1) : ℤ) ∣ z 1 := fun h ↦ Nat.pow_succ_factorization_not_dvd
    (Int.natAbs_ne_zero.mpr hz1_ne) Nat.prime_two (Int.ofNat_dvd_left.mp h)
  have hcop : Nat.Coprime (2 ^ (a + 1)) (2 * k₁ + 1).natAbs :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left (a + 1)
  have hdiv_step : ∀ u : ℤ, (∃ m : ℤ, u * (2 * k₁ + 1) = (2 * m) * z 1) →
      (2 ^ (a + 1) : ℤ) ∣ u := fun u ⟨m, hm⟩ ↦ by
    obtain ⟨q, hq⟩ := ha_dvd
    exact Int.ofNat_dvd_left.mpr (hcop.dvd_of_dvd_mul_right (by
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp
        (⟨m * q, by rw [hm, hq, pow_succ']; ring⟩ : (2 ^ (a + 1) : ℤ) ∣ u * (2 * k₁ + 1))))
  have hpi : ∀ r : ℕ, ∀ c : ℝ, τ * (z r : ℝ) = Real.pi * c →
      (z r : ℝ) * (2 * (k₁ : ℝ) + 1) = c * (z 1 : ℝ) := fun r c hc ↦
    mul_left_cancel₀ Real.pi_ne_zero (by linear_combination (z 1 : ℝ) * hc - (z r : ℝ) * hk₁)
  refine ⟨a, ha_dvd, ha_not, fun r ↦ ⟨fun h2 ↦ ?_, fun hodd ↦ ?_⟩⟩
  · obtain ⟨s, rfl⟩ := h2
    obtain ⟨k, hk⟩ := (exp_I_mul_eq_one_iff (τ * (z (2 * s) : ℝ))).mp
      (by simpa [mul_assoc, pow_mul] using hz (2 * s))
    exact hdiv_step (z (2 * s)) ⟨k, by exact_mod_cast hpi (2 * s) (2 * (k : ℝ)) (by linarith)⟩
  · obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hodd)
    obtain ⟨k, hk⟩ := (exp_I_mul_eq_neg_one_iff (τ * (z (2 * s + 1) : ℝ))).mp
      (by simpa [mul_assoc, pow_add, pow_mul] using hz (2 * s + 1))
    exact hdiv_step (z (2 * s + 1) - z 1) ⟨k - k₁, by
      have hm : z (2 * s + 1) * (2 * k₁ + 1) = (2 * k + 1) * z 1 := by
        exact_mod_cast hpi (2 * s + 1) (2 * (k : ℝ) + 1) hk
      linear_combination hm⟩

private lemma intRamanujanSum_two_mul_of_odd {u : ℕ} (hu : Odd u) (a : ℤ) :
    ZMod.intRamanujanSum u (2 * a) = ZMod.intRamanujanSum u a := by
  let _ : NeZero u := ⟨by obtain ⟨k, rfl⟩ := hu; omega⟩
  have hunit : IsUnit (2 : ZMod u) :=
    (ZMod.isUnit_iff_coprime 2 u).mpr (Nat.coprime_two_left.mpr hu)
  apply Int.cast_injective (α := ℂ)
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum,
    ← ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  push_cast; exact ZMod.ramanujanSum_mul_of_isUnit_left hunit (a : ZMod u)

private lemma intRamanujanSum_two_pow_two_mul_sub {β t : ℕ} (ht : ¬ 2 ∣ t) :
    ZMod.intRamanujanSum (2 ^ β) ((2 * t : ℕ) : ℤ) - ZMod.intRamanujanSum (2 ^ β) (t : ℤ) =
      if β = 1 then 2 else if β = 2 then -2 else 0 := by
  have hgcd1 : ∀ k : ℕ, Int.gcd (t : ℤ) ((2 ^ k : ℕ) : ℤ) = 1 := fun k ↦ by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr ht).symm.pow_right k
  have hgcd2 : ∀ k : ℕ, Int.gcd ((2 * t : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ) = 2 := fun k ↦ by
    rw [Int.gcd_natCast_natCast, pow_succ', Nat.gcd_mul_left,
      Nat.coprime_iff_gcd_eq_one.mp ((Nat.prime_two.coprime_iff_not_dvd.mpr ht).symm.pow_right k),
      mul_one]
  rcases β with _ | _ | _ | k
  · simp
  · rw [show ((2 * t : ℕ) : ℤ) = 0 + (t : ℤ) * ((2 ^ 1 : ℕ) : ℤ) by push_cast; ring,
      ZMod.intRamanujanSum_add_mul_right, ZMod.intRamanujanSum_zero_right,
      ZMod.intRamanujanSum_of_coprime (hgcd1 1)]
    simp [Nat.totient_prime Nat.prime_two, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  · rw [ZMod.intRamanujanSum_eq_holder, ZMod.intRamanujanSum_of_coprime (hgcd1 2), hgcd2 1,
      show (2 ^ 2 : ℕ) / 2 = 2 by norm_num,
      ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      show Nat.totient (2 ^ 2) = 2 by decide, show Nat.totient 2 = 1 by decide]; norm_num
  · have hnsq : ∀ m : ℕ, 2 ≤ m → ¬ Squarefree (2 ^ m) := fun m hm ↦ by
      rw [Nat.squarefree_pow_iff (by decide) (by omega)]; omega
    have hdiv : 2 ^ (k + 3) / 2 = 2 ^ (k + 2) := by
      rw [pow_succ', Nat.mul_div_right _ (by decide)]
    rw [ZMod.intRamanujanSum_eq_holder, ZMod.intRamanujanSum_of_coprime (hgcd1 (k + 3)),
      hgcd2 (k + 2), hdiv,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnsq (k + 3) (by omega)),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (hnsq (k + 2) (by omega))]; simp

private lemma sum_range_intRamanujanSum_two_mul_add_one {m u : ℕ} (hm_odd : Odd m) (hu : u ∣ m) :
    ∑ j ∈ Finset.range m, ZMod.intRamanujanSum u ((2 * j + 1 : ℕ) : ℤ) =
      if u = 1 then (m : ℤ) else 0 := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  · rw [ite_eq_right hu1]
    have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
    let _ : NeZero u := ⟨(Nat.pos_of_dvd_of_pos hu hm_pos).ne'⟩
    have hunit : IsUnit (2 : ZMod u) :=
      (ZMod.isUnit_iff_coprime 2 u).mpr (Nat.coprime_two_left.mpr (hm_odd.of_dvd_nat hu))
    have hblock : ∑ b ∈ Finset.range u, ZMod.intRamanujanSum u ((2 * b + 1 : ℕ) : ℤ) = 0 := by
      apply Int.cast_injective (α := ℂ); rw [Int.cast_sum, Int.cast_zero]
      have hbij : (∑ b ∈ Finset.range u, ZMod.ramanujanSum u (((2 * b + 1 : ℕ) : ℤ) : ZMod u)) =
          ∑ x : ZMod u, ZMod.ramanujanSum u x := by
        refine Finset.sum_bij (fun b _ ↦ (((2 * b + 1 : ℕ) : ℤ) : ZMod u))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro b₁ hb₁ b₂ hb₂ heq
          push_cast at heq
          have hv := congrArg ZMod.val (hunit.mul_left_cancel (add_right_cancel heq))
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hb₂)] at hv
        · intro x _; let y : ZMod u := ↑hunit.unit⁻¹ * (x - 1)
          refine ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
          push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [y]
          conv_lhs => arg 1; arg 1; rw [← IsUnit.unit_spec hunit]
          rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
      simp_rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
      rw [hbij, ZMod.sum_ramanujanSum u, ite_eq_right hu1]
    obtain ⟨q, hm_eq⟩ := hu
    suffices ∀ q' : ℕ, ∑ j ∈ Finset.range (u * q'),
        ZMod.intRamanujanSum u ((2 * j + 1 : ℕ) : ℤ) = 0 from hm_eq ▸ this q
    intro q'; induction q' with
    | zero => simp
    | succ q' ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add, Finset.sum_congr rfl fun b _ ↦ by
        rw [show ((2 * (u * q' + b) + 1 : ℕ) : ℤ) =
              ((2 * b + 1 : ℕ) : ℤ) + (2 * (q' : ℤ)) * (u : ℤ) by push_cast; ring,
          ZMod.intRamanujanSum_add_mul_right], hblock]

private lemma intRamanujanSum_finset_prod_of_coprime {ι : Type*} (S : Finset ι)
    (f : ι → ℕ) (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (f i) (f j)) (a : ℤ) :
    ZMod.intRamanujanSum (∏ i ∈ S, f i) a = ∏ i ∈ S, ZMod.intRamanujanSum (f i) a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ZMod.intRamanujanSum_mul_of_coprime (Nat.coprime_prod_right_iff.mpr fun i hi ↦
        hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi hx).symm),
      ih fun i hi j hj hij ↦
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij]

private lemma not_prime_dvd_prod_pow {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ p) (e : ℕ → ℕ) : ¬ p ∣ ∏ q ∈ S, q ^ e q := by
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]; intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · obtain ⟨hq_p, hq_ne⟩ := hS q (Finset.mem_insert_self q s)
      exact (hq_p.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h1)).elim hp.ne_one (hq_ne ∘ Eq.symm)
    · exact ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)) h2

private lemma not_two_dvd_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ S, ¬ (2 : ℤ) ∣ f i) : ¬ (2 : ℤ) ∣ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]; intro hdvd
    exact (Int.prime_two.dvd_mul.mp hdvd).elim (h x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma odd_intRamanujanSum_prime_pow_iff {p k r : ℕ} (hp : p.Prime) (hp_odd : 2 < p)
    (hk : 1 ≤ k) :
    ¬ (2 : ℤ) ∣ ZMod.intRamanujanSum (p ^ k) (r : ℤ) ↔ p ^ (k - 1) ∣ r ∧ ¬ p ^ k ∣ r := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h2_not_sub : ¬ (2 : ℤ) ∣ (p ^ (k - 1) : ℤ) := by
    exact_mod_cast mt even_iff_two_dvd.mpr
      (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two (by omega)).pow)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp
    (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (r : ℤ) (p ^ k)))
  have hj_eq' : Int.gcd (r : ℤ) ((p ^ k : ℕ) : ℤ) = p ^ j := by simpa using hj_eq
  have hj_dvd_r : p ^ j ∣ r := Int.ofNat_dvd.mp (hj_eq ▸ Int.gcd_dvd_left (r : ℤ) (p ^ k))
  have hj1_not_dvd : j < k → ¬ p ^ (j + 1) ∣ r := fun hlt hpow ↦ by
    have h3 : p ^ (j + 1) ∣ p ^ j := hj_eq ▸
      Int.dvd_gcd (by exact_mod_cast hpow) (by exact_mod_cast Nat.pow_dvd_pow p (by omega))
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3; omega
  rcases Nat.lt_or_eq_of_le hj_le with hj_lt | rfl
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj_lt) with hj2 | rfl
    · rw [ZMod.intRamanujanSum_eq_holder, hj_eq', Nat.pow_div hj_le hp.pos,
        ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
        ite_eq_right (by omega), zero_mul]
      exact ⟨fun h ↦ False.elim (h (dvd_zero 2)), fun ⟨hpk1, _⟩ ↦
        False.elim (hj1_not_dvd hj_lt (dvd_trans (Nat.pow_dvd_pow p (by omega)) hpk1))⟩
    · rw [show ZMod.intRamanujanSum (p ^ (j + 1)) (r : ℤ) = -(p ^ j : ℤ) by
          rw [ZMod.intRamanujanSum_eq_holder, hj_eq', Nat.pow_div hj_le hp.pos,
            show j.succ - j = 1 by omega, pow_one, ArithmeticFunction.moebius_apply_prime hp,
            Nat.totient_prime_pow_succ hp j, Nat.totient_prime hp,
            Nat.mul_div_left _ (Nat.sub_pos_of_lt hp.one_lt)]; push_cast; ring,
        show j.succ - 1 = j by omega]
      exact ⟨fun _ ↦ ⟨hj_dvd_r, hj1_not_dvd (by omega)⟩, fun _ h2 ↦ h2_not_sub (dvd_neg.mp h2)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [show ZMod.intRamanujanSum (p ^ (m + 1)) (r : ℤ) = (p ^ m * (p - 1) : ℤ) by
        rw [ZMod.intRamanujanSum_eq_holder, hj_eq', Nat.div_self (pow_pos hp.pos (m + 1)),
          ArithmeticFunction.moebius_apply_one, Nat.totient_one, Nat.div_one,
          Nat.totient_prime_pow_succ hp m, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hp.pos, Nat.cast_one]; ring, Nat.add_sub_cancel]
    obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨fun h ↦ absurd ⟨(p ^ m : ℤ) * (s : ℤ),
        by rw [show (p : ℤ) - 1 = 2 * (s : ℤ) by omega]; ring⟩ h,
      fun ⟨_, hnot⟩ ↦ absurd hj_dvd_r hnot⟩

private lemma exists_odd_sum_ramanujanSum_of_odd_set {m : ℕ} (hm_odd : Odd m) {U : Finset ℕ}
    (hU_ne : U.Nonempty) (hU_odd : ∀ u ∈ U, Odd u) (hU_gt : ∀ u ∈ U, 1 < u)
    (hU_dvd : ∀ u ∈ U, u ∣ m) :
    ∃ r : ℕ, ¬ (2 : ℤ) ∣ ∑ u ∈ U, ZMod.intRamanujanSum u (r : ℤ) := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
  let u₀ : ℕ := U.min' hU_ne; have hu₀_mem : u₀ ∈ U := Finset.min'_mem U hU_ne
  have hu₀_pos : 0 < u₀ := Nat.zero_lt_of_lt (hU_gt u₀ hu₀_mem)
  let A : ℕ := ∏ p ∈ u₀.primeFactors, p ^ (u₀.factorization p - 1)
  let B : ℕ := ∏ p ∈ m.primeFactors \ u₀.primeFactors, p ^ m.factorization p; let r := A * B
  have hodd_iff : ∀ u ∈ U, ¬ (2 : ℤ) ∣ ZMod.intRamanujanSum u (r : ℤ) ↔
      ∀ p ∈ u.primeFactors, p ^ (u.factorization p - 1) ∣ r ∧ ¬ p ^ u.factorization p ∣ r := by
    intro u hu; have hu_gt := hU_gt u hu
    rw [show ZMod.intRamanujanSum u (r : ℤ) =
        ∏ p ∈ u.primeFactors, ZMod.intRamanujanSum (p ^ u.factorization p) (r : ℤ) by
      conv_lhs => rw [← (by simpa [Finsupp.prod] using
        Nat.prod_factorization_pow_eq_self (by omega : u ≠ 0) :
        ∏ p ∈ u.primeFactors, p ^ u.factorization p = u)]
      exact intRamanujanSum_finset_prod_of_coprime u.primeFactors _ (fun p hp q hq hpq ↦
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _) (r : ℤ)]
    have hp_props : ∀ p ∈ u.primeFactors, p.Prime ∧ 2 < p ∧ 1 ≤ u.factorization p := by
      intro p hp; have hp_p := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp_p, lt_of_le_of_ne hp_p.two_le (fun h ↦ by
          subst h; obtain ⟨k, hk⟩ := hU_odd u hu; have := Nat.dvd_of_mem_primeFactors hp; omega),
        Nat.succ_le_of_lt (hp_p.factorization_pos_of_dvd (by omega)
          (Nat.dvd_of_mem_primeFactors hp))⟩
    exact ⟨fun hodd p hp ↦ (odd_intRamanujanSum_prime_pow_iff (hp_props p hp).1
        (hp_props p hp).2.1 (hp_props p hp).2.2).mp fun h2 ↦
          hodd (dvd_trans h2 (Finset.dvd_prod_of_mem _ hp)),
      fun hall ↦ not_two_dvd_finset_prod u.primeFactors _ fun p hp ↦
        (odd_intRamanujanSum_prime_pow_iff (hp_props p hp).1 (hp_props p hp).2.1
          (hp_props p hp).2.2).mpr (hall p hp)⟩
  have hu₀_not_pow : ∀ p ∈ u₀.primeFactors, ¬ p ^ u₀.factorization p ∣ r := fun p hp hpk ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hk : 1 ≤ u₀.factorization p := Nat.succ_le_of_lt
      (hp_prime.factorization_pos_of_dvd hu₀_pos.ne' (Nat.dvd_of_mem_primeFactors hp))
    have hnotB : ¬ p ∣ B := not_prime_dvd_prod_pow hp_prime (fun q hq ↦
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1,
        fun heq ↦ (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)⟩) _
    have hpkA : p ^ u₀.factorization p ∣ A :=
      ((hp_prime.coprime_iff_not_dvd.mpr hnotB).pow_left _).dvd_of_dvd_mul_right hpk
    rw [show A = p ^ (u₀.factorization p - 1) *
          (u₀.primeFactors.erase p).prod (fun q ↦ q ^ (u₀.factorization q - 1)) by
        dsimp only [A]; rw [← Finset.mul_prod_erase u₀.primeFactors _ hp],
      show p ^ u₀.factorization p = p ^ (u₀.factorization p - 1) * p by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]] at hpkA
    exact not_prime_dvd_prod_pow hp_prime (fun q hq ↦
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq), Finset.ne_of_mem_erase hq⟩)
      _ ((Nat.mul_dvd_mul_iff_left (pow_pos hp_prime.pos _)).mp hpkA)
  have hu₀_odd : ¬ (2 : ℤ) ∣ ZMod.intRamanujanSum u₀ (r : ℤ) := (hodd_iff u₀ hu₀_mem).mpr
    fun p hp ↦ ⟨dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hp) _, hu₀_not_pow p hp⟩
  have hother_even : ∀ u ∈ U, u ≠ u₀ → (2 : ℤ) ∣ ZMod.intRamanujanSum u (r : ℤ) := by
    intro u hu hne; by_contra hodd; have hall := (hodd_iff u hu).mp hodd
    have hu_pos : 0 < u := Nat.zero_lt_of_lt (hU_gt u hu)
    refine hne (le_antisymm (Nat.le_of_dvd hu₀_pos
      ((Nat.factorization_le_iff_dvd hu_pos.ne' hu₀_pos.ne').mp fun p ↦ ?_))
      (Finset.min'_le U u hu))
    by_cases hp : p ∈ u.primeFactors
    · have hp_prime := Nat.prime_of_mem_primeFactors hp
      by_cases hp₀ : p ∈ u₀.primeFactors
      · by_contra hgt
        exact hu₀_not_pow p hp₀ (dvd_trans (Nat.pow_dvd_pow p (by omega)) (hall p hp).1)
      · have hpm : p ∈ m.primeFactors \ u₀.primeFactors := Finset.mem_sdiff.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (Nat.dvd_of_mem_primeFactors hp)
            (hU_dvd u hu), hm_pos.ne'⟩, hp₀⟩
        exact absurd (dvd_trans (Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd
          hu_pos.ne' hm_pos.ne').mpr (hU_dvd u hu) p))
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpm) _)) (hall p hp).2
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp; omega
  refine ⟨r, fun hsum ↦ hu₀_odd ?_⟩
  rw [← Finset.add_sum_erase U _ hu₀_mem] at hsum
  exact (dvd_add_left (Finset.dvd_sum fun u hu ↦
    hother_even u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))).mp hsum

private lemma odd_div_ordProj_two {k : ℕ} (hk : k ≠ 0) : Odd (k / 2 ^ k.factorization 2) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; rintro ⟨q, hq⟩
  exact Nat.pow_succ_factorization_not_dvd hk Nat.prime_two ⟨q, by
    have h := Nat.mul_div_cancel' (Nat.ordProj_dvd k 2); rw [hq] at h
    (conv_lhs => rw [← h]); ring⟩

private lemma sum_filter_factorization_two_range {n α m : ℕ} (hn_pos : 0 < n) (hm_odd : Odd m)
    (hm_mul : 2 ^ α * m = n) {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (β : ℕ) :
    (∑ d ∈ D.filter (fun d ↦ (n / d).factorization 2 = β),
      ∑ j ∈ Finset.range m, ZMod.intRamanujanSum ((n / d) / 2 ^ β) ((2 * j + 1 : ℕ) : ℤ)) =
      if 2 ^ β ∣ n ∧ n / 2 ^ β ∈ D then (m : ℤ) else 0 := by
  have hd_dvd_n : ∀ d ∈ D, d ∣ n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1
  have hd_lt_n : ∀ d ∈ D, d < n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2
  have hterm : ∀ d ∈ D.filter (fun d ↦ (n / d).factorization 2 = β),
      (∑ j ∈ Finset.range m, ZMod.intRamanujanSum ((n / d) / 2 ^ β) ((2 * j + 1 : ℕ) : ℤ)) =
        if d * 2 ^ β = n then (m : ℤ) else 0 := by
    intro d hd; obtain ⟨hdD, hfac⟩ := Finset.mem_filter.mp hd
    have hN_pos : 0 < n / d :=
      Nat.div_pos (hd_lt_n d hdD).le (Nat.pos_of_dvd_of_pos (hd_dvd_n d hdD) hn_pos)
    have h2β_dvd_N : 2 ^ β ∣ n / d := hfac ▸ Nat.ordProj_dvd (n / d) 2
    have hu_odd : Odd ((n / d) / 2 ^ β) := hfac ▸ odd_div_ordProj_two hN_pos.ne'
    have hu_dvd_m : (n / d) / 2 ^ β ∣ m :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (by obtain ⟨k, hk⟩ := hu_odd; omega)).symm.pow_right α).dvd_of_dvd_mul_left
        (hm_mul.symm ▸ dvd_trans (Nat.div_dvd_of_dvd h2β_dvd_N)
          (Nat.div_dvd_of_dvd (hd_dvd_n d hdD)))
    have hprod : d * (2 ^ β * ((n / d) / 2 ^ β)) = n := by
      rw [Nat.mul_div_cancel' h2β_dvd_N, Nat.mul_div_cancel' (hd_dvd_n d hdD)]
    have heq_iff : (n / d) / 2 ^ β = 1 ↔ d * 2 ^ β = n := ⟨fun h1 ↦ by simpa [h1] using hprod,
      fun heq ↦ Nat.eq_of_mul_eq_mul_left (mul_pos (Nat.pos_of_dvd_of_pos (hd_dvd_n d hdD)
        hn_pos) (Nat.two_pow_pos β)) (by rw [mul_assoc, hprod, heq, mul_one])⟩
    rw [sum_range_intRamanujanSum_two_mul_add_one hm_odd hu_dvd_m]; simp only [heq_iff]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcond : 2 ^ β ∣ n ∧ n / 2 ^ β ∈ D
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond),
      Finset.sum_eq_single (n / 2 ^ β) (fun d _ hne ↦ ite_eq_right fun heq ↦
        hne (Nat.eq_div_of_mul_eq_left (Nat.two_pow_pos β).ne' heq))
      (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hcond.2, by
        rw [Nat.div_div_self hcond.1 hn_pos.ne', Nat.Prime.factorization_pow Nat.prime_two,
          Finsupp.single_eq_same]⟩))),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.div_mul_cancel hcond.1))]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
    exact Finset.sum_eq_zero fun d hd ↦ ite_eq_right fun heq ↦ hcond
      ⟨⟨d, by linarith⟩, by rw [← heq, Nat.mul_div_left _ (Nat.two_pow_pos β)]
                            exact (Finset.mem_filter.mp hd).1⟩

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {m : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s')).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma pst_two_adic_dichotomy {n a : ℕ} (hn_pos : 0 < n) (h2_dvd_n : 2 ∣ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (ha_dvd : (2 ^ a : ℤ) ∣ icgEigenvalue n D 1 - icgEigenvalue n D 0)
    (ha_not : ¬ (2 ^ (a + 1) : ℤ) ∣ icgEigenvalue n D 1 - icgEigenvalue n D 0)
    (hz_val : ∀ r : ℕ, (2 ∣ r → (2 ^ (a + 1) : ℤ) ∣ icgEigenvalue n D r - icgEigenvalue n D 0) ∧
      (¬ 2 ∣ r → (2 ^ (a + 1) : ℤ) ∣
        (icgEigenvalue n D r - icgEigenvalue n D 0) -
          (icgEigenvalue n D 1 - icgEigenvalue n D 0))) :
    (∀ r : ℕ, (2 : ℤ) ∣ icgEigenvalue n D r - icgEigenvalue n D 0) ∧
      ((n / 2 ∈ D ∧ ¬ (4 ∣ n ∧ n / 4 ∈ D)) ∨ (n / 2 ∉ D ∧ 4 ∣ n ∧ n / 4 ∈ D)) := by
  let z : ℕ → ℤ := fun r ↦ icgEigenvalue n D r - icgEigenvalue n D 0
  let m : ℕ := n / 2 ^ n.factorization 2
  have hd_dvd_n : ∀ d ∈ D, d ∣ n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1
  have hd_lt_n : ∀ d ∈ D, d < n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2
  have hm_mul : 2 ^ n.factorization 2 * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hm_odd : Odd m := odd_div_ordProj_two hn_pos.ne'
  let W : ℕ → ℤ := fun t ↦
    (∑ d ∈ D.filter (fun d ↦ (n / d).factorization 2 = 1),
      ZMod.intRamanujanSum ((n / d) / 2) (t : ℤ)) -
    (∑ d ∈ D.filter (fun d ↦ (n / d).factorization 2 = 2),
      ZMod.intRamanujanSum ((n / d) / 4) (t : ℤ))
  have hdiff_odd : ∀ t : ℕ, ¬ 2 ∣ t → z (2 * t) - z t = 2 * W t := fun t ht ↦ by
    dsimp only [z, W]
    rw [sub_sub_sub_cancel_right, icgEigenvalue_def, icgEigenvalue_def, ← Finset.sum_sub_distrib,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    let N : ℕ := n / d; let β : ℕ := N.factorization 2; let u : ℕ := N / 2 ^ β
    have hN_pos : 0 < N :=
      Nat.div_pos (hd_lt_n d hd).le (Nat.pos_of_dvd_of_pos (hd_dvd_n d hd) hn_pos)
    have hu_mul : 2 ^ β * u = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)
    have hu_odd : Odd u := odd_div_ordProj_two hN_pos.ne'
    have hcop_βu : Nat.Coprime (2 ^ β) u :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := hu_odd; omega)).pow_left β
    change ZMod.intRamanujanSum N ((2 * t : ℕ) : ℤ) - ZMod.intRamanujanSum N (t : ℤ) =
      2 * ((if β = 1 then ZMod.intRamanujanSum (N / 2) (t : ℤ) else 0) -
        if β = 2 then ZMod.intRamanujanSum (N / 4) (t : ℤ) else 0)
    rw [← hu_mul, ZMod.intRamanujanSum_mul_of_coprime hcop_βu,
      ZMod.intRamanujanSum_mul_of_coprime hcop_βu,
      show ZMod.intRamanujanSum u ((2 * t : ℕ) : ℤ) = ZMod.intRamanujanSum u (t : ℤ) by
        simpa [Nat.cast_mul] using intRamanujanSum_two_mul_of_odd hu_odd (t : ℤ),
      ← sub_mul, intRamanujanSum_two_pow_two_mul_sub ht]
    by_cases hβ1 : β = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ1),
        ite_eq_right_iff.mpr fun h ↦ by omega,
        hβ1, pow_one, Nat.mul_div_right _ (by decide)]; ring
    · by_cases hβ2 : β = 2
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hβ1 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ2),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hβ1 h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hβ2),
          hβ2, show (2 ^ 2 : ℕ) = 4 by norm_num, Nat.mul_div_right _ (by decide)]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hβ1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hβ2 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hβ1 h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hβ2 h)]; ring
  have h2W_plus : ∀ t : ℕ, ¬ 2 ∣ t → (2 ^ (a + 1) : ℤ) ∣ 2 * W t + z 1 := fun t ht ↦ by
    rw [show 2 * W t + z 1 = z (2 * t) - (z t - z 1) by rw [← hdiff_odd t ht]; ring]
    exact dvd_sub ((hz_val (2 * t)).1 (dvd_mul_right 2 t)) ((hz_val t).2 ht)
  have h2W_dvd : ∀ t : ℕ, ¬ 2 ∣ t → (2 ^ a : ℤ) ∣ 2 * W t := fun t ht ↦ by
    rw [show 2 * W t = (2 * W t + z 1) - z 1 by ring]
    exact dvd_sub (dvd_trans ⟨2, by rw [pow_succ]⟩ (h2W_plus t ht)) ha_dvd
  let δ : ℤ := (if n / 2 ∈ D then 1 else 0) - (if 4 ∣ n ∧ n / 4 ∈ D then 1 else 0)
  have hsum_W : ∑ j ∈ Finset.range m, W (2 * j + 1) = (m : ℤ) * δ := by
    dsimp only [W]; rw [Finset.sum_sub_distrib, Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have h1 := sum_filter_factorization_two_range hn_pos hm_odd hm_mul hD 1
    have h2 := sum_filter_factorization_two_range hn_pos hm_odd hm_mul hD 2
    simp only [pow_one, show (2 ^ 2 : ℕ) = 4 by norm_num, and_iff_right h2_dvd_n] at h1 h2
    rw [h1, h2]; dsimp only [δ]; split_ifs <;> ring
  have h2mδ_dvd : (2 ^ a : ℤ) ∣ 2 * ((m : ℤ) * δ) := by
    rw [← hsum_W, Finset.mul_sum]; exact Finset.dvd_sum fun j _ ↦ h2W_dvd (2 * j + 1) (by omega)
  have h2mδ_not : ¬ (2 ^ (a + 1) : ℤ) ∣ 2 * ((m : ℤ) * δ) := fun hdvd ↦ by
    have hm_z1 : (2 ^ (a + 1) : ℤ) ∣ (m : ℤ) * z 1 := by
      rw [show (m : ℤ) * z 1 =
          (∑ j ∈ Finset.range m, (2 * W (2 * j + 1) + z 1)) - 2 * ((m : ℤ) * δ) by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, hsum_W]; ring]
      exact dvd_sub (Finset.dvd_sum fun j _ ↦ h2W_plus (2 * j + 1) (by omega)) hdvd
    have hcop_m : Nat.Coprime (2 ^ (a + 1)) m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by obtain ⟨k, hk⟩ := hm_odd; omega)).pow_left (a + 1)
    exact ha_not (Int.ofNat_dvd_left.mpr (hcop_m.dvd_of_dvd_mul_left (by
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hm_z1)))
  have hδ_ne : δ ≠ 0 := fun h0 ↦ h2mδ_not (by rw [h0]; simp)
  have hmδ_odd : ¬ (2 : ℤ) ∣ (m : ℤ) * δ := by
    obtain ⟨s, hs⟩ := hm_odd
    have hδ1 : δ = 1 ∨ δ = -1 := by dsimp only [δ] at hδ_ne ⊢; split_ifs at hδ_ne ⊢ <;> omega
    rcases hδ1 with h1 | h1 <;> rw [h1, hs] <;> push_cast <;> omega
  have ha1 : a = 1 := by
    rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with ha0 | rfl | ha2
    · exact False.elim (h2mδ_not ⟨(m : ℤ) * δ, by rw [ha0]; ring⟩)
    · rfl
    · obtain ⟨q, hq⟩ := h2mδ_dvd
      have hpow : (2 : ℤ) ^ a = 2 * (2 * 2 ^ (a - 2)) := by
        conv_lhs => rw [← Nat.sub_add_cancel ha2, pow_add]
        ring
      exact False.elim (hmδ_odd ⟨2 ^ (a - 2) * q, by rw [hpow] at hq; linarith⟩)
  refine ⟨fun r ↦ ?_, by dsimp only [δ] at hδ_ne; split_ifs at hδ_ne with h1 h2 h2 <;> simp_all⟩
  by_cases h2 : 2 ∣ r
  · exact dvd_trans (by rw [ha1]; decide) ((hz_val r).1 h2)
  · exact (dvd_sub_left (dvd_trans (by rw [ha1]; decide) ha_dvd)).mp
      (dvd_trans (by rw [ha1]; decide) ((hz_val r).2 h2))

private lemma two_lt_div_of_dvd_of_lt_of_ne_two {n d : ℕ} (hdvd : d ∣ n) (hlt : d < n)
    (hne2 : n / d ≠ 2) : 2 < n / d := by
  have hmul := Nat.div_mul_cancel hdvd
  rcases hq : n / d with _ | _ | _ | k <;> rw [hq] at hmul <;> omega

private lemma not_pst_of_two_pow_quot_mem {n d₀ k₀ : ℕ} [NeZero n] (hn : 4 < n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty)
    (hall_even_diff : ∀ r : ℕ, (2 : ℤ) ∣ icgEigenvalue n D r - icgEigenvalue n D 0)
    (hd₀ : d₀ ∈ D) (hk₀ : k₀ = 1 ∨ k₀ = 2) (hdiv₀ : n / d₀ = 2 ^ k₀)
    (hnot_half : ∀ d ∈ D, d ≠ d₀ → n / d ≠ 2) : False := by
  have hn_pos : 0 < n := NeZero.pos n
  have hd_dvd_n : ∀ d ∈ D, d ∣ n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1
  have hd_lt_n : ∀ d ∈ D, d < n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2
  have hn_eq : d₀ * 2 ^ k₀ = n := by rw [← hdiv₀, Nat.mul_div_cancel' (hd_dvd_n d₀ hd₀)]
  have hd₀_gt1 : 1 < d₀ := by
    have : 2 ^ k₀ ≤ 4 := by rcases hk₀ with rfl | rfl <;> norm_num
    nlinarith
  obtain ⟨p, hp⟩ := hpriv d₀ hd₀
  obtain ⟨hp_prime_fac, hp_not_d₀, hp_other⟩ := mem_privatePrimes_iff.mp hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp_prime_fac
  have hp2 : p = 2 := by_contra fun hne ↦ hp_not_d₀
    ((((Nat.coprime_primes hp_prime Nat.prime_two).mpr hne).pow_right k₀).dvd_of_dvd_mul_right
      (hn_eq.symm ▸ Nat.dvd_of_mem_primeFactors hp_prime_fac))
  subst hp2
  have hd₀_odd : Odd d₀ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hp_not_d₀)
  let D' : Finset ℕ := D.erase d₀
  have hD'_ne : D'.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hd₀_dvd : d₀ ∣ D.gcd id := Finset.dvd_gcd fun d hd ↦
      if h : d = d₀ then h ▸ dvd_refl d₀
      else absurd (by rw [← hemp]; exact Finset.mem_erase.mpr ⟨h, hd⟩) (Finset.notMem_empty _)
    rw [(icgGraph_connected_iff_gcd_eq_one (by linarith) hD).mp hconn] at hd₀_dvd
    exact absurd (Nat.le_of_dvd (by decide) hd₀_dvd) (by omega)
  let oddPart : ℕ → ℕ := fun d ↦ if 2 ∣ n / d then (n / d) / 2 else n / d
  have hoddPart_props : ∀ d ∈ D', oddPart d ∣ d₀ ∧ Odd (oddPart d) ∧ 1 < oddPart d ∧
      (n / d = oddPart d ∨ n / d = 2 * oddPart d) ∧
      ∀ r : ℕ, ZMod.intRamanujanSum (n / d) (r : ℤ) ≡
        ZMod.intRamanujanSum (oddPart d) (r : ℤ) [ZMOD 2] := by
    intro d hd; obtain ⟨hne, hdD⟩ := Finset.mem_erase.mp hd
    have hN_gt2 : 2 < n / d :=
      two_lt_div_of_dvd_of_lt_of_ne_two (hd_dvd_n d hdD) (hd_lt_n d hdD) (hnot_half d hdD hne)
    have hN_dvd_2d₀ : n / d ∣ 2 * d₀ := by
      obtain ⟨s, hs⟩ := hp_other d hdD hne
      have hmul : (n / d) * (2 * s) = d₀ * 2 ^ k₀ := by
        rw [← hs]; exact (Nat.div_mul_cancel (hd_dvd_n d hdD)).trans hn_eq.symm
      rcases hk₀ with rfl | rfl <;> [exact ⟨2 * s, by linarith⟩; exact ⟨s, by linarith⟩]
    dsimp only [oddPart]; by_cases h2N : 2 ∣ n / d
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h2N)]
      obtain ⟨q, hq⟩ := hN_dvd_2d₀
      have hu_dvd : (n / d) / 2 ∣ d₀ := ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        (by rw [← mul_assoc, Nat.mul_div_cancel' h2N, ← hq])⟩
      have hu_odd : Odd ((n / d) / 2) := hd₀_odd.of_dvd_nat hu_dvd
      refine ⟨hu_dvd, hu_odd, by omega, Or.inr (Nat.mul_div_cancel' h2N).symm, fun r ↦ ?_⟩
      conv_lhs => rw [← Nat.mul_div_cancel' h2N]
      rw [ZMod.intRamanujanSum_mul_of_coprime (Nat.coprime_two_left.mpr hu_odd),
        Int.modEq_iff_dvd, intRamanujanSum_two_eq]
      split_ifs; · simp
      · exact ⟨ZMod.intRamanujanSum ((n / d) / 2) (r : ℤ), by ring⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h2N h)]
      have hu_dvd : n / d ∣ d₀ :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr h2N).symm).dvd_of_dvd_mul_left hN_dvd_2d₀
      exact ⟨hu_dvd, hd₀_odd.of_dvd_nat hu_dvd, by omega, Or.inl rfl, fun _ ↦ Int.ModEq.refl _⟩
  let U : Finset ℕ := D'.image oddPart
  obtain ⟨r, hr⟩ := exists_odd_sum_ramanujanSum_of_odd_set hd₀_odd (hD'_ne.image _)
    (fun u hu ↦ let ⟨d, hd, hdu⟩ := Finset.mem_image.mp hu; hdu ▸ (hoddPart_props d hd).2.1)
    (fun u hu ↦ let ⟨d, hd, hdu⟩ := Finset.mem_image.mp hu; hdu ▸ (hoddPart_props d hd).2.2.1)
    (fun u hu ↦ let ⟨d, hd, hdu⟩ := Finset.mem_image.mp hu; hdu ▸ (hoddPart_props d hd).1)
  have hantichain : ∀ a ∈ D, ∀ b ∈ D, a ∣ b → a = b := fun a ha b hb hdvd ↦ by
    by_contra hne; obtain ⟨q, hq⟩ := hpriv b hb
    obtain ⟨_, hq_not_b, hq_a⟩ := mem_privatePrimes_iff.mp hq
    exact hq_not_b (dvd_trans (hq_a a ha hne) hdvd)
  have hodd_mul : ∀ d ∈ D', d * (if 2 ∣ n / d then 2 else 1) * oddPart d = n := fun d hd ↦ by
    dsimp only [oddPart]; split_ifs with h2
    · rw [mul_assoc, Nat.mul_div_cancel' h2,
        Nat.mul_div_cancel' (hd_dvd_n d (Finset.mem_of_mem_erase hd))]
    · rw [mul_one, Nat.mul_div_cancel' (hd_dvd_n d (Finset.mem_of_mem_erase hd))]
  have hinj : Set.InjOn oddPart (D' : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hd₁D := Finset.mem_of_mem_erase hd₁; have hd₂D := Finset.mem_of_mem_erase hd₂
    have hcc : d₁ * (if 2 ∣ n / d₁ then 2 else 1) = d₂ * (if 2 ∣ n / d₂ then 2 else 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hoddPart_props d₁ hd₁).2.2.1)
        ((hodd_mul d₁ hd₁).trans (by rw [heq]; exact (hodd_mul d₂ hd₂).symm))
    split_ifs at hcc <;> first
      | omega
      | exact hantichain d₁ hd₁D d₂ hd₂D ⟨2, by omega⟩
      | exact (hantichain d₂ hd₂D d₁ hd₁D ⟨2, by omega⟩).symm
  have hc₀_mod : (2 : ℤ) ∣
      ZMod.intRamanujanSum (n / d₀) (r : ℤ) - ZMod.intRamanujanSum (n / d₀) 0 := by
    rw [hdiv₀]; rcases hk₀ with rfl | rfl
    · rw [pow_one, ZMod.intRamanujanSum_zero_right, intRamanujanSum_two_eq]
      split_ifs <;> [exact ⟨0, by decide⟩; exact ⟨-1, by decide⟩]
    · rw [show (2 ^ 2 : ℕ) = 4 by norm_num, ZMod.intRamanujanSum_zero_right,
        show (Nat.totient 4 : ℤ) = 2 by decide]
      obtain ⟨s, hs⟩ := (two_pow_dvd_intRamanujanSum_two_pow r).1; exact ⟨s - 1, by linarith⟩
  have hsum_zero_even : (2 : ℤ) ∣ ∑ d ∈ D', ZMod.intRamanujanSum (n / d) 0 := Finset.dvd_sum
    fun d hd ↦ by
      obtain ⟨hne, hdD⟩ := Finset.mem_erase.mp hd; rw [ZMod.intRamanujanSum_zero_right]
      exact_mod_cast even_iff_two_dvd.mp (Nat.totient_even (two_lt_div_of_dvd_of_lt_of_ne_two
        (hd_dvd_n d hdD) (hd_lt_n d hdD) (hnot_half d hdD hne)))
  have htot := hall_even_diff r
  rw [show icgEigenvalue n D r - icgEigenvalue n D 0 =
      (ZMod.intRamanujanSum (n / d₀) (r : ℤ) - ZMod.intRamanujanSum (n / d₀) 0) +
        (∑ d ∈ D', ZMod.intRamanujanSum (n / d) (r : ℤ) -
          ∑ d ∈ D', ZMod.intRamanujanSum (n / d) 0) by
    rw [icgEigenvalue_def, icgEigenvalue_def, ← Finset.add_sum_erase D _ hd₀,
      ← Finset.add_sum_erase D _ hd₀]; simp only [Nat.cast_zero]; ring] at htot
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (show ∑ d ∈ D', ZMod.intRamanujanSum (n / d) (r : ℤ) ≡
      ∑ u ∈ U, ZMod.intRamanujanSum u (r : ℤ) [ZMOD 2] by
    dsimp only [U]; rw [Finset.sum_image hinj]
    exact int_modEq_sum D' fun d hd ↦ (hoddPart_props d hd).2.2.2.2 r)
  obtain ⟨s, hs⟩ := (dvd_sub_left hsum_zero_even).mp ((dvd_add_right hc₀_mod).mp htot)
  exact hr ⟨s + k, by linarith⟩

/-- No minimal-connected integral circulant graph `icgGraph n D` (`D ⊆ n.properDivisors`,
`∀ d ∈ D, (privatePrimes n D d).Nonempty`) of order `n > 4` admits perfect state transfer. -/
theorem not_hasPerfectStateTransfer_of_minimal_connected_gt_four {n : ℕ} [NeZero n]
    (hn : 4 < n) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) {u v : ZMod n} :
    ¬ (icgGraph n (D : Set ℕ)).HasPerfectStateTransfer u v := by
  intro hpst; let G := icgGraph n (D : Set ℕ); have hn_pos : 0 < n := NeZero.pos n
  have hd_dvd_n : ∀ d ∈ D, d ∣ n := fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1
  have hpst0 : G.HasPerfectStateTransfer 0 (v - u) := by
    let e_u : G ≃g G := RelIso.mk (Equiv.addRight (-u))
      fun {_ _} ↦ by simp [G, icgGraph_adj, add_sub_add_right_eq_sub]
    simpa [e_u, sub_eq_add_neg] using (e_u.hasPerfectStateTransfer_iff u v).mpr hpst
  let w : ZMod n := v - u; obtain ⟨τ, hτ_pst⟩ := (G.hasPerfectStateTransfer_def 0 w).mp hpst0
  let e_neg : G ≃g G := RelIso.mk (Equiv.neg (ZMod n)) fun {x y} ↦ by
    simp only [Equiv.neg_apply, G, icgGraph_adj, ne_eq, neg_inj, show -x - -y = -(x - y) by ring]
    refine and_congr_right fun _ ↦ ?_
    rw [show (-(x - y)).val.gcd n = Int.gcd (-((x - y).val : ℤ)) n by
        simpa [Int.cast_neg, ZMod.natCast_zmod_val] using
          nat_gcd_zmod_intCast (n := n) (-((x - y).val : ℤ)),
      show (x - y).val.gcd n = Int.gcd ((x - y).val : ℤ) n by
        simpa [ZMod.natCast_zmod_val] using nat_gcd_zmod_intCast (n := n) ((x - y).val : ℤ),
      Int.neg_gcd]
  have hw_neg : -w = w := hpst0.hasPrettyGoodStateTransfer.aut_eq_of_eq e_neg neg_zero
  obtain ⟨h0w, _, hnorm⟩ := (G.hasPerfectStateTransferAt_iff_norm_eq_one 0 w τ).mp hτ_pst
  have hw_val_pos : 0 < w.val := Nat.pos_of_ne_zero fun h0 ↦
    h0w.symm (by simpa using congrArg ((↑) : ℕ → ZMod n) h0)
  have h2w : 2 * w.val = n := by
    have := ZMod.val_lt w; have hv := congrArg ZMod.val hw_neg
    rw [ZMod.neg_val] at hv; split_ifs at hv <;> omega
  have h2_dvd_n : 2 ∣ n := ⟨w.val, h2w.symm⟩
  have hw_eq : w = ((n / 2 : ℕ) : ZMod n) := by
    rw [← show w.val = n / 2 by omega, ZMod.natCast_zmod_val]
  have hwalk := quantumWalk_icgGraph_zero_apply hD τ w
  rw [hwalk, norm_mul, one_div, norm_inv, Complex.norm_natCast] at hnorm
  have hsum_norm : ‖∑ r : ZMod n, Complex.exp (Complex.I * (τ : ℂ) *
      (icgEigenvalue n D r.val : ℂ)) * ZMod.stdAddChar (r * w)‖ = (n : ℝ) := by
    have hmul := congrArg ((n : ℝ) * ·) hnorm
    rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), one_mul, mul_one] at hmul
  have hunit : ∀ r : ZMod n, ‖Complex.exp (Complex.I * (τ : ℂ) *
      (icgEigenvalue n D r.val : ℂ)) * ZMod.stdAddChar (r * w)‖ = 1 := fun r ↦ by
    rw [norm_mul, show Complex.I * (τ : ℂ) * (icgEigenvalue n D r.val : ℂ) =
        ((τ * (icgEigenvalue n D r.val : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, hw_eq, stdAddChar_half_mul (n / 2) (by omega) r]
    simp
  have hconst := eq_const_of_norm_sum_eq_card _ hunit hsum_norm
  let z : ℕ → ℤ := fun r ↦ icgEigenvalue n D r - icgEigenvalue n D 0
  have heig_per : ∀ r : ℕ, icgEigenvalue n D r = icgEigenvalue n D (r % n) := fun r ↦
    Finset.sum_congr rfl fun d hd ↦ by
      have hnd : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (hd_dvd_n d hd)).symm
      rw [show (r : ℤ) = ((r % n : ℕ) : ℤ) + (((r / n) * d : ℕ) : ℤ) * ((n / d : ℕ) : ℤ) by
          have : (r : ℤ) = ((r % n : ℕ) : ℤ) + (n : ℤ) * ((r / n : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mod_add_div r n).symm
          rw [this, hnd]; push_cast; ring, ZMod.intRamanujanSum_add_mul_right]
  have hz_exp : ∀ r : ℕ, Complex.exp (Complex.I * (τ : ℂ) * (z r : ℂ)) = (-1 : ℂ) ^ r := by
    intro r
    let r' : ZMod n := (r : ZMod n); have hr'_val : r'.val = r % n := ZMod.val_natCast n r
    have hcr := hconst r'
    rw [ZMod.val_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, hw_eq,
      stdAddChar_half_mul (n / 2) (by omega) r'] at hcr
    have hmul : Complex.exp (Complex.I * (τ : ℂ) * (z r'.val : ℂ)) = (-1 : ℂ) ^ r'.val := by
      rw [show z r'.val = icgEigenvalue n D r'.val - icgEigenvalue n D 0 from rfl,
        Int.cast_sub, mul_sub, Complex.exp_sub,
        show Complex.exp (Complex.I * (τ : ℂ) * (icgEigenvalue n D r'.val : ℂ)) =
          Complex.exp (Complex.I * (τ : ℂ) * (icgEigenvalue n D 0 : ℂ)) * (-1 : ℂ) ^ r'.val by
          rw [← hcr, mul_assoc (Complex.exp _) _ ((-1 : ℂ) ^ r'.val), ← mul_pow]; norm_num,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hpow_mod : (-1 : ℂ) ^ r = (-1 : ℂ) ^ r'.val := by
      obtain ⟨h, hh⟩ := h2_dvd_n
      obtain ⟨s, hs⟩ : ∃ s, r = 2 * s + r % n :=
        ⟨h * (r / n), by have := Nat.div_add_mod r n; nlinarith⟩
      rw [hr'_val]; (conv_lhs => rw [hs, pow_add, pow_mul]); norm_num
    rw [show z r = z r'.val by dsimp only [z]; rw [hr'_val, ← heig_per r], hpow_mod, hmul]
  obtain ⟨a, ha_dvd, ha_not, hz_val⟩ := two_pow_dvd_of_exp_neg_one_pow hz_exp
  obtain ⟨hall_even_diff, hdich⟩ := pst_two_adic_dichotomy hn_pos h2_dvd_n hD ha_dvd ha_not hz_val
  rcases hdich with ⟨hn2, _⟩ | ⟨hn2, h4_dvd_n, hn4⟩
  · exact not_pst_of_two_pow_quot_mem hn hD hconn hpriv hall_even_diff hn2 (Or.inl rfl)
      (by obtain ⟨q, rfl⟩ := h2_dvd_n
          rw [Nat.mul_div_right _ (by decide), Nat.mul_div_left _ (by omega), pow_one])
      fun d hdD hne h2 ↦ hne (Nat.eq_div_of_mul_eq_left (by decide)
        (h2 ▸ Nat.mul_div_cancel' (hd_dvd_n d hdD)))
  · exact not_pst_of_two_pow_quot_mem hn hD hconn hpriv hall_even_diff hn4 (Or.inr rfl)
      (by obtain ⟨q, rfl⟩ := h4_dvd_n
          rw [Nat.mul_div_right _ (by decide), Nat.mul_div_left _ (by omega)]; norm_num)
      fun d hdD _ h2 ↦ hn2 (Nat.eq_div_of_mul_eq_left (by decide)
        (h2 ▸ Nat.mul_div_cancel' (hd_dvd_n d hdD)) ▸ hdD)

/-- Corollary of `not_hasPerfectStateTransfer_of_minimal_connected_gt_four`: no minimal-connected
integral circulant graph `icgGraph n D` of order `n > 4` exhibiting perfect state transfer can
attain `diam = maxDiamBound n` or `diam = maxDiamBound n + 1`. -/
theorem not_diam_eq_maxDiamBound_of_minimal_pst_gt_four {n : ℕ} [NeZero n] (hn : 4 < n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    (hconn : (icgGraph n (D : Set ℕ)).Connected)
    (hpriv : ∀ d ∈ D, (privatePrimes n D d).Nonempty) {u v : ZMod n}
    (hpst : (icgGraph n (D : Set ℕ)).HasPerfectStateTransfer u v) :
    (icgGraph n (D : Set ℕ)).diam ≠ maxDiamBound n ∧
      (icgGraph n (D : Set ℕ)).diam ≠ maxDiamBound n + 1 :=
  (not_hasPerfectStateTransfer_of_minimal_connected_gt_four hn hD hconn hpriv hpst).elim

/-! ### 3. Diameter-Two Lower-Bound Sharpness Across Divisor-Set Cardinalities -/

private lemma exists_two_pow_mul_odd_of_not_pow_not_odd {n : ℕ} (hn : 2 ≤ n)
    (hn_not_prime : ¬ n.Prime) (h : ¬ ((∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n)) :
    ∃ α m : ℕ, 1 ≤ α ∧ 1 < m ∧ Odd m ∧ 2 ^ α * m = n := by
  have h2_dvd : 2 ∣ n := by
    by_contra h2; exact h (Or.inr (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)))
  let α : ℕ := n.factorization 2; let m : ℕ := n / 2 ^ α
  have hm_mul : 2 ^ α * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hα : 1 ≤ α := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2_dvd
  have hm : 1 < m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm
    · rw [Nat.lt_one_iff.mp hm0, mul_zero] at hm_mul; omega
    · rw [hm1, mul_one] at hm_mul
      exact False.elim (h (Or.inl ⟨α, lt_of_le_of_ne hα fun hα1 ↦
        hn_not_prime (by rw [← hm_mul, ← hα1, pow_one]; exact Nat.prime_two), hm_mul.symm⟩))
    · exact hm
  exact ⟨α, m, hα, hm, odd_div_ordProj_two (by omega), hm_mul⟩

private lemma not_dvd_of_int_gcd_eq_one {z : ℤ} {n p : ℕ} (hp : p.Prime)
    (hg : Int.gcd z n = 1) (hdvd : p ∣ n) : ¬ (p : ℤ) ∣ z := fun hpz ↦
  hp.ne_one (by simpa [hg] using Int.dvd_gcd hpz (Int.ofNat_dvd.mpr hdvd))

/-- For any composite integer `n ≥ 2`, `(icgGraph n {1}).diam = 2` if and only if `n` is a
power of `2` (`n = 2 ^ k` with `2 ≤ k`) or `n` is odd (Klotz and Sander 2007, Theorem 9). -/
theorem diam_icgGraph_singleton_one_eq_two_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hn_not_prime : ¬ n.Prime) :
    (icgGraph n ({1} : Set ℕ)).diam = 2 ↔ (∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n := by
  let D₁ : Finset ℕ := {1}; have hset : ({1} : Set ℕ) = (D₁ : Set ℕ) := by simp [D₁]
  have hD₁_sub : D₁ ⊆ n.properDivisors :=
    Finset.singleton_subset_iff.mpr (Nat.one_mem_properDivisors_iff_one_lt.mpr hn)
  have hconn : (icgGraph n ({1} : Set ℕ)).Connected := by
    rw [hset]; exact connected_of_one_mem hn hD₁_sub (by simp [D₁])
  have hn_notMem : n ∉ ({1} : Set ℕ) := by simp; omega
  constructor
  · intro hdiam; by_contra hnot
    obtain ⟨α, m, hα, hm, hm_odd, hm_mul⟩ :=
      exists_two_pow_mul_odd_of_not_pow_not_odd hn hn_not_prime hnot
    have h2_dvd_n : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega)) ⟨m, hm_mul.symm⟩
    have hm_dvd_n : m ∣ n := ⟨2 ^ α, by linarith⟩
    have hm_lt_n : m < n := by have : 2 ≤ 2 ^ α := Nat.le_self_pow (by omega) 2; nlinarith
    have hdist3 : 3 ≤ (icgGraph n ({1} : Set ℕ)).dist 0 (m : ZMod n) := by
      refine le_dist_zero_of_forall_lt_int_steps hconn fun q hq x hx hsum ↦ ?_
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        have hm0 : m % n = 0 := by simpa [ZMod.val_natCast] using congrArg ZMod.val hsum.symm
        rw [Nat.mod_eq_of_lt hm_lt_n] at hm0; omega
      · rw [Fin.sum_univ_one] at hsum; have hg := hx 0
        rw [← nat_gcd_zmod_intCast (n := n) (x 0), hsum, ZMod.val_natCast_of_lt hm_lt_n,
          Nat.gcd_eq_left hm_dvd_n] at hg; simp at hg; omega
      · rw [Fin.sum_univ_two] at hsum
        have hdvd_diff : (n : ℤ) ∣ x 0 + x 1 - (m : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hsum, sub_self]
        have hodd_x : ∀ i : Fin 2, ¬ (2 : ℤ) ∣ x i := fun i ↦
          not_dvd_of_int_gcd_eq_one Nat.prime_two (by simpa using hx i) h2_dvd_n
        obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, x 0 = 2 * k₀ + 1 := ⟨x 0 / 2, by have := hodd_x 0; omega⟩
        obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℤ, x 1 = 2 * k₁ + 1 := ⟨x 1 / 2, by have := hodd_x 1; omega⟩
        obtain ⟨t, ht⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr h2_dvd_n) hdvd_diff
        obtain ⟨s, hs⟩ := hm_odd; omega
    have := hdist3.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)); omega
  · intro hcase
    have hn1 : n ≠ 1 := by omega
    have hD₁_ssub : D₁ ⊂ n.properDivisors := Finset.ssubset_iff_subset_ne.mpr ⟨hD₁_sub, fun heq ↦
      (Nat.minFac_prime hn1).ne_one (by
        have hm := Nat.mem_properDivisors.mpr ⟨Nat.minFac_dvd n,
          lt_of_le_of_ne (Nat.minFac_le (by omega)) fun h ↦ hn_not_prime (h ▸ Nat.minFac_prime hn1)⟩
        rw [← heq] at hm; exact Finset.mem_singleton.mp hm)⟩
    refine le_antisymm ((diam_icgGraph_le_iff_forall_dist_zero_le hconn 2).mpr fun l ↦ ?_)
      (by have hc : (icgGraph n (D₁ : Set ℕ)).Connected := by rwa [← hset]
          simpa [hset] using two_le_diam_of_ssubset_properDivisors hD₁_ssub hc)
    rcases hcase with ⟨k, hk, rfl⟩ | hodd
    · by_cases h2 : 2 ∣ l.val
      · refine dist_zero_le_two_of_two_steps hn_notMem (y₁ := 1) (y₂ := (l.val : ℤ) - 1)
          (Int.modEq_iff_dvd.mpr ⟨0, by ring⟩) (by simp) ?_
        have hodd_y : ¬ 2 ∣ ((l.val : ℤ) - 1).natAbs := fun hd ↦ by
          obtain ⟨s, hs⟩ := Int.ofNat_dvd_left.mpr hd; obtain ⟨t, ht⟩ := h2; omega
        simp only [Set.mem_singleton_iff, Int.gcd_def, Int.natAbs_natCast]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd_y).symm.pow_right k).gcd_eq_one
      · refine (dist_zero_le_one_of_step hn_notMem (y := (l.val : ℤ)) Int.ModEq.rfl ?_).trans
          (by decide)
        simp only [Set.mem_singleton_iff, Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm).pow_right k
    · obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ := exists_two_summands_of_odd_div
        (NeZero.pos n) (one_dvd n) (l.val : ℤ) (one_dvd _) (by simpa using hodd)
      exact dist_zero_le_two_of_two_steps hn_notMem (by simpa using hmod)
        (by simpa using hg₁) (by simpa using hg₂)

/-- For any composite integer `n ≥ 2` that is either a power of `2` or odd, every proper
subset `D ⊂ n.properDivisors` containing `1` satisfies `(icgGraph n D).diam = 2`. -/
theorem diam_icgGraph_eq_two_of_one_mem_ssubset {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (h1_or_odd : (∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n) (hn_not_prime : ¬ n.Prime)
    {D : Finset ℕ} (hD : D ⊂ n.properDivisors) (h1 : 1 ∈ D) :
    (icgGraph n (D : Set ℕ)).diam = 2 :=
  le_antisymm ((diam_icgGraph_le_of_subset (Set.singleton_subset_iff.mpr h1) (by
      simpa using connected_of_one_mem hn (Finset.singleton_subset_iff.mpr (hD.subset h1))
        (by simp))).trans ((diam_icgGraph_singleton_one_eq_two_iff hn hn_not_prime).mpr
      h1_or_odd).le)
    (two_le_diam_of_ssubset_properDivisors hD (connected_of_one_mem hn hD.subset h1))

private lemma int_gcd_eq_of_modEq {a b c : ℤ} (h : a ≡ b [ZMOD c]) :
    Int.gcd a c = Int.gcd b c := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hdvd : ∀ x y k' : ℤ, x - y = c * k' → Int.gcd y c ∣ Int.gcd x c := fun x y k' hxy ↦
    Int.dvd_gcd (by
      rw [show x = y + c * k' by linarith]
      exact dvd_add (Int.gcd_dvd_left y c) (dvd_mul_of_dvd_left (Int.gcd_dvd_right y c) k'))
      (Int.gcd_dvd_right y c)
  exact Nat.dvd_antisymm (hdvd b a k hk) (hdvd a b (-k) (by linarith))

/-- For `n = 2 ^ α * m` with `1 ≤ α`, `1 < m`, and `Odd m`, the two-generator integral circulant
graph `icgGraph (2 ^ α * m) {1, 2 ^ α}` has diameter `2`. -/
theorem diam_icgGraph_one_two_pow_eq_two {α m : ℕ} [NeZero m] (hα : 1 ≤ α) (hm : 1 < m)
    (hm_odd : Odd m) :
    (icgGraph (2 ^ α * m) ({1, 2 ^ α} : Set ℕ)).diam = 2 := by
  let D₀ : Finset ℕ := {1, 2 ^ α}; have hset : ({1, 2 ^ α} : Set ℕ) = (D₀ : Set ℕ) := by simp [D₀]
  have h2α_ge : 2 ≤ 2 ^ α := Nat.le_self_pow (by omega) 2
  have hn_ge : 2 ≤ 2 ^ α * m := by nlinarith
  have hD₀_sub : D₀ ⊆ (2 ^ α * m).properDivisors := by
    simp only [D₀, Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_properDivisors]
    exact ⟨⟨one_dvd _, hn_ge⟩, dvd_mul_right _ _, by nlinarith⟩
  have hD₀_ssub : D₀ ⊂ (2 ^ α * m).properDivisors := Finset.ssubset_iff_subset_ne.mpr
    ⟨hD₀_sub, fun heq ↦ by
      have hm_mem : m ∈ D₀ := heq ▸ Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by nlinarith⟩
      simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hm_mem
      rcases hm_mem with hm1 | hpow
      · omega
      · obtain ⟨k, hk⟩ := hm_odd; obtain ⟨s, hs⟩ := dvd_pow_self 2 (by omega : α ≠ 0); omega⟩
  have hconn : (icgGraph (2 ^ α * m) ({1, 2 ^ α} : Set ℕ)).Connected := by
    rw [hset]; exact connected_of_one_mem hn_ge hD₀_sub (by simp [D₀])
  have hn_notMem : 2 ^ α * m ∉ ({1, 2 ^ α} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; constructor <;> nlinarith
  refine le_antisymm ((diam_icgGraph_le_iff_forall_dist_zero_le hconn 2).mpr fun l ↦ ?_)
    (by have hc : (icgGraph (2 ^ α * m) (D₀ : Set ℕ)).Connected := by rwa [← hset]
        simpa [hset] using two_le_diam_of_ssubset_properDivisors hD₀_ssub hc)
  by_cases h2 : 2 ∣ l.val
  · obtain ⟨y₁, y₂, hmod, hg₁, hg₂⟩ := exists_two_summands_of_two_mul_dvd
      (n := 2 ^ α * m) (d := 1) (NeZero.pos _) (one_dvd _) (l.val : ℤ) (by exact_mod_cast h2)
    exact dist_zero_le_two_of_two_steps hn_notMem (by simpa using hmod)
      (Or.inl (by simpa using hg₁)) (Or.inl (by simpa using hg₂))
  · obtain ⟨z₁, z₂, hz_mod, hgz₁, hgz₂⟩ := exists_two_summands_of_odd_div
      (NeZero.pos m) (one_dvd m) (l.val : ℤ) (one_dvd _) (by simpa using hm_odd)
    have hcop : Nat.Coprime (2 ^ α) m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := hm_odd; omega)).pow_left α
    obtain ⟨y₁, hy₁_2, hy₁_m⟩ := exists_int_modEq_coprime hcop (l.val : ℤ) z₁
    let y₂ : ℤ := (l.val : ℤ) - y₁
    have hy₁_gcd : Int.gcd y₁ ((2 ^ α * m : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
      refine Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr ?_)
        (Nat.coprime_iff_gcd_eq_one.mpr ?_)
      · have h := (int_gcd_eq_of_modEq hy₁_2).trans (by
          rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right α)
        simpa [Int.gcd_def] using h
      · simpa [Int.gcd_def] using (int_gcd_eq_of_modEq hy₁_m).trans (by simpa using hgz₁)
    obtain ⟨u, hu⟩ : ((2 ^ α : ℕ) : ℤ) ∣ y₂ := Int.modEq_iff_dvd.mp hy₁_2
    obtain ⟨q₁, hq₁⟩ := Int.modEq_iff_dvd.mp hy₁_m
    obtain ⟨q₂, hq₂⟩ := Int.modEq_iff_dvd.mp
      (by simpa using hz_mod : z₁ + z₂ ≡ (l.val : ℤ) [ZMOD (m : ℤ)])
    have hy₂_m : y₂ ≡ z₂ [ZMOD (m : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(q₂ + q₁), by dsimp only [y₂]; linear_combination -hq₂ - hq₁⟩
    have h2u_m : Int.gcd (((2 ^ α : ℕ) : ℤ) * u) (m : ℤ) = 1 :=
      hu ▸ (int_gcd_eq_of_modEq hy₂_m).trans (by simpa using hgz₂)
    have hy₂_gcd : Int.gcd y₂ ((2 ^ α * m : ℕ) : ℤ) = 2 ^ α := by
      rw [hu, Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast]
      suffices Int.gcd u m = 1 by rw [this, mul_one]
      exact Nat.eq_one_of_dvd_one (h2u_m ▸ Int.dvd_gcd
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left u m) ((2 ^ α : ℕ) : ℤ))
        (Int.gcd_dvd_right u m))
    exact dist_zero_le_two_of_two_steps hn_notMem
      (by change y₁ + ((l.val : ℤ) - y₁) ≡ (l.val : ℤ) [ZMOD _]; rw [add_sub_cancel])
      (Or.inl hy₁_gcd) (Or.inr hy₂_gcd)

/-- For `n = 2 ^ α * m` (`1 ≤ α`, `1 < m`, `Odd m`), every proper subset
`D ⊂ (2 ^ α * m).properDivisors` containing `{1, 2 ^ α}` satisfies
`(icgGraph (2 ^ α * m) D).diam = 2`. -/
theorem diam_icgGraph_eq_two_of_one_two_pow_subset_ssubset {α m : ℕ} [NeZero m] (hα : 1 ≤ α)
    (hm : 1 < m) (hm_odd : Odd m) {D : Finset ℕ} (hD : D ⊂ (2 ^ α * m).properDivisors)
    (h1 : 1 ∈ D) (h2 : 2 ^ α ∈ D) :
    (icgGraph (2 ^ α * m) (D : Set ℕ)).diam = 2 := by
  have hn_ge : 2 ≤ 2 ^ α * m := by have := Nat.one_le_two_pow (n := α); nlinarith
  have hD₀ : ({1, 2 ^ α} : Finset ℕ) ⊆ (2 ^ α * m).properDivisors :=
    Finset.insert_subset_iff.mpr ⟨hD.subset h1, Finset.singleton_subset_iff.mpr (hD.subset h2)⟩
  have hconn₀ : (icgGraph (2 ^ α * m) ({1, 2 ^ α} : Set ℕ)).Connected := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      connected_of_one_mem hn_ge hD₀ (by simp)
  exact le_antisymm
    ((diam_icgGraph_le_of_subset (Set.insert_subset h1 (Set.singleton_subset_iff.mpr h2))
      hconn₀).trans (diam_icgGraph_one_two_pow_eq_two hα hm hm_odd).le)
    (two_le_diam_of_ssubset_properDivisors hD (connected_of_one_mem hn_ge hD.subset h1))

/-- Counterexample to unconditional `diam = 2` attainability at `|D| = 1`: for `n = 6`, the only
connected divisor set `D ⊆ (6 : ℕ).properDivisors` of cardinality `1` is `D = {1}`, and
`(icgGraph 6 {1}).diam = 3`. -/
theorem counterexample_sec4_six_card_one :
    (∀ D : Finset ℕ, D ⊆ (6 : ℕ).properDivisors →
      (icgGraph 6 (D : Set ℕ)).Connected → D.card = 1 → D = {1}) ∧
    (icgGraph 6 ({1} : Set ℕ)).diam = 3 := by
  refine ⟨fun D hD hconn hcard ↦ ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hcard
    have hd1 : d = 1 := by simpa using (icgGraph_connected_iff_gcd_eq_one (by decide) hD).mp hconn
    subst hd1; rfl
  · have h := diam_icgGraph_two_mul_odd_prime_one Nat.prime_three (by decide : 2 < 3)
    rw [diam_icgGraph_congr (by norm_num : 6 = 2 * 3), h.1, h.2]

private lemma exists_superset_card_eq {n t : ℕ} {B : Finset ℕ} (hB : B ⊆ n.properDivisors)
    (hBt : B.card ≤ t) (ht_lt : t < n.properDivisors.card) :
    ∃ D : Finset ℕ, B ⊆ D ∧ D ⊂ n.properDivisors ∧ D.card = t := by
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_sdiff_of_subset hB]; omega : t - B.card ≤ (n.properDivisors \ B).card)
  have hcard : (B ∪ E).card = t := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hE_sub), hE_card]; omega
  exact ⟨B ∪ E, Finset.subset_union_left, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.union_subset hB (hE_sub.trans Finset.sdiff_subset),
      fun heq ↦ by rw [heq] at hcard; omega⟩, hcard⟩

/-- Sharpness of the `diam = 2` lower bound across divisor-set cardinalities: for every composite
integer `n ≥ 2` and every `t < n.properDivisors.card` with `1 ≤ t` (when `n` is a power of `2`
or odd) or `2 ≤ t` (when `n` is even and not a power of `2`), there exists `D ⊆ n.properDivisors`
with `D.card = t`, `(icgGraph n D).Connected`, and `(icgGraph n D).diam = 2`. -/
theorem exists_diam_eq_two_of_card {n t : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hn_not_prime : ¬ n.Prime) (ht_lt : t < n.properDivisors.card)
    (ht_ge : (((∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n) → 1 ≤ t) ∧
      (¬ ((∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n) → 2 ≤ t)) :
    ∃ D : Finset ℕ, D ⊆ n.properDivisors ∧ D.card = t ∧
      (icgGraph n (D : Set ℕ)).Connected ∧ (icgGraph n (D : Set ℕ)).diam = 2 := by
  classical
  have h1_prop : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  by_cases h1_or_odd : (∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k) ∨ Odd n
  · obtain ⟨D, hBD, hD_ssub, hD_card⟩ := exists_superset_card_eq
      (Finset.singleton_subset_iff.mpr h1_prop) (by simpa using ht_ge.1 h1_or_odd) ht_lt
    have h1D : 1 ∈ D := Finset.singleton_subset_iff.mp hBD
    exact ⟨D, hD_ssub.subset, hD_card, connected_of_one_mem hn hD_ssub.subset h1D,
      diam_icgGraph_eq_two_of_one_mem_ssubset hn h1_or_odd hn_not_prime hD_ssub h1D⟩
  · obtain ⟨α, m, hα, hm, hm_odd, hm_mul⟩ :=
      exists_two_pow_mul_odd_of_not_pow_not_odd hn hn_not_prime h1_or_odd
    let _ : NeZero m := ⟨by omega⟩
    have h2α_ge : 2 ≤ 2 ^ α := Nat.le_self_pow (by omega) 2
    obtain ⟨D, hBD, hD_ssub, hD_card⟩ := exists_superset_card_eq
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_properDivisors]
          exact ⟨⟨one_dvd _, by omega⟩, ⟨m, hm_mul.symm⟩, by nlinarith⟩ :
        ({1, 2 ^ α} : Finset ℕ) ⊆ n.properDivisors)
      (by rw [Finset.card_pair (by omega)]; exact ht_ge.2 h1_or_odd) ht_lt
    have h1D : 1 ∈ D := hBD (by simp); have h2D : 2 ^ α ∈ D := hBD (by simp)
    exact ⟨D, hD_ssub.subset, hD_card, connected_of_one_mem hn hD_ssub.subset h1D, by
      rw [diam_icgGraph_congr hm_mul.symm]
      exact diam_icgGraph_eq_two_of_one_two_pow_subset_ssubset hα hm hm_odd (hm_mul ▸ hD_ssub)
        h1D h2D⟩

end Papers.arxiv_2307_09081
