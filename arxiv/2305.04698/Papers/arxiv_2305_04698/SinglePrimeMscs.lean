module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v2), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04698.Multivariable
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Single-Prime Multiple Shift Complementary Sets and Type-II Z-Complementary Sets

Formalization of the single-prime construction from Section III (`Construction`) of
`arXiv:2305.04698v2` ("Direct Constructions of Multiple Shift Complementary Sets of Flexible
Lengths" by Abhishek Roy and Sudhan Majhi):

1. **Tail-coordinate embedding and phase functions**: defines the tail-coordinate embedding
   `Papers.arxiv_2305_04698.liftTailCoord`, the quadratic-plus-prefix multivariable function
   `Papers.arxiv_2305_04698.singlePrimeBaseFun`, the $\gamma$-indexed phase function
   `Papers.arxiv_2305_04698.singlePrimePhaseFun`, and the complex phase-coded family
   `Papers.arxiv_2305_04698.singlePrimePhaseSeq` of length $p^m$, together with
   prefix-vanishing simplification
   (`Papers.arxiv_2305_04698.singlePrimeBaseFun_s_eq_one`) and pairwise distinctness of the
   $p$ constituent sequences (`Papers.arxiv_2305_04698.injective_singlePrimePhaseSeq`).
2. **Pairwise character cancellation and positive-shift autocorrelation vanishing**: establishes
   first-tail-coordinate cancellation
   (`Papers.arxiv_2305_04698.sum_phase_diff_singlePrime_eq_zero`) and the general positive-shift
   autocorrelation sum cancellation
   (`Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_singlePrime_pos_eq_zero`) via digit-shift
   bijections at the minimal differing tail coordinate.
3. **Single-prime MSCS and Type-II ZCS theorems**: proves that
   `Papers.arxiv_2305_04698.singlePrimePhaseSeq` yields a $(p, p^m, p^{s-1})$-multiple shift
   complementary set (`Papers.arxiv_2305_04698.thm_main`), has vanishing autocorrelation sum at
   all integer lags $|\tau| > p^{s-1}$ (`Papers.arxiv_2305_04698.cor_1`), and forms a type-II
   $(p, p^m, p^m - p^{s-1})$-Z-complementary set (`Papers.arxiv_2305_04698.remark_typeII_zcs`).

## Main declarations

* `Papers.arxiv_2305_04698.liftTailCoord`,
  `Papers.arxiv_2305_04698.liftTailCoord_def`,
  `Papers.arxiv_2305_04698.val_liftTailCoord`,
  `Papers.arxiv_2305_04698.liftTailCoord_injective`,
  `Papers.arxiv_2305_04698.le_val_liftTailCoord`: tail-coordinate embedding into `Fin m`.
* `Papers.arxiv_2305_04698.singlePrimeBaseFun`,
  `Papers.arxiv_2305_04698.singlePrimeBaseFun_def`,
  `Papers.arxiv_2305_04698.singlePrimeBaseFun_apply`,
  `Papers.arxiv_2305_04698.singlePrimeBaseFun_s_eq_one`,
  `Papers.arxiv_2305_04698.singlePrimePhaseFun`,
  `Papers.arxiv_2305_04698.singlePrimePhaseFun_def`,
  `Papers.arxiv_2305_04698.singlePrimePhaseFun_apply`,
  `Papers.arxiv_2305_04698.singlePrimePhaseSeq`,
  `Papers.arxiv_2305_04698.singlePrimePhaseSeq_def`,
  `Papers.arxiv_2305_04698.singlePrimePhaseSeq_apply`,
  `Papers.arxiv_2305_04698.injective_singlePrimePhaseSeq`: single-prime multivariable phase
  functions and sequence family.
* `Papers.arxiv_2305_04698.sum_phase_diff_singlePrime_eq_zero`,
  `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_singlePrime_pos_eq_zero`: shared character
  cancellation lemmas.
* `Papers.arxiv_2305_04698.thm_main`,
  `Papers.arxiv_2305_04698.cor_1`,
  `Papers.arxiv_2305_04698.remark_typeII_zcs`: main single-prime MSCS, high-lag vanishing, and
  type-II ZCS theorems.

## Source correspondence

Corresponds to `Abhishek_MSCS_v7.tex` (Section III):
* Theorem 1 (`Abhishek_MSCS_v7.tex:336-347`): `Papers.arxiv_2305_04698.thm_main`.
* Corollary 1 (`Abhishek_MSCS_v7.tex:420-426`): `Papers.arxiv_2305_04698.cor_1`.
* Remark 1 (Type-II ZCS property; `Abhishek_MSCS_v7.tex:442-444`):
  `Papers.arxiv_2305_04698.remark_typeII_zcs`.

## Formalization Notes

None for the single-prime construction and Type-II ZCS results formalized in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Tail-Coordinate Embedding and Single-Prime Phase Sequences -/

section SinglePrimeDefinitions

/-- Embed tail coordinate `k : Fin (m - s + 1)` into `Fin m` by shifting by `s - 1`,
corresponding to 1-based tail index `s + k` in `{s, s + 1, ..., m}`. -/
@[expose] def liftTailCoord (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m) (k : Fin (m - s + 1)) :
    Fin m :=
  ⟨(s - 1) + k.val, by omega⟩

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.liftTailCoord`. -/
theorem liftTailCoord_def (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m) (k : Fin (m - s + 1)) :
    liftTailCoord m s hs₁ hm k = ⟨(s - 1) + k.val, by omega⟩ :=
  rfl

/-- Underlying natural-number index of `Papers.arxiv_2305_04698.liftTailCoord`. -/
@[simp, grind =]
theorem val_liftTailCoord (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m) (k : Fin (m - s + 1)) :
    (liftTailCoord m s hs₁ hm k).val = (s - 1) + k.val :=
  rfl

/-- Injectivity of `Papers.arxiv_2305_04698.liftTailCoord`. -/
theorem liftTailCoord_injective (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m) :
    Function.Injective (liftTailCoord m s hs₁ hm) := by
  intro k₁ k₂ h
  ext
  have hv := congrArg Fin.val h
  rw [val_liftTailCoord, val_liftTailCoord] at hv
  omega

/-- Lower bound `s - 1 ≤ (liftTailCoord m s hs₁ hm k).val` separating tail coordinates from the
`s - 1` prefix coordinates. -/
theorem le_val_liftTailCoord (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m) (k : Fin (m - s + 1)) :
    s - 1 ≤ (liftTailCoord m s hs₁ hm k).val := by
  rw [val_liftTailCoord]
  omega

private lemma exists_liftTailCoord_eq_of_le (m s : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    {r : Fin m} (hr : s - 1 ≤ r.val) :
    ∃ k : Fin (m - s + 1), liftTailCoord m s hs₁ hm k = r := by
  refine ⟨⟨r.val - (s - 1), by omega⟩, Fin.ext ?_⟩
  rw [val_liftTailCoord]
  dsimp
  omega

/-- Base multivariable function $f : \mathbb{Z}_p^m \to \mathbb{Z}_\lambda$ in the single-prime
construction, combining a quadratic path over tail coordinates ordered by `π`, a linear form `g`,
a constant `g₀`, and an arbitrary function `h` on the first `s - 1` coordinates. -/
@[expose] def singlePrimeBaseFun (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (v : Fin m → Fin p) : ZMod lam :=
  (((lam / p : ℕ) : ZMod lam) *
    ∑ i : Fin (m - s),
      ((v (liftTailCoord m s hs₁ hm (π i.castSucc)) : ℕ) : ZMod lam) *
        ((v (liftTailCoord m s hs₁ hm (π i.succ)) : ℕ) : ZMod lam)) +
    (∑ i : Fin m, g i * ((v i : ℕ) : ZMod lam)) +
    g₀ +
    h (fun r : Fin (s - 1) ↦ v ⟨r.val, by omega⟩)

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.singlePrimeBaseFun`. -/
theorem singlePrimeBaseFun_def (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h = fun v : Fin m → Fin p ↦
      (((lam / p : ℕ) : ZMod lam) *
        ∑ i : Fin (m - s),
          ((v (liftTailCoord m s hs₁ hm (π i.castSucc)) : ℕ) : ZMod lam) *
            ((v (liftTailCoord m s hs₁ hm (π i.succ)) : ℕ) : ZMod lam)) +
        (∑ i : Fin m, g i * ((v i : ℕ) : ZMod lam)) +
        g₀ +
        h (fun r : Fin (s - 1) ↦ v ⟨r.val, by omega⟩) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.singlePrimeBaseFun`. -/
@[simp, grind =]
theorem singlePrimeBaseFun_apply (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (v : Fin m → Fin p) :
    singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v =
      (((lam / p : ℕ) : ZMod lam) *
        ∑ i : Fin (m - s),
          ((v (liftTailCoord m s hs₁ hm (π i.castSucc)) : ℕ) : ZMod lam) *
            ((v (liftTailCoord m s hs₁ hm (π i.succ)) : ℕ) : ZMod lam)) +
        (∑ i : Fin m, g i * ((v i : ℕ) : ZMod lam)) +
        g₀ +
        h (fun r : Fin (s - 1) ↦ v ⟨r.val, by omega⟩) :=
  rfl

/-- When `s = 1` and `h = 0`, the prefix term `h` in `Papers.arxiv_2305_04698.singlePrimeBaseFun`
vanishes identically. -/
theorem singlePrimeBaseFun_s_eq_one (p m lam : ℕ) (hs₁ : 1 ≤ 1) (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin (m - 1 + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (1 - 1) → Fin p) → ZMod lam) (hh : h = 0) (v : Fin m → Fin p) :
    singlePrimeBaseFun p m 1 lam hs₁ hm π g g₀ h v =
      (((lam / p : ℕ) : ZMod lam) *
        ∑ i : Fin (m - 1),
          ((v (liftTailCoord m 1 hs₁ hm (π i.castSucc)) : ℕ) : ZMod lam) *
            ((v (liftTailCoord m 1 hs₁ hm (π i.succ)) : ℕ) : ZMod lam)) +
        (∑ i : Fin m, g i * ((v i : ℕ) : ZMod lam)) +
        g₀ := by
  subst hh
  rw [singlePrimeBaseFun_apply]
  simp

/-- Phase-indexed multivariable function $a^\gamma : \mathbb{Z}_p^m \to \mathbb{Z}_\lambda$
obtained from `Papers.arxiv_2305_04698.singlePrimeBaseFun` by adding
$(\lambda / p) v_{\pi(s)} \gamma$. -/
@[expose] def singlePrimePhaseFun (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p) (v : Fin m → Fin p) : ZMod lam :=
  singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v +
    ((lam / p : ℕ) : ZMod lam) *
      ((v (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) : ℕ) : ZMod lam) *
      ((γ : ℕ) : ZMod lam)

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.singlePrimePhaseFun`. -/
theorem singlePrimePhaseFun_def (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p) :
    singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ = fun v : Fin m → Fin p ↦
      singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v +
        ((lam / p : ℕ) : ZMod lam) *
          ((v (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.singlePrimePhaseFun`. -/
@[grind =]
theorem singlePrimePhaseFun_apply (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p) (v : Fin m → Fin p) :
    singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v =
      singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v +
        ((lam / p : ℕ) : ZMod lam) *
          ((v (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) :=
  rfl

/-- Complex phase-coded sequence family $\omega_\lambda^{a^\gamma}$ of length $p^m$ indexed by
`γ : Fin p`. -/
@[expose] noncomputable def singlePrimePhaseSeq (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hs₁ : 1 ≤ s) (hm : s ≤ m) (π : Equiv.Perm (Fin (m - s + 1)))
    (g : Fin m → ZMod lam) (g₀ : ZMod lam) (h : (Fin (s - 1) → Fin p) → ZMod lam)
    (γ : Fin p) : Fin (p ^ m) → ℂ :=
  ComplementarySeq.phaseCode lam
    (fun i ↦ singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i))

/-- Definitional unfolding equation for `Papers.arxiv_2305_04698.singlePrimePhaseSeq`. -/
theorem singlePrimePhaseSeq_def (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hs₁ : 1 ≤ s) (hm : s ≤ m) (π : Equiv.Perm (Fin (m - s + 1)))
    (g : Fin m → ZMod lam) (g₀ : ZMod lam) (h : (Fin (s - 1) → Fin p) → ZMod lam)
    (γ : Fin p) :
    singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ =
      ComplementarySeq.phaseCode lam
        (fun i ↦ singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i)) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_04698.singlePrimePhaseSeq`. -/
@[simp, grind =]
theorem singlePrimePhaseSeq_apply (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hs₁ : 1 ≤ s) (hm : s ≤ m) (π : Equiv.Perm (Fin (m - s + 1)))
    (g : Fin m → ZMod lam) (g₀ : ZMod lam) (h : (Fin (s - 1) → Fin p) → ZMod lam)
    (γ : Fin p) (i : Fin (p ^ m)) :
    singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ i =
      ZMod.stdAddChar (N := lam)
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i)) := by
  rw [singlePrimePhaseSeq_def, ComplementarySeq.phaseCode_apply]

private lemma int_eq_of_sub_dvd {p : ℕ} {a b : ℤ}
    (ha₀ : 0 ≤ a) (ha : a < p) (hb₀ : 0 ≤ b) (hb : b < p) (hdvd : (p : ℤ) ∣ a - b) :
    a = b := by
  rcases hdvd with ⟨k, hk⟩
  have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
    · have hle : (p : ℤ) * k ≤ -(p : ℤ) := by
        simpa using mul_le_mul_of_nonneg_left (by omega : k ≤ -1) hp_nonneg
      rw [← hk] at hle
      omega
    · have hle : (p : ℤ) ≤ (p : ℤ) * k := by
        simpa using mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) hp_nonneg
      rw [← hk] at hle
      omega
  subst hk0
  omega

/-- When `p` is prime and `p ∣ lam`, the `p` sequences in
`Papers.arxiv_2305_04698.singlePrimePhaseSeq` are pairwise distinct. -/
theorem injective_singlePrimePhaseSeq (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    Function.Injective (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  intro γ₁ γ₂ hEq
  let u₀ : Fin m := liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)
  let v : Fin m → Fin p := fun r ↦ if r = u₀ then ⟨1, hp.one_lt⟩ else 0
  let i : Fin (p ^ m) := (radixVecEquiv p m).symm v
  have hvi : radixVecEquiv p m i = v := (radixVecEquiv p m).apply_symm_apply v
  have hvu₀ : v u₀ = ⟨1, hp.one_lt⟩ := by simp [v]
  have hi_eq := congrFun hEq i
  rw [singlePrimePhaseSeq_apply, singlePrimePhaseSeq_apply, hvi, singlePrimePhaseFun_apply,
    singlePrimePhaseFun_apply, hvu₀] at hi_eq
  have hdecomp : ∀ γ : Fin p,
      singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v +
        ((lam / p : ℕ) : ZMod lam) * (((⟨1, hp.one_lt⟩ : Fin p) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) =
      singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v +
        (((lam / p : ℕ) * (γ : ℤ) : ℤ) : ZMod lam) := by
    intro γ
    have hval1 : (((⟨1, hp.one_lt⟩ : Fin p) : ℕ) : ZMod lam) = 1 := by simp
    rw [hval1, mul_one, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  rw [hdecomp γ₁, hdecomp γ₂, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul] at hi_eq
  have hnorm : ‖ZMod.stdAddChar (N := lam) (singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v)‖ = 1 :=
    (ZMod.stdAddChar (N := lam)).norm_apply _
  have hne0 : ZMod.stdAddChar (N := lam) (singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h v) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hchar := mul_left_cancel₀ hne0 hi_eq
  rw [ComplementarySeq.stdAddChar_natCast_div_mul hdvd,
    ComplementarySeq.stdAddChar_natCast_div_mul hdvd,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.exp_eq_exp_iff_exists_int] at hchar
  rcases hchar with ⟨k, hk⟩
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcz : ((γ₁ : ℤ) : ℂ) = ((γ₂ : ℤ) : ℂ) + (k : ℂ) * (p : ℂ) := by
    have hmul : (2 : ℂ) * Real.pi * Complex.I * ((γ₁ : ℤ) : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (((γ₂ : ℤ) : ℂ) + (k : ℂ) * (p : ℂ)) := by
      calc
        (2 : ℂ) * Real.pi * Complex.I * ((γ₁ : ℤ) : ℂ)
          = ((2 : ℂ) * Real.pi * Complex.I * ((γ₁ : ℤ) : ℂ) / (p : ℂ)) * (p : ℂ) := by
              rw [div_mul_cancel₀ _ hp_ne]
        _ = ((2 : ℂ) * Real.pi * Complex.I * ((γ₂ : ℤ) : ℂ) / (p : ℂ) +
              (k : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) * (p : ℂ) := by
              simpa using congrArg (· * (p : ℂ)) hk
        _ = (2 : ℂ) * Real.pi * Complex.I * (((γ₂ : ℤ) : ℂ) + (k : ℂ) * (p : ℂ)) := by
              rw [add_mul, div_mul_cancel₀ _ hp_ne]
              ring
    exact mul_left_cancel₀ h2pi hmul
  have hz : (γ₁ : ℤ) = (γ₂ : ℤ) + (p : ℤ) * k := by
    have hz' : (γ₁ : ℤ) = (γ₂ : ℤ) + k * (p : ℤ) := by exact_mod_cast hcz
    linear_combination hz'
  have hval : (γ₁ : ℤ) = (γ₂ : ℤ) :=
    int_eq_of_sub_dvd (Int.natCast_nonneg _) (Int.ofNat_lt.mpr γ₁.isLt)
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr γ₂.isLt) ⟨k, by linear_combination hz⟩
  ext
  omega

end SinglePrimeDefinitions

/-! ### Pairwise Character Cancellation and Positive-Shift Autocorrelation Vanishing -/

section CancellationHelpers

private lemma natCast_mul_intCast_sub_mul (lam q a b c : ℕ) :
    ((q : ZMod lam) * ((a : ℕ) : ZMod lam) * ((c : ℕ) : ZMod lam) -
      (q : ZMod lam) * ((b : ℕ) : ZMod lam) * ((c : ℕ) : ZMod lam)) =
    (((q : ℤ) * (((a : ℤ) - (b : ℤ)) * (c : ℤ)) : ℤ) : ZMod lam) := by
  rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  ring

private lemma natCast_mul_intCast_mul_sub (lam q a b c : ℕ) :
    (q : ZMod lam) * ((c : ℕ) : ZMod lam) * (((a : ℕ) : ZMod lam) - ((b : ℕ) : ZMod lam)) =
      (((q : ℤ) * (((a : ℤ) - (b : ℤ)) * (c : ℤ)) : ℤ) : ZMod lam) := by
  rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  ring

private lemma stdAddChar_natCast_div_mul_int {lam p : ℕ} [NeZero lam] [NeZero p]
    (hp : p ∣ lam) (x : ℤ) :
    ZMod.stdAddChar (N := lam) ((((lam / p : ℕ) : ℤ) * x : ℤ) : ZMod lam) =
      ZMod.stdAddChar (N := p) (x : ZMod p) := by
  simpa using ComplementarySeq.stdAddChar_natCast_div_mul hp x

/-- First-tail-coordinate character cancellation: if `i` and `j` differ at the first permuted
tail coordinate `liftTailCoord m s hs₁ hm (π ⟨0, _⟩)`, then the sum of character differences over
`γ : Fin p` vanishes. -/
theorem sum_phase_diff_singlePrime_eq_zero (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) {i j : Fin (p ^ m)}
    (hne : radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) ≠
      radixVecEquiv p m j (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩))) :
    ∑ γ : Fin p,
      ZMod.stdAddChar (N := lam)
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
         singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m j)) = 0 := by
  let u₀ : Fin m := liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)
  let vi : Fin m → Fin p := radixVecEquiv p m i
  let vj : Fin m → Fin p := radixVecEquiv p m j
  let baseDiff : ZMod lam :=
    singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h vi -
      singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h vj
  have hterm : ∀ γ : Fin p,
      ZMod.stdAddChar (N := lam)
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ vi -
         singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ vj) =
      ZMod.stdAddChar (N := lam) baseDiff *
        ZMod.stdAddChar (N := p)
          (((((vi u₀ : ℕ) : ℤ) - ((vj u₀ : ℕ) : ℤ)) * (γ : ℤ) : ℤ) : ZMod p) := by
    intro γ
    let q_div : ℕ := lam / p
    have hdiff_cast := natCast_mul_intCast_sub_mul lam q_div (vi u₀).val (vj u₀).val γ.val
    have hexp :
        singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ vi -
          singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ vj =
        baseDiff +
          ((((lam / p : ℕ) : ℤ) * ((((vi u₀ : ℕ) : ℤ) - ((vj u₀ : ℕ) : ℤ)) * (γ : ℤ)) : ℤ) :
            ZMod lam) := by
      rw [singlePrimePhaseFun_apply, singlePrimePhaseFun_apply]
      change (singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h vi +
          (q_div : ZMod lam) * ((vi u₀ : ℕ) : ZMod lam) * ((γ : ℕ) : ZMod lam)) -
        (singlePrimeBaseFun p m s lam hs₁ hm π g g₀ h vj +
          (q_div : ZMod lam) * ((vj u₀ : ℕ) : ZMod lam) * ((γ : ℕ) : ZMod lam)) =
        baseDiff +
          (((q_div : ℤ) * ((((vi u₀ : ℕ) : ℤ) - ((vj u₀ : ℕ) : ℤ)) * (γ : ℤ)) : ℤ) :
            ZMod lam)
      dsimp [baseDiff]
      linear_combination hdiff_cast
    rw [hexp, AddChar.map_add_eq_mul, stdAddChar_natCast_div_mul_int hdvd]
  rw [Finset.sum_congr rfl fun γ _ ↦ hterm γ, ← Finset.mul_sum]
  have hndvd : ¬ (p : ℤ) ∣ (((vi u₀ : ℕ) : ℤ) - ((vj u₀ : ℕ) : ℤ)) := by
    intro hd
    have hval : ((vi u₀ : ℕ) : ℤ) = ((vj u₀ : ℕ) : ℤ) :=
      int_eq_of_sub_dvd (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (vi u₀).isLt)
        (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (vj u₀).isLt) hd
    exact hne (Fin.ext (Int.ofNat.inj hval))
  rw [ComplementarySeq.sum_stdAddChar_intCast_mul_eq_zero hp hndvd, mul_zero]

private lemma quadSum_update_sub_update (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (v₁ v₂ : Fin m → Fin p)
    (ϕ : Fin (m - s + 1)) (hϕ : 0 < ϕ.val)
    (hmin : ∀ k : Fin (m - s + 1), k.val < ϕ.val →
      v₁ (liftTailCoord m s hs₁ hm (π k)) = v₂ (liftTailCoord m s hs₁ hm (π k)))
    (d : Fin p) :
    let coord : Fin (m - s + 1) → Fin m := fun k ↦ liftTailCoord m s hs₁ hm (π k)
    let u : Fin m := coord ⟨ϕ.val - 1, by omega⟩
    let v₁' : Fin m → Fin p := Function.update v₁ u d
    let v₂' : Fin m → Fin p := Function.update v₂ u d
    ((∑ r : Fin (m - s),
        ((v₁' (coord r.castSucc) : ℕ) : ZMod lam) *
          ((v₁' (coord r.succ) : ℕ) : ZMod lam)) -
      (∑ r : Fin (m - s),
        ((v₂' (coord r.castSucc) : ℕ) : ZMod lam) *
          ((v₂' (coord r.succ) : ℕ) : ZMod lam))) -
    ((∑ r : Fin (m - s),
        ((v₁ (coord r.castSucc) : ℕ) : ZMod lam) *
          ((v₁ (coord r.succ) : ℕ) : ZMod lam)) -
      (∑ r : Fin (m - s),
        ((v₂ (coord r.castSucc) : ℕ) : ZMod lam) *
          ((v₂ (coord r.succ) : ℕ) : ZMod lam))) =
      (((d : ℕ) : ZMod lam) - ((v₁ u : ℕ) : ZMod lam)) *
        (((v₁ (coord ϕ) : ℕ) : ZMod lam) - ((v₂ (coord ϕ) : ℕ) : ZMod lam)) := by
  intro coord u v₁' v₂'
  have hcoord_inj : Function.Injective coord :=
    (liftTailCoord_injective m s hs₁ hm).comp π.injective
  let q : Fin (m - s + 1) := ⟨ϕ.val - 1, by omega⟩
  have hq_lt : q.val < ϕ.val := by
    dsimp [q]
    omega
  have hu_eq : v₁ u = v₂ u := hmin q hq_lt
  let qTerm : (Fin m → Fin p) → Fin (m - s) → ZMod lam := fun v r ↦
    ((v (coord r.castSucc) : ℕ) : ZMod lam) * ((v (coord r.succ) : ℕ) : ZMod lam)
  let q₀ : Fin (m - s) := ⟨q.val, by omega⟩
  have hq₀_cast : q₀.castSucc = q := Fin.ext rfl
  have hq₀_succ : q₀.succ = ϕ := by
    ext
    dsimp [q₀, q]
    omega
  have hcomb :
      ((∑ r : Fin (m - s), qTerm v₁' r) - (∑ r : Fin (m - s), qTerm v₂' r)) -
        ((∑ r : Fin (m - s), qTerm v₁ r) - (∑ r : Fin (m - s), qTerm v₂ r)) =
      ∑ r : Fin (m - s), ((qTerm v₁' r - qTerm v₂' r) - (qTerm v₁ r - qTerm v₂ r)) := by
    simp_rw [← Finset.sum_sub_distrib]
  change ((∑ r : Fin (m - s), qTerm v₁' r) - (∑ r : Fin (m - s), qTerm v₂' r)) -
      ((∑ r : Fin (m - s), qTerm v₁ r) - (∑ r : Fin (m - s), qTerm v₂ r)) = _
  rw [hcomb]
  refine (Fintype.sum_eq_single q₀ fun r hr ↦ ?_).trans ?_
  · have hrcast : r.castSucc ≠ q := by
      intro hEq
      have hv := congrArg Fin.val hEq
      rw [Fin.val_castSucc] at hv
      exact hr (Fin.ext hv)
    have hucast : coord r.castSucc ≠ u := hcoord_inj.ne hrcast
    have h1cast : v₁' (coord r.castSucc) = v₁ (coord r.castSucc) :=
      Function.update_of_ne hucast d v₁
    have h2cast : v₂' (coord r.castSucc) = v₂ (coord r.castSucc) :=
      Function.update_of_ne hucast d v₂
    by_cases hrsucc : r.succ = q
    · have husucc : coord r.succ = u := congrArg coord hrsucc
      have hlt_cast : r.castSucc.val < ϕ.val := by
        have hsucc_val := congrArg Fin.val hrsucc
        dsimp [q] at hsucc_val
        rw [Fin.val_castSucc]
        omega
      have hcast_eq : v₁ (coord r.castSucc) = v₂ (coord r.castSucc) :=
        hmin r.castSucc hlt_cast
      simp [qTerm, v₁', v₂', h1cast, h2cast, husucc, hcast_eq, hu_eq]
    · have husucc : coord r.succ ≠ u := hcoord_inj.ne hrsucc
      have h1succ : v₁' (coord r.succ) = v₁ (coord r.succ) :=
        Function.update_of_ne husucc d v₁
      have h2succ : v₂' (coord r.succ) = v₂ (coord r.succ) :=
        Function.update_of_ne husucc d v₂
      simp [qTerm, v₁', v₂', h1cast, h2cast, h1succ, h2succ]
  · have hu_succ : coord ϕ ≠ u := hcoord_inj.ne (Fin.ne_of_gt hq_lt)
    have h1cast : v₁' (coord q₀.castSucc) = d := by
      rw [hq₀_cast]
      exact Function.update_self u d v₁
    have h2cast : v₂' (coord q₀.castSucc) = d := by
      rw [hq₀_cast]
      exact Function.update_self u d v₂
    have h1succ : v₁' (coord q₀.succ) = v₁ (coord ϕ) := by
      rw [hq₀_succ]
      exact Function.update_of_ne hu_succ d v₁
    have h2succ : v₂' (coord q₀.succ) = v₂ (coord ϕ) := by
      rw [hq₀_succ]
      exact Function.update_of_ne hu_succ d v₂
    have h10cast : v₁ (coord q₀.castSucc) = v₁ u := by rw [hq₀_cast]
    have h20cast : v₂ (coord q₀.castSucc) = v₁ u := by rw [hq₀_cast, hu_eq]
    have h10succ : v₁ (coord q₀.succ) = v₁ (coord ϕ) := by rw [hq₀_succ]
    have h20succ : v₂ (coord q₀.succ) = v₂ (coord ϕ) := by rw [hq₀_succ]
    dsimp [qTerm]
    rw [h1cast, h2cast, h1succ, h2succ, h10cast, h20cast, h10succ, h20succ]
    ring

private lemma singlePrimePhaseFun_update_sub_update (p m s lam : ℕ) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p)
    (v₁ v₂ : Fin m → Fin p) (ϕ : Fin (m - s + 1)) (hϕ : 0 < ϕ.val)
    (hmin : ∀ k : Fin (m - s + 1), k.val < ϕ.val →
      v₁ (liftTailCoord m s hs₁ hm (π k)) = v₂ (liftTailCoord m s hs₁ hm (π k)))
    (d : Fin p) :
    (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
        (Function.update v₁ (liftTailCoord m s hs₁ hm (π ⟨ϕ.val - 1, by omega⟩)) d) -
      singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
        (Function.update v₂ (liftTailCoord m s hs₁ hm (π ⟨ϕ.val - 1, by omega⟩)) d)) -
    (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₁ -
      singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₂) =
      ((lam / p : ℕ) : ZMod lam) *
        (((d : ℕ) : ZMod lam) -
          ((v₁ (liftTailCoord m s hs₁ hm (π ⟨ϕ.val - 1, by omega⟩)) : ℕ) : ZMod lam)) *
        (((v₁ (liftTailCoord m s hs₁ hm (π ϕ)) : ℕ) : ZMod lam) -
          ((v₂ (liftTailCoord m s hs₁ hm (π ϕ)) : ℕ) : ZMod lam)) := by
  let coord : Fin (m - s + 1) → Fin m := fun k ↦ liftTailCoord m s hs₁ hm (π k)
  have hcoord_inj : Function.Injective coord :=
    (liftTailCoord_injective m s hs₁ hm).comp π.injective
  let q : Fin (m - s + 1) := ⟨ϕ.val - 1, by omega⟩
  let u : Fin m := coord q
  have hq_lt : q.val < ϕ.val := by
    dsimp [q]
    omega
  have hu_eq : v₁ u = v₂ u := hmin q hq_lt
  let v₁' : Fin m → Fin p := Function.update v₁ u d
  let v₂' : Fin m → Fin p := Function.update v₂ u d
  have hh_eq : ∀ v : Fin m → Fin p,
      h (fun r : Fin (s - 1) ↦ Function.update v u d ⟨r.val, by omega⟩) =
        h (fun r : Fin (s - 1) ↦ v ⟨r.val, by omega⟩) := by
    intro v
    congr 1
    funext r
    have hru : (⟨r.val, by omega⟩ : Fin m) ≠ u := by
      intro hEq
      have hle := le_val_liftTailCoord m s hs₁ hm (π q)
      have hval := congrArg Fin.val hEq
      dsimp [u, coord] at hval
      omega
    exact Function.update_of_ne hru d v
  have hlin_eq :
      (∑ r : Fin m, g r * ((v₁' r : ℕ) : ZMod lam)) -
        (∑ r : Fin m, g r * ((v₁ r : ℕ) : ZMod lam)) =
      (∑ r : Fin m, g r * ((v₂' r : ℕ) : ZMod lam)) -
        (∑ r : Fin m, g r * ((v₂ r : ℕ) : ZMod lam)) := by
    have hlin_single : ∀ v : Fin m → Fin p,
        (∑ r : Fin m, g r * ((Function.update v u d r : ℕ) : ZMod lam)) -
          (∑ r : Fin m, g r * ((v r : ℕ) : ZMod lam)) =
        g u * (((d : ℕ) : ZMod lam) - ((v u : ℕ) : ZMod lam)) := by
      intro v
      rw [← Finset.sum_sub_distrib]
      refine (Fintype.sum_eq_single u fun r hr ↦ ?_).trans ?_
      · rw [Function.update_of_ne hr d v, sub_self]
      · simp [mul_sub]
    rw [hlin_single v₁, hlin_single v₂, hu_eq]
  let k₀ : Fin (m - s + 1) := ⟨0, by omega⟩
  have hgam_eq :
      ((lam / p : ℕ) : ZMod lam) * ((v₁' (coord k₀) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) -
        ((lam / p : ℕ) : ZMod lam) * ((v₁ (coord k₀) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) =
      ((lam / p : ℕ) : ZMod lam) * ((v₂' (coord k₀) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) -
        ((lam / p : ℕ) : ZMod lam) * ((v₂ (coord k₀) : ℕ) : ZMod lam) *
          ((γ : ℕ) : ZMod lam) := by
    by_cases hk₀ : k₀ = q
    · have hcu : coord k₀ = u := congrArg coord hk₀
      simp only [v₁', v₂', hcu, Function.update_self, hu_eq]
    · have hcu : coord k₀ ≠ u := hcoord_inj.ne hk₀
      dsimp [v₁', v₂']
      rw [Function.update_of_ne hcu d v₁, Function.update_of_ne hcu d v₂, sub_self, sub_self]
  let quadSum : (Fin m → Fin p) → ZMod lam := fun v ↦
    ∑ r : Fin (m - s),
      ((v (coord r.castSucc) : ℕ) : ZMod lam) * ((v (coord r.succ) : ℕ) : ZMod lam)
  let linSum : (Fin m → Fin p) → ZMod lam := fun v ↦
    ∑ r : Fin m, g r * ((v r : ℕ) : ZMod lam)
  let hTerm : (Fin m → Fin p) → ZMod lam := fun v ↦
    h (fun r : Fin (s - 1) ↦ v ⟨r.val, by omega⟩)
  let gamTerm : (Fin m → Fin p) → ZMod lam := fun v ↦
    ((lam / p : ℕ) : ZMod lam) * ((v (coord k₀) : ℕ) : ZMod lam) * ((γ : ℕ) : ZMod lam)
  have hphase_eq : ∀ v : Fin m → Fin p,
      singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v =
        ((lam / p : ℕ) : ZMod lam) * quadSum v + linSum v + g₀ + hTerm v + gamTerm v :=
    fun _ ↦ rfl
  have htotal :
      (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₁' -
        singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₂') -
      (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₁ -
        singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ v₂) =
      ((lam / p : ℕ) : ZMod lam) *
        ((quadSum v₁' - quadSum v₂') - (quadSum v₁ - quadSum v₂)) := by
    have hh1 : hTerm v₁' = hTerm v₁ := hh_eq v₁
    have hh2 : hTerm v₂' = hTerm v₂ := hh_eq v₂
    rw [hphase_eq v₁', hphase_eq v₂', hphase_eq v₁, hphase_eq v₂, hh1, hh2]
    have hlin_sub : (linSum v₁' - linSum v₂') - (linSum v₁ - linSum v₂) = 0 := by
      dsimp [linSum]
      linear_combination hlin_eq
    have hgam_sub : (gamTerm v₁' - gamTerm v₂') - (gamTerm v₁ - gamTerm v₂) = 0 := by
      dsimp [gamTerm]
      linear_combination hgam_eq
    linear_combination hlin_sub + hgam_sub
  rw [htotal, quadSum_update_sub_update p m s lam hs₁ hm π v₁ v₂ ϕ hϕ hmin d, mul_assoc]

private lemma natCast_div_mul_mod_add_sub {p lam : ℕ} (hdvd : p ∣ lam) (d₀ δ : Fin p) :
    ((lam / p : ℕ) : ZMod lam) *
      ((((d₀.val + δ.val) % p : ℕ) : ZMod lam) - ((d₀.val : ℕ) : ZMod lam)) =
      ((lam / p : ℕ) : ZMod lam) * ((δ.val : ℕ) : ZMod lam) := by
  have hdiv : d₀.val + δ.val = (d₀.val + δ.val) % p + p * ((d₀.val + δ.val) / p) :=
    (Nat.mod_add_div (d₀.val + δ.val) p).symm
  have hmod_z : (((d₀.val + δ.val) % p : ℕ) : ZMod lam) - ((d₀.val : ℕ) : ZMod lam) =
      ((δ.val : ℕ) : ZMod lam) - (p : ZMod lam) * (((d₀.val + δ.val) / p : ℕ) : ZMod lam) := by
    have h1 : ((d₀.val : ℕ) : ZMod lam) + ((δ.val : ℕ) : ZMod lam) =
        (((d₀.val + δ.val) % p : ℕ) : ZMod lam) +
          (p : ZMod lam) * (((d₀.val + δ.val) / p : ℕ) : ZMod lam) := by
      simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod lam) hdiv
    linear_combination -h1
  rw [hmod_z, mul_sub, ← mul_assoc]
  have hlam : ((lam / p : ℕ) : ZMod lam) * (p : ZMod lam) = 0 := by
    have hmul : (lam / p) * p = lam := Nat.div_mul_cancel hdvd
    have hcast : ((lam / p : ℕ) : ZMod lam) * (p : ZMod lam) = (lam : ZMod lam) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod lam) hmul
    rw [hcast, ZMod.natCast_self]
  rw [hlam, zero_mul, sub_zero]

private lemma radixUpdate_radixUpdate {p m : ℕ} [NeZero p] (i : Fin (p ^ m)) (u : Fin m)
    (d₁ d₂ : Fin p) :
    radixUpdate p m (radixUpdate p m i u d₁) u d₂ = radixUpdate p m i u d₂ := by
  apply (radixVecEquiv p m).injective
  rw [radixVecEquiv_radixUpdate, radixVecEquiv_radixUpdate, radixVecEquiv_radixUpdate,
    Function.update_idem]

private lemma radixUpdate_self {p m : ℕ} [NeZero p] (i : Fin (p ^ m)) (u : Fin m) :
    radixUpdate p m i u (radixVecEquiv p m i u) = i := by
  apply (radixVecEquiv p m).injective
  rw [radixVecEquiv_radixUpdate, Function.update_eq_self]

private def radixShiftDigit (p m : ℕ) [NeZero p] (u : Fin m) (δ : Fin p) (i : Fin (p ^ m)) :
    Fin (p ^ m) :=
  radixUpdate p m i u
    ⟨((radixVecEquiv p m i u).val + δ.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩

private lemma radixShiftDigit_eq_radixUpdate {p m : ℕ} [NeZero p] (u : Fin m) (δ : Fin p)
    (i : Fin (p ^ m)) :
    radixShiftDigit p m u δ i =
      radixUpdate p m i u
        ⟨((radixVecEquiv p m i u).val + δ.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ :=
  rfl

private lemma radixShiftDigit_zero {p m : ℕ} [NeZero p] (u : Fin m) (i : Fin (p ^ m)) :
    radixShiftDigit p m u 0 i = i := by
  rw [radixShiftDigit_eq_radixUpdate]
  have hdigit :
      (⟨((radixVecEquiv p m i u).val + (0 : Fin p).val) % p,
        Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = radixVecEquiv p m i u := by
    ext
    simp [Nat.mod_eq_of_lt (radixVecEquiv p m i u).isLt]
  rw [hdigit, radixUpdate_self]

private lemma radixShiftDigit_add {p m : ℕ} [NeZero p] (u : Fin m) (δ₁ δ₂ : Fin p)
    (i : Fin (p ^ m)) :
    radixShiftDigit p m u δ₂ (radixShiftDigit p m u δ₁ i) =
      radixShiftDigit p m u
        ⟨(δ₁.val + δ₂.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ i := by
  rw [radixShiftDigit_eq_radixUpdate, radixShiftDigit_eq_radixUpdate,
    radixShiftDigit_eq_radixUpdate]
  have hu :
      radixVecEquiv p m
        (radixUpdate p m i u
          ⟨((radixVecEquiv p m i u).val + δ₁.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩) u =
      ⟨((radixVecEquiv p m i u).val + δ₁.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
    rw [radixVecEquiv_radixUpdate, Function.update_self]
  have hdigit :
      (⟨((radixVecEquiv p m
          (radixUpdate p m i u
            ⟨((radixVecEquiv p m i u).val + δ₁.val) % p,
              Nat.mod_lt _ (NeZero.pos p)⟩) u).val +
        δ₂.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) =
      ⟨((radixVecEquiv p m i u).val + (δ₁.val + δ₂.val) % p) % p,
        Nat.mod_lt _ (NeZero.pos p)⟩ := by
    ext
    dsimp
    rw [hu]
    dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod]
    rw [Nat.mod_mod]
  rw [hdigit, radixUpdate_radixUpdate]

private lemma radixShiftDigit_cancel {p m : ℕ} [NeZero p] (u : Fin m) (δ₁ δ₂ : Fin p)
    (hsum : (δ₁.val + δ₂.val) % p = 0) (i : Fin (p ^ m)) :
    radixShiftDigit p m u δ₂ (radixShiftDigit p m u δ₁ i) = i := by
  rw [radixShiftDigit_add]
  have h0 : (⟨(δ₁.val + δ₂.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = 0 :=
    Fin.ext hsum
  rw [h0, radixShiftDigit_zero]

private def case2DiffAt (p m s : ℕ) [NeZero p] (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (τ : ℕ) (i : Fin (p ^ m)) (k : ℕ) : Prop :=
  ∃ (hk : k < m - s + 1) (hi : i.val + τ < p ^ m),
    radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π ⟨k, hk⟩)) ≠
      radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π ⟨k, hk⟩))

private noncomputable def case2PhiVal (p m s : ℕ) [NeZero p] (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (τ : ℕ) (i : Fin (p ^ m)) : ℕ := by
  classical
  exact if hex : ∃ k, case2DiffAt p m s hs₁ hm π τ i k then Nat.find hex else 0

private noncomputable def case2PivotCoord (p m s : ℕ) [NeZero p] (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (τ : ℕ) (i : Fin (p ^ m)) : Fin m :=
  let phi := case2PhiVal p m s hs₁ hm π τ i
  if hlt : phi - 1 < m - s + 1 then
    liftTailCoord m s hs₁ hm (π ⟨phi - 1, hlt⟩)
  else
    liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)

private lemma case2PivotCoord_props (p m s : ℕ) [NeZero p] (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (τ : ℕ)
    (hτ_tail : ∀ (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m),
      ∃ k : Fin (m - s + 1),
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) ≠
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k)))
    (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m)
    (hu₀ : radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) =
      radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩))) :
    ∃ hphi_lt : case2PhiVal p m s hs₁ hm π τ i < m - s + 1,
      0 < case2PhiVal p m s hs₁ hm π τ i ∧
      case2PivotCoord p m s hs₁ hm π τ i =
        liftTailCoord m s hs₁ hm (π ⟨case2PhiVal p m s hs₁ hm π τ i - 1, by omega⟩) ∧
      radixVecEquiv p m i
        (liftTailCoord m s hs₁ hm (π ⟨case2PhiVal p m s hs₁ hm π τ i, hphi_lt⟩)) ≠
      radixVecEquiv p m ⟨i.val + τ, hi⟩
        (liftTailCoord m s hs₁ hm (π ⟨case2PhiVal p m s hs₁ hm π τ i, hphi_lt⟩)) ∧
      (∀ k : Fin (m - s + 1), k.val < case2PhiVal p m s hs₁ hm π τ i →
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) =
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k))) := by
  classical
  rcases hτ_tail i hi with ⟨k_wit, hk_wit⟩
  have hex : ∃ k, case2DiffAt p m s hs₁ hm π τ i k := ⟨k_wit.val, k_wit.isLt, hi, hk_wit⟩
  have hphi_def : case2PhiVal p m s hs₁ hm π τ i = Nat.find hex := by
    dsimp [case2PhiVal]
    split_ifs
    rfl
  have hspec := Nat.find_spec hex
  rw [← hphi_def] at hspec
  rcases hspec with ⟨hphi_lt, _, hne⟩
  have hphi_pos : 0 < case2PhiVal p m s hs₁ hm π τ i := by
    by_contra h0
    have hphi0 : case2PhiVal p m s hs₁ hm π τ i = 0 := by omega
    have hidx0 :
        (⟨case2PhiVal p m s hs₁ hm π τ i, hphi_lt⟩ : Fin (m - s + 1)) = ⟨0, by omega⟩ :=
      Fin.ext hphi0
    rw [hidx0] at hne
    exact hne hu₀
  have hpivot_eq :
      case2PivotCoord p m s hs₁ hm π τ i =
        liftTailCoord m s hs₁ hm (π ⟨case2PhiVal p m s hs₁ hm π τ i - 1, by omega⟩) := by
    dsimp [case2PivotCoord]
    split_ifs with hlt
    · rfl
    · exact absurd (by omega) hlt
  refine ⟨hphi_lt, hphi_pos, hpivot_eq, hne, fun k hk_lt ↦ ?_⟩
  rw [hphi_def] at hk_lt
  have hnot : ¬ case2DiffAt p m s hs₁ hm π τ i k.val := Nat.find_min hex hk_lt
  by_contra hk_ne
  exact hnot ⟨k.isLt, hi, hk_ne⟩

private lemma case2PivotCoord_shift_pres (p m s : ℕ) [NeZero p] (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (τ : ℕ)
    (hτ_tail : ∀ (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m),
      ∃ k : Fin (m - s + 1),
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) ≠
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k)))
    (i : Fin (p ^ m))
    (hi_mem : ∃ hi : i.val + τ < p ^ m,
      radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) =
        radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)))
    (δ : Fin p) :
    (∃ hi' : (radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i).val + τ < p ^ m,
      radixVecEquiv p m (radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i)
        (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) =
      radixVecEquiv p m
        ⟨(radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i).val + τ, hi'⟩
        (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩))) ∧
    case2PivotCoord p m s hs₁ hm π τ
      (radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i) =
      case2PivotCoord p m s hs₁ hm π τ i := by
  classical
  rcases hi_mem with ⟨hi, hu₀⟩
  rcases case2PivotCoord_props p m s hs₁ hm π τ hτ_tail i hi hu₀ with
    ⟨hphi_lt, hphi_pos, hpivot_eq, hne, hmin⟩
  let coord : Fin (m - s + 1) → Fin m := fun k ↦ liftTailCoord m s hs₁ hm (π k)
  have hcoord_inj : Function.Injective coord :=
    (liftTailCoord_injective m s hs₁ hm).comp π.injective
  let u : Fin m := case2PivotCoord p m s hs₁ hm π τ i
  let q : Fin (m - s + 1) := ⟨case2PhiVal p m s hs₁ hm π τ i - 1, by omega⟩
  have hu_eq : radixVecEquiv p m i u = radixVecEquiv p m ⟨i.val + τ, hi⟩ u := by
    dsimp [u]
    rw [hpivot_eq]
    exact hmin q (by dsimp [q]; omega)
  let d : Fin p :=
    ⟨((radixVecEquiv p m i u).val + δ.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  let i' : Fin (p ^ m) := radixShiftDigit p m u δ i
  let j' : Fin (p ^ m) := radixUpdate p m ⟨i.val + τ, hi⟩ u d
  have hi'_eq : i' = radixUpdate p m i u d := rfl
  have hj'_val : i'.val + τ = j'.val := radixUpdate_add_eq_of_digit_eq hu_eq d rfl
  have hi' : i'.val + τ < p ^ m := hj'_val ▸ j'.isLt
  have hj'_fin : (⟨i'.val + τ, hi'⟩ : Fin (p ^ m)) = j' := Fin.ext hj'_val
  have hcoord_agree : ∀ k : Fin (m - s + 1),
      (radixVecEquiv p m i' (coord k) = radixVecEquiv p m j' (coord k)) ↔
      (radixVecEquiv p m i (coord k) = radixVecEquiv p m ⟨i.val + τ, hi⟩ (coord k)) := by
    intro k
    rw [hi'_eq, radixVecEquiv_radixUpdate, radixVecEquiv_radixUpdate]
    by_cases hkq : k = q
    · have hcu : coord k = u := by
        dsimp [u]
        rw [hkq, hpivot_eq]
      rw [hcu, Function.update_self, Function.update_self]
      simp [hu_eq]
    · have hcu : coord k ≠ u := by
        dsimp [u]
        rw [hpivot_eq]
        exact hcoord_inj.ne hkq
      rw [Function.update_of_ne hcu d (radixVecEquiv p m i),
        Function.update_of_ne hcu d (radixVecEquiv p m ⟨i.val + τ, hi⟩)]
  have hi'_mem : ∃ hi'' : i'.val + τ < p ^ m,
      radixVecEquiv p m i' (coord ⟨0, by omega⟩) =
        radixVecEquiv p m ⟨i'.val + τ, hi''⟩ (coord ⟨0, by omega⟩) := by
    refine ⟨hi', ?_⟩
    rw [hj'_fin]
    exact (hcoord_agree ⟨0, by omega⟩).mpr (hmin ⟨0, by omega⟩ (by simpa using hphi_pos))
  have hdiff_iff : ∀ k : ℕ,
      case2DiffAt p m s hs₁ hm π τ i' k ↔ case2DiffAt p m s hs₁ hm π τ i k := by
    intro k
    constructor
    · rintro ⟨hk, hi'', hne'⟩
      refine ⟨hk, hi, fun heq ↦ hne' ?_⟩
      rw [hj'_fin]
      exact (hcoord_agree ⟨k, hk⟩).mpr heq
    · rintro ⟨hk, hi'', hne'⟩
      refine ⟨hk, hi', fun heq ↦ hne' ?_⟩
      rw [hj'_fin] at heq
      exact (hcoord_agree ⟨k, hk⟩).mp heq
  have hphi_eq : case2PhiVal p m s hs₁ hm π τ i' = case2PhiVal p m s hs₁ hm π τ i := by
    have hex : ∃ k, case2DiffAt p m s hs₁ hm π τ i k :=
      ⟨case2PhiVal p m s hs₁ hm π τ i, hphi_lt, hi, hne⟩
    have hex' : ∃ k, case2DiffAt p m s hs₁ hm π τ i' k := (exists_congr hdiff_iff).mpr hex
    have h1 : case2PhiVal p m s hs₁ hm π τ i' = Nat.find hex' := by
      dsimp [case2PhiVal]
      split_ifs
      rfl
    have h2 : case2PhiVal p m s hs₁ hm π τ i = Nat.find hex := by
      dsimp [case2PhiVal]
      split_ifs
      rfl
    rw [h1, h2]
    exact Nat.find_congr' fun {k} ↦ hdiff_iff k
  refine ⟨hi'_mem, ?_⟩
  have hlhs :
      case2PivotCoord p m s hs₁ hm π τ i' =
        let phi := case2PhiVal p m s hs₁ hm π τ i'
        if hlt : phi - 1 < m - s + 1 then liftTailCoord m s hs₁ hm (π ⟨phi - 1, hlt⟩)
        else liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩) :=
    rfl
  have hrhs :
      case2PivotCoord p m s hs₁ hm π τ i =
        let phi := case2PhiVal p m s hs₁ hm π τ i
        if hlt : phi - 1 < m - s + 1 then liftTailCoord m s hs₁ hm (π ⟨phi - 1, hlt⟩)
        else liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩) :=
    rfl
  rw [hlhs, hrhs]
  simp only [hphi_eq]

private lemma sum_case2_orbit_eq_zero (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p) (τ : ℕ)
    (hτ_tail : ∀ (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m),
      ∃ k : Fin (m - s + 1),
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) ≠
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k)))
    (i : Fin (p ^ m))
    (hi_mem : ∃ hi : i.val + τ < p ^ m,
      radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)) =
        radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩))) :
    ∑ δ : Fin p,
      (if hi : (radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i).val + τ < p ^ m
      then
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m (radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i)) -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m
              ⟨(radixShiftDigit p m (case2PivotCoord p m s hs₁ hm π τ i) δ i).val + τ, hi⟩))
      else 0) = 0 := by
  rcases hi_mem with ⟨hi, hu₀⟩
  rcases case2PivotCoord_props p m s hs₁ hm π τ hτ_tail i hi hu₀ with
    ⟨hphi_lt, hphi_pos, hpivot_eq, hne, hmin⟩
  let coord : Fin (m - s + 1) → Fin m := fun k ↦ liftTailCoord m s hs₁ hm (π k)
  let j : Fin (p ^ m) := ⟨i.val + τ, hi⟩
  let ϕ : Fin (m - s + 1) := ⟨case2PhiVal p m s hs₁ hm π τ i, hphi_lt⟩
  let u : Fin m := case2PivotCoord p m s hs₁ hm π τ i
  have hu_eq : radixVecEquiv p m i u = radixVecEquiv p m j u := by
    dsimp [u]
    rw [hpivot_eq]
    exact hmin ⟨case2PhiVal p m s hs₁ hm π τ i - 1, by omega⟩ (by simp; omega)
  let d₀ : Fin p := radixVecEquiv p m i u
  let stepDiff : ℤ :=
    ((radixVecEquiv p m i (coord ϕ) : ℕ) : ℤ) -
      ((radixVecEquiv p m j (coord ϕ) : ℕ) : ℤ)
  have hterm : ∀ δ : Fin p,
      (if hi' : (radixShiftDigit p m u δ i).val + τ < p ^ m then
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m (radixShiftDigit p m u δ i)) -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m ⟨(radixShiftDigit p m u δ i).val + τ, hi'⟩))
      else 0) =
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m j)) *
        ZMod.stdAddChar (N := p) ((stepDiff * (δ : ℤ) : ℤ) : ZMod p) := by
    intro δ
    let d : Fin p := ⟨(d₀.val + δ.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
    let i' : Fin (p ^ m) := radixShiftDigit p m u δ i
    let j' : Fin (p ^ m) := radixUpdate p m j u d
    have hj'_val : i'.val + τ = j'.val := radixUpdate_add_eq_of_digit_eq hu_eq d rfl
    have hi' : i'.val + τ < p ^ m := hj'_val ▸ j'.isLt
    have hj'_fin : (⟨i'.val + τ, hi'⟩ : Fin (p ^ m)) = j' := Fin.ext hj'_val
    have hF :
        (if hi'' : i'.val + τ < p ^ m then
          ZMod.stdAddChar (N := lam)
            (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i') -
             singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
              (radixVecEquiv p m ⟨i'.val + τ, hi''⟩))
        else 0) =
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i') -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m j')) := by
      split_ifs
      rw [hj'_fin]
    rw [hF]
    have hi'_vec : radixVecEquiv p m i' = Function.update (radixVecEquiv p m i) u d :=
      radixVecEquiv_radixUpdate p m i u d
    have hj'_vec : radixVecEquiv p m j' = Function.update (radixVecEquiv p m j) u d :=
      radixVecEquiv_radixUpdate p m j u d
    have hsub_eq := singlePrimePhaseFun_update_sub_update p m s lam hs₁ hm π g g₀ h γ
      (radixVecEquiv p m i) (radixVecEquiv p m j) ϕ hphi_pos hmin d
    have hpi : liftTailCoord m s hs₁ hm (π ⟨ϕ.val - 1, by omega⟩) = u := by
      dsimp [u, ϕ]
      rw [hpivot_eq]
    rw [hpi] at hsub_eq
    let q_div : ℕ := lam / p
    have hmul_mod := natCast_div_mul_mod_add_sub hdvd d₀ δ
    have hexp :
        singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i') -
          singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m j') =
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
          singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m j)) +
        ((((lam / p : ℕ) : ℤ) * (stepDiff * (δ : ℤ)) : ℤ) : ZMod lam) := by
      rw [hi'_vec, hj'_vec]
      have hstep :
          ((lam / p : ℕ) : ZMod lam) *
            (((d : ℕ) : ZMod lam) - ((radixVecEquiv p m i u : ℕ) : ZMod lam)) *
            (((radixVecEquiv p m i (coord ϕ) : ℕ) : ZMod lam) -
              ((radixVecEquiv p m j (coord ϕ) : ℕ) : ZMod lam)) =
          (((q_div : ℤ) * (stepDiff * (δ : ℤ)) : ℤ) : ZMod lam) := by
        have h1 :
            ((lam / p : ℕ) : ZMod lam) *
              (((d : ℕ) : ZMod lam) - ((radixVecEquiv p m i u : ℕ) : ZMod lam)) =
            ((lam / p : ℕ) : ZMod lam) * ((δ.val : ℕ) : ZMod lam) :=
          hmul_mod
        rw [h1]
        exact natCast_mul_intCast_mul_sub lam q_div
          (radixVecEquiv p m i (coord ϕ)).val (radixVecEquiv p m j (coord ϕ)).val δ.val
      have hq2 :
          ((((lam / p : ℕ) : ℤ) * (stepDiff * (δ : ℤ)) : ℤ) : ZMod lam) =
          (((q_div : ℤ) * (stepDiff * (δ : ℤ)) : ℤ) : ZMod lam) := rfl
      rw [hq2]
      linear_combination hsub_eq + hstep
    rw [hexp, AddChar.map_add_eq_mul, stdAddChar_natCast_div_mul_int hdvd]
  rw [Finset.sum_congr rfl fun δ _ ↦ hterm δ, ← Finset.mul_sum]
  have hndvd : ¬ (p : ℤ) ∣ stepDiff := by
    intro hd
    have hval : ((radixVecEquiv p m i (coord ϕ) : ℕ) : ℤ) =
        ((radixVecEquiv p m j (coord ϕ) : ℕ) : ℤ) :=
      int_eq_of_sub_dvd (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (radixVecEquiv p m i (coord ϕ)).isLt)
        (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (radixVecEquiv p m j (coord ϕ)).isLt) hd
    exact hne (Fin.ext (Int.ofNat.inj hval))
  rw [ComplementarySeq.sum_stdAddChar_intCast_mul_eq_zero hp hndvd, mul_zero]

private lemma sum_case2_singlePrime_eq_zero (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (γ : Fin p) (τ : ℕ)
    (hτ_tail : ∀ (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m),
      ∃ k : Fin (m - s + 1),
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) ≠
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k))) :
    let u₀ : Fin m := liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)
    let S_II : Finset (Fin (p ^ m)) :=
      Finset.univ.filter fun i : Fin (p ^ m) ↦
        ∃ hi : i.val + τ < p ^ m,
          radixVecEquiv p m i u₀ = radixVecEquiv p m ⟨i.val + τ, hi⟩ u₀
    ∑ i ∈ S_II,
      (if hi : i.val + τ < p ^ m then
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
             (radixVecEquiv p m ⟨i.val + τ, hi⟩))
      else 0) = 0 := by
  classical
  intro u₀ S_II
  let F : Fin (p ^ m) → ℂ := fun i ↦
    if hi : i.val + τ < p ^ m then
      ZMod.stdAddChar (N := lam)
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
         singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
           (radixVecEquiv p m ⟨i.val + τ, hi⟩))
    else 0
  let pivot : Fin (p ^ m) → Fin m := case2PivotCoord p m s hs₁ hm π τ
  have hshift : ∀ i ∈ S_II, ∀ δ : Fin p,
      radixShiftDigit p m (pivot i) δ i ∈ S_II ∧
        pivot (radixShiftDigit p m (pivot i) δ i) = pivot i := by
    intro i hi_mem δ
    rw [Finset.mem_filter] at hi_mem
    have hpres := case2PivotCoord_shift_pres p m s hs₁ hm π τ hτ_tail i hi_mem.2 δ
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres.1⟩, hpres.2⟩
  have hbij : ∀ δ : Fin p,
      ∑ i ∈ S_II, F i = ∑ i ∈ S_II, F (radixShiftDigit p m (pivot i) δ i) := by
    intro δ
    let negδ : Fin p := ⟨(p - δ.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
    have hneg1 : (δ.val + negδ.val) % p = 0 := by
      dsimp [negδ]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : δ.val + (p - δ.val) = p := by omega
      rw [hsum, Nat.mod_self]
    have hneg2 : (negδ.val + δ.val) % p = 0 := by
      rw [add_comm]
      exact hneg1
    symm
    refine Finset.sum_bij' (g := F)
      (fun i _ ↦ radixShiftDigit p m (pivot i) δ i)
      (fun i _ ↦ radixShiftDigit p m (pivot i) negδ i)
      (fun i hi ↦ (hshift i hi δ).1)
      (fun i hi ↦ (hshift i hi negδ).1)
      (fun i hi ↦ ?_)
      (fun i hi ↦ ?_)
      (fun _ _ ↦ rfl)
    · rw [(hshift i hi δ).2]
      exact radixShiftDigit_cancel (pivot i) δ negδ hneg1 i
    · rw [(hshift i hi negδ).2]
      exact radixShiftDigit_cancel (pivot i) negδ δ hneg2 i
  have hsum_mul : (p : ℂ) * ∑ i ∈ S_II, F i = 0 := by
    calc
      (p : ℂ) * ∑ i ∈ S_II, F i
        = ∑ _δ : Fin p, ∑ i ∈ S_II, F i := by simp
      _ = ∑ δ : Fin p, ∑ i ∈ S_II, F (radixShiftDigit p m (pivot i) δ i) :=
          Finset.sum_congr rfl fun δ _ ↦ hbij δ
      _ = ∑ i ∈ S_II, ∑ δ : Fin p, F (radixShiftDigit p m (pivot i) δ i) :=
          Finset.sum_comm
      _ = ∑ _i ∈ S_II, (0 : ℂ) := by
          refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
          rw [Finset.mem_filter] at hi_mem
          exact sum_case2_orbit_eq_zero p m s lam hp hdvd hs₁ hm π g g₀ h γ τ hτ_tail i hi_mem.2
      _ = 0 := Finset.sum_const_zero
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact (mul_eq_zero.mp hsum_mul).resolve_left hp_ne

/-- Positive-shift autocorrelation sum cancellation: for any positive shift `τ : ℕ` such that
every index pair `(i, i + τ)` in `Fin (p ^ m)` differs in at least one tail coordinate
`liftTailCoord m s hs₁ hm (π k)`, the sum of aperiodic autocorrelations of
`Papers.arxiv_2305_04698.singlePrimePhaseSeq` over `γ : Fin p` vanishes. -/
theorem sum_aperiodicAutoCorr_singlePrime_pos_eq_zero (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) (τ : ℕ)
    (hτ_tail : ∀ (i : Fin (p ^ m)) (hi : i.val + τ < p ^ m),
      ∃ k : Fin (m - s + 1),
        radixVecEquiv p m i (liftTailCoord m s hs₁ hm (π k)) ≠
          radixVecEquiv p m ⟨i.val + τ, hi⟩ (liftTailCoord m s hs₁ hm (π k))) :
    ∑ γ : Fin p,
      ComplementarySeq.aperiodicAutoCorr
        (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) (τ : ℤ) = 0 := by
  classical
  let u₀ : Fin m := liftTailCoord m s hs₁ hm (π ⟨0, by omega⟩)
  let F : Fin p → Fin (p ^ m) → ℂ := fun γ i ↦
    if hi : i.val + τ < p ^ m then
      ZMod.stdAddChar (N := lam)
        (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
         singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
           (radixVecEquiv p m ⟨i.val + τ, hi⟩))
    else 0
  have hcorr : ∀ γ : Fin p,
      ComplementarySeq.aperiodicAutoCorr
        (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) (τ : ℤ) =
      ∑ i : Fin (p ^ m), F γ i := by
    intro γ
    rw [singlePrimePhaseSeq_def,
      ComplementarySeq.aperiodicAutoCorr_phaseCode_of_nonneg lam _ (Int.natCast_nonneg τ),
      Int.toNat_natCast]
    let g_nat : ℕ → ℂ := fun k ↦
      if hk : k + τ < p ^ m then
        ZMod.stdAddChar (N := lam)
          (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m ⟨k, Nat.lt_of_add_right_lt hk⟩) -
           singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
            (radixVecEquiv p m ⟨k + τ, hk⟩))
      else 0
    have hrange :
        (∑ k ∈ Finset.range (p ^ m - τ), g_nat k) = ∑ k ∈ Finset.range (p ^ m), g_nat k := by
      refine Finset.sum_subset (Finset.range_mono (Nat.sub_le (p ^ m) τ)) fun k _ hk_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hk_not
      have hnot : ¬ (k + τ < p ^ m) := by omega
      simp [g_nat, hnot]
    have huniv : (∑ k ∈ Finset.range (p ^ m), g_nat k) = ∑ i : Fin (p ^ m), F γ i := by
      rw [← Fin.sum_univ_eq_sum_range g_nat]
    exact hrange.trans huniv
  simp_rw [hcorr]
  let Q : Fin (p ^ m) → Prop := fun i ↦
    ∃ hi : i.val + τ < p ^ m, radixVecEquiv p m i u₀ = radixVecEquiv p m ⟨i.val + τ, hi⟩ u₀
  have hsplit : ∀ γ : Fin p,
      (∑ i : Fin (p ^ m), F γ i) =
        (∑ i ∈ Finset.univ.filter Q, F γ i) +
          (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Q i), F γ i) :=
    fun γ ↦ (Finset.sum_filter_add_sum_filter_not Finset.univ Q (F γ)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hSII :
      (∑ γ : Fin p, ∑ i ∈ Finset.univ.filter Q, F γ i) = 0 := by
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    exact sum_case2_singlePrime_eq_zero p m s lam hp hdvd hs₁ hm π g g₀ h γ τ hτ_tail
  have hSI :
      (∑ γ : Fin p, ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ Q i), F γ i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
    rw [Finset.mem_filter] at hi_mem
    have hnotQ : ¬ Q i := hi_mem.2
    by_cases hi : i.val + τ < p ^ m
    · have hne : radixVecEquiv p m i u₀ ≠ radixVecEquiv p m ⟨i.val + τ, hi⟩ u₀ :=
        fun heq ↦ hnotQ ⟨hi, heq⟩
      have hF : ∀ γ : Fin p,
          F γ i =
            ZMod.stdAddChar (N := lam)
              (singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ (radixVecEquiv p m i) -
               singlePrimePhaseFun p m s lam hs₁ hm π g g₀ h γ
                 (radixVecEquiv p m ⟨i.val + τ, hi⟩)) := by
        intro γ
        dsimp [F]
        split_ifs
        rfl
      simp_rw [hF]
      exact sum_phase_diff_singlePrime_eq_zero p m s lam hp hdvd hs₁ hm π g g₀ h hne
    · have hF : ∀ γ : Fin p, F γ i = 0 := by
        intro γ
        dsimp [F]
        split_ifs
        rfl
      simp [hF]
  rw [hSII, hSI, add_zero]

end CancellationHelpers

/-! ### Main Single-Prime MSCS and Type-II ZCS Theorems -/

section MainTheorems

/-- Single-prime multiple shift complementary set construction: for a prime `p`, positive integer
`lam` with `p ∣ lam`, integers `1 ≤ s ≤ m`, permutation `π` of `Fin (m - s + 1)`, linear
coefficients `g`, constant `g₀`, and prefix function `h`, the `p`-sequence family
`Papers.arxiv_2305_04698.singlePrimePhaseSeq` forms a `(p, p ^ m, p ^ (s - 1))`-MSCS. -/
theorem thm_main (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    ComplementarySeq.IsMultipleShiftComplementarySet p (p ^ m) (p ^ (s - 1))
      (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  rw [ComplementarySeq.isMultipleShiftComplementarySet_iff_pos]
  refine ⟨Nat.pow_pos hp.pos, fun τ hτ₀ _ hdvd_τ ↦ ?_⟩
  have hτ_eq : ((τ.toNat : ℕ) : ℤ) = τ := Int.toNat_of_nonneg hτ₀.le
  rw [← hτ_eq]
  refine sum_aperiodicAutoCorr_singlePrime_pos_eq_zero p m s lam hp hdvd hs₁ hm π g g₀ h
    τ.toNat fun i hi ↦ ?_
  let j : Fin (p ^ m) := ⟨i.val + τ.toNat, hi⟩
  have hdvd_sub : ((p ^ (s - 1) : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) := by
    have hsub : (j : ℤ) - (i : ℤ) = τ := by
      dsimp [j]
      omega
    rw [hsub]
    exact hdvd_τ
  have hlow := radixVecEquiv_eq_of_sub_dvd_pow (p := p) (m := m) hdvd_sub
  have hij : i ≠ j := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp [j] at hv
    omega
  have hvec : radixVecEquiv p m i ≠ radixVecEquiv p m j :=
    fun hEq ↦ hij ((radixVecEquiv p m).injective hEq)
  have hex_r : ∃ r : Fin m, radixVecEquiv p m i r ≠ radixVecEquiv p m j r := by
    by_contra hno
    push Not at hno
    exact hvec (funext hno)
  rcases hex_r with ⟨r, hr_ne⟩
  have hr_ge : s - 1 ≤ r.val := by
    by_contra hr_lt
    rw [not_le] at hr_lt
    exact hr_ne (hlow r hr_lt)
  rcases exists_liftTailCoord_eq_of_le m s hs₁ hm hr_ge with ⟨k₀, hk₀⟩
  refine ⟨π.symm k₀, ?_⟩
  rw [Equiv.apply_symm_apply, hk₀]
  exact hr_ne

/-- High-lag autocorrelation vanishing: for any integer lag `τ` with `(p ^ (s - 1) : ℤ) < |τ|`,
the sum of aperiodic autocorrelations of `Papers.arxiv_2305_04698.singlePrimePhaseSeq` over
`γ : Fin p` vanishes. -/
theorem cor_1 (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    ∀ τ : ℤ, ((p ^ (s - 1) : ℕ) : ℤ) < |τ| →
      ∑ γ : Fin p,
        ComplementarySeq.aperiodicAutoCorr
          (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) τ = 0 := by
  intro τ hτ
  by_cases hle : ((p ^ m : ℕ) : ℤ) ≤ |τ|
  · exact Finset.sum_eq_zero fun γ _ ↦
      ComplementarySeq.aperiodicAutoCorr_of_le_abs _ hle
  · rw [not_le] at hle
    have hpos_lemma : ∀ σ : ℤ, ((p ^ (s - 1) : ℕ) : ℤ) < σ → σ < ((p ^ m : ℕ) : ℤ) →
        ∑ γ : Fin p,
          ComplementarySeq.aperiodicAutoCorr
            (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) σ = 0 := by
      intro σ hσ_gt _
      have hσ_pos : 0 < σ := by
        have hpow_nonneg : (0 : ℤ) ≤ ((p ^ (s - 1) : ℕ) : ℤ) := Int.natCast_nonneg _
        omega
      have hσ_eq : ((σ.toNat : ℕ) : ℤ) = σ := Int.toNat_of_nonneg hσ_pos.le
      rw [← hσ_eq]
      refine sum_aperiodicAutoCorr_singlePrime_pos_eq_zero p m s lam hp hdvd hs₁ hm π g g₀ h
        σ.toNat fun i hi ↦ ?_
      let j : Fin (p ^ m) := ⟨i.val + σ.toNat, hi⟩
      have hj_val : (j : ℤ) = (i : ℤ) + σ := by
        change ((i.val + σ.toNat : ℕ) : ℤ) = (i.val : ℤ) + σ
        rw [Nat.cast_add, hσ_eq]
      have hlt_sub : ((p ^ (s - 1) : ℕ) : ℤ) < (j : ℤ) - (i : ℤ) := by linarith
      rcases exists_ne_ge_of_pow_lt_sub (p := p) (m := m) hlt_sub with ⟨r, hr_ge, hr_ne⟩
      rcases exists_liftTailCoord_eq_of_le m s hs₁ hm hr_ge with ⟨k₀, hk₀⟩
      refine ⟨π.symm k₀, ?_⟩
      rw [Equiv.apply_symm_apply, hk₀]
      exact hr_ne
    rcases le_or_gt 0 τ with hnonneg | hneg
    · have habs : |τ| = τ := abs_of_nonneg hnonneg
      exact hpos_lemma τ (habs ▸ hτ) (habs ▸ hle)
    · have habs : |τ| = -τ := abs_of_neg hneg
      have hneg_sum := hpos_lemma (-τ) (habs ▸ hτ) (habs ▸ hle)
      have hconj :
          (∑ γ : Fin p,
            ComplementarySeq.aperiodicAutoCorr
              (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) τ) =
          star (∑ γ : Fin p,
            ComplementarySeq.aperiodicAutoCorr
              (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h γ) (-τ)) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [← ComplementarySeq.aperiodicAutoCorr_neg, neg_neg]
      rw [hconj, hneg_sum, star_zero]

/-- Type-II Z-complementary set property: `Papers.arxiv_2305_04698.singlePrimePhaseSeq` forms
a type-II `(p, p ^ m, p ^ m - p ^ (s - 1))`-Z-complementary set. -/
theorem remark_typeII_zcs (p m s lam : ℕ) [NeZero p] [NeZero lam]
    (hp : Nat.Prime p) (hdvd : p ∣ lam) (hs₁ : 1 ≤ s) (hm : s ≤ m)
    (π : Equiv.Perm (Fin (m - s + 1))) (g : Fin m → ZMod lam) (g₀ : ZMod lam)
    (h : (Fin (s - 1) → Fin p) → ZMod lam) :
    ComplementarySeq.IsTypeIIZComplementarySet p (p ^ m) (p ^ m - p ^ (s - 1))
      (singlePrimePhaseSeq p m s lam hs₁ hm π g g₀ h) := by
  have hlt : p ^ (s - 1) < p ^ m := Nat.pow_lt_pow_right hp.one_lt (by omega)
  refine ComplementarySeq.isTypeIIZComplementarySet_of_forall_gt (by omega) fun τ hτ ↦ ?_
  have hcast : ((p ^ m - p ^ (s - 1) : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) - ((p ^ (s - 1) : ℕ) : ℤ) :=
    Int.ofNat_sub hlt.le
  rw [hcast] at hτ
  have habs : ((p ^ (s - 1) : ℕ) : ℤ) < |τ| := lt_of_lt_of_le (by omega) (le_abs_self τ)
  exact cor_1 p m s lam hp hdvd hs₁ hm π g g₀ h τ habs

end MainTheorems

end Papers.arxiv_2305_04698
